import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Translation.Continuity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Leibniz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.Segment

/-!
# Approximation up to the boundary under the segment condition

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space and `1 ≤ p < ∞`. Let `Ω ⊆ E` be an open set satisfying the segment condition
(`PDEResLib.HasSegmentCondition`, `Sobolev/Domains/Cone/Segment.lean`): every frontier point has a
neighbourhood `U` and a vector `y ≠ 0` with `z + t • y ∈ Ω` for `z ∈ closure Ω ∩ U`, `0 < t < 1`.
Then every `f ∈ W^{k,p}(Ω; F)` is the limit in `W^{k,p}(Ω)` of restrictions to `Ω` of test
functions on `E`: `C_c^∞(E)|_Ω` is dense in `W^{k,p}(Ω)` (Adams–Fournier, *Sobolev Spaces*,
Theorem 3.22). `Ω` need not be bounded. Lipschitz and `C^m` boundaries satisfy the segment
condition, so this contains Evans §5.3.3, Theorem 3 (bounded `C¹` domains) and its
uniform-convergence remark.

## Main results

* `MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub`: **cutting off at infinity** in
  `W^{k,p}(Ω)`, for any open `Ω`: `D^j (χ(·/R) f) → D^j f` in `Lᵖ(Ω)` as `R → ∞`.
* `MemWkp.exists_testFunction_eLpNorm_sub_le_of_segmentCondition`,
  `MemWkp.exists_testFunction_tendsto_of_segmentCondition`: **approximation up to the boundary**:
  test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f` in `Lᵖ(Ω)` for all `j ≤ k`.
* `MemWkp.exists_testFunction_eLpNorm_sub_le_and_norm_sub_le_of_segmentCondition`,
  `MemWkp.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_segmentCondition`: for bounded
  `Ω` and `f` with a representative `v` continuous on `closure Ω`, the approximants can be chosen
  converging to `v` uniformly on `closure Ω` as well.
* `WkpSpace.dense_setOf_testFunction_of_segmentCondition`: bundled form.
* Corollaries for Lipschitz and `C^m` boundaries (`..._of_hasLipschitzBoundary`,
  `..._of_hasCkBoundary`), with no boundedness assumption except for uniform convergence.

## Implementation notes

* The proof follows Adams–Fournier. After cutting off at infinity, `f` vanishes outside a ball.
  A smooth partition of unity (`exists_smooth_partition_of_frontier_subset`) subordinate to the
  open set `Ω` and finitely many segment neighbourhoods splits `f` into pieces `g = ψ • f`
  supported in compact sets `S` inside segment neighbourhoods `U` with directions `y` (`y = 0`,
  `U = Ω` for the interior piece). The translate `g (· + t • y)` is a Sobolev function on
  `Ω - t • y`, which contains the compact set `closure Ω ∩ cthickening (δ / 2) (S - t • y)` for
  small `t > 0`; its mollifications `ρₙ ⋆ g (· + t • y)` are test functions converging to it in
  `W^{k,p}` near that set (`MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_subset`)
  and vanishing away from it, while `g (· + t • y) → g` by the continuity of translations in
  `Lᵖ(E)` of the weak differentials extended by zero (`tendsto_eLpNorm_comp_sub_sub`).
* The uniform estimate uses the uniform continuity of `v` on the compact `closure Ω` and the
  averaging bound `dist_convolution_le` for the mollifier.
* The approximation property is carried through the proof by a private predicate
  `IsTestApprox`, closed under finite sums, a.e. changes and limits in `W^{k,p}(Ω)`.
* Some auxiliary facts on indicators are stated for an abstract normed group: instantiating
  Mathlib's lemmas directly at spaces of multilinear maps `E [×j]→L[ℝ] F` triggers expensive
  unification of instance paths.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal NNReal

noncomputable section

namespace PDEResLib

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f g : E → F} {T : Set E} {v w : E → F}

/-! ### Auxiliary facts on indicators

Stated for an abstract normed group, so that instantiating them at spaces of multilinear maps
avoids expensive unification of instance paths. -/

section Indicator

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {H : Type*} [NormedAddCommGroup H]

/-- If `h = 1_s h` a.e. on `t ⊇ s`, the `Lᵖ(t)` norm of `h` is its `Lᵖ(s)` norm. -/
private theorem eLpNorm_restrict_eq_of_ae_eq_indicator {h : α → H} {s t : Set α}
    (hs : MeasurableSet s) (hst : s ⊆ t) (hh : h =ᵐ[ν.restrict t] s.indicator h) :
    eLpNorm h p (ν.restrict t) = eLpNorm h p (ν.restrict s) := by
  rw [eLpNorm_congr_ae hh, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    Measure.restrict_restrict hs, inter_eq_left.2 hst]

end Indicator

/-! ### Approximability by test functions -/

section Approx

/-- `f` is approximable in `W^{k,p}(Ω)` by test functions on `E` which are moreover uniformly
close to `v` on `T`. -/
private def IsTestApprox (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (k : ℕ) (f : E → F)
    (T : Set E) (v : E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : 𝓓((⊤ : Opens E), F), (∀ j ≤ k, eLpNorm (fun x ↦
    iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤
      ENNReal.ofReal ε) ∧ ∀ x ∈ T, ‖φ x - v x‖ ≤ ε

/-- Almost-everywhere equal representatives have the same test approximations. -/
private theorem IsTestApprox.congr (h : IsTestApprox μ Ω p k f T v)
    (hfg : f =ᵐ[μ.restrict Ω] g) (hvw : ∀ x ∈ T, v x = w x) : IsTestApprox μ Ω p k g T w := by
  intro ε hε
  obtain ⟨φ, h1, h2⟩ := h ε hε
  refine ⟨φ, fun j hj ↦ le_of_eq_of_le (eLpNorm_congr_ae ?_) (h1 j hj), fun x hx ↦ ?_⟩
  · filter_upwards [weakIteratedFDeriv_congr_ae (j := j) hfg] with x hx
    rw [hx]
  · rw [← hvw x hx]
    exact h2 x hx

/-- The zero test sequence approximates the zero function in the test approximation predicate. -/
private theorem isTestApprox_zero : IsTestApprox μ Ω p k (0 : E → F) T 0 := by
  intro ε hε
  refine ⟨0, fun j hj ↦ ?_, fun x _ ↦ ?_⟩
  · have h0 : (fun x ↦ iteratedFDeriv ℝ j ⇑(0 : 𝓓((⊤ : Opens E), F)) x -
        weakIteratedFDeriv μ Ω j (0 : E → F) x) =ᵐ[μ.restrict Ω]
          fun _ ↦ 0 := by
      filter_upwards [(HasWeakFTaylorSeriesUpTo.zero (μ := μ) (Ω := Ω) (k := k)
        (F := F)).weakIteratedFDeriv_ae_eq hj] with x hx
      rw [hx, FunLike.coe_zero]
      simp
    rw [eLpNorm_congr_ae h0]
    exact (eLpNorm_fun_zero (α := E) (ε := E [×j]→L[ℝ] F)
      (p := p) (μ := μ.restrict Ω)).trans_le bot_le
  · rw [FunLike.coe_zero]
    simp [hε.le]

/-- Adding two test approximations gives a test approximation to the sum. -/
private theorem IsTestApprox.add (hf : MemWkp μ Ω p k f) (hg : MemWkp μ Ω p k g)
    (h₁ : IsTestApprox μ Ω p k f T v) (h₂ : IsTestApprox μ Ω p k g T w) (hp : 1 ≤ p) :
    IsTestApprox μ Ω p k (f + g) T (v + w) := by
  intro ε hε
  obtain ⟨φ₁, h11, h12⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨φ₂, h21, h22⟩ := h₂ (ε / 2) (half_pos hε)
  have hε2 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine ⟨φ₁ + φ₂, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hD : ∀ x, iteratedFDeriv ℝ j ⇑(φ₁ + φ₂) x =
        iteratedFDeriv ℝ j φ₁ x + iteratedFDeriv ℝ j φ₂ x := fun x ↦ by
      rw [FunLike.coe_add]
      exact iteratedFDeriv_add_apply
        ((φ₁.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((φ₂.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
    calc eLpNorm (fun x ↦ iteratedFDeriv ℝ j ⇑(φ₁ + φ₂) x -
          weakIteratedFDeriv μ Ω j (f + g) x) p (μ.restrict Ω)
        = eLpNorm ((fun x ↦ iteratedFDeriv ℝ j φ₁ x - weakIteratedFDeriv μ Ω j f x) +
            fun x ↦ iteratedFDeriv ℝ j φ₂ x - weakIteratedFDeriv μ Ω j g x) p
            (μ.restrict Ω) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [hf.weakIteratedFDeriv_add hg hj] with x hx
          simp only [hD, hx, Pi.add_apply]
          abel
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          (eLpNorm_add_le hp).trans (add_le_add (h11 j hj) (h21 j hj))
      _ = ENNReal.ofReal ε := hε2
  · calc ‖(φ₁ + φ₂) x - (v + w) x‖ = ‖(φ₁ x - v x) + (φ₂ x - w x)‖ := by
          rw [FunLike.coe_add]
          simp only [Pi.add_apply]
          congr 1
          abel
      _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add (h12 x hx) (h22 x hx))
      _ = ε := add_halves ε

/-- Assume `∀ i ∈ s, MemWkp μ Ω p k (g i)`, `∀ i ∈ s, IsTestApprox μ Ω p k (g i) T (w i)`, and `1
≤ p`. Then `MemWkp μ Ω p k (∑ i ∈ s, g i)` and `IsTestApprox μ Ω p k (∑ i ∈ s, g i) T (∑ i ∈ s, w
i)`. -/
private theorem isTestApprox_sum {ι : Type*} (s : Finset ι) {g w : ι → E → F}
    (hg : ∀ i ∈ s, MemWkp μ Ω p k (g i)) (h : ∀ i ∈ s, IsTestApprox μ Ω p k (g i) T (w i))
    (hp : 1 ≤ p) :
    MemWkp μ Ω p k (∑ i ∈ s, g i) ∧ IsTestApprox μ Ω p k (∑ i ∈ s, g i) T (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using memWkp_zero, by simpa using isTestApprox_zero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have ha' := Finset.mem_insert_self a s
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hg a ha').add h1, (h a ha').add (hg a ha') h1 h2 hp⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Approximability passes to limits in `W^{k,p}(Ω)`. -/
private theorem IsTestApprox.of_approx (hp : 1 ≤ p)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, MemWkp μ Ω p k g ∧ IsTestApprox μ Ω p k g T v ∧ ∀ j ≤ k,
      eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) ≤ ENNReal.ofReal ε) :
    IsTestApprox μ Ω p k f T v := by
  intro ε hε
  obtain ⟨g, hg, hgA, hgf⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨φ, hφ1, hφ2⟩ := hgA (ε / 2) (half_pos hε)
  refine ⟨φ, fun j hj ↦ ?_, fun x hx ↦ (hφ2 x hx).trans (half_le_self hε.le)⟩
  calc eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω)
      = eLpNorm ((fun x ↦ iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω j g x) +
          fun x ↦ weakIteratedFDeriv μ Ω j g x - weakIteratedFDeriv μ Ω j f x) p
          (μ.restrict Ω) := by
        congr 1
        funext x
        simp only [Pi.add_apply, sub_add_sub_cancel]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (eLpNorm_add_le hp).trans (add_le_add (hφ1 j hj) (hgf j hj))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- From approximability to a sequence of approximants. -/
private theorem IsTestApprox.exists_seq (h : IsTestApprox μ Ω p k f T v) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), (∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦
      iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop
        (𝓝 0)) ∧ TendstoUniformlyOn (fun n x ↦ φ n x) v atTop T := by
  choose φ hφ1 hφ2 using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨φ, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) fun n ↦ hφ1 n j hj, ?_⟩
  · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    exact (hφ2 n x hx).trans_lt ((Nat.one_div_le_one_div hn).trans_lt hN)

end Approx

/-! ### Translated mollifications -/

section Translation

variable [μ.IsAddHaarMeasure]

/-- The mollification `ρₙ ⋆ g (· + a)` of a translate. -/
private def transMoll (μ : Measure E) (g : E → F) (a : E) (n : ℕ) : E → F :=
  (bumpOfRadius E (1 / ((n : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
    fun x ↦ g (x + a)

omit [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- If `∀ x, g x ≠ 0 → x ∈ S`, then the support of `transMoll μ g a n` is contained in `thickening
(bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut ((· + a) ⁻¹' S)`. -/
private theorem support_transMoll_subset [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {S : Set E} (hgS : ∀ x, g x ≠ 0 → x ∈ S) (a : E)
    (n : ℕ) :
    support (transMoll μ g a n) ⊆
      thickening (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut ((· + a) ⁻¹' S) := by
  intro x hx
  obtain ⟨t, ht, z, hz, rfl⟩ := Set.mem_add.1 (support_convolution_subset _ hx)
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ht
  refine mem_thickening_iff.2 ⟨z, hgS _ hz, ?_⟩
  rwa [dist_eq_norm, add_sub_cancel_right]

omit [CompleteSpace F] in
/-- If `g` belongs to $L^{p}$ with respect to `μ` and `1 ≤ p`, then `transMoll μ g a n` is smooth.
-/
private theorem contDiff_transMoll (hg : MemLp g p μ) (hp : 1 ≤ p) (a : E) (n : ℕ) :
    ContDiff ℝ ∞ (transMoll μ g a n) :=
  ((bumpOfRadius E (1 / ((n : ℝ) + 1))).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left
    _ (bumpOfRadius E (1 / ((n : ℝ) + 1))).contDiff_normed
    ((hg.comp_measurePreserving (measurePreserving_add_right μ a)).locallyIntegrable hp)

omit [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- If `S` is compact and `∀ x, g x ≠ 0 → x ∈ S`, then `transMoll μ g a n` has compact support. -/
private theorem hasCompactSupport_transMoll [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {S : Set E} (hS : IsCompact S)
    (hgS : ∀ x, g x ≠ 0 → x ∈ S) (a : E) (n : ℕ) : HasCompactSupport (transMoll μ g a n) :=
  HasCompactSupport.intro ((Homeomorph.addRight a).isCompact_preimage.2 hS).cthickening
    fun _ hx ↦ notMem_support.1 fun h ↦ hx (thickening_subset_cthickening _ _
      (support_transMoll_subset hgS a n h))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A Sobolev function vanishing outside `Ω` lies in `Lᵖ(E)`. -/
private theorem MemWkp.memLp_of_support_subset (hg : MemWkp μ Ω p k g)
    (hgΩ : ∀ x, g x ≠ 0 → x ∈ (Ω : Set E)) : MemLp g p μ := by
  have h := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hg.memLp
  rwa [indicator_eq_self.2 fun x hx ↦ hgΩ x hx] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The geometry of the translation step: if `cthickening δ S ⊆ U`, the segment condition holds
on `U` with direction `y`, `0 < t < 1` and `‖t • y‖ < δ / 2`, then the points of `closure Ω` near
`S - t • y` are translated into `Ω` by `t • y`. -/
private theorem closure_inter_cthickening_subset {S U : Set E} {y : E}
    (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω) {δ : ℝ}
    (hδ : 0 < δ) (hδU : cthickening δ S ⊆ U) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hta : ‖t • y‖ < δ / 2) :
    closure (Ω : Set E) ∩ cthickening (δ / 2) ((· + t • y) ⁻¹' S) ⊆
      (· + t • y) ⁻¹' (Ω : Set E) := by
  have hle : δ / 2 + ‖t • y‖ ≤ δ := by linarith
  have hS'U : cthickening (δ / 2) ((· + t • y) ⁻¹' S) ⊆ U := by
    refine (cthickening_subset_of_subset _ ?_).trans ((cthickening_cthickening_subset
      (half_pos hδ).le (norm_nonneg _) S).trans ((cthickening_mono hle S).trans hδU))
    intro x hx
    refine mem_cthickening_of_dist_le x (x + t • y) ‖t • y‖ S hx ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact fun z hz ↦ hseg z ⟨hz.1, hS'U hz.2⟩ t ht

/-- **The translation step, `W^{k,p}` part.** Let `g ∈ W^{k,p}(Ω)` vanish outside `Ω ∩ S`, with
`S` compact inside an open `U` such that `z + t • y ∈ Ω` for `z ∈ closure Ω ∩ U`, `0 < t < 1`.
Then for small `t > 0` and large `n` the mollified translates `ρₙ ⋆ g (· + t • y)` are
`ε`-close to `g` in `W^{k,p}(Ω)`. -/
private theorem eventually_eLpNorm_transMoll_sub_le (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hg : MemWkp μ Ω p k g) {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    {y : E} (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    (hgS : ∀ x, g x ≠ 0 → x ∈ (Ω : Set E) ∩ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ j ≤ k, eLpNorm (fun x ↦
      iteratedFDeriv ℝ j (transMoll μ g (t • y) n) x - weakIteratedFDeriv μ Ω j g x) p
        (μ.restrict Ω) ≤ ENNReal.ofReal ε := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  have hgm : MemLp g p μ := hg.memLp_of_support_subset fun x hx ↦ (hgS x hx).1
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  -- the weak differentials extended by zero, and the continuity of their translations
  obtain ⟨G, hGdef⟩ : ∃ G : (j : ℕ) → E → E [×j]→L[ℝ] F,
      G = fun j ↦ (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j g) := ⟨_, rfl⟩
  have hG : ∀ j ≤ k, MemLp (G j) p μ := fun j hj ↦ by
    rw [hGdef]
    exact (memLp_indicator_iff_restrict (ε := E [×j]→L[ℝ] F) hΩm.nullMeasurableSet).2
      (hg.memLp_weakIteratedFDeriv hj)
  have hty : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ t • y) (𝓝 0) (𝓝 ((0 : ℝ) • y)) :=
      (continuous_id.smul continuous_const).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have htr : ∀ j ≤ k, Tendsto (fun t : ℝ ↦ eLpNorm (fun x ↦ G j (x + t • y) - G j x) p μ)
      (𝓝[>] 0) (𝓝 0) := by
    intro j hj
    have hlim : Tendsto (fun t : ℝ ↦ -(t • y)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hty.neg
    refine ((tendsto_eLpNorm_comp_sub_sub hp hp' (hG j hj)).comp hlim).congr fun t ↦ ?_
    simp only [comp_apply, sub_neg_eq_add]
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    (tendsto_norm_zero.comp hty).eventually (gt_mem_nhds (half_pos hδ)),
    (eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
      ENNReal.tendsto_nhds_zero.1 (htr j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2]
    with t ht htδ htG
  -- the translate `h = g (· + a)` lives on `Ωt ⊇ closure Ω ∩ cthickening (δ / 2) S'`
  set a : E := t • y
  have hta : ‖a‖ < δ / 2 := htδ
  set h : E → F := fun x ↦ g (x + a)
  set Ωt : Opens E := Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω
  have hh : MemWkp μ Ωt p k h := MemWkp.comp_add_right a hg
  set S' : Set E := (· + a) ⁻¹' S
  have hS' : IsCompact S' := (Homeomorph.addRight a).isCompact_preimage.2 hS
  have hhS' : ∀ x, h x ≠ 0 → x ∈ S' := fun x hx ↦ (hgS _ hx).2
  set K : Set E := closure (Ω : Set E) ∩ cthickening (δ / 2) S'
  have hK : IsCompact K := hS'.cthickening.inter_left isClosed_closure
  have hKΩt : K ⊆ Ωt := closure_inter_cthickening_subset hseg hδ hδU ht hta
  set Ω' : Opens E := Ω ⊓ ⟨thickening (δ / 2) S', isOpen_thickening⟩
  have hΩ'Ω : (Ω' : Set E) ⊆ Ω := fun x hx ↦ hx.1
  have hΩ'K : (Ω' : Set E) ⊆ K := fun x hx ↦
    ⟨subset_closure hx.1, thickening_subset_cthickening _ _ hx.2⟩
  have hΩ'Ωt : Ω' ≤ Ωt := fun x hx ↦ hKΩt (hΩ'K hx)
  have hmoll : Tendsto (fun n : ℕ ↦ (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  filter_upwards [(eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
      ENNReal.tendsto_nhds_zero.1
        (hh.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_subset hp hp' hK hΩ'K hKΩt
          hmoll (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2,
    hmoll.eventually (gt_mem_nhds (half_pos hδ))] with n hn hrn
  intro j hj
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  set φ := transMoll μ g a n
  have hφ : ContDiff ℝ ∞ φ := contDiff_transMoll hgm hp a n
  -- the derivatives of `φ` vanish off `thickening (δ / 2) S'`
  have hφ0 : ∀ x, x ∉ thickening (δ / 2) S' → iteratedFDeriv ℝ j φ x = 0 := by
    intro x hx
    refine notMem_support.1 fun hx' ↦ hx ?_
    have h2 : tsupport φ ⊆
        cthickening (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut S' :=
      (closure_mono (support_transMoll_subset (fun x hx ↦ (hgS x hx).2) a n)).trans
        (closure_thickening_subset_cthickening _ _)
    exact cthickening_subset_thickening' (half_pos hδ) hrn S'
      (h2 (support_iteratedFDeriv_subset j hx'))
  -- the weak differentials of the translate
  have hW1 : weakIteratedFDeriv μ Ωt j h =ᵐ[μ.restrict Ωt]
      fun x ↦ weakIteratedFDeriv μ Ω j g (x + a) := hg.weakIteratedFDeriv_comp_add_right_ae_eq a hj
  have hW0 : ∀ᵐ x ∂μ.restrict Ωt, x ∉ S' → weakIteratedFDeriv μ Ωt j h x = 0 :=
    hh.ae_weakIteratedFDeriv_eq_zero hS'.isClosed
      (ae_of_all _ fun x hx ↦ not_not.1 fun h' ↦ hx (hhS' x h')) hj
  have hW2 : weakIteratedFDeriv μ Ω' j h =ᵐ[μ.restrict Ω'] weakIteratedFDeriv μ Ωt j h :=
    hh.weakIteratedFDeriv_mono_set_ae_eq hΩ'Ωt hj
  set Fj : E → E [×j]→L[ℝ] F := fun x ↦ iteratedFDeriv ℝ j φ x - G j (x + a)
  have hFΩ' : Fj =ᵐ[μ.restrict Ω'] fun x ↦
      iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω' j h x := by
    filter_upwards [hW2, ae_restrict_of_ae_restrict_of_subset hΩ'Ωt hW1,
      ae_restrict_mem Ω'.isOpen.measurableSet] with x h2 h1 hx
    have hxa : x + a ∈ (Ω : Set E) := hΩ'Ωt hx
    simp only [Fj, hGdef, indicator_of_mem hxa, h2, h1]
  have hFΩ : Fj =ᵐ[μ.restrict Ω] (Ω' : Set E).indicator Fj := by
    have h1 := (ae_restrict_iff' Ωt.isOpen.measurableSet).1 hW1
    have h0 := (ae_restrict_iff' Ωt.isOpen.measurableSet).1 hW0
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h0, ae_restrict_mem hΩm]
      with x h1 h0 hxΩ
    by_cases hx : x ∈ (Ω' : Set E)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hxth : x ∉ thickening (δ / 2) S' := fun h' ↦ hx ⟨hxΩ, h'⟩
      simp only [Fj, hφ0 x hxth, zero_sub, neg_eq_zero]
      by_cases hxa : x + a ∈ (Ω : Set E)
      · have hxt : x ∈ (Ωt : Set E) := hxa
        simp only [hGdef, indicator_of_mem hxa]
        rw [← h1 hxt, h0 hxt fun h' ↦ hxth (self_subset_thickening (half_pos hδ) _ h')]
      · simp only [hGdef]
        exact indicator_of_notMem hxa _
  calc eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω j g x) p
        (μ.restrict Ω)
      = eLpNorm (Fj + fun x ↦ G j (x + a) - G j x) p (μ.restrict Ω) := by
        refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hΩm fun x hx ↦ ?_)
        have hGx : G j x = weakIteratedFDeriv μ Ω j g x := by
          rw [hGdef]
          exact indicator_of_mem hx _
        simp only [Fj, Pi.add_apply, sub_add_sub_cancel, hGx]
    _ ≤ eLpNorm Fj p (μ.restrict Ω) +
          eLpNorm (fun x ↦ G j (x + a) - G j x) p (μ.restrict Ω) :=
        eLpNorm_add_le (f := Fj) (g := fun x ↦ G j (x + a) - G j x) (μ := μ.restrict Ω) hp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        refine add_le_add ?_ ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (htG j hj'))
        rw [eLpNorm_restrict_eq_of_ae_eq_indicator Ω'.isOpen.measurableSet hΩ'Ω hFΩ,
          eLpNorm_congr_ae hFΩ']
        exact hn j hj'
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **The translation step, uniform part.** In the situation of
`eventually_eLpNorm_transMoll_sub_le`, if moreover `closure Ω` is compact and `g = v` a.e. on `Ω`
for some `v` continuous on `closure Ω` and vanishing on `closure Ω \ S`, then for small `t > 0`
and large `n` the mollified translates are uniformly `ε`-close to `v` on `closure Ω`. -/
private theorem eventually_norm_transMoll_sub_le (hg : MemWkp μ Ω p k g)
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) {y : E}
    (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    (hgS : ∀ x, g x ≠ 0 → x ∈ (Ω : Set E) ∩ S) (hcl : IsCompact (closure (Ω : Set E)))
    (hv : ContinuousOn v (closure (Ω : Set E))) (hgv : g =ᵐ[μ.restrict Ω] v)
    (hvS : ∀ x ∈ closure (Ω : Set E), x ∉ S → v x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ closure (Ω : Set E),
      ‖transMoll μ g (t • y) n x - v x‖ ≤ ε := by
  classical
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hgm : MemLp g p μ := hg.memLp_of_support_subset fun x hx ↦ (hgS x hx).1
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨η, hη, hvη⟩ :=
    Metric.uniformContinuousOn_iff_le.1 (hcl.uniformContinuousOn_of_continuous hv) ε hε
  have hty : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ t • y) (𝓝 0) (𝓝 ((0 : ℝ) • y)) :=
      (continuous_id.smul continuous_const).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT one_pos, (tendsto_norm_zero.comp hty).eventually
    (gt_mem_nhds (lt_min (half_pos hδ) (half_pos hη)))] with t ht htδ
  set a : E := t • y
  have hta : ‖a‖ < min (δ / 2) (η / 2) := htδ
  set S' : Set E := (· + a) ⁻¹' S
  have hS' : IsCompact S' := (Homeomorph.addRight a).isCompact_preimage.2 hS
  set K : Set E := closure (Ω : Set E) ∩ cthickening (δ / 2) S'
  have hK : IsCompact K := hS'.cthickening.inter_left isClosed_closure
  have hKΩt : K ⊆ (· + a) ⁻¹' (Ω : Set E) :=
    closure_inter_cthickening_subset hseg hδ hδU ht (hta.trans_le (min_le_left _ _))
  obtain ⟨η', hη', hη'K⟩ := hK.exists_cthickening_subset_open
    (Ω.isOpen.preimage (continuous_add_const a)) hKΩt
  -- the translate agrees a.e. with the translate of `v` cut off outside `Ω - a`
  set h₃ : E → F := fun z ↦ if z + a ∈ (Ω : Set E) then v (z + a) else 0
  have hh₃ : (fun z ↦ g (z + a)) =ᵐ[μ] h₃ := by
    filter_upwards [(measurePreserving_add_right μ a).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hΩm).1 hgv)] with z hz
    by_cases hza : z + a ∈ (Ω : Set E)
    · simp only [h₃, ite_eq_left hza, hz hza]
    · simp only [h₃, ite_eq_right hza]
      by_contra hne
      exact hza (hgS _ hne).1
  have hh₃m : AEStronglyMeasurable h₃ μ :=
    (hgm.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right μ a)).congr hh₃
  have hmoll : Tendsto (fun n : ℕ ↦ (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ ↦ Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  filter_upwards [hmoll.eventually
    (gt_mem_nhds (lt_min (half_pos hδ) (lt_min hη' (half_pos hη))))] with n hrn
  set b := bumpOfRadius E (1 / ((n : ℝ) + 1))
  set r := b.rOut
  have hr : r < δ / 2 ∧ r < η' ∧ r < η / 2 := ⟨hrn.trans_le (min_le_left _ _),
    (hrn.trans_le (min_le_right _ _)).trans_le (min_le_left _ _),
    (hrn.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
  intro x hx
  by_cases hxK : x ∈ cthickening (δ / 2) S'
  · have hconv : transMoll μ g a n x =
        (b.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h₃) x := by
      unfold transMoll
      rw [convolution_congr _ (ae_eq_refl _) hh₃]
    rw [hconv, ← dist_eq_norm]
    refine dist_convolution_le hε.le b.support_normed_eq.subset b.nonneg_normed b.integral_normed
      hh₃m fun z hz ↦ ?_
    rw [mem_ball] at hz
    have hza : z + a ∈ (Ω : Set E) :=
      hη'K (mem_cthickening_of_dist_le z x η' K ⟨hx, hxK⟩ (hz.trans hr.2.1).le)
    simp only [h₃, ite_eq_left hza]
    refine hvη _ (subset_closure hza) x hx ?_
    calc dist (z + a) x ≤ dist z x + ‖a‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add (hz.trans hr.2.2).le (hta.le.trans (min_le_right _ _))
      _ = η := add_halves η
  · have h1 : transMoll μ g a n x = 0 := notMem_support.1 fun h' ↦ hxK
      (thickening_subset_cthickening _ _ (thickening_mono hr.1.le _
        (support_transMoll_subset (fun x hx ↦ (hgS x hx).2) a n h')))
    have h2 : v x = 0 := hvS x hx fun hxS ↦ hxK (mem_cthickening_of_dist_le x (x - a) (δ / 2) S'
      (by simpa [S'] using hxS) (by
        rw [dist_eq_norm, sub_sub_cancel]
        exact (hta.le.trans (min_le_left _ _))))
    rw [h1, h2, sub_zero, norm_zero]
    exact hε.le

/-- **The translation step**: a Sobolev function vanishing outside `Ω ∩ S`, `S` compact inside a
segment neighbourhood `U` with direction `y`, is approximable by test functions (uniformly close
to `v` on `T = closure Ω` under the hypotheses of the uniform part). -/
private theorem isTestApprox_of_translate (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemWkp μ Ω p k g)
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) {y : E}
    (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    (hgS : ∀ x, g x ≠ 0 → x ∈ (Ω : Set E) ∩ S)
    (hT : T = ∅ ∨ (T = closure (Ω : Set E) ∧ IsCompact (closure (Ω : Set E)) ∧
      ContinuousOn v (closure (Ω : Set E)) ∧ g =ᵐ[μ.restrict Ω] v ∧
      ∀ x ∈ closure (Ω : Set E), x ∉ S → v x = 0)) :
    IsTestApprox μ Ω p k g T v := by
  intro ε hε
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ T,
      ‖transMoll μ g (t • y) n x - v x‖ ≤ ε := by
    rcases hT with rfl | ⟨rfl, hcl, hv, hgv, hvS⟩
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ x hx ↦
        absurd hx (notMem_empty x)
    · exact eventually_norm_transMoll_sub_le hg hS hU hSU hseg hgS hcl hv hgv hvS hε
  obtain ⟨t, ht⟩ :=
    ((eventually_eLpNorm_transMoll_sub_le hp hp' hg hS hU hSU hseg hgS hε).and h2).exists
  obtain ⟨n, hn⟩ := (ht.1.and ht.2).exists
  have hgm : MemLp g p μ := hg.memLp_of_support_subset fun x hx ↦ (hgS x hx).1
  exact ⟨⟨transMoll μ g (t • y) n, contDiff_transMoll hgm hp _ n,
    hasCompactSupport_transMoll hS (fun x hx ↦ (hgS x hx).2) _ n, subset_univ _⟩, hn.1, hn.2⟩

end Translation

/-! ### Localisation -/

section Localisation

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Partition of unity adapted to the segment condition**: finitely many smooth compactly
supported `ψ i` summing to `1` on `closure Ω ∩ closedBall 0 R`, with `tsupport (ψ i)` inside an
open set `U i` on which the segment condition holds with direction `y i` (for the interior
piece, `U i = Ω` and `y i = 0`). -/
theorem exists_segment_partition (hΩ : HasSegmentCondition (Ω : Set E)) (R : ℝ) :
    ∃ (ι : Type u) (_ : Fintype ι) (ψ : ι → E → ℝ) (U : ι → Set E) (y : ι → E),
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ x ∈ closure (Ω : Set E) ∩ closedBall 0 R, ∑ i, ψ i x = 1) ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i, tsupport (ψ i) ⊆ U i) ∧
      ∀ i, ∀ z ∈ closure (Ω : Set E) ∩ U i, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y i ∈ Ω := by
  classical
  choose! V hV Y hY hVY using hΩ
  -- the cover of `closure Ω` by `Ω` (direction `0`) and the segment neighbourhoods
  set W : Option E → Set E := fun o ↦ o.elim (Ω : Set E) fun x ↦ interior (V x)
  set Z : Option E → E := fun o ↦ o.elim 0 Y
  set I : Set (Option E) := insert none (some '' frontier (Ω : Set E))
  have hWo : ∀ o ∈ I, IsOpen (W o) := by
    rintro o (rfl | ⟨x, -, rfl⟩)
    · exact Ω.isOpen
    · exact isOpen_interior
  have hWseg : ∀ o ∈ I, ∀ z ∈ closure (Ω : Set E) ∩ W o, ∀ t ∈ Ioo (0 : ℝ) 1,
      z + t • Z o ∈ Ω := by
    rintro o (rfl | ⟨x, hx, rfl⟩) z hz t ht
    · simpa [W, Z] using hz.2
    · exact hVY x hx z ⟨hz.1, interior_subset hz.2⟩ t ht
  set B : Set E := ball 0 (R + 1)
  have hb : Bornology.IsBounded ((Ω : Set E) ∩ B) := isBounded_ball.subset inter_subset_right
  have hfr : IsCompact (frontier ((Ω : Set E) ∩ B)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  have hcov : frontier ((Ω : Set E) ∩ B) ⊆ ⋃ o ∈ I, W o := by
    intro x hx
    have hxc : x ∈ closure (Ω : Set E) :=
      closure_mono inter_subset_left (frontier_subset_closure hx)
    by_cases hxΩ : x ∈ (Ω : Set E)
    · exact mem_biUnion (mem_insert none _) hxΩ
    · have hxf : x ∈ frontier (Ω : Set E) := ⟨hxc, by rwa [Ω.isOpen.interior_eq]⟩
      exact mem_biUnion (mem_insert_of_mem _ (mem_image_of_mem some hxf))
        (mem_interior_iff_mem_nhds.2 (hV x hxf))
  obtain ⟨b, hbI, hbfin, hbcov⟩ := hfr.elim_finite_subcover_image hWo hcov
  set s := hbfin.toFinset
  have hsI : ∀ i : s, (i : Option E) ∈ I := fun i ↦ hbI (hbfin.mem_toFinset.1 i.property)
  obtain ⟨ψ, hψs, hψc, -, hψ1, hψnone, hψsome⟩ := exists_smooth_partition_of_frontier_subset hb
    (fun i : s ↦ W i) (fun i ↦ hWo _ (hsI i)) fun x hx ↦ by
      obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.1 (hbcov hx)
      exact mem_iUnion.2 ⟨⟨o, hbfin.mem_toFinset.2 ho⟩, hxo⟩
  refine ⟨Option s, inferInstance, ψ, fun o ↦ o.elim (Ω : Set E) fun i ↦ W i,
    fun o ↦ o.elim 0 fun i ↦ Z i, hψs, hψc, fun x hx ↦ hψ1 x ?_, ?_, ?_, ?_⟩
  · have hxB : x ∈ B :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx.2).trans_lt (lt_add_one R))
    have := isOpen_ball.inter_closure ⟨hxB, hx.1⟩
    rwa [inter_comm] at this
  · rintro (_ | i)
    · exact Ω.isOpen
    · exact hWo _ (hsI i)
  · rintro (_ | i)
    · exact hψnone.trans (interior_subset.trans inter_subset_left)
    · exact hψsome i
  · rintro (_ | i) z hz t ht
    · simpa using hz.2
    · exact hWseg _ (hsI i) z hz t ht

variable [μ.IsAddHaarMeasure]

/-- **Functions with bounded support**: under the segment condition, a function of `W^{k,p}(Ω)`
vanishing a.e. outside a ball is approximable by test functions (uniformly close to `v` on
`closure Ω` when `f = v` a.e., `v` continuous on `closure Ω ⊆ closedBall 0 R`). -/
private theorem isTestApprox_of_ae_eq_zero (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hΩ : HasSegmentCondition (Ω : Set E)) (hf : MemWkp μ Ω p k f) {R : ℝ}
    (hfR : ∀ᵐ x ∂μ.restrict Ω, x ∉ closedBall (0 : E) R → f x = 0)
    (hT : T = ∅ ∨ (T = closure (Ω : Set E) ∧ closure (Ω : Set E) ⊆ closedBall 0 R ∧
      ContinuousOn v (closure (Ω : Set E)) ∧ f =ᵐ[μ.restrict Ω] v)) :
    IsTestApprox μ Ω p k f T v := by
  classical
  obtain ⟨ι, _, ψ, U, y, hψs, hψc, hψ1, hUo, hψU, hseg⟩ := exists_segment_partition hΩ R
  set S : ι → Set E := fun i ↦ tsupport (ψ i) ∩ closedBall 0 R
  have hS : ∀ i, IsCompact (S i) := fun i ↦ (hψc i).isCompact.inter_right isClosed_closedBall
  set g : ι → E → F := fun i ↦ ((Ω : Set E) ∩ S i).indicator fun x ↦ ψ i x • f x
  set w : ι → E → F := fun i x ↦ ψ i x • v x
  have hgψ : ∀ i, g i =ᵐ[μ.restrict Ω] fun x ↦ ψ i x • f x := fun i ↦ by
    filter_upwards [hfR, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    simp only [g]
    by_cases hxS : x ∈ S i
    · exact indicator_of_mem (show x ∈ (Ω : Set E) ∩ S i from ⟨hxΩ, hxS⟩) _
    · rw [indicator_of_notMem (fun h : x ∈ (Ω : Set E) ∩ S i ↦ hxS h.2)]
      by_cases hxt : x ∈ tsupport (ψ i)
      · rw [hx fun h ↦ hxS ⟨hxt, h⟩, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hxt, zero_smul]
  have hg : ∀ i, MemWkp μ Ω p k (g i) := fun i ↦
    (hf.contDiff_smul_of_hasCompactSupport ((hψs i).of_le (by exact_mod_cast le_top))
      (hψc i)).congr_ae (hgψ i).symm
  have hgS : ∀ i x, g i x ≠ 0 → x ∈ (Ω : Set E) ∩ S i := fun i x hx ↦ by
    by_contra h
    exact hx (indicator_of_notMem h _)
  have hpiece : ∀ i, IsTestApprox μ Ω p k (g i) T (w i) := fun i ↦ by
    refine isTestApprox_of_translate hp hp' (hg i) (hS i) (hUo i)
      (inter_subset_left.trans (hψU i)) (hseg i) (hgS i) ?_
    rcases hT with rfl | ⟨rfl, hcl, hv, hfv⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure hcl,
        (hψs i).continuous.continuousOn.smul hv, ?_, fun x hx hxS ↦ ?_⟩
      · filter_upwards [hgψ i, hfv] with x h1 h2
        rw [h1, h2]
      · have hxt : x ∉ tsupport (ψ i) := fun h ↦ hxS ⟨h, hcl hx⟩
        simp only [w, image_eq_zero_of_notMem_tsupport hxt, zero_smul]
  obtain ⟨-, hsum⟩ := isTestApprox_sum Finset.univ (fun i _ ↦ hg i) (fun i _ ↦ hpiece i) hp
  refine hsum.congr ?_ fun x hx ↦ ?_
  · filter_upwards [hfR, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [Finset.sum_apply]
    by_cases hxR : x ∈ closedBall (0 : E) R
    · have hgx : ∀ i, g i x = ψ i x • f x := fun i ↦ by
        simp only [g]
        by_cases hxt : x ∈ tsupport (ψ i)
        · exact indicator_of_mem (show x ∈ (Ω : Set E) ∩ S i from ⟨hxΩ, hxt, hxR⟩) _
        · rw [indicator_of_notMem (fun h : x ∈ (Ω : Set E) ∩ S i ↦ hxt h.2.1),
            image_eq_zero_of_notMem_tsupport hxt,
            zero_smul]
      simp only [hgx, ← Finset.sum_smul, hψ1 x ⟨subset_closure hxΩ, hxR⟩, one_smul]
    · rw [hx hxR]
      exact Finset.sum_eq_zero fun i _ ↦
      indicator_of_notMem (fun h : x ∈ (Ω : Set E) ∩ S i ↦ hxR h.2.2) _
  · rw [Finset.sum_apply]
    rcases hT with rfl | ⟨rfl, hcl, -, -⟩
    · exact absurd hx (notMem_empty x)
    · simp only [w, ← Finset.sum_smul, hψ1 x ⟨hx, hcl hx⟩, one_smul]

end Localisation

/-! ### Cutting off at infinity -/

section Cutoff

variable [μ.IsAddHaarMeasure]

/-- **Cutting off at infinity in `W^{k,p}(Ω)`**: let `χ` be smooth, compactly supported, `= 1` on
the closed unit ball, `f ∈ W^{k,p}(Ω; F)` and `p < ∞`. Then for `j ≤ k`,
`D^j (χ(·/R) f) → D^j f` in `Lᵖ(Ω)` as `R = m + 1 → ∞`. No condition on `Ω`. -/
theorem MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub (hf : MemWkp μ Ω p k f)
    (hp' : p ≠ ⊤) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1) {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j
      (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • f y) x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv (ψ := χ) (k := k) (S := univ) fun i hi ↦ by
    obtain ⟨C, hC⟩ := (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      |>.bounded_above_of_compact_support (hχc.iteratedFDeriv i)
    exact ⟨C, fun x _ ↦ hC x⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0 (mem_univ _))
  set H : E → ℝ := fun x ↦ ∑ i ∈ Finset.range (k + 1), ‖weakIteratedFDeriv μ Ω i f x‖
  have hHle : ∀ i ≤ k, ∀ x, ‖weakIteratedFDeriv μ Ω i f x‖ ≤ H x := fun i hi x ↦
    Finset.single_le_sum (f := fun i ↦ ‖weakIteratedFDeriv μ Ω i f x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set C : ℝ := M * 2 ^ j + 1
  have hHp : MemLp (fun x ↦ C * H x) p (μ.restrict Ω) :=
    (memLp_finsetSum _ fun i hi ↦ (hf.memLp_weakIteratedFDeriv
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).norm).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_indicator_le_norm hHp hp') (fun _ ↦ bot_le) fun m ↦ ?_
  set R : ℝ := (m : ℝ) + 1
  have hR : 1 ≤ R := by simp [R]
  have hR0 : 0 < R := by linarith
  set χR : E → ℝ := fun y ↦ χ (R⁻¹ • y)
  have hχR : ContDiff ℝ ∞ χR := hχ.comp (contDiff_const_smul _)
  have hD : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i χR x‖ ≤ M := fun i hi x ↦ by
    rw [iteratedFDeriv_comp_const_smul _ (hχ.of_le (by exact_mod_cast le_top)), norm_smul,
      norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
    calc (R⁻¹) ^ i * ‖iteratedFDeriv ℝ i χ (R⁻¹ • x)‖ ≤ 1 * M := by
          gcongr
          · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
          · exact hM i hi _ (mem_univ _)
      _ = M := one_mul _
  have hfχ : MemWkp μ Ω p k (fun y ↦ χR y • f y) :=
    hf.contDiff_smul_of_hasCompactSupport (hχR.of_le (by exact_mod_cast le_top))
      (hχc.comp_smul (inv_ne_zero hR0.ne'))
  -- on `Ω ∩ ball 0 R` the cutoff is `1`, so the weak differentials agree there
  set V : Opens E := Ω ⊓ ⟨ball 0 R, isOpen_ball⟩
  have hVΩ : V ≤ Ω := inf_le_left
  have hloc : ∀ᵐ x ∂μ.restrict V,
      weakIteratedFDeriv μ Ω j (fun y ↦ χR y • f y) x = weakIteratedFDeriv μ Ω j f x := by
    have heq : (fun y ↦ χR y • f y) =ᵐ[μ.restrict V] f :=
      ae_restrict_of_forall_mem V.isOpen.measurableSet fun x hx ↦ by
        have h1 : χR x = 1 := hχ1 _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, inv_mul_le_one₀ hR0]
          exact (mem_ball_zero_iff.1 hx.2).le)
        simp only [h1, one_smul]
    filter_upwards [hfχ.weakIteratedFDeriv_mono_set_ae_eq hVΩ hj,
      weakIteratedFDeriv_congr_ae (j := j) heq, hf.weakIteratedFDeriv_mono_set_ae_eq hVΩ hj]
      with x h1 h2 h3
    rw [← h1, h2, h3]
  have hloc' := (ae_restrict_iff' V.isOpen.measurableSet).1 hloc
  have hm : AEStronglyMeasurable (fun x ↦
      weakIteratedFDeriv μ Ω j (fun y ↦ χR y • f y) x - weakIteratedFDeriv μ Ω j f x)
      (μ.restrict Ω) := (hfχ.memLp_weakIteratedFDeriv hj).aestronglyMeasurable.sub
        (hf.memLp_weakIteratedFDeriv hj).aestronglyMeasurable
  refine eLpNorm_mono_ae_real hm ?_
  filter_upwards [ae_restrict_of_ae hloc', hf.weakIteratedFDeriv_contDiffOn_smul
    (hχR.contDiffOn.of_le (by exact_mod_cast le_top)) hj,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hl hL hxΩ
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : E | R ≤ ‖x‖} from hx)]
    refine (norm_sub_le _ _).trans ?_
    rw [hL]
    have h1 := norm_leibniz_le_of_le j (P := fun i ↦ iteratedFDeriv ℝ i χR x)
      (fun i ↦ weakIteratedFDeriv μ Ω i f x) fun i hi ↦ hD i (hi.trans hj) x
    have h2 : ∑ s : Finset (Fin j), ‖weakIteratedFDeriv μ Ω (sᶜ).card f x‖ ≤ 2 ^ j * H x := by
      calc ∑ s : Finset (Fin j), ‖weakIteratedFDeriv μ Ω (sᶜ).card f x‖
          ≤ ∑ _s : Finset (Fin j), H x := Finset.sum_le_sum fun s _ ↦
            hHle _ (((Finset.card_le_univ _).trans_eq (Fintype.card_fin j)).trans hj) x
        _ = 2 ^ j * H x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
    calc _ ≤ M * (2 ^ j * H x) + H x :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hM0)) (hHle j hj x)
      _ = C * H x := by ring
  · rw [indicator_of_notMem (show x ∉ {x : E | R ≤ ‖x‖} from hx),
      hl ⟨hxΩ, mem_ball_zero_iff.2 (not_le.1 hx)⟩, sub_self, norm_zero]

end Cutoff

/-! ### Approximation up to the boundary -/

section Approximation

variable [μ.IsAddHaarMeasure]

/-- Under the segment condition every `f ∈ W^{k,p}(Ω)` is approximable by test functions:
cut off at infinity, then localise and translate. -/
private theorem isTestApprox_of_segmentCondition (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) : IsTestApprox μ Ω p k f ∅ 0 := by
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → b x = 1 := fun x hx ↦
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  refine IsTestApprox.of_approx hp fun ε hε ↦ ?_
  have hlim := fun j (hj : j ≤ k) ↦ hf.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp'
    b.contDiff b.hasCompactSupport hχ1 hj
  obtain ⟨m, hm⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hlim j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _
      (ENNReal.ofReal_pos.2 hε)).exists
  set R : ℝ := (m : ℝ) + 1
  have hR0 : 0 < R := by positivity
  have hg : MemWkp μ Ω p k (fun y ↦ b (R⁻¹ • y) • f y) :=
    hf.contDiff_smul_of_hasCompactSupport
      ((b.contDiff.comp (contDiff_const_smul _)).of_le (by exact_mod_cast le_top))
      (b.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne'))
  refine ⟨_, hg, isTestApprox_of_ae_eq_zero hp hp' hΩ hg (R := 2 * R)
    (ae_of_all _ fun x hx ↦ ?_) (Or.inl rfl),
    fun j hj ↦ hm j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  have hb : R⁻¹ • x ∉ support b := by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [b.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0,
      not_lt, le_inv_mul_iff₀ hR0]
    change R * 2 ≤ ‖x‖
    linarith
  rw [notMem_support.1 hb, zero_smul]

/-- **Approximation up to the boundary under the segment condition**, quantitative form: for
an open set `Ω` with the segment condition, `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε > 0`, there
is a test function `φ ∈ 𝓓(E, F)` with `‖D^j φ - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k`. -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le_of_segmentCondition (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ _ ↦ le_top⟩
  obtain ⟨φ, hφ, -⟩ := isTestApprox_of_segmentCondition hf hp hp' hΩ ε.toReal
    (ENNReal.toReal_pos hε.ne' hεt)
  exact ⟨φ, fun j hj ↦ (hφ j hj).trans_eq (ENNReal.ofReal_toReal hεt)⟩

/-- **Approximation up to the boundary under the segment condition** (Adams–Fournier,
*Sobolev Spaces*, Theorem 3.22): for an open set `Ω` satisfying the segment condition (bounded
or not), `f ∈ W^{k,p}(Ω; F)` and `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E, F)` whose
derivatives of every order `j ≤ k` converge in `Lᵖ(Ω)` to the weak derivatives of `f`: the
restrictions to `Ω` of `C_c^∞(E)` are dense in `W^{k,p}(Ω)`. -/
theorem MemWkp.exists_testFunction_tendsto_of_segmentCondition (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) :=
  (isTestApprox_of_segmentCondition hf hp hp' hΩ).exists_seq.imp fun _ h ↦ h.1

/-- Under the segment condition on a bounded `Ω`, a Sobolev function with a representative `v`
continuous on `closure Ω` is approximable by test functions which are also uniformly close to
`v` on `closure Ω`. -/
private theorem isTestApprox_closure_of_segmentCondition (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hv : ContinuousOn v (closure (Ω : Set E))) (hfv : f =ᵐ[μ.restrict Ω] v) :
    IsTestApprox μ Ω p k f (closure (Ω : Set E)) v := by
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall 0
  exact isTestApprox_of_ae_eq_zero hp hp' hΩ hf
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx hxR ↦
      absurd (hR (subset_closure hx)) hxR) (Or.inr ⟨rfl, hR, hv, hfv⟩)

/-- **Approximation up to the boundary with uniform convergence**, quantitative form (Evans
§5.3.3, remark after Theorem 3): let `Ω` be a bounded open set with the segment condition,
`f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, with a representative `v` continuous on `closure Ω`. For
`ε > 0` there is a test function `φ ∈ 𝓓(E, F)` with `‖D^j φ - D^j f‖_{Lᵖ(Ω)} ≤ ε` for `j ≤ k`
and `‖φ - v‖ ≤ ε` on `closure Ω`. -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le_and_norm_sub_le_of_segmentCondition
    (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hv : ContinuousOn v (closure (Ω : Set E)))
    (hfv : f =ᵐ[μ.restrict Ω] v) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens E), F), (∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ENNReal.ofReal ε) ∧
      ∀ x ∈ closure (Ω : Set E), ‖φ x - v x‖ ≤ ε :=
  isTestApprox_closure_of_segmentCondition hf hp hp' hΩ hb hv hfv ε hε

/-- **Approximation up to the boundary with uniform convergence** (Evans §5.3.3, remark after
Theorem 3): for a bounded open set `Ω` with the segment condition and `f ∈ W^{k,p}(Ω; F)`,
`1 ≤ p < ∞`, with a representative `v` continuous on `closure Ω`, there are test functions
`φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f` in `Lᵖ(Ω)` for `j ≤ k` and `φ n → v` uniformly on
`closure Ω`. -/
theorem MemWkp.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_segmentCondition
    (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hv : ContinuousOn v (closure (Ω : Set E)))
    (hfv : f =ᵐ[μ.restrict Ω] v) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), (∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0)) ∧
      TendstoUniformlyOn (fun n x ↦ φ n x) v atTop (closure (Ω : Set E)) :=
  (isTestApprox_closure_of_segmentCondition hf hp hp' hΩ hb hv hfv).exists_seq

/-! #### Lipschitz and `C^m` boundaries -/

/-- **Approximation up to the boundary on Lipschitz domains** (bounded or not). -/
theorem MemWkp.exists_testFunction_tendsto_of_hasLipschitzBoundary (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasLipschitzBoundary (Ω : Set E)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) :=
  hf.exists_testFunction_tendsto_of_segmentCondition hp hp' hΩ.hasSegmentCondition

/-- **Approximation up to the boundary on `C^m` domains** (any `m`, bounded or not; Evans §5.3.3,
Theorem 3, without boundedness). -/
theorem MemWkp.exists_testFunction_tendsto_of_hasCkBoundary {m : ℕ∞} (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasCkBoundary m (Ω : Set E)) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) :=
  hf.exists_testFunction_tendsto_of_segmentCondition hp hp' hΩ.hasSegmentCondition

/-- **Uniform approximation up to the boundary on bounded Lipschitz domains**. -/
theorem MemWkp.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_hasLipschitzBoundary
    (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasLipschitzBoundary (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hv : ContinuousOn v (closure (Ω : Set E)))
    (hfv : f =ᵐ[μ.restrict Ω] v) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), (∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0)) ∧
      TendstoUniformlyOn (fun n x ↦ φ n x) v atTop (closure (Ω : Set E)) :=
  hf.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_segmentCondition hp hp'
    hΩ.hasSegmentCondition hb hv hfv

/-- **Uniform approximation up to the boundary on bounded `C^m` domains** (Evans §5.3.3, remark
after Theorem 3). -/
theorem MemWkp.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_hasCkBoundary {m : ℕ∞}
    (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasCkBoundary m (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hv : ContinuousOn v (closure (Ω : Set E)))
    (hfv : f =ᵐ[μ.restrict Ω] v) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), (∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0)) ∧
      TendstoUniformlyOn (fun n x ↦ φ n x) v atTop (closure (Ω : Set E)) :=
  hf.exists_testFunction_tendsto_and_tendstoUniformlyOn_of_segmentCondition hp hp'
    hΩ.hasSegmentCondition hb hv hfv

end Approximation

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [Fact (1 ≤ p)]

/-- **Approximation up to the boundary under the segment condition**, bundled form: for an open
set `Ω` with the segment condition and `1 ≤ p < ∞`, the elements of `W^{k,p}(Ω; F)` that are
restrictions of test functions on `E` are dense in `W^{k,p}(Ω; F)`. -/
theorem WkpSpace.dense_setOf_testFunction_of_segmentCondition (hp : p ≠ ⊤)
    (hΩ : HasSegmentCondition (Ω : Set E)) :
    Dense {u : WkpSpace μ Ω p k F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ} := by
  intro u
  obtain ⟨φ, hlim⟩ :=
    u.memWkp.exists_testFunction_tendsto_of_segmentCondition Fact.out hp hΩ
  have hφ : ∀ n, MemWkp μ Ω p k (φ n) := fun n ↦
    memWkp_of_contDiffOn ((φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
      fun j _ ↦ (memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) j).restrict _
  refine mem_closure_of_tendsto (f := fun n ↦ WkpSpace.ofMemWkp (hφ n)) (b := atTop) ?_
    (Eventually.of_forall fun n ↦ ⟨φ n, coeFn_ofMemWkp _⟩)
  rw [WkpSpace.tendsto_iff_eLpNorm]
  intro j hj
  refine (hlim j hj).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) (coeFn_ofMemWkp (hφ n)),
    weakIteratedFDeriv_ae_eq_iteratedFDeriv (μ := μ) (Ω := Ω)
      ((φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top) : ContDiffOn ℝ k (φ n) Ω) hj]
    with x h1 h2
  rw [h1, h2]

/-- **Approximation up to the boundary on Lipschitz domains**, bundled form. -/
theorem WkpSpace.dense_setOf_testFunction_of_hasLipschitzBoundary (hp : p ≠ ⊤)
    (hΩ : HasLipschitzBoundary (Ω : Set E)) :
    Dense {u : WkpSpace μ Ω p k F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ} :=
  dense_setOf_testFunction_of_segmentCondition hp hΩ.hasSegmentCondition

/-- **Approximation up to the boundary on `C^m` domains**, bundled form (any `m`, bounded or
not). -/
theorem WkpSpace.dense_setOf_testFunction_of_hasCkBoundary {m : ℕ∞} (hp : p ≠ ⊤)
    (hΩ : HasCkBoundary m (Ω : Set E)) :
    Dense {u : WkpSpace μ Ω p k F | ∃ φ : 𝓓((⊤ : Opens E), F),
      (u : E → F) =ᵐ[μ.restrict Ω] φ} :=
  dense_setOf_testFunction_of_segmentCondition hp hΩ.hasSegmentCondition

end Bundled

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Translation.Continuity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Atlas.PartitionOfUnity
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Cone.Segment
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Interior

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
  A smooth partition of unity (`exists_segment_partition`) subordinate to `Ω` and finitely many
  segment neighbourhoods splits `f` into pieces `g = ψ • f` supported in compact sets `S` inside
  segment neighbourhoods `U` with directions `y` (`y = 0`, `U = Ω` for the interior piece). The
  translate `g (· + t • y)` is a Sobolev function on `Ω - t • y`, which for small `t > 0` contains
  the compact set `closure Ω ∩ (S - t • y)`. Cut off outside a neighbourhood of this set and
  extended by zero it is a compactly supported function of `W^{k,p}(E)`, equal to
  `1_Ω g (· + t • y)` on `closure Ω`. Test functions are dense there
  (`MemWkp.exists_testFunction_tendsto_of_ae_eq_zero`), while `g (· + t • y) → g` by the
  continuity of translations in `Lᵖ(E)` of the weak differentials extended by zero
  (`tendsto_eLpNorm_comp_sub_sub`).
* For the uniform estimate the representative `v` takes the place of `f`. The translate cut off as
  above is then continuous with compact support on `E`, so the same test functions converge
  uniformly, and `v (· + t • y) → v` uniformly on the compact set `closure Ω`.
* The approximation property is carried through the proof by a private predicate
  `IsTestApprox`, closed under finite sums.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Manifold ENNReal

noncomputable section

namespace PDEResLib

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f g v : E → F} {T : Set E}

/-! ### Approximability by test functions -/

section Approx

/-- `f` is approximable in `W^{k,p}(Ω)` by test functions on `E` which are moreover uniformly
close to `f` on `T`. -/
private def IsTestApprox (μ : Measure E) (Ω : Opens E) (p : ℝ≥0∞) (k : ℕ) (T : Set E)
    (f : E → F) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ φ : 𝓓((⊤ : Opens E), F), (∀ j ≤ k, eLpNorm (fun x ↦
    iteratedFDeriv ℝ j φ x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε) ∧
      ∀ x ∈ T, edist (φ x) (f x) ≤ ε

/-- Functions equal a.e. on `Ω` and everywhere on `T` have the same test approximations. -/
private theorem IsTestApprox.congr (h : IsTestApprox μ Ω p k T f) (hfg : f =ᵐ[μ.restrict Ω] g)
    (hT : EqOn f g T) : IsTestApprox μ Ω p k T g := fun ε hε ↦ by
  obtain ⟨φ, h1, h2⟩ := h ε hε
  refine ⟨φ, fun j hj ↦ (eLpNorm_congr_ae ?_).trans_le (h1 j hj), fun x hx ↦ hT hx ▸ h2 x hx⟩
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) hfg] with x hx
  rw [hx]

/-- Finite sums of approximable functions are approximable. -/
private theorem isTestApprox_sum {ι : Type*} [Fintype ι] {g : ι → E → F}
    (hg : ∀ i, MemWkp μ Ω p k (g i)) (h : ∀ i, IsTestApprox μ Ω p k T (g i)) (hp : 1 ≤ p) :
    IsTestApprox μ Ω p k T (fun x ↦ ∑ i, g i x) := fun ε hε ↦ by
  choose φ hφ hφT using fun i ↦ h i (ε / Fintype.card ι) (by simp [ENNReal.div_eq_zero_iff, hε])
  have hsum {b : ι → ℝ≥0∞} (hb : ∀ i, b i ≤ ε / Fintype.card ι) : ∑ i, b i ≤ ε :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hb i).trans (by simpa using ENNReal.mul_div_le)
  refine ⟨∑ i, φ i, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · refine (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_sum_le (s := Finset.univ) (f := fun i x ↦
      iteratedFDeriv ℝ j (φ i) x - weakIteratedFDeriv μ Ω j (g i) x) hp).trans
        (hsum fun i ↦ hφ i j hj))
    filter_upwards [(HasWeakFTaylorSeriesUpTo.sum Finset.univ fun i _ ↦
      (hg i).hasWeakFTaylorSeriesUpTo).weakIteratedFDeriv_ae_eq hj] with x hx
    rw [hx, FunLike.coe_sum, Finset.sum_fn, iteratedFDeriv_sum fun i _ ↦
      (φ i).contDiff.of_le (by exact_mod_cast le_top), Finset.sum_apply, Finset.sum_apply,
      Finset.sum_sub_distrib]
  · rw [FunLike.coe_sum, Finset.sum_apply, eDist_eq_eNorm_sub, ← Finset.sum_sub_distrib]
    exact (eNorm_sum_le _ _).trans (hsum fun i ↦ eDist_eq_eNorm_sub (φ i x) _ ▸ hφT i x hx)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- From approximability to a sequence of approximants. -/
private theorem IsTestApprox.exists_seq (h : IsTestApprox μ Ω p k T f) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), (∀ j ≤ k, Tendsto (fun n ↦ eLpNorm (fun x ↦
      iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop
        (𝓝 0)) ∧ TendstoUniformlyOn (fun n x ↦ φ n x) f atTop T := by
  choose φ hφ hφT using fun n : ℕ ↦ h (n : ℝ≥0∞)⁻¹ (by simp)
  refine ⟨φ, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ hφ n j hj,
    EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε)] with n hn x hx
  exact edist_comm (f x) _ ▸ (hφT n x hx).trans_lt hn

end Approx

/-! ### Translated pieces -/

section Translation

variable [μ.IsAddHaarMeasure]

/-- **The translated piece on the whole space.** Let `g ∈ W^{k,p}(Ω)` vanish on `closure Ω` off a
compact `S`, and let `a` be a vector with `x + a ∈ Ω` for the points `x ∈ closure Ω` with
`x + a ∈ S`. Then there is a compactly supported `u ∈ W^{k,p}(E)` equal to `(1_Ω g) (· + a)` on
`closure Ω`, with `D^j u = (1_Ω D^j g) (· + a)` a.e. on `Ω`; it is continuous if `g` is. -/
private theorem exists_memWkp_top_eqOn_translate (hg : MemWkp μ Ω p k g) {S : Set E}
    (hS : IsCompact S) (hgS : ∀ x ∈ closure (Ω : Set E), x ∉ S → g x = 0) {a : E}
    (ha : ∀ x ∈ closure (Ω : Set E), x + a ∈ S → x + a ∈ Ω) :
    ∃ u : E → F, MemWkp μ ⊤ p k u ∧ HasCompactSupport u ∧ (ContinuousOn g Ω → Continuous u) ∧
      EqOn u (fun x ↦ (Ω : Set E).indicator g (x + a)) (closure Ω) ∧
      ∀ j ≤ k, weakIteratedFDeriv μ Ω j u =ᵐ[μ.restrict Ω]
        fun x ↦ (Ω : Set E).indicator (weakIteratedFDeriv μ Ω j g) (x + a) := by
  set Ωt : Opens E := Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω
  have hK : IsCompact (closure (Ω : Set E) ∩ (· + a) ⁻¹' S) :=
    ((Homeomorph.addRight a).isCompact_preimage.2 hS).inter_left isClosed_closure
  have hKΩ : closure (Ω : Set E) ∩ (· + a) ⁻¹' S ⊆ Ωt := fun x hx ↦ ha x hx.1 hx.2
  obtain ⟨χ, hχ, hχc, hχΩ, hχ1⟩ := exists_contDiff_eqOn_one_tsupport_subset hK Ωt.isOpen hKΩ
  set u : E → F := (Ωt : Set E).indicator fun x ↦ χ x • g (x + a)
  have hu0 : ∀ x, χ x = 0 → u x = 0 := fun x hx ↦ by simp [u, hx]
  have huW : MemWkp μ ⊤ p k u := (hg.comp_add_right (a := a)).memWkp_indicator_contDiffOn_smul
    (hχ.of_le (by exact_mod_cast le_top)).contDiffOn hχc hχΩ ⊤
  have hu : EqOn u (fun x ↦ (Ω : Set E).indicator g (x + a)) (closure Ω) := fun x hx ↦ by
    change (Ωt : Set E).indicator _ x = (Ω : Set E).indicator g (x + a)
    by_cases hxt : x + a ∈ (Ω : Set E)
    · rw [indicator_of_mem (show x ∈ (Ωt : Set E) from hxt), indicator_of_mem hxt]
      by_cases hxS : x + a ∈ S
      · rw [hχ1 ⟨hx, hxS⟩, Pi.one_apply, one_smul]
      · rw [hgS _ (subset_closure hxt) hxS, smul_zero]
    · rw [indicator_of_notMem (show x ∉ (Ωt : Set E) from hxt), indicator_of_notMem hxt]
  refine ⟨u, huW, hχc.mono' (support_subset_iff'.2 fun x hx ↦ hu0 x
    (image_eq_zero_of_notMem_tsupport hx)), fun hgc ↦ ?_, hu, fun j hj ↦ ?_⟩
  · have hgt : ContinuousOn (fun x ↦ g (x + a)) Ωt := hgc.comp (by fun_prop) fun x hx ↦ hx
    exact ((hχ.continuous.continuousOn.smul hgt).congr fun x hx ↦ indicator_of_mem hx _)
      |>.continuous_of_tsupport_subset Ωt.isOpen ((closure_mono
        (support_subset_iff'.2 fun x hx ↦ hu0 x (notMem_support.1 hx))).trans hχΩ)
  have huΩ := huW.mono_set (le_top : Ω ≤ ⊤)
  have h0 := huΩ.ae_weakIteratedFDeriv_eq_zero hK.isClosed (ae_restrict_of_forall_mem
    Ω.isOpen.measurableSet fun x hx hxK ↦ (hu (subset_closure hx)).trans
      (indicator_apply_eq_zero.2 fun hxt ↦ hgS _ (subset_closure hxt) fun hxS ↦
        hxK ⟨subset_closure hx, hxS⟩)) hj
  have h1 : weakIteratedFDeriv μ Ω j u =ᵐ[μ.restrict (Ω ⊓ Ωt : Opens E)]
      fun x ↦ weakIteratedFDeriv μ Ω j g (x + a) :=
    (huΩ.weakIteratedFDeriv_mono_set_ae_eq inf_le_left hj).symm.trans <|
      (weakIteratedFDeriv_congr_ae (ae_restrict_of_forall_mem (Ω ⊓ Ωt).isOpen.measurableSet
        fun x hx ↦ (hu (subset_closure hx.1)).trans
          (indicator_of_mem (a := x + a) hx.2 g))).trans <|
      ((hg.comp_add_right (a := a)).weakIteratedFDeriv_mono_set_ae_eq inf_le_right hj).trans <|
      ae_restrict_of_ae_restrict_of_subset (inf_le_right : Ω ⊓ Ωt ≤ Ωt)
        (hg.weakIteratedFDeriv_comp_add_right_ae_eq a hj)
  filter_upwards [h0, ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ Ωt).isOpen.measurableSet).1 h1),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h0 h1 hx
  by_cases hxt : x + a ∈ (Ω : Set E)
  · rw [h1 ⟨hx, hxt⟩, indicator_of_mem hxt]
  · rw [h0 fun hxK ↦ hxt (hKΩ hxK)]
    exact (indicator_of_notMem hxt _).symm

/-- **The translation step**: let `g ∈ W^{k,p}(Ω)` vanish on `closure Ω` off a compact set `S`
inside a segment neighbourhood `U` with direction `y`, and let `T ⊆ closure Ω`. For every `ε ≠ 0`
there is a compactly supported `u ∈ W^{k,p}(E)` which is `ε`-close to `g` in `W^{k,p}(Ω)`, and if
`g` is continuous on the compact set `closure Ω`, then `u` is continuous and `ε`-close to `g` on
`T`. -/
private theorem exists_memWkp_top_close (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hg : MemWkp μ Ω p k g)
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) {y : E}
    (hseg : ∀ z ∈ closure (Ω : Set E) ∩ U, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω)
    (hgS : ∀ x ∈ closure (Ω : Set E), x ∉ S → g x = 0) (hT : T ⊆ closure Ω)
    (hTg : T.Nonempty → IsCompact (closure (Ω : Set E)) ∧ ContinuousOn g (closure Ω))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u : E → F, MemWkp μ ⊤ p k u ∧ HasCompactSupport u ∧ (T.Nonempty → Continuous u) ∧
      (∀ j ≤ k, eLpNorm (fun x ↦ weakIteratedFDeriv μ ⊤ j u x - weakIteratedFDeriv μ Ω j g x) p
        (μ.restrict Ω) ≤ ε) ∧ ∀ x ∈ T, edist (u x) (g x) ≤ ε := by
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  have hty : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.smul_const y).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  have htr := (eventually_all_finite (finite_Iic k)).2 fun j (hj : j ≤ k) ↦
    ENNReal.tendsto_nhds_zero.1 ((tendsto_eLpNorm_comp_sub_sub hp hp'
      ((memLp_indicator_iff_restrict (ε := E [×j]→L[ℝ] F)
        Ω.isOpen.measurableSet.nullMeasurableSet).2 (hg.memLp_weakIteratedFDeriv hj))).comp
          (by simpa using hty.neg)) _ hε
  have huc : ∀ᶠ a in 𝓝 (0 : E), ∀ x ∈ T, x + a ∈ closure (Ω : Set E) →
      edist (g (x + a)) (g x) ≤ ε := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨η, hη, h⟩ := EMetric.uniformContinuousOn_iff.1
      ((hTg hne).1.uniformContinuousOn_of_continuous (hTg hne).2) _ hε
    filter_upwards [Metric.eball_mem_nhds 0 hη] with a ha x hx hxa
    exact (h hxa (hT hx) (by simpa [eDist_eq_eNorm_sub] using ha)).le
  obtain ⟨t, ht, hta, htr, huc⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsGT one_pos).and ((hty.eventually (ball_mem_nhds 0 hδ)).and
      (htr.and (hty.eventually huc)))).exists
  set a := t • y
  have haU : ∀ x, x + a ∈ S → x ∈ U := fun x hx ↦ hδU (mem_cthickening_of_dist_le x _ δ S hx
    (by simpa using (mem_ball_zero_iff.1 hta).le))
  obtain ⟨u, huW, huc', hucont, hu, hDu⟩ := exists_memWkp_top_eqOn_translate hg hS hgS (a := a)
    fun x hx hxS ↦ hseg x ⟨hx, haU x hxS⟩ t ht
  refine ⟨u, huW, huc', fun h ↦ hucont ((hTg h).2.mono subset_closure), fun j hj ↦
    ((eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
      (htr j hj), fun x hx ↦ ?_⟩
  · filter_upwards [hDu j hj, huW.weakIteratedFDeriv_mono_set_ae_eq (le_top : Ω ≤ ⊤) hj,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
    simp [← h2, h1, indicator_of_mem hx, a]
  rw [hu (hT hx)]
  by_cases hxU : x ∈ U
  · have hxa := hseg x ⟨hT hx, hxU⟩ t ht
    simpa [indicator_of_mem (show x + a ∈ (Ω : Set E) from hxa)] using
      huc x hx (subset_closure hxa)
  · have h0 : (Ω : Set E).indicator g (x + a) = 0 := indicator_apply_eq_zero.2 fun hxa ↦
      hgS _ (subset_closure hxa) fun hxS ↦ hxU (haU x hxS)
    simp [h0, hgS x (hT hx) fun hxS ↦ hxU (hSU hxS)]

/-- A function of `W^{k,p}(Ω)` is approximable by test functions if it is approximable by compactly
supported functions of `W^{k,p}(E)`, continuous if `T` is not empty. -/
private theorem IsTestApprox.of_forall_exists (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ u : E → F, MemWkp μ ⊤ p k u ∧ HasCompactSupport u ∧
      (T.Nonempty → Continuous u) ∧ (∀ j ≤ k, eLpNorm (fun x ↦ weakIteratedFDeriv μ ⊤ j u x -
        weakIteratedFDeriv μ Ω j g x) p (μ.restrict Ω) ≤ ε) ∧ ∀ x ∈ T, edist (u x) (g x) ≤ ε) :
    IsTestApprox μ Ω p k T g := fun ε hε ↦ by
  have hε2 := ENNReal.half_pos hε
  obtain ⟨u, huW, huc, hucont, hug, hugT⟩ := h _ hε2
  obtain ⟨φ, hφ, hφu⟩ := huW.exists_testFunction_tendsto_of_ae_eq_zero hp hp' huc.isCompact
    (Ω := ⊤) (subset_univ _) (ae_of_all _ fun x ↦ image_eq_zero_of_notMem_tsupport)
  have hφT : ∀ᶠ n in atTop, ∀ x ∈ T, edist (φ n x) (u x) ≤ ε / 2 := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    filter_upwards [EMetric.tendstoUniformly_iff.1
      (hφu (huc.uniformContinuous_of_continuous (hucont hne))) _ hε2] with n hn x _
    exact edist_comm (u x) _ ▸ (hn x).le
  obtain ⟨n, hn, hnT⟩ := (((eventually_all_finite (finite_Iic k)).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hφ j hj) _ hε2).and hφT).exists
  exact ⟨φ n, fun j hj ↦ (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ _ _).trans
    ((add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hn j hj))
      (hug j hj)).trans_eq (ENNReal.add_halves ε)), fun x hx ↦ (edist_triangle _ (u x) _).trans
        ((add_le_add (hnT x hx) (hugT x hx)).trans_eq (ENNReal.add_halves ε))⟩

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
  have hK : IsCompact (closure (Ω : Set E) ∩ closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left isClosed_closure
  -- `Ω` with direction `0`, and the segment neighbourhoods, cover `closure Ω`
  have hW : ∀ x ∈ closure (Ω : Set E) ∩ closedBall 0 R, ∃ W ∈ 𝓝 x, ∃ y : E, IsOpen W ∧
      ∀ z ∈ closure (Ω : Set E) ∩ W, ∀ t ∈ Ioo (0 : ℝ) 1, z + t • y ∈ Ω := by
    intro x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · exact ⟨Ω, Ω.isOpen.mem_nhds hxΩ, 0, Ω.isOpen, fun z hz t _ ↦ by simpa using hz.2⟩
    · obtain ⟨V, hV, y, -, hVy⟩ := hΩ x ⟨hx.1, by rwa [Ω.isOpen.interior_eq]⟩
      exact ⟨_, interior_mem_nhds.2 hV, y, isOpen_interior,
        fun z hz ↦ hVy z ⟨hz.1, interior_subset hz.2⟩⟩
  choose! W hWx y hWo hWy using hW
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover W hWx
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i : s ↦ W i ∩ ball 0 (R + 1)) (fun i ↦ (hWo i (hsK i i.2)).inter isOpen_ball)
    fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi, closedBall_subset_ball (lt_add_one R) hx.2⟩
  exact ⟨s, inferInstance, fun i ↦ ψ i, fun i ↦ W i, fun i ↦ y i,
    fun i ↦ contMDiff_iff_contDiff.1 (ψ i).contMDiff, fun i ↦ isCompact_of_isClosed_isBounded
      (isClosed_tsupport _) (isBounded_ball.subset ((hψ i).trans inter_subset_right)),
    fun x hx ↦ finsum_eq_sum_of_fintype (fun i ↦ ψ i x) ▸ ψ.sum_eq_one hx,
    fun i ↦ hWo i (hsK i i.2), fun i ↦ (hψ i).trans inter_subset_left, fun i ↦ hWy i (hsK i i.2)⟩

variable [μ.IsAddHaarMeasure]

/-- **Functions with bounded support**: under the segment condition, a function of `W^{k,p}(Ω)`
vanishing on `closure Ω` outside a ball is approximable by test functions, uniformly on
`T ⊆ closure Ω` if it is continuous on the compact set `closure Ω`. -/
private theorem isTestApprox_of_eq_zero (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hΩ : HasSegmentCondition (Ω : Set E)) (hf : MemWkp μ Ω p k f) {R : ℝ}
    (hfR : ∀ x ∈ closure (Ω : Set E), x ∉ closedBall (0 : E) R → f x = 0) (hT : T ⊆ closure Ω)
    (hTf : T.Nonempty → IsCompact (closure (Ω : Set E)) ∧ ContinuousOn f (closure Ω)) :
    IsTestApprox μ Ω p k T f := by
  obtain ⟨ι, _, ψ, U, y, hψs, hψc, hψ1, hUo, hψU, hseg⟩ := exists_segment_partition hΩ R
  have hg : ∀ i, MemWkp μ Ω p k (fun x ↦ ψ i x • f x) := fun i ↦
    hf.contDiff_smul_of_hasCompactSupport ((hψs i).of_le (by exact_mod_cast le_top)) (hψc i)
  have hsum : EqOn (fun x ↦ ∑ i, ψ i x • f x) f (closure Ω) := fun x hx ↦ by
    by_cases hxR : x ∈ closedBall (0 : E) R
    · simp only [← Finset.sum_smul, hψ1 x ⟨hx, hxR⟩, one_smul]
    · simp [hfR x hx hxR]
  refine (isTestApprox_sum hg (fun i ↦ .of_forall_exists hp hp' fun _ ↦ exists_memWkp_top_close
    hp hp' (hg i) (hψc i).isCompact (hUo i) (hψU i) (hseg i) (fun x _ hx ↦ ?_) hT fun h ↦
      ⟨(hTf h).1, (hψs i).continuous.continuousOn.smul (hTf h).2⟩) hp).congr
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hsum (subset_closure hx))
    (hsum.mono hT)
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

end Localisation

/-! ### Cutting off at infinity -/

section Cutoff

variable [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- **Cutting off at infinity in `W^{k,p}(Ω)`**: let `χ` be smooth, compactly supported, `= 1` on
the closed unit ball, `f ∈ W^{k,p}(Ω; F)` and `p < ∞`. Then for `j ≤ k`,
`D^j (χ(·/R) f) → D^j f` in `Lᵖ(Ω)` as `R = m + 1 → ∞`. No condition on `Ω`. This
is the case of the weight `1` in the weighted statement. -/
theorem MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub (hf : MemWkp μ Ω p k f)
    (hp' : p ≠ ⊤) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, ‖x‖ ≤ 1 → χ x = 1) {j : ℕ} (hj : j ≤ k) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ Ω j
      (fun y ↦ χ (((m : ℝ) + 1)⁻¹ • y) • f y) x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω)) atTop (𝓝 0) := by
  simpa only [ContinuousWeight.measure_one] using (memWeightedWkp_one_iff.2
    hf).tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp' hχ hχc hχ1 hj

end Cutoff

/-! ### Approximation up to the boundary -/

section Approximation

variable [μ.IsAddHaarMeasure]

/-- Under the segment condition every `f ∈ W^{k,p}(Ω)` is approximable by test functions:
cut off at infinity, then localise and translate. -/
private theorem isTestApprox_of_segmentCondition (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) : IsTestApprox μ Ω p k ∅ f := by
  intro ε hε
  have hε2 := ENNReal.half_pos hε
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_contDiff_eq_one_of_norm_le_one E
  obtain ⟨m, hm⟩ := ((eventually_all_finite (finite_Iic k)).2 fun j hj ↦
    ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp'
      hχ hχc hχ1 hj) _ hε2).exists
  have hχm := hχc.comp_smul (inv_ne_zero (by positivity : (m : ℝ) + 1 ≠ 0))
  obtain ⟨R, hR⟩ := hχm.isCompact.isBounded.subset_closedBall 0
  obtain ⟨φ, hφ, -⟩ := isTestApprox_of_eq_zero (T := ∅) hp hp' hΩ
    (hf.contDiff_smul_of_hasCompactSupport ((hχ.comp (contDiff_const_smul _)).of_le
      (by exact_mod_cast le_top)) hχm) (R := R) (fun x _ hx ↦ by
        exact (congrArg (· • f x) (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hR h))).trans
          (zero_smul ℝ _)) (empty_subset _) (by simp) _ hε2.ne'
  exact ⟨φ, fun j hj ↦ (eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hp _ _ _).trans
    ((add_le_add (hφ j hj) (hm j hj)).trans_eq (ENNReal.add_halves ε)), by simp⟩

/-- **Approximation up to the boundary under the segment condition**, quantitative form: for
an open set `Ω` with the segment condition, `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε > 0`, there
is a test function `φ ∈ 𝓓(E, F)` with `‖D^j φ - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k`. -/
theorem MemWkp.exists_testFunction_eLpNorm_sub_le_of_segmentCondition (hf : MemWkp μ Ω p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε :=
  (isTestApprox_of_segmentCondition hf hp hp' hΩ ε hε.ne').imp fun _ h ↦ h.1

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

/-- Under the segment condition on a bounded `Ω`, a function of `W^{k,p}(Ω)` continuous on
`closure Ω` is approximable by test functions, uniformly on `closure Ω`. -/
private theorem isTestApprox_closure_of_segmentCondition (hv : MemWkp μ Ω p k v) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hΩ : HasSegmentCondition (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E))
    (hvc : ContinuousOn v (closure (Ω : Set E))) :
    IsTestApprox μ Ω p k (closure (Ω : Set E)) v := by
  obtain ⟨R, hR⟩ := hb.closure.subset_closedBall 0
  exact isTestApprox_of_eq_zero hp hp' hΩ hv (fun x hx hxR ↦ absurd (hR hx) hxR) subset_rfl
    fun _ ↦ ⟨hb.isCompact_closure, hvc⟩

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
      ∀ x ∈ closure (Ω : Set E), ‖φ x - v x‖ ≤ ε := by
  obtain ⟨φ, h1, h2⟩ := isTestApprox_closure_of_segmentCondition (hf.congr_ae hfv) hp hp' hΩ hb hv
    (ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨φ, fun j hj ↦ (eLpNorm_congr_ae ?_).trans_le (h1 j hj), fun x hx ↦
    dist_eq_norm (φ x) (v x) ▸ (edist_le_ofReal hε.le).1 (h2 x hx)⟩
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) hfv] with x hx
  rw [hx]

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
      TendstoUniformlyOn (fun n x ↦ φ n x) v atTop (closure (Ω : Set E)) := by
  obtain ⟨φ, h1, h2⟩ :=
    (isTestApprox_closure_of_segmentCondition (hf.congr_ae hfv) hp hp' hΩ hb hv).exists_seq
  refine ⟨φ, fun j hj ↦ (h1 j hj).congr fun n ↦ eLpNorm_congr_ae ?_, h2⟩
  filter_upwards [weakIteratedFDeriv_congr_ae (j := j) hfv] with x hx
  rw [hx]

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
  have hφ : ∀ n, ContDiffOn ℝ k (φ n) Ω := fun n ↦
    (φ n).contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  exact mem_closure_of_tendsto_iteratedFDeriv hφ (fun n ↦ memWkp_of_contDiffOn (hφ n) fun j _ ↦
    (memLp_iteratedFDeriv_testFunction (μ := μ) (φ n) j).restrict _)
    (fun n ↦ ⟨φ n, coeFn_ofMemWkp _⟩) hlim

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

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Leibniz.Zero
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension

/-!
# Global approximation by smooth functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` an
arbitrary open set, `F` a real Banach space and `1 ≤ p < ∞`. This file proves the theorem of
Meyers and Serrin (Evans §5.3.2, Theorem 2): `C^∞(Ω) ∩ W^{k,p}(Ω; F)` is dense in
`W^{k,p}(Ω; F)`. No regularity of `Ω` and no boundedness is assumed.

## Main results

* `PDEResLib.norm_iteratedFDeriv_smul_le_indicator`: the product of a smooth `ψ` with a function
  smooth on an open set containing `tsupport ψ` (smooth by
  `PDEResLib.contDiff_smul_of_tsupport_subset`) satisfies the Leibniz bound
  `‖D^j (ψ • h)‖ ≤ 1_{tsupport ψ} 2^k B Σ_{l ≤ k} ‖D^l h‖` for `j ≤ k`, `‖D^l ψ‖ ≤ B`.
* `PDEResLib.MemWkp.exists_testFunction_contDiff_smul_sub_le`: for a smooth `ψ` with compact
  support in an open `U ⊆ Ω`, the product `ψ f` is a limit in `W^{k,p}(Ω)` of test functions on `U`.
* `MemWkp.exists_contDiffOn_eLpNorm_sub_le`: **Meyers–Serrin, quantitative form**: for
  `f ∈ W^{k,p}(Ω)` and `ε > 0` there is `g ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` with `‖D^j g - D^j f‖_{Lᵖ(Ω)} ≤ ε`
  for all `j ≤ k` (`D^j g` classical, `D^j f` weak).
* `MemWkp.exists_contDiffOn_tendsto`: **Meyers–Serrin**, sequential form.
* `WkpSpace.dense_setOf_contDiffOn`: **Meyers–Serrin**, bundled form: the elements of
  `W^{k,p}(Ω; F)` with a representative smooth on `Ω` are dense.

## Implementation notes

* Let `ψ_0 = χ_0`, `ψ_{i+1} = χ_{i+1} - χ_i` for smooth cutoffs `χ_m = 1` on a compact exhaustion
  `K m` of `Ω`. The approximant is `g = Σ_i φ_i`, where `φ_i` is a test function which is
  `η_i`-close to `ψ_i f` in `W^{k,p}(Ω)` and vanishes on `K m` for `m + 2 ≤ i`, with `Σ_i η_i ≤ ε`.
* In the interior of `K m` only the indices `i < m + 2` contribute and `Σ_i ψ_i = 1`, so that
  `g - f = Σ_i (φ_i - ψ_i f)` is bounded by `Σ_i η_i` in `W^{k,p}`. The bound on `Ω` follows by
  monotone convergence (`eLpNorm_restrict_iUnion_le`).
* The approximants are smooth on `Ω` only; smoothness up to the boundary needs a regular `Ω`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal Manifold

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Products with smooth cutoffs -/

section Leibniz

omit [FiniteDimensional ℝ E] in
/-- **Leibniz bound for a cutoff**: let `ψ` be smooth with `‖D^l ψ‖ ≤ B` for `l ≤ k`, and `h`
smooth on an open set containing `tsupport ψ`. Then for `j ≤ k`,
`‖D^j (ψ • h) x‖ ≤ 1_{tsupport ψ}(x) 2^k B Σ_{l ≤ k} ‖D^l h x‖`. -/
theorem norm_iteratedFDeriv_smul_le_indicator {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {U : Set E}
    (hU : IsOpen U) {h : E → F} (hh : ContDiffOn ℝ ∞ h U) (hψU : tsupport ψ ⊆ U) {k j : ℕ}
    (hj : j ≤ k) {B : ℝ} (hB : ∀ l ≤ k, ∀ x, ‖iteratedFDeriv ℝ l ψ x‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y ↦ ψ y • h y) x‖ ≤ (tsupport ψ).indicator
      (fun y ↦ 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h y‖) x := by
  by_cases hx : x ∈ tsupport ψ
  · rw [indicator_of_mem hx]
    have hxU := hψU hx
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x)
    have key := norm_iteratedFDerivWithin_smul_le hψ.contDiffOn hh hU.uniqueDiffOn hxU (n := j)
      (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j hU hxU] at key
    refine key.trans ?_
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ U x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) h U x‖
        ≤ ∑ i ∈ Finset.range (j + 1), 2 ^ k * B * ‖iteratedFDeriv ℝ (j - i) h x‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [iteratedFDerivWithin_of_isOpen i hU hxU,
            iteratedFDerivWithin_of_isOpen (j - i) hU hxU]
          have hc : (j.choose i : ℝ) ≤ 2 ^ k := by
            have : j.choose i ≤ 2 ^ k :=
              (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hc (hB i (hi'.trans hj) x) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = 2 ^ k * B * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i h x‖ := by
          rw [← Finset.mul_sum]
          congr 1
          simpa using Finset.sum_range_reflect (fun i ↦ ‖iteratedFDeriv ℝ i h x‖) (j + 1)
      _ ≤ 2 ^ k * B * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l h x‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun _ _ _ ↦ norm_nonneg _) (by positivity)
  · rw [indicator_of_notMem hx, norm_le_zero_iff]
    have : (fun y ↦ ψ y • h y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    rw [(this.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

end Leibniz

/-! ### Test functions near a cutoff product -/

/-- An a.e. finite decomposition bounds the `Lᵖ` norm by the sum of the bounds of the pieces. Stated
for an abstract normed group, since unification is expensive at spaces of multilinear maps. -/
private theorem eLpNorm_le_sum_of_ae_eq {α ι H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p) {s : Finset ι} {h : α → H} {G : ι → α → H}
    {η : ι → ℝ≥0∞} (hh : h =ᵐ[ν] fun x ↦ ∑ i ∈ s, G i x) (hG : ∀ i, eLpNorm (G i) p ν ≤ η i) :
    eLpNorm h p ν ≤ ∑ i ∈ s, η i := by
  rw [eLpNorm_congr_ae hh, ← Finset.sum_fn]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ hG i)

/-- The telescoping differences `χ 0, χ 1 - χ 0, χ 2 - χ 1, …` of a sequence of functions. -/
private def telescope (χ : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => χ 0
  | i + 1 => χ (i + 1) - χ i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The sum of the consecutive differences of the cutoffs telescopes to the last cutoff. -/
private theorem sum_range_telescope (χ : ℕ → E → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), telescope χ i = χ m := by
  induction m with
  | zero => simp [telescope]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [telescope]

variable [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f : E → F}

/-- Let `f ∈ W^{k,p}(Ω)`, `1 ≤ p < ∞`, and `ψ` a smooth function with compact support in an open set
`U ⊆ Ω`. Then there are test functions `φ` on `U` with `‖D^j φ - D^j (ψ f)‖_{Lᵖ(Ω)} ≤ ε` for
`j ≤ k`. -/
theorem MemWkp.exists_testFunction_contDiff_smul_sub_le (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {U : Opens E}
    (hU : U ≤ Ω) (hψU : tsupport ψ ⊆ U) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : 𝓓(U, F), ∀ j ≤ k, eLpNorm (fun x ↦ iteratedFDeriv ℝ j φ x -
      weakIteratedFDeriv μ Ω j (fun x ↦ ψ x • f x) x) p (μ.restrict Ω) ≤ ε := by
  have hψk : ContDiff ℝ k ψ := hψ.of_le (by exact_mod_cast le_top)
  obtain ⟨-, φ, hφ⟩ := (hf.mono_set hU).memWkpZero_contDiffOn_smul hp hp' hψk.contDiffOn hψc hψU
  have hW := (hf.memWkpZero_contDiffOn_smul hp hp' hψk.contDiffOn hψc (hψU.trans hU)).memWkp
  obtain ⟨n, hn⟩ := ((finite_Iic k).eventually_all.2 fun j hj ↦
    (hφ j hj).eventually (ge_mem_nhds hε)).exists
  refine ⟨φ n, fun j hj ↦ le_trans (le_of_eq ?_) (hn j hj)⟩
  rw [← inter_eq_self_of_subset_left hU, ← Measure.restrict_restrict U.isOpen.measurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hW.ae_weakIteratedFDeriv_eq_zero (isClosed_tsupport ψ)
      (ae_of_all _ fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]) hj,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
      (hW.weakIteratedFDeriv_mono_set_ae_eq hU hj))] with x h1 h2
  by_cases hx : x ∈ (U : Set E)
  · rw [indicator_of_mem hx, h2 hx]
  · rw [indicator_of_notMem hx, h1 fun h ↦ hx (hψU h), sub_zero,
      image_eq_zero_of_notMem_tsupport fun h ↦ hx ((φ n).tsupport_subset
        (tsupport_iteratedFDeriv_subset j h))]

/-! ### The Meyers–Serrin theorem -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A smooth partition of unity along an exhaustion** of an open set `Ω` by compact sets `K m`:
the functions `ψ i` are supported in open sets `U i ⊆ Ω` which do not meet `K m` for `m + 2 ≤ i`,
and `ψ 0 + ⋯ + ψ m = 1` on `K m`. -/
private theorem exists_partition_of_exhaustion (Ω : Opens E) :
    ∃ (K : ℕ → Set E) (ψ : ℕ → E → ℝ) (U : ℕ → Opens E),
      (∀ m, K m ⊆ interior (K (m + 1))) ∧ ⋃ m, K m = Ω ∧
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ U i ∧ U i ≤ Ω) ∧
      (∀ m, ∀ x ∈ K m, ∑ i ∈ Finset.range (m + 1), ψ i x = 1) ∧
      ∀ m i, m + 2 ≤ i → ∀ x ∈ K m, x ∉ U i := by
  obtain ⟨K, hKc, hKi, hKU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  have hKΩ : ∀ m, K m ⊆ Ω := fun m ↦ hKU ▸ subset_iUnion K m
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  choose χ hχs hχc hχΩ hχ1 using fun m ↦
    exists_contDiff_eqOn_one_tsupport_subset (hKc m) Ω.isOpen (hKΩ m)
  set ψ := telescope χ
  have hψs : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦ by
    cases i with
    | zero => exact hχs 0
    | succ i => exact (hχs _).sub (hχs _)
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i ↦ by
    cases i with
    | zero => exact hχc 0
    | succ i => exact (hχc _).sub (hχc _)
  have hψΩ : ∀ i, tsupport (ψ i) ⊆ Ω := fun i ↦ by
    cases i with
    | zero => exact hχΩ 0
    | succ i =>
      exact (tsupport_binop_subset (fun a b : ℝ ↦ a - b) (sub_zero 0) (χ (i + 1)) (χ i)).trans
        (union_subset (hχΩ _) (hχΩ _))
  have hψsum : ∀ m, ∀ x ∈ K m, ∑ i ∈ Finset.range (m + 1), ψ i x = 1 := fun m x hx ↦ by
    rw [← Finset.sum_apply, sum_range_telescope]
    exact hχ1 m hx
  -- the piece `ψ i` vanishes near `K m` for `m + 2 ≤ i`
  let U (i : ℕ) : Opens E := Ω ⊓ ⟨(⋃ m ∈ Finset.range (i - 1), K m)ᶜ,
    ((Finset.range (i - 1)).isCompact_biUnion fun m _ ↦ hKc m).isClosed.isOpen_compl⟩
  refine ⟨K, ψ, U, hKi, hKU, fun i ↦ ⟨hψs i, hψc i, fun x hx ↦ ⟨hψΩ i hx, fun h ↦ ?_⟩, inf_le_left⟩,
    hψsum, fun m i hi x hx h ↦ h.2 (mem_biUnion (Finset.mem_range.2 (by omega)) hx)⟩
  obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 h
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by have := Finset.mem_range.1 hm; omega⟩
  have hmi : m + 1 ≤ i := by have := Finset.mem_range.1 hm; omega
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
  filter_upwards [mem_interior_iff_mem_nhds.1 (hKi m hxm)] with y hy
  change χ (i + 1) y - χ i y = 0
  rw [hχ1 (i + 1) (hKmono (by omega) hy), hχ1 i (hKmono hmi hy), sub_self]

/-- **Meyers–Serrin theorem**, quantitative form (Evans §5.3.2, Theorem 2; no assumption on the
open set `Ω`): for `f ∈ W^{k,p}(Ω; F)`, `1 ≤ p < ∞`, and `ε > 0` there is a function `g` smooth on
`Ω` with `g ∈ W^{k,p}(Ω)` and `‖D^j g - D^j f‖_{Lᵖ(Ω)} ≤ ε` for all `j ≤ k` (`D^j g` the classical,
`D^j f` the weak differential). -/
theorem MemWkp.exists_contDiffOn_eLpNorm_sub_le (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧ MemWkp μ Ω p k g ∧ ∀ j ≤ k,
      eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) ≤ ε := by
  classical
  wlog hεt : ε ≠ ⊤ generalizing ε
  · obtain ⟨g, h1, h2, h3⟩ := this one_pos ENNReal.one_ne_top
    exact ⟨g, h1, h2, fun j hj ↦ (h3 j hj).trans (by rw [not_not.1 hεt]; exact le_top)⟩
  obtain ⟨K, ψ, U, hKi, hKU, hψ, hψsum, hU⟩ := exists_partition_of_exhaustion Ω
  have hKΩ : ∀ m, K m ⊆ Ω := fun m ↦ hKU ▸ subset_iUnion K m
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  -- approximate the pieces `ψ i • f` by test functions, with summable errors
  obtain ⟨η, hη0, hηε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose φ hφ using fun i ↦ hf.exists_testFunction_contDiff_smul_sub_le hp hp' (hψ i).1 (hψ i).2.1
    (hψ i).2.2.2 (hψ i).2.2.1 (hη0 i)
  set g : E → F := fun x ↦ ∑' i, φ i x
  have hgK (m : ℕ) : ∀ x ∈ K m, g x = ∑ i ∈ Finset.range (m + 2), φ i x :=
    fun x hx ↦ tsum_eq_sum fun i hi ↦ image_eq_zero_of_notMem_tsupport fun h ↦
      hU m i (by simpa using hi) x hx ((φ i).tsupport_subset h)
  have hgsm : ContDiffOn ℝ ∞ g Ω := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hKU.symm ▸ hx : x ∈ ⋃ m, K m)
    refine ((ContDiff.sum fun i (_ : i ∈ Finset.range (m + 3)) ↦
      (φ i).contDiff).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKi m hm)] with y hy
    exact hgK (m + 1) y hy
  -- the estimate in the interior of each `K m`, then on `Ω`
  have hest (j : ℕ) (hj : j ≤ k) (m : ℕ) : eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict (interior (K m))) ≤ ε := by
    let W : Opens E := ⟨interior (K m), isOpen_interior⟩
    have hWΩ : W ≤ Ω := interior_subset.trans (hKΩ m)
    have hsum := HasWeakFTaylorSeriesUpTo.sum (Finset.range (m + 2)) fun i _ ↦
      (hasWeakFTaylorSeriesUpTo_iteratedFDeriv (μ := μ) (Ω := Ω) (k := k)
        ((φ i).contDiff.of_le (by exact_mod_cast le_top)).contDiffOn).sub
          (hf.memWkpZero_contDiffOn_smul hp hp'
            ((hψ i).1.of_le (by exact_mod_cast le_top)).contDiffOn
            (hψ i).2.1 ((hψ i).2.2.1.trans (hψ i).2.2.2)).memWkp.hasWeakFTaylorSeriesUpTo
    let G (i : ℕ) (x : E) : E [×j]→L[ℝ] F :=
      iteratedFDeriv ℝ j (φ i) x - weakIteratedFDeriv μ Ω j (fun x ↦ ψ i x • f x) x
    have hae : (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) =ᵐ[μ.restrict W]
        fun x ↦ ∑ i ∈ Finset.range (m + 2), G i x :=
      ((hasWeakFTaylorSeriesUpTo_iteratedFDeriv (hgsm.of_le (by exact_mod_cast le_top))).sub
        hf.hasWeakFTaylorSeriesUpTo).mono_set hWΩ |>.ae_eq_of_ae_eq (hsum.mono_set hWΩ)
          (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun x hx ↦ by
            have h1 := hψsum (m + 1) x (hKmono m.le_succ (interior_subset hx))
            simp only [Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul,
              hgK m x (interior_subset hx)]) hj
    exact (eLpNorm_le_sum_of_ae_eq hp hae fun i ↦ (eLpNorm_mono_measure _
      (μ.restrict_mono_set hWΩ)).trans (hφ i j hj)).trans ((sum_le_tsum _).trans hηε.le)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hKU' : ⋃ m, interior (K m) = Ω := by
    refine subset_antisymm (iUnion_subset fun m ↦ interior_subset.trans (hKΩ m)) ?_
    rw [← hKU]
    exact iUnion_subset fun m ↦ (hKi m).trans (subset_iUnion (fun m ↦ interior (K m)) (m + 1))
  have hΩest (j : ℕ) (hj : j ≤ k) : eLpNorm (fun x ↦ iteratedFDeriv ℝ j g x -
      weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω) ≤ ε := by
    simpa only [hKU'] using eLpNorm_restrict_iUnion_le hp0 hp'
      (fun m ↦ isOpen_interior.measurableSet) (fun _ _ h ↦ interior_mono (hKmono h)) (hest j hj)
  have hgk : ContDiffOn ℝ k g Ω := hgsm.of_le (by exact_mod_cast le_top)
  have hmem : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j g) p (μ.restrict Ω) := by
    intro j hj
    have hDf := hf.memLp_weakIteratedFDeriv hj
    have hdiff : MemLp (fun x ↦ iteratedFDeriv ℝ j g x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω) :=
      (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hΩest j hj).trans_lt hεt.lt_top)
    simpa [Pi.add_def] using hdiff.add hDf
  exact ⟨g, hgsm, memWkp_of_contDiffOn hgk hmem, hΩest⟩

/-- **Meyers–Serrin theorem** (Evans §5.3.2, Theorem 2, for an arbitrary open set `Ω`): for
`f ∈ W^{k,p}(Ω; F)` and `1 ≤ p < ∞` there are functions `g n ∈ C^∞(Ω) ∩ W^{k,p}(Ω)` whose
derivatives of every order `j ≤ k` converge in `Lᵖ(Ω)` to the weak derivatives of `f`. -/
theorem MemWkp.exists_contDiffOn_tendsto (hf : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    ∃ g : ℕ → E → F, (∀ n, ContDiffOn ℝ ∞ (g n) Ω ∧ MemWkp μ Ω p k (g n)) ∧ ∀ j ≤ k,
      Tendsto (fun n ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j (g n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  choose g hg hgm hgε using fun n : ℕ ↦ hf.exists_contDiffOn_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  refine ⟨g, fun n ↦ ⟨hg n, hgm n⟩, fun j hj ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ ↦ bot_le) fun n ↦ hgε n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### The bundled form -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **Meyers–Serrin theorem**, bundled form: for `1 ≤ p < ∞` and an arbitrary open set `Ω`, the
elements of `W^{k,p}(Ω; F)` with a representative smooth on `Ω` are dense in `W^{k,p}(Ω; F)`. -/
theorem WkpSpace.dense_setOf_contDiffOn (hp : p ≠ ⊤) :
    Dense {u : WkpSpace μ Ω p k F | ∃ g : E → F, ContDiffOn ℝ ∞ g Ω ∧
      (u : E → F) =ᵐ[μ.restrict Ω] g} := by
  intro u
  obtain ⟨g, hg, hlim⟩ := u.memWkp.exists_contDiffOn_tendsto Fact.out hp
  exact mem_closure_of_tendsto_iteratedFDeriv
    (fun n ↦ (hg n).1.of_le (by exact_mod_cast le_top)) (fun n ↦ (hg n).2)
    (fun n ↦ ⟨g n, (hg n).1, coeFn_ofMemWkp _⟩) hlim

end Bundled

end PDEResLib

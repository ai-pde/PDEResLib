import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Rellich
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.TestFunctions
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimate

/-!
# Translations and difference quotients of `BV` functions

For `u ∈ BV(Ω; F)` the translation estimate `‖u(· + h) - u‖_{L¹(A)} ≤ |h| |Du|(Ω)` holds on every
set `A` such that the segments `[x, x + h]`, `x ∈ A`, are in `Ω`. Conversely, a function of `L¹(Ω)`
whose difference quotients in the directions of an orthonormal basis are bounded in `L¹` has bounded
variation. (For `p > 1` the same condition gives `W^{1,p}`; for `p = 1` it characterises `BV`.)

## Main results

* `PDEResLib.MemBV.eLpNorm_comp_add_sub_le`: the translation estimate.
* `PDEResLib.variation_le_sum_of_frequently_eLpNorm_sub_le`: the converse.
* `PDEResLib.memBV_top_iff_translation`: `u ∈ L¹(E)` is in `BV(E)` iff
  `‖u(· + h) - u‖_{L¹} ≤ C |h|` for some `C`.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {u : E → F}

/-- The `L¹` norm of the weak differential is at most the total variation. -/
theorem MemWkp.eLpNorm_weakFDeriv_le_variation {g : E → F} (hg : MemWkp μ Ω 1 1 g) :
    eLpNorm (weakFDeriv μ Ω g) 1 (μ.restrict Ω) ≤ variation μ Ω g := by
  refine le_trans (le_of_eq ?_) hg.eLpNorm_weakIteratedFDeriv_one_le_variation
  exact eLpNorm_congr_norm_ae (hg.memLp_weakFDeriv le_rfl).aestronglyMeasurable
    (hg.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable
    (.of_forall fun x ↦ norm_weakFDeriv _ x)

/-- **The translation estimate in `BV`**: `‖u(· + h) - u‖_{L¹(A)} ≤ |h| |Du|(Ω)` if the segments
`[x, x + h]`, `x ∈ A`, are in `Ω`. -/
theorem MemBV.eLpNorm_comp_add_sub_le (hu : MemBV μ Ω u) {A : Set E} {h : E}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) :
    eLpNorm (fun x ↦ u (x + h) - u x) 1 (μ.restrict A) ≤ ‖h‖ₑ * variation μ Ω u := by
  obtain ⟨g, -, hgW, h1, hv⟩ := hu.exists_memWkp_tendsto_variation
  have hA0 : A ⊆ Ω := fun x hx ↦ by simpa using hA x hx 0 (by simp)
  have hA1 : ∀ x ∈ A, x + h ∈ Ω := fun x hx ↦ by simpa using hA x hx 1 (by simp)
  have hum := hu.integrableOn.aestronglyMeasurable
  have hgm := fun n ↦ (hgW n).memLp.aestronglyMeasurable
  -- translates are measurable on `A`
  have htr {w : E → F} (hw : AEStronglyMeasurable w (μ.restrict Ω)) :
      AEStronglyMeasurable (fun x ↦ w (x + h)) (μ.restrict A) := by
    have hmp : MeasurePreserving (fun x ↦ x + h) (μ.restrict ((fun x ↦ x + h) ⁻¹' Ω))
        (μ.restrict Ω) :=
      (measurePreserving_add_right μ h).restrict_preimage Ω.isOpen.measurableSet
    exact (hw.comp_measurePreserving hmp).mono_measure
      (Measure.restrict_mono (fun x hx ↦ hA1 x hx) le_rfl)
  have hres {w : E → F} (hw : AEStronglyMeasurable w (μ.restrict Ω)) :
      AEStronglyMeasurable w (μ.restrict A) := hw.mono_measure (Measure.restrict_mono hA0 le_rfl)
  have hle (n : ℕ) : eLpNorm (fun x ↦ u (x + h) - u x) 1 (μ.restrict A) ≤
      eLpNorm (g n - u) 1 (μ.restrict Ω) + ‖h‖ₑ * variation μ Ω (g n) +
        eLpNorm (g n - u) 1 (μ.restrict Ω) := by
    have e : (fun x ↦ u (x + h) - u x) = ((fun x ↦ (u - g n) (x + h)) +
        fun x ↦ g n (x + h) - g n x) + (g n - u) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    rw [e]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add
      ((eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)) ?_)
    · refine (eLpNorm_comp_add_right_restrict_le (u - g n) hA1 1).trans_eq ?_
      rw [← neg_sub, eLpNorm_neg]
    · exact ((hgW n).eLpNorm_sub_comp_add_le le_rfl ENNReal.one_ne_top hA).trans
        (by gcongr; exact (hgW n).eLpNorm_weakFDeriv_le_variation)
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono hA0 le_rfl)
  have ht := (h1.add (ENNReal.Tendsto.const_mul (a := ‖h‖ₑ) hv (.inr eNorm_lt_top.ne))).add h1
  rw [zero_add, add_zero] at ht
  exact ge_of_tendsto' ht hle

/-- Testing against a derivative: if the difference quotients of `u` in the direction `v` are
bounded in `L¹` by `C`, then `|∫_Ω ⟪u, ∂_v ψ⟫| ≤ C` for test functions with `|ψ| ≤ 1`. -/
theorem ofReal_abs_integral_inner_fderiv_le_of_frequently (hu : LocallyIntegrableOn u Ω μ) {v : E}
    {C : ℝ≥0∞}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ u (x + t • v) - u x) 1
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ENNReal.ofReal t)
    (ψ : 𝓓(Ω, F)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal |∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ| ≤ C := by
  set K := tsupport ψ
  have hKc : IsCompact K := ψ.hasCompactSupport
  -- a compact neighbourhood of the support
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open Ω.isOpen ψ.tsupport_subset
  set K' := Metric.cthickening δ K
  have hK'c : IsCompact K' := hKc.cthickening
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  have hu' : IntegrableOn u K' μ := hu.integrableOn_compact_subset hδΩ hK'c
  let w : E → F := K'.indicator u
  have hw : Integrable w μ := hu'.integrable_indicator hK'c.measurableSet
  -- small translations keep the support in `K'`
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • v‖ ≤ δ := by
    have : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ ↦ ‖t • v‖ := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_le_const hδ
  have hmem {t : ℝ} (ht : ‖t • v‖ ≤ δ) {x : E} (hx : x + t • v ∈ K ∨ x - t • v ∈ K ∨ x ∈ K) :
      x ∈ K' := by
    rcases hx with hx | hx | hx
    · refine Metric.mem_cthickening_of_dist_le x _ δ K hx ?_
      simpa [dist_eq_norm] using ht
    · refine Metric.mem_cthickening_of_dist_le x _ δ K hx ?_
      simpa [dist_eq_norm] using ht
    · exact hKK' hx
  -- the difference quotients of the test function
  let q : ℝ → ℝ := fun t ↦ ∫ x, ⟪w x, t⁻¹ • (ψ x - ψ (x - t • v))⟫ ∂μ
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ)) := by
    obtain ⟨M, hM⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (ψ.contDiff.continuous_fderiv (by simp))
    have hψd : Differentiable ℝ ψ := ψ.contDiff.differentiable (by simp)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖ * (M * ‖v‖)) ?_ ?_
      (hw.norm.mul_const _) (.of_forall fun x ↦ ?_)
    · refine .of_forall fun t ↦ hw.aestronglyMeasurable.inner (Continuous.aestronglyMeasurable ?_)
      have := ψ.continuous
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine .of_forall fun x ↦ (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 : ‖ψ x - ψ (x - t • v)‖ ≤ M * ‖x - (x - t • v)‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ ↦ hψd y)
          (fun y _ ↦ hM y) (mem_univ _) (mem_univ _)
      have ht' : (0 : ℝ) < t := ht
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le, inv_mul_le_iff₀ ht']
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht'.le] at h1
      linarith
    · have hl : HasLineDerivAt ℝ ψ (fderiv ℝ ψ x v) x v :=
        (hψd x).hasFDerivAt.hasLineDerivAt v
      have hs := hasDerivAt_iff_tendsto_slope_zero.1 hl
      have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact neg_ne_zero.2 (ne_of_gt ht)
      have hs' := hs.comp hn
      refine Tendsto.inner tendsto_const_nhds (hs'.congr fun t ↦ ?_)
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, neg_smul, inv_neg]
      rw [← smul_neg, neg_sub, ← sub_eq_add_neg]
  have hlim : ∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ = ∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ := by
    have h0 (x : E) (hx : x ∉ K) : fderiv ℝ ψ x v = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
      rfl
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [h0 x fun h ↦ hx (ψ.tsupport_subset h), inner_zero_right]]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp only [w, indicator_of_mem (hKK' hx)]
    · simp only [h0 x hx, inner_zero_right]
  rw [← hlim]
  -- the bound on the difference quotients
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hεt
  · simp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ENNReal.ofReal |∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ| ≤
      ENNReal.ofReal |q t| + ε := by
    have := (hq.abs.sub_const ε.toReal).eventually_lt_const
      (sub_lt_self _ (ENNReal.toReal_pos hε.ne' hεt))
    have h2 := hq.abs.eventually_const_lt
      (sub_lt_self |∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ| (ENNReal.toReal_pos hε.ne' hεt))
    filter_upwards [h2] with t ht
    calc ENNReal.ofReal |∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ|
        ≤ ENNReal.ofReal (|q t| + ε.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hεt]
  obtain ⟨t, ⟨htC, htδ, hte⟩, ht0⟩ :=
    ((hC.and_eventually (hsmall.and hev)).and_eventually self_mem_nhdsWithin).exists
  have ht0' : (0 : ℝ) < t := ht0
  refine hte.trans (add_le_add_left ?_ ε)
  -- discrete integration by parts
  have hψi (a : E) : Integrable (fun x ↦ ⟪w x, ψ (x - a)⟫) μ := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.inner (Continuous.aestronglyMeasurable
      (by have := ψ.continuous; fun_prop))) (.of_forall fun x ↦ ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hψ _))
  have hq' : q t = t⁻¹ * ∫ x, ⟪w x - w (x + t • v), ψ x⟫ ∂μ := by
    have h1 : ∫ x, ⟪w x, ψ (x - t • v)⟫ ∂μ = ∫ x, ⟪w (x + t • v), ψ x⟫ ∂μ := by
      rw [← integral_add_right_eq_self _ (t • v)]
      simp only [add_sub_cancel_right]
    have h2 : Integrable (fun x ↦ ⟪w (x + t • v), ψ x⟫) μ := by
      have := (hψi (t • v)).comp_add_right (t • v)
      simpa only [add_sub_cancel_right] using this
    have h3 : Integrable (fun x ↦ ⟪w x, ψ x⟫) μ := by simpa using hψi 0
    simp only [q, real_inner_smul_right, inner_sub_right, inner_sub_left]
    rw [integral_const_mul, integral_sub h3 (hψi _), integral_sub h3 h2, h1]
  rw [hq', abs_mul, abs_of_pos (inv_pos.2 ht0'), ENNReal.ofReal_mul (inv_pos.2 ht0').le,
    ENNReal.ofReal_inv_of_pos ht0', ← Real.norm_eq_abs, ofReal_norm]
  have hbd : ‖∫ x, ⟪w x - w (x + t • v), ψ x⟫ ∂μ‖ₑ ≤ C * ENNReal.ofReal t := by
    refine le_trans ?_ htC
    have hS : MeasurableSet {x | x ∈ Ω ∧ x + t • v ∈ Ω} :=
      Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage (measurable_add_const _))
    have hm : AEStronglyMeasurable (fun x ↦ u (x + t • v) - u x)
        (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) := by
      have s1 : {x | x ∈ Ω ∧ x + t • v ∈ Ω} ⊆ (fun x ↦ x + t • v) ⁻¹' Ω := by
        rintro x ⟨-, hx⟩
        exact hx
      have s2 : {x | x ∈ Ω ∧ x + t • v ∈ Ω} ⊆ Ω := by
        rintro x ⟨hx, -⟩
        exact hx
      have hmp : MeasurePreserving (fun x ↦ x + t • v)
          (μ.restrict ((fun x ↦ x + t • v) ⁻¹' Ω)) (μ.restrict Ω) :=
        (measurePreserving_add_right μ _).restrict_preimage Ω.isOpen.measurableSet
      exact ((hu.aestronglyMeasurable.comp_measurePreserving hmp).mono_measure
        (Measure.restrict_mono s1 le_rfl)).sub (hu.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono s2 le_rfl))
    rw [eLpNorm_one_eq_lintegral_eNorm hm, ← lintegral_indicator hS]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have hx1 : x ∈ K' := hKK' hx
      have hx2 : x + t • v ∈ K' := hmem htδ (.inr (.inl (by simpa using hx)))
      rw [indicator_of_mem (show x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω} from ⟨hδΩ hx1, hδΩ hx2⟩)]
      simp only [w, indicator_of_mem hx1, indicator_of_mem hx2]
      refine (eNorm_inner_le_eNorm _ _).trans ?_
      rw [← eNorm_neg, neg_sub]
      refine mul_le_of_le_one_right zero_le ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hψ x)
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right, eNorm_zero]
      exact zero_le
  calc (ENNReal.ofReal t)⁻¹ * ‖∫ x, ⟪w x - w (x + t • v), ψ x⟫ ∂μ‖ₑ
      ≤ (ENNReal.ofReal t)⁻¹ * (C * ENNReal.ofReal t) := by gcongr
    _ = C := by
        rw [mul_comm C, ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using ht0')
          ENNReal.ofReal_ne_top, one_mul]

/-- **Bounded difference quotients in `L¹` give bounded variation**: if for each vector `bᵢ` of an
orthonormal basis `‖u(· + t bᵢ) - u‖_{L¹} ≤ Cᵢ t` for arbitrarily small `t > 0`, then
`|Du|(Ω) ≤ ∑ Cᵢ`. -/
theorem variation_le_sum_of_frequently_eLpNorm_sub_le (hu : LocallyIntegrableOn u Ω μ) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {C : ι → ℝ≥0∞}
    (hC : ∀ i, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ u (x + t • b i) - u x) 1
      (μ.restrict {x | x ∈ Ω ∧ x + t • b i ∈ Ω}) ≤ C i * ENNReal.ofReal t) :
    variation μ Ω u ≤ ∑ i, C i := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  let ψ : ι → 𝓓(Ω, F) := fun i ↦ TestFunction.postcompCLM (HSHom.eval (b i)) Φ
  have hψ (i : ι) (x : E) : ‖ψ i x‖ ≤ 1 := by
    refine (HSHom.norm_eval_le (b i) (Φ x)).trans ?_
    rw [b.norm_eq_one, mul_one]
    exact hΦ x
  have hi (i : ι) : Integrable (fun x ↦ ⟪u x, fderiv ℝ (ψ i) x (b i)⟫) (μ.restrict Ω) := by
    have h1 := (integrable_inner_testFunction hu
      (TestFunction.lineDerivCLM ℝ (b i) (ψ i) : 𝓓(Ω, F))).integrableOn (s := (Ω : Set E))
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top]
  have e (x : E) : ⟪u x, fieldDiv Φ x⟫ = ∑ i, ⟪u x, fderiv ℝ (ψ i) x (b i)⟫ := by
    rw [fieldDiv_eq_sum_fderiv b (Φ.contDiff.differentiable (by simp) x), inner_sum]
    rfl
  simp only [e]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
    (ofReal_abs_integral_inner_fderiv_le_of_frequently hu (hC i) (ψ i) (hψ i))

/-- **`BV(E)` is characterised by the translation estimate**: `u ∈ L¹(E)` has bounded variation iff
`‖u(· + h) - u‖_{L¹} ≤ C |h|` for all `h`, for some constant `C`. -/
theorem memBV_top_iff_translation (hu : MemLp u 1 μ) :
    MemBV μ ⊤ u ↔
      ∃ C : ℝ≥0, ∀ h, eLpNorm (fun x ↦ u (x + h) - u x) 1 μ ≤ C * ‖h‖ₑ := by
  constructor
  · intro h
    refine ⟨(variation μ ⊤ u).toNNReal, fun a ↦ ?_⟩
    have := h.eLpNorm_comp_add_sub_le (A := univ) (h := a) fun _ _ _ _ ↦ mem_univ _
    rwa [Measure.restrict_univ, mul_comm, ← ENNReal.coe_toNNReal h.2.ne] at this
  · rintro ⟨C, hC⟩
    have hu' : MemLp u 1 (μ.restrict (⊤ : Opens E)) := by simpa using hu
    refine ⟨hu', (variation_le_sum_of_frequently_eLpNorm_sub_le
      (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.1 hu')) (stdOrthonormalBasis ℝ E)
      (C := fun _ ↦ C) fun i ↦ Eventually.frequently ?_).trans_lt (by simp [ENNReal.mul_lt_top])⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hC _).trans_eq ?_)
    rw [← ofReal_norm (t • _), norm_smul, OrthonormalBasis.norm_eq_one, mul_one,
      Real.norm_of_nonneg ht'.le]

end PDEResLib

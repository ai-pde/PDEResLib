import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.Slicing
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Convergence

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
  have ht := (h1.add (ENNReal.Tendsto.const_mul (a := ‖h‖ₑ) hv (.inr eNorm_lt_top.ne))).add h1
  rw [zero_add, add_zero] at ht
  refine ge_of_tendsto' ht fun n ↦ ?_
  have e : (fun x ↦ u (x + h) - u x) = ((fun x ↦ (u - g n) (x + h)) +
      fun x ↦ g n (x + h) - g n x) + (g n - u) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [e]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans (add_le_add ?_
    ?_)) (eLpNorm_mono_measure _ (Measure.restrict_mono hA0 le_rfl)))
  · refine (eLpNorm_comp_add_right_restrict_le (u - g n) hA1 1).trans_eq ?_
    rw [← neg_sub, eLpNorm_neg]
  · exact ((hgW n).eLpNorm_sub_comp_add_le le_rfl ENNReal.one_ne_top hA).trans
      (by gcongr; exact (hgW n).eLpNorm_weakFDeriv_le_variation)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ F] in
/-- Pairing an integrable function with the difference quotients of a `C¹` function with compact
support: `∫ ⟪w(x), t⁻¹ (ψ(x) - ψ(x - t v))⟫ dx → ∫ ⟪w, ∂_v ψ⟫` as `t → 0`. -/
theorem tendsto_integral_inner_slope [NormedSpace ℝ E] [FiniteDimensional ℝ E] {w ψ : E → F}
    (hw : Integrable w μ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, ⟪w x, t⁻¹ • (ψ x - ψ (x - t • v))⟫ ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ)) := by
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc one_ne_zero
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖w x‖ * (L * ‖v‖))
    (.of_forall fun t ↦ hw.aestronglyMeasurable.inner
      (by fun_prop : Continuous _).aestronglyMeasurable) ?_ (hw.norm.mul_const _)
    (.of_forall fun x ↦ tendsto_const_nhds.inner ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    refine .of_forall fun x ↦ (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    gcongr
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ht)]
    simpa [dist_eq_norm, norm_smul, mul_left_comm] using hL.dist_le_mul x (x - t • v)
  · have h1 : HasDerivAt (fun t : ℝ ↦ x - t • v) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x
    simpa [smul_sub, sub_eq_add_neg, add_comm] using ((hψ.differentiable one_ne_zero
      _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).neg.tendsto_slope_zero

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Discrete integration by parts**: `∫ ⟪w, ψ - ψ(· - a)⟫ = ∫ ⟪w - w(· + a), ψ⟫` for `w ∈ L¹` and
a bounded continuous function `ψ`. -/
theorem integral_inner_sub_comp_sub {w ψ : E → F} (hw : Integrable w μ)
    (hψ : Continuous ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) (a : E) :
    ∫ x, ⟪w x, ψ x - ψ (x - a)⟫ ∂μ = ∫ x, ⟪w x - w (x + a), ψ x⟫ ∂μ := by
  have hi (b : E) : Integrable (fun x ↦ ⟪w x, ψ (x - b)⟫) μ :=
    (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.inner
      (by fun_prop : Continuous _).aestronglyMeasurable) (.of_forall fun x ↦
        (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by gcongr; exact hC _))
  have h2 := (hi a).comp_add_right a
  have h3 := hi 0
  simp only [add_sub_cancel_right] at h2
  simp only [sub_zero] at h3
  simp only [inner_sub_right, inner_sub_left]
  rw [integral_sub h3 (hi _), integral_sub h3 h2,
    ← integral_add_right_eq_self (fun x ↦ ⟪w x, ψ (x - a)⟫) a]
  simp only [add_sub_cancel_right]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Testing against a derivative: if the difference quotients of `u` in the direction `v` are
bounded in `L¹` by `C`, then `|∫_Ω ⟪u, ∂_v ψ⟫| ≤ C` for test functions with `|ψ| ≤ 1`. -/
theorem ofReal_abs_integral_inner_fderiv_le_of_frequently [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hu : LocallyIntegrableOn u Ω μ) {v : E}
    {C : ℝ≥0∞}
    (hC : ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ u (x + t • v) - u x) 1
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) ≤ C * ENNReal.ofReal t)
    (ψ : 𝓓(Ω, F)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal |∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ| ≤ C := by
  -- a compact neighbourhood of the support
  have hKc : IsCompact (tsupport ψ) := ψ.hasCompactSupport
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open Ω.isOpen ψ.tsupport_subset
  set w : E → F := (Metric.cthickening δ (tsupport ψ)).indicator u
  have hw : Integrable w μ :=
    (hu.integrableOn_compact_subset hδΩ hKc.cthickening).integrable_indicator
      hKc.cthickening.measurableSet
  have hwu {x a : E} (hx : x ∈ tsupport ψ) (ha : ‖a‖ ≤ δ) : w (x + a) = u (x + a) ∧ x + a ∈ Ω := by
    have h := Metric.mem_cthickening_of_dist_le (x + a) x δ _ hx (by simpa [dist_eq_norm] using ha)
    exact ⟨indicator_of_mem h _, hδΩ h⟩
  have hlim : ∫ x, ⟪w x, fderiv ℝ ψ x v⟫ ∂μ = ∫ x in Ω, ⟪u x, fderiv ℝ ψ x v⟫ ∂μ := by
    have h0 (x : E) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x v = 0 := by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [h0 x fun h ↦ hx (ψ.tsupport_subset h), inner_zero_right]]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport ψ
    · simpa using congrArg (⟪·, fderiv ℝ ψ x v⟫) (hwu hx (a := 0) (by simpa using hδ.le)).1
    · simp [h0 x hx]
  rw [← hlim]
  refine le_of_tendsto_of_frequently (ENNReal.tendsto_ofReal ((tendsto_integral_inner_slope hw
    (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport v).mono_left (nhdsGT_le_nhdsNE 0)).abs) ?_
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • v‖ ≤ δ :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ‖t • v‖).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds |>.eventually_le_const hδ
  refine ((hC.and_eventually hsmall).and_eventually self_mem_nhdsWithin).mono ?_
  rintro t ⟨⟨htC, htδ⟩, ht0 : 0 < t⟩
  have hS : MeasurableSet {x | x ∈ Ω ∧ x + t • v ∈ Ω} :=
    Ω.isOpen.measurableSet.inter (Ω.isOpen.measurableSet.preimage (measurable_add_const _))
  have hm : AEStronglyMeasurable (fun x ↦ u (x + t • v) - u x)
      (μ.restrict {x | x ∈ Ω ∧ x + t • v ∈ Ω}) :=
    (AEStronglyMeasurable.comp_add_right_restrict Ω.isOpen.measurableSet hu.aestronglyMeasurable
      fun x (hx : x ∈ Ω ∧ x + t • v ∈ Ω) ↦ hx.2).sub (hu.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (sep_subset _ _) le_rfl))
  rw [eLpNorm_one_eq_lintegral_eNorm hm, ← lintegral_indicator hS] at htC
  simp only [real_inner_smul_right]
  rw [integral_const_mul, integral_inner_sub_comp_sub hw ψ.continuous hψ, abs_mul,
    abs_of_pos (inv_pos.2 ht0), ENNReal.ofReal_mul (inv_pos.2 ht0).le,
    ENNReal.ofReal_inv_of_pos ht0, ← Real.norm_eq_abs, ofReal_norm, mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ((eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono fun x ↦ ?_).trans htC))
  by_cases hx : x ∈ tsupport ψ
  · rw [indicator_of_mem (show x ∈ {x | x ∈ Ω ∧ x + t • v ∈ Ω} from
      ⟨ψ.tsupport_subset hx, (hwu hx htδ).2⟩), (hwu hx htδ).1, ← eNorm_neg (u _ - _), neg_sub]
    have := (hwu hx (a := 0) (by simpa using hδ.le)).1
    rw [add_zero] at this
    rw [this]
    exact (eNorm_inner_le_eNorm _ _).trans (mul_le_of_le_one_right zero_le
      (by simpa [← ofReal_norm] using hψ x))
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Bounded difference quotients in `L¹` give bounded variation**: if for each vector `bᵢ` of an
orthonormal basis `‖u(· + t bᵢ) - u‖_{L¹} ≤ Cᵢ t` for arbitrarily small `t > 0`, then
`|Du|(Ω) ≤ ∑ Cᵢ`. -/
theorem variation_le_sum_of_frequently_eLpNorm_sub_le (hu : LocallyIntegrableOn u Ω μ) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {C : ι → ℝ≥0∞}
    (hC : ∀ i, ∃ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (fun x ↦ u (x + t • b i) - u x) 1
      (μ.restrict {x | x ∈ Ω ∧ x + t • b i ∈ Ω}) ≤ C i * ENNReal.ofReal t) :
    variation μ Ω u ≤ ∑ i, C i := by
  exact (variation_le_sum_lineVariation hu b).trans (Finset.sum_le_sum fun i _ ↦
    lineVariation_le_iff.2 fun ψ hψ ↦ (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (ofReal_abs_integral_inner_fderiv_le_of_frequently hu (hC i) ψ hψ))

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

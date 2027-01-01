import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Smoothing

/-!
# Mollification: kernel bounds, compactly supported error, and basis bounds

Complements to `Toolkit/MeasureTheory/Convolution/Mollifier.lean`,
`Sobolev/Calculus/Mollification/Basic.lean` and `Sobolev/Calculus/Mollification/Smoothing.lean`.
Throughout, `E` is a finite-dimensional real normed space with an additive Haar measure `μ`,
mollifiers are Mathlib's normed bumps `φ.normed μ` of radius `φ.rOut`, and the mollification of
`f` is `φ.normed μ ⋆[lsmul ℝ ℝ, μ] f`.

## Main results

* `PDEResLib.lintegral_convolution_rpow_le`: **Minkowski's inequality for a probability kernel**
  at the level of lower integrals: if `∫⁻ w = 1`, then
  `∫⁻ (∫⁻ F t · w (x - t) dt)^q dx ≤ ∫⁻ F^q` for `q ≥ 1` (no finiteness assumption).
* `PDEResLib.eLpNorm_normed_convolution_indicator_le`: the mollification of the extension by
  zero of `f` from a measurable set `U` satisfies `‖φ.normed μ ⋆ 1_U f‖_{Lᵖ(E)} ≤ ‖f‖_{Lᵖ(U)}`,
  `1 ≤ p`.
* `PDEResLib.eLpNorm_normed_convolution_sub_le_of_hasCompactSupport`: **the mollification error**
  for a compactly supported `C¹` function `ψ : E → F`:
  `‖φ.normed μ ⋆ ψ - ψ‖_{Lᵖ(E)} ≤ φ.rOut ‖Dψ‖_{Lᵖ(E)}`, `1 ≤ p < ∞`.
* `PDEResLib.norm_le_mul_sum_norm_apply_basis` and
  `PDEResLib.eLpNorm_le_mul_sum_eLpNorm_apply_basis`: a continuous linear map `L : E →L[ℝ] F`
  is bounded by `‖b.equivFunL‖ Σᵢ ‖L (b i)‖` for a basis `b` of `E`, and the corresponding
  bound `‖g‖_{Lᵖ} ≤ ‖b.equivFunL‖ Σᵢ ‖g (·) (b i)‖_{Lᵖ}` for `g : X → E →L[ℝ] F` (for instance
  `g = Dψ`: the differential is controlled by the directional derivatives along a basis).
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-! ### Minkowski's inequality for a probability kernel -/

/-- **Minkowski's integral inequality for a probability kernel** (lower integrals, no finiteness
assumption): if `∫⁻ w = 1` and `q ≥ 1`, then `∫⁻ (∫⁻ F t · w (x - t) dt)^q dx ≤ ∫⁻ F^q`. -/
theorem lintegral_convolution_rpow_le {w F : E → ℝ≥0∞} (hw : Measurable w) (hF : Measurable F)
    (hw1 : ∫⁻ y, w y ∂μ = 1) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, (∫⁻ t, F t * w (x - t) ∂μ) ^ q ∂μ ≤ ∫⁻ x, F x ^ q ∂μ := by
  have hFq : Measurable fun t ↦ F t ^ q := hF.pow_const q
  -- the reflected kernel `t ↦ w (x - t)` has mass `1`
  have hmass : ∀ x, ∫⁻ t, w (x - t) ∂μ = 1 := fun x ↦ by
    rw [lintegral_sub_left_eq_self (fun y ↦ w y) x, hw1]
  -- pointwise Jensen
  have hJ : ∀ x, (∫⁻ t, F t * w (x - t) ∂μ) ^ q ≤ ∫⁻ t, F t ^ q * w (x - t) ∂μ := fun x ↦ by
    have hwx : Measurable fun t ↦ w (x - t) := hw.comp (measurable_const.sub measurable_id)
    have h := lintegral_mul_rpow_le (μ := μ) hwx hF (hmass x) hq
    simpa [mul_comm (w _)] using h
  refine (lintegral_mono hJ).trans_eq ?_
  -- Tonelli and translation invariance
  rw [lintegral_lintegral_swap ((hFq.comp measurable_snd).mul
    (hw.comp (measurable_fst.sub measurable_snd))).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hwt : Measurable fun x ↦ w (x - t) := hw.comp (measurable_sub_const t)
  rw [lintegral_const_mul _ hwt,
    lintegral_sub_right_eq_self (fun y ↦ w y) t, hw1, mul_one]

/-! ### Mollification of an extension by zero -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}

/-- **The mollification does not increase the `Lᵖ` norm of an extension by zero**:
`‖φ.normed μ ⋆ 1_U f‖_{Lᵖ(E)} ≤ ‖f‖_{Lᵖ(U)}` for `U` measurable and `1 ≤ p`. -/
theorem eLpNorm_normed_convolution_indicator_le (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p)
    {U : Set E} (hU : MeasurableSet U) {f : E → G}
    (hf : AEStronglyMeasurable f (μ.restrict U)) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U.indicator f) p μ ≤
      eLpNorm f p (μ.restrict U) := by
  refine (eLpNorm_normed_convolution_le φ hp
    ((aestronglyMeasurable_indicator_iff hU).2 hf)).trans_eq ?_
  exact eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet

/-! ### The mollification error for compactly supported functions -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [μ.IsAddHaarMeasure] in
/-- The mollification of a function vanishing outside `S` vanishes outside the closed
`φ.rOut`-thickening of `S`. -/
theorem support_normed_convolution_subset [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (φ : ContDiffBump (0 : E)) (ψ : E → F) :
    Function.support (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) ⊆
      cthickening φ.rOut (Function.support ψ) := by
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ha
  refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨b, hb, ?_⟩)
  simpa [dist_eq_norm] using ha

/-- **The mollification error for a compactly supported `C¹` function**:
`‖φ.normed μ ⋆ ψ - ψ‖_{Lᵖ(E)} ≤ φ.rOut ‖Dψ‖_{Lᵖ(E)}` for `1 ≤ p < ∞`. -/
theorem eLpNorm_normed_convolution_sub_le_of_hasCompactSupport [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ψ : E → F} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ - ψ) p μ ≤
      ENNReal.ofReal φ.rOut * eLpNorm (fderiv ℝ ψ) p μ := by
  set r := φ.rOut
  set Ω := cthickening r (tsupport ψ)
  set K := cthickening r Ω
  have hΩc : IsCompact Ω := hψc.isCompact.cthickening
  have hKc : IsCompact K := hΩc.cthickening
  have hSK : tsupport ψ ⊆ K :=
    (self_subset_cthickening _).trans (self_subset_cthickening _)
  have hind : K.indicator ψ = ψ :=
    indicator_eq_self.2 ((subset_tsupport ψ).trans hSK)
  have h := eLpNorm_normed_convolution_indicator_sub_le (μ := μ) φ hp hp'
    isClosed_cthickening.measurableSet hKc subset_rfl isOpen_univ (subset_univ K)
    hψ.contDiffOn
  rw [hind] at h
  have hsupp : Function.support (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ - ψ) ⊆ Ω := by
    refine (Function.support_sub _ _).trans (union_subset ?_ ?_)
    · exact (support_normed_convolution_subset φ ψ).trans
        (cthickening_subset_of_subset _ (subset_tsupport ψ))
    · exact (subset_tsupport ψ).trans (self_subset_cthickening _)
  have hm : AEStronglyMeasurable (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ - ψ) μ :=
    (φ.continuous_normed.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hψ.continuous.aestronglyMeasurable).sub hψ.continuous.aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  exact h.trans (by gcongr; exact Measure.restrict_le_self)

/-! ### Bounds through the values on a basis -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous linear map `L : E →L[ℝ] F` is bounded by its values on a basis `b`:
`‖L‖ ≤ ‖b.equivFunL‖ Σᵢ ‖L (b i)‖`. -/
theorem norm_le_mul_sum_norm_apply_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (L : E →L[ℝ] F) :
    ‖L‖ ≤ ‖(b.equivFunL : E →L[ℝ] (ι → ℝ))‖ * ∑ i, ‖L (b i)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  calc ‖L v‖ = ‖∑ i, b.equivFunL v i • L (b i)‖ := by
        simp_rw [← map_smul, ← map_sum]
        exact congrArg (‖L ·‖) (b.sum_equivFun v).symm
    _ ≤ ∑ i, ‖b.equivFunL v i • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖(b.equivFunL : E →L[ℝ] (ι → ℝ))‖ * ‖v‖ * ‖L (b i)‖ := by
        simp_rw [norm_smul]
        gcongr with i
        exact (norm_le_pi_norm (b.equivFunL v) i).trans
          ((b.equivFunL : E →L[ℝ] (ι → ℝ)).le_opNorm v)
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **`Lᵖ` bound through the values on a basis**: for `g : X → (E →L[ℝ] F)` strongly measurable
and `1 ≤ p`, `‖g‖_{Lᵖ} ≤ ‖b.equivFunL‖ Σᵢ ‖x ↦ g x (b i)‖_{Lᵖ}`. Applied to `g = Dψ`: the
differential is controlled by the directional derivatives along a basis. -/
theorem eLpNorm_le_mul_sum_eLpNorm_apply_basis {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) {g : X → E →L[ℝ] F}
    (hg : AEStronglyMeasurable g ν) (hp : 1 ≤ p) :
    eLpNorm g p ν ≤
      ‖(b.equivFunL : E →L[ℝ] (ι → ℝ))‖ₑ * ∑ i, eLpNorm (fun x ↦ g x (b i)) p ν :=
  (eLpNorm_le_ofReal_mul_sum_of_ae_norm_le hp hg (fun i _ ↦ hg.apply_continuousLinearMap (b i))
    (ae_of_all _ fun x ↦ norm_le_mul_sum_norm_apply_basis b (g x))).trans_eq (by rw [ofReal_norm])

end PDEResLib

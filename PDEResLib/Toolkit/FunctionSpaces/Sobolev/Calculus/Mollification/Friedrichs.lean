import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tools for Friedrichs' lemma: explicit mollifier bounds and box kernels

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`,
`d = finrank ℝ E`. Mollifiers are, as in `Toolkit/MeasureTheory/Convolution/Mollifier.lean`,
Mathlib's normed bump functions `ρ = φ.normed μ` (`φ : ContDiffBump (0 : E)`, radius `ε = φ.rOut`),
and mollification is Mathlib's convolution `ρ ⋆[lsmul ℝ ℝ, μ] f`, `x ↦ ∫ ρ t • f (x - t) dμ(t)`;
the standard mollifier of radius `ε` is `(bumpOfRadius E ε).normed μ`. This file collects the
quantitative facts used in Friedrichs' commutator lemma: the commutator integrand is dominated by
`ε^{-d}` on `closedBall 0 ε`, and a pointwise bound by a convolution with such a box kernel gives
an `Lᵖ` bound uniform in `ε`.

## Main definitions

* `PDEResLib.boxKernel E K ε`: the box kernel `K ε^{-d} 1_{‖z‖ ≤ ε}` (`ℝ≥0∞`-valued), of
  `ε`-independent mass `K |B₁|` (`PDEResLib.lintegral_boxKernel`).

## Main results

* Young's inequality for a pointwise bound by the box kernel,
  `PDEResLib.eLpNorm_le_of_enorm_le_boxKernel`: if `‖F x‖ ≤ ∫ K (x - y) ‖g y‖ dμ(y)` a.e., `K`
  the box kernel, then `‖F‖_p ≤ K |B₁| ‖g‖_p`, `1 ≤ p ≤ ∞`, uniformly in `ε` (the case of the
  general positive kernel `PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le` is in
  `Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`).
* Pairing a mollification with a vector `w` of an inner product space:
  `MeasureTheory.ConvolutionExistsAt.inner_convolution_lsmul`
  (`⟪w, (κ ⋆ f) x⟫ = ∫ ⟪κ t • w, f (x - t)⟫ dμ(t)`) and the form tested against the reflected
  kernel, `MeasureTheory.ConvolutionExistsAt.inner_convolution_lsmul_eq_integral_comp_sub`
  (`= ∫ ⟪κ (x - y) • w, f y⟫ dμ(y)`).
* Scaling of normed bump functions with the same ratio `rOut / rIn`:
  `ContDiffBump.normed_eq_of_div_eq` and `ContDiffBump.norm_fderiv_normed_eq_of_div_eq`.
* Explicit bounds: `ContDiffBump.normed_le_div_rOut_pow`
  (`ρ ≤ K^d / μ(B₁) · ε^{-d}` if `rOut ≤ K rIn`) and `PDEResLib.exists_norm_fderiv_normed_le`
  (`‖Dρ‖ ≤ M ε^{-d-1}` for all bumps of a fixed ratio), with the corresponding box-kernel
  dominations `ContDiffBump.enorm_normed_le_boxKernel` and
  `PDEResLib.exists_enorm_smul_fderiv_normed_le_boxKernel` (`ε ‖Dρ‖ ≤ boxKernel E M ε`), and
  `ContDiffBump.fderiv_normed_eq_zero` (`Dρ = 0` outside `closedBall 0 ε`).
* For the mollifiers of radius `ε`: `PDEResLib.bumpOfRadius_normed_le` (`≤ 2^d / μ(B₁) · ε^{-d}`),
  `PDEResLib.exists_norm_fderiv_bumpOfRadius_normed_le` (`‖Dρ_ε‖ ≤ M ε^{-d-1}`) and the scaling
  formula `PDEResLib.bumpOfRadius_normed_eq` (`ρ_ε z = ε^{-d} ρ_1 (ε⁻¹ z)`).

## Implementation notes

* A normed bump function with ratio `R = rOut / rIn` is the rescaling of the one of radius `1`
  with the same ratio (Mathlib builds every `ContDiffBump` from one base function per ratio), so
  the derivative bound has a constant depending only on `R`; for the ratio-free value bound,
  Mathlib's `ContDiffBump.normed_le_div_measure_closedBall_rOut` gives the explicit constant.
* The reflection invariance of `μ` (`Measure.IsNegInvariant`, an instance-free consequence of
  being an additive Haar measure in finite dimension) is enabled as a local instance.
-/

open MeasureTheory Metric Function Set Filter
open scoped ENNReal ContDiff Convolution InnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

local notation "lsm" => ContinuousLinearMap.lsmul ℝ ℝ

/-! ### Positive convolutions -/

section PositiveConvolution

/-- `∫ K (x - y) g y dμ(y) = ∫ K t g (x - t) dμ(t)` for `ℝ≥0∞`-valued `K`, `g`. -/
theorem lintegral_comp_sub_mul_eq (K g : E → ℝ≥0∞) (x : E) :
    ∫⁻ y, K (x - y) * g y ∂μ = ∫⁻ t, K t * g (x - t) ∂μ := by
  rw [← lintegral_sub_left_eq_self (fun y ↦ K (x - y) * g y) x]
  simp

end PositiveConvolution

/-! ### Pairing a mollification with a vector -/

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G] [CompleteSpace G] {κ : E → ℝ} {f : E → G} {x : E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Pairing a convolution with a vector**: `⟪w, (κ ⋆ f) x⟫ = ∫ ⟪κ t • w, f (x - t)⟫ dμ(t)`. -/
theorem _root_.MeasureTheory.ConvolutionExistsAt.inner_convolution_lsmul
    (h : ConvolutionExistsAt κ f x lsm μ) (w : G) :
    ⟪w, (κ ⋆[lsm, μ] f) x⟫_𝕜 = ∫ t, ⟪κ t • w, f (x - t)⟫_𝕜 ∂μ := by
  rw [convolution_def, ← integral_inner h]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    inner_smul_real_right, inner_smul_real_left]

omit [CompleteSpace G] in
/-- The integrand of `⟪w, (κ ⋆ f) x⟫` tested against the reflected kernel `y ↦ κ (x - y) • w` is
integrable. -/
theorem _root_.MeasureTheory.ConvolutionExistsAt.integrable_inner_smul_comp_sub
    (h : ConvolutionExistsAt κ f x lsm μ) (w : G) :
    Integrable (fun y ↦ ⟪κ (x - y) • w, f y⟫_𝕜) μ := by
  have h1 : Integrable (fun t ↦ ⟪κ t • w, f (x - t)⟫_𝕜) μ := by
    refine (Integrable.const_inner (𝕜 := 𝕜) w h).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      inner_smul_real_right, inner_smul_real_left]
  simpa using h1.comp_sub_left x

/-- **Pairing a mollification with a vector**, in the form tested against the reflected kernel:
`⟪w, (κ ⋆ f) x⟫ = ∫ ⟪κ (x - y) • w, f y⟫ dμ(y)`. -/
theorem _root_.MeasureTheory.ConvolutionExistsAt.inner_convolution_lsmul_eq_integral_comp_sub
    (h : ConvolutionExistsAt κ f x lsm μ) (w : G) :
    ⟪w, (κ ⋆[lsm, μ] f) x⟫_𝕜 = ∫ y, ⟪κ (x - y) • w, f y⟫_𝕜 ∂μ := by
  rw [h.inner_convolution_lsmul, ← integral_sub_left_eq_self _ μ x]
  simp

end Inner

/-! ### Scaling and explicit bounds for normed bump functions -/

section Bump

omit [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Two bump functions with the same ratio `rOut / rIn` are rescalings of each other:
`f x = g ((g.rOut / f.rOut) • x)`. -/
theorem _root_.ContDiffBump.apply_eq_apply_smul_of_div_eq (f g : ContDiffBump (0 : E))
    (h : f.rOut / f.rIn = g.rOut / g.rIn) (x : E) : f x = g ((g.rOut / f.rOut) • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply, h, sub_zero, sub_zero, smul_smul]
  congr 2
  have h1 := f.rIn_pos.ne'
  have h2 := g.rIn_pos.ne'
  have h3 := f.rOut_pos.ne'
  field_simp at h ⊢
  linarith

/-- **Scaling of normed bump functions** with the same ratio `rOut / rIn`:
`f.normed μ x = s ^ d * g.normed μ (s • x)`, `s = g.rOut / f.rOut`, `d = finrank ℝ E`. -/
theorem _root_.ContDiffBump.normed_eq_of_div_eq (f g : ContDiffBump (0 : E))
    (h : f.rOut / f.rIn = g.rOut / g.rIn) (x : E) :
    f.normed μ x = (g.rOut / f.rOut) ^ Module.finrank ℝ E *
      g.normed μ ((g.rOut / f.rOut) • x) := by
  have hs : 0 < g.rOut / f.rOut := div_pos g.rOut_pos f.rOut_pos
  have hint : ∫ y, f y ∂μ =
      ((g.rOut / f.rOut) ^ Module.finrank ℝ E)⁻¹ * ∫ y, g y ∂μ := by
    simp_rw [ContDiffBump.apply_eq_apply_smul_of_div_eq f g h]
    rw [Measure.integral_comp_smul_of_nonneg μ (fun y ↦ g y) _ (hR := hs.le), smul_eq_mul]
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hint,
    ContDiffBump.apply_eq_apply_smul_of_div_eq f g h]
  have := g.integral_pos (μ := μ)
  have : 0 < (g.rOut / f.rOut) ^ Module.finrank ℝ E := pow_pos hs _
  field_simp

/-- **Scaling of derivatives of normed bump functions** with the same ratio `rOut / rIn`:
`‖D (f.normed μ) x‖ = s ^ (d + 1) ‖D (g.normed μ) (s • x)‖`, `s = g.rOut / f.rOut`. -/
theorem _root_.ContDiffBump.norm_fderiv_normed_eq_of_div_eq (f g : ContDiffBump (0 : E))
    (h : f.rOut / f.rIn = g.rOut / g.rIn) (x : E) :
    ‖fderiv ℝ (f.normed μ) x‖ = (g.rOut / f.rOut) ^ (Module.finrank ℝ E + 1) *
      ‖fderiv ℝ (g.normed μ) ((g.rOut / f.rOut) • x)‖ := by
  set s := g.rOut / f.rOut
  have hs : 0 < s := div_pos g.rOut_pos f.rOut_pos
  have hfun : f.normed μ = fun y ↦ s ^ Module.finrank ℝ E * g.normed μ (s • y) :=
    funext (ContDiffBump.normed_eq_of_div_eq f g h)
  have hd : HasFDerivAt (fun y ↦ s ^ Module.finrank ℝ E * g.normed μ (s • y))
      ((s ^ Module.finrank ℝ E) • ((fderiv ℝ (g.normed μ) (s • x)).comp
        (s • ContinuousLinearMap.id ℝ E))) x :=
    (((g.contDiff_normed (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul s)).const_mul _
  rw [hfun, hd.fderiv, norm_smul, ContinuousLinearMap.comp_smul, norm_smul,
    ContinuousLinearMap.comp_id, Real.norm_of_nonneg (pow_pos hs _).le,
    Real.norm_of_nonneg hs.le, pow_succ]
  ring

/-- **Explicit bound for a normed bump function**: `f.normed μ x ≤ K ^ d / μ(B₁) · rOut^{-d}` if
`rOut ≤ K rIn`, `d = finrank ℝ E`, `B₁ = closedBall 0 1`. -/
theorem _root_.ContDiffBump.normed_le_div_rOut_pow (f : ContDiffBump (0 : E)) {K : ℝ}
    (hK : f.rOut ≤ K * f.rIn) (x : E) :
    f.normed μ x ≤ K ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1) /
      f.rOut ^ Module.finrank ℝ E := by
  refine (f.normed_le_div_measure_closedBall_rOut μ K hK x).trans (le_of_eq ?_)
  rw [Measure.addHaar_real_closedBall' μ _ f.rOut_pos.le, div_div, mul_comm]

omit [μ.IsAddHaarMeasure] in
/-- The derivative of a normed bump function vanishes outside `closedBall 0 rOut`. -/
theorem _root_.ContDiffBump.fderiv_normed_eq_zero [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (f : ContDiffBump (0 : E)) {z : E}
    (hz : f.rOut < ‖z‖) : fderiv ℝ (f.normed μ) z = 0 := by
  by_contra hne
  have := (support_fderiv_subset ℝ (f := f.normed μ)) hne
  rw [f.tsupport_normed_eq, mem_closedBall, dist_zero_right] at this
  linarith

variable (μ) in
/-- **Explicit derivative bound for normed bump functions of a fixed ratio**: for every `R` there
is `M ≥ 0` with `‖D (f.normed μ)‖ ≤ M rOut^{-d-1}` for all bump functions with `rOut = R rIn`. -/
theorem exists_norm_fderiv_normed_le (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ f : ContDiffBump (0 : E), f.rOut = R * f.rIn → ∀ x,
      ‖fderiv ℝ (f.normed μ) x‖ ≤ M / f.rOut ^ (Module.finrank ℝ E + 1) := by
  rcases le_or_gt R 1 with hR | hR
  · refine ⟨0, le_rfl, fun f hf ↦ ?_⟩
    have := f.rIn_lt_rOut
    nlinarith [f.rIn_pos]
  have hR0 : 0 < R := zero_lt_one.trans hR
  let g : ContDiffBump (0 : E) :=
    ⟨1 / R, 1, by positivity, by rw [div_lt_one hR0]; exact hR⟩
  obtain ⟨C, hC⟩ := ((g.contDiff_normed (μ := μ) (n := 1)).continuous_fderiv one_ne_zero)
    |>.bounded_above_of_compact_support (g.hasCompactSupport_normed.fderiv ℝ)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun f hf x ↦ ?_⟩
  have hdiv : f.rOut / f.rIn = g.rOut / g.rIn := by
    rw [hf, mul_div_assoc, div_self f.rIn_pos.ne']
    simp [g]
  rw [f.norm_fderiv_normed_eq_of_div_eq g hdiv]
  have hg1 : g.rOut = 1 := rfl
  rw [hg1, div_pow, one_pow, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (hC _) (pow_pos f.rOut_pos _).le

end Bump

/-! ### The box kernel -/

section Box

variable (E) in
/-- The **box kernel** `K ε^{-d} 1_{‖z‖ ≤ ε}`, `d = finrank ℝ E`, with values in `ℝ≥0∞`. -/
def boxKernel (K ε : ℝ) : E → ℝ≥0∞ :=
  (closedBall 0 ε).indicator fun _ ↦ ENNReal.ofReal (K / ε ^ Module.finrank ℝ E)

variable {K ε : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `‖z‖ ≤ ε`, then `boxKernel E K ε z` equals the nonnegative extended-real value of `K / ε ^
Module.finrank ℝ E`. -/
theorem boxKernel_of_norm_le {z : E} (hz : ‖z‖ ≤ ε) :
    boxKernel E K ε z = ENNReal.ofReal (K / ε ^ Module.finrank ℝ E) := by
  rw [boxKernel, indicator_of_mem (by simpa using hz)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The box kernel vanishes outside the closed ball of radius `ε`. -/
theorem boxKernel_of_lt_norm {z : E} (hz : ε < ‖z‖) : boxKernel E K ε z = 0 := by
  rw [boxKernel, indicator_of_notMem (by simpa using hz)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- `boxKernel E K ε` is measurable. -/
theorem measurable_boxKernel [OpensMeasurableSpace E] (K ε : ℝ) :
    Measurable (boxKernel E K ε) :=
  measurable_const.indicator isClosed_closedBall.measurableSet

variable (μ) in
/-- The mass `K |B₁|` of the box kernel does not depend on `ε`. -/
theorem lintegral_boxKernel (hK : 0 ≤ K) (hε : 0 < ε) :
    ∫⁻ z, boxKernel E K ε z ∂μ = ENNReal.ofReal K * μ (ball (0 : E) 1) := by
  rw [boxKernel, lintegral_indicator_const isClosed_closedBall.measurableSet,
    Measure.addHaar_closedBall _ _ hε.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (pow_pos hε _).ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Domination by the box kernel**: a function vanishing outside `closedBall 0 ε` and bounded
by `K ε^{-d}` is dominated by `boxKernel E K ε`. -/
theorem enorm_le_boxKernel {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : ∀ z, ε < ‖z‖ → g z = 0) (hb : ∀ z, ‖g z‖ ≤ K / ε ^ Module.finrank ℝ E) (z : E) :
    ‖g z‖ₑ ≤ boxKernel E K ε z := by
  rcases le_or_gt ‖z‖ ε with hz | hz
  · rw [boxKernel_of_norm_le hz, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb z)
  · simp [hg z hz]

/-- **Young's inequality for the box kernel**: if `‖F x‖ ≤ ∫ boxKernel E K ε (x - y) ‖g y‖ dμ(y)`
for a.e. `x`, then `‖F‖_p ≤ K |B₁| ‖g‖_p`, `1 ≤ p ≤ ∞`, uniformly in `ε`. -/
theorem eLpNorm_le_of_enorm_le_boxKernel {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p) (hK : 0 ≤ K) (hε : 0 < ε) {F : E → G}
    (hF : AEStronglyMeasurable F μ) {g : E → H} (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ ∫⁻ y, boxKernel E K ε (x - y) * ‖g y‖ₑ ∂μ) :
    eLpNorm F p μ ≤ ENNReal.ofReal K * μ (ball (0 : E) 1) * eLpNorm g p μ := by
  rw [← lintegral_boxKernel μ hK hε]
  exact eLpNorm_le_lintegral_mul_of_enorm_le hp hF (measurable_boxKernel K ε).aemeasurable hg h

end Box

/-! ### Box-kernel domination of mollifiers -/

section BoxBump

/-- **A normed bump function is dominated by a box kernel**: if `rOut ≤ K rIn`, then
`f.normed μ ≤ boxKernel E (K ^ d / μ(B₁)) rOut`. -/
theorem _root_.ContDiffBump.enorm_normed_le_boxKernel (f : ContDiffBump (0 : E)) {K : ℝ}
    (hK : f.rOut ≤ K * f.rIn) (z : E) :
    ‖f.normed μ z‖ₑ ≤
      boxKernel E (K ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1)) f.rOut z := by
  refine enorm_le_boxKernel (fun z hz ↦ ?_) (fun z ↦ ?_) z
  · exact notMem_support.mp fun h ↦ by
      rw [f.support_normed_eq, mem_ball, dist_zero_right] at h
      linarith
  · rw [Real.norm_of_nonneg (f.nonneg_normed z)]
    exact f.normed_le_div_rOut_pow hK z

variable (μ) in
/-- **The derivative of a normed bump function is dominated by a box kernel**: for every `R`
there is `M ≥ 0` with `rOut ‖D (f.normed μ)‖ ≤ boxKernel E M rOut` for all bump functions with
`rOut = R rIn`. -/
theorem exists_enorm_smul_fderiv_normed_le_boxKernel (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ f : ContDiffBump (0 : E), f.rOut = R * f.rIn → ∀ z,
      ‖f.rOut • fderiv ℝ (f.normed μ) z‖ₑ ≤ boxKernel E M f.rOut z := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_normed_le μ (E := E) R
  refine ⟨M, hM0, fun f hf z ↦ enorm_le_boxKernel
    (g := fun z ↦ f.rOut • fderiv ℝ (f.normed μ) z) (fun z hz ↦ ?_) (fun z ↦ ?_) z⟩
  · rw [f.fderiv_normed_eq_zero hz, smul_zero]
  · rw [norm_smul, Real.norm_of_nonneg f.rOut_pos.le]
    have h1 := hM f hf z
    have h2 : 0 < f.rOut ^ Module.finrank ℝ E := pow_pos f.rOut_pos _
    calc f.rOut * ‖fderiv ℝ (f.normed μ) z‖
        ≤ f.rOut * (M / f.rOut ^ (Module.finrank ℝ E + 1)) :=
          mul_le_mul_of_nonneg_left h1 f.rOut_pos.le
      _ = M / f.rOut ^ Module.finrank ℝ E := by
          rw [pow_succ]
          field_simp [f.rOut_pos.ne']

end BoxBump

/-! ### The mollifiers of radius `ε` -/

section OfRadius

/-- **Value bound for the mollifier of radius `ε`**: `(bumpOfRadius E ε).normed μ ≤
2^d / μ(B₁) · ε^{-d}` for `ε > 0`, `d = finrank ℝ E`, `B₁ = closedBall 0 1`. -/
theorem bumpOfRadius_normed_le {ε : ℝ} (hε : 0 < ε) (x : E) :
    (bumpOfRadius E ε).normed μ x ≤
      2 ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1) / ε ^ Module.finrank ℝ E := by
  refine ((bumpOfRadius E ε).normed_le_div_rOut_pow (bumpOfRadius_rOut_eq_two_mul_rIn ε).le
    x).trans_eq ?_
  rw [bumpOfRadius_rOut hε]

variable (μ) in
/-- **Uniform derivative bound for the mollifiers of radius `ε`**: there is `M ≥ 0` with
`‖D (bumpOfRadius E ε).normed μ‖ ≤ M ε^{-d-1}` for all `ε > 0`. -/
theorem exists_norm_fderiv_bumpOfRadius_normed_le :
    ∃ M, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ x : E,
      ‖fderiv ℝ ((bumpOfRadius E ε).normed μ) x‖ ≤ M / ε ^ (Module.finrank ℝ E + 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_normed_le μ (E := E) 2
  refine ⟨M, hM0, fun ε hε x ↦ (hM _ (bumpOfRadius_rOut_eq_two_mul_rIn ε) x).trans_eq ?_⟩
  rw [bumpOfRadius_rOut hε]

/-- **Scaling of the mollifiers of radius `ε`**: `ρ_ε z = ε^{-d} ρ_1 (ε⁻¹ z)` for `ε > 0`, where
`ρ_ε = (bumpOfRadius E ε).normed μ` and `d = finrank ℝ E`. -/
theorem bumpOfRadius_normed_eq {ε : ℝ} (hε : 0 < ε) (z : E) :
    (bumpOfRadius E ε).normed μ z =
      (ε ^ Module.finrank ℝ E)⁻¹ * (bumpOfRadius E 1).normed μ (ε⁻¹ • z) := by
  have h := (bumpOfRadius E ε).normed_eq_of_div_eq (μ := μ) (bumpOfRadius E 1) (by
    rw [bumpOfRadius_rOut_eq_two_mul_rIn ε, bumpOfRadius_rOut_eq_two_mul_rIn 1,
      mul_div_cancel_right₀ _ (bumpOfRadius E ε).rIn_pos.ne',
      mul_div_cancel_right₀ _ (bumpOfRadius E 1).rIn_pos.ne']) z
  rwa [bumpOfRadius_rOut hε, bumpOfRadius_rOut one_pos, one_div, inv_pow] at h

end OfRadius

end PDEResLib

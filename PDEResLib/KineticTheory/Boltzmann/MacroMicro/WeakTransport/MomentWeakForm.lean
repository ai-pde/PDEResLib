import PDEResLib.KineticTheory.Boltzmann.MacroMicro.WeakTransport.TensorTest

/-! # Weak transport on a fixed velocity moment -/

open MeasureTheory
open scoped ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A spacetime test times a fixed Schwartz velocity profile, with coordinates
ordered as time followed by phase. -/
def schwartzMomentTest (η : 𝓢(ℝ × X, ℝ)) (ψ : 𝓢(Y, ℝ)) : 𝓢(ℝ × (X × Y), ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.prodAssoc ℝ ℝ X Y).symm
    (schwartzTensor η ψ)

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- The test function for a moment is the product `η (t, x) ψ v`. -/
@[simp] theorem schwartzMomentTest_apply (η : 𝓢(ℝ × X, ℝ)) (ψ : 𝓢(Y, ℝ))
    (t : ℝ) (x : X) (v : Y) : schwartzMomentTest η ψ (t, (x, v)) = η (t, x) * ψ v := rfl

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- A spacetime derivative leaves the velocity factor of the test intact. -/
theorem fderiv_schwartzMomentTest_spacetime (η : 𝓢(ℝ × X, ℝ)) (ψ : 𝓢(Y, ℝ))
    (t : ℝ) (x : X) (v : Y) (a : ℝ) (b : X) :
    fderiv ℝ (schwartzMomentTest η ψ) (t, (x, v)) (a, (b, 0)) =
      fderiv ℝ η (t, x) (a, b) * ψ v := by
  let e := (ContinuousLinearEquiv.prodAssoc ℝ ℝ X Y).symm
  have h := ((schwartzTensor η ψ).differentiable (e (t, (x, v)))).hasFDerivAt.comp
    (t, (x, v)) (e.toContinuousLinearMap.hasFDerivAt (x := (t, (x, v))))
  change fderiv ℝ ((schwartzTensor η ψ : (ℝ × X) × Y → ℝ) ∘ e)
    (t, (x, v)) (a, (b, 0)) = _
  rw [h.fderiv]
  change fderiv ℝ (schwartzTensor η ψ) ((t, x), v) ((a, b), 0) = _
  rw [fderiv_schwartzTensor, map_zero, mul_zero, add_zero]

/-- The ordinary velocity moment of a phase function. -/
def velocityMoment (ν : Measure Y) (f : X × Y → ℝ) (ψ : Y → ℝ) (x : X) : ℝ :=
  ∫ v, f (x, v) * ψ v ∂ν

variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X] [BorelSpace X]
  [NormedSpace ℝ Y] [BorelSpace Y] in
/-- Fubini moves a spatial test factor outside the velocity moment. -/
theorem integral_mul_velocityMoment (f : X × Y → ℝ) (a : X → ℝ) (ψ : Y → ℝ)
    (h : Integrable (fun z ↦ f z * (a z.1 * ψ z.2)) (μ.prod ν)) :
    (∫ z, f z * (a z.1 * ψ z.2) ∂μ.prod ν) = ∫ x, a x * velocityMoment ν f ψ x ∂μ := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp_rw [show ∀ v, f (x, v) * (a x * ψ v) = a x * (f (x, v) * ψ v) by intro v; ring]
    exact integral_const_mul _ _

end KineticTheory.Boltzmann

import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Moments.PolynomialBasis

/-! # Expansion of the macroscopic transport polynomial -/

open MeasureTheory PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann

/-- In the polynomial convention of (6.1), a macroscopic field
has scalar coefficients for the constant and energy modes and three
coefficients for the linear velocity modes. -/
structure MacroCoefficients where
  /-- Coefficient of the constant velocity polynomial. -/
  density : ℝ
  /-- Coefficients of the linear velocity polynomials. -/
  momentum : Fin 3 → ℝ
  /-- Coefficient of the squared velocity norm. -/
  energy : ℝ

/-- The polynomial part of a macroscopic perturbation. -/
def MacroCoefficients.polynomial (a : MacroCoefficients) (v : Vel 3) : ℝ :=
  a.density + ∑ j, a.momentum j * v j + a.energy * ‖v‖ ^ 2

/-- The macroscopic perturbation obtained by attaching the Maxwellian factor. -/
def MacroCoefficients.field (a : MacroCoefficients) (v : Vel 3) : ℝ :=
  a.polynomial v * stdMaxwellian 3 v ^ (1 / 2 : ℝ)

/-- Scale the polynomial coefficients by the derivative of a scalar test. -/
def MacroCoefficients.scale (r : ℝ) (a : MacroCoefficients) : MacroCoefficients :=
  ⟨r * a.density, fun j ↦ r * a.momentum j, r * a.energy⟩

/-- Scaling the coefficients scales the macroscopic field. -/
@[simp] theorem MacroCoefficients.scale_field (r : ℝ) (a : MacroCoefficients) (v : Vel 3) :
    (a.scale r).field v = r * a.field v := by
  simp only [scale, field, polynomial, mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Coefficients of the orthogonal velocity projection in the polynomial
basis consisting of the constant, coordinates and squared velocity norm. -/
def MacroCoefficients.ofVelocity (f : Vel 3 → ℝ) : MacroCoefficients :=
  let m (i : HydroIdx 3) := ∫ v, f v * macroBasis 0 1 i v
  let c := m .energy / Real.sqrt 6
  ⟨m .mass - 3 * c, fun j ↦ m (.mom j), c⟩

/-- Expanding the normalized hydrodynamic modes gives the polynomial
convention used in the macroscopic transport system. -/
theorem macroProj_eq_coefficients_field (f : Vel 3 → ℝ) (v : Vel 3) :
    macroProj 0 1 f v = (MacroCoefficients.ofVelocity f).field v := by
  rw [macroProj, HydroIdx.sum_eq]
  simp only [MacroCoefficients.ofVelocity, MacroCoefficients.field, MacroCoefficients.polynomial]
  have hm : maxwellian (d := 3) 1 0 1 v = stdMaxwellian 3 v := rfl
  have hMass : macroBasis (0 : Vel 3) 1 .mass v = stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
    simp [macroBasis, hydroPoly, hm, Real.sqrt_eq_rpow]
  have hMom (j : Fin 3) : macroBasis (0 : Vel 3) 1 (.mom j) v =
      v j * stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
    simp [macroBasis, hydroPoly, hm, Real.sqrt_eq_rpow]
  have hEnergy : macroBasis (0 : Vel 3) 1 .energy v =
      (‖v‖ ^ 2 - 3) / Real.sqrt 6 * stdMaxwellian 3 v ^ (1 / 2 : ℝ) := by
    simp [macroBasis, hydroPoly, hm, Real.sqrt_eq_rpow]
    norm_num
  simp_rw [hMass, hMom, hEnergy]
  simp only [add_mul, Finset.sum_mul, ← mul_assoc]
  ring

/-- The thirteen coefficients of the transport of a macroscopic
perturbation. The inputs are the time and spatial derivatives
of the macroscopic fields. -/
def macroTransportMomentCoefficients (dt : MacroCoefficients) (dx : Fin 3 → MacroCoefficients) :
    MacroMomentIdx → ℝ
  | .inl i => (dx i).energy
  | .inr (.inl i) => dt.energy + (dx i).momentum i
  | .inr (.inr (.inl i)) => (dx i).momentum (i + 1) + (dx (i + 1)).momentum i
  | .inr (.inr (.inr (.inl i))) => dt.momentum i + (dx i).density
  | .inr (.inr (.inr (.inr ()))) => dt.density

/-- The squared norm in three coordinates. -/
private theorem vel_norm_sq_fin3 (v : Vel 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- AMUXY JFA 2012 (6.3) uses exactly these thirteen coefficients:
the transport of a macroscopic field lies in their Gaussian span. -/
theorem macroTransport_field_eq_sum (dt : MacroCoefficients) (dx : Fin 3 → MacroCoefficients)
    (v : Vel 3) :
    dt.field v + ∑ j, v j * (dx j).field v =
      ∑ i, macroTransportMomentCoefficients dt dx i * macroMomentSchwartz i v := by
  simp only [MacroCoefficients.field, macroMomentSchwartz_apply, ← mul_assoc,
    ← Finset.sum_mul, macroMomentPolynomial, macroTransportMomentCoefficients,
    MacroCoefficients.polynomial, Fintype.sum_sum_type, Fintype.sum_unique, mul_one]
  rw [← add_mul]
  congr 1
  simp only [vel_norm_sq_fin3, Fin.sum_univ_three,
    show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
    show (2 : Fin 3) + 1 = 0 by rfl]
  ring

end KineticTheory.Boltzmann

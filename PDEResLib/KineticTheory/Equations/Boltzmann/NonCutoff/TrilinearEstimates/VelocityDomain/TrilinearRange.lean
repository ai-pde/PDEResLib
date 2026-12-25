import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.PowerLaw

/-! # Kernel hypotheses for AMUXY JFA (2012) -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- The strict lower bound in Theorem 1.2, expressed using the combined exponent. -/
theorem trilinear_range_iff {s γ : ℝ} :
    max (-3) (-3 / 2 - 2 * s) < γ ↔ -3 < γ ∧ -(3 / 2 : ℝ) < γ + 2 * s := by
  rw [max_lt_iff]
  constructor <;> rintro ⟨hγ, h⟩ <;> exact ⟨hγ, by linarith⟩

end KineticTheory.Boltzmann.AMUXY.JFA

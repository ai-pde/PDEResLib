import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.PowerLaw
/-! # Hard-potential parameters for AMUXY, Anal. Appl. (2011) -/
namespace KineticTheory.Boltzmann.AMUXY.AA
open NonCutoff
/-- The strict hard-potential hypothesis of Theorem 1.1. The angular and
kinetic hypotheses of (1.2) use the shared `IsPowerLawNonCutoff` bundle. -/
def HardPotential (s γ : ℝ) : Prop := 0 < γ + 2 * s
/-- The combined hard-potential exponent gives a positive velocity norm weight. -/
theorem HardPotential.weight_pos {s γ : ℝ} (h : HardPotential s γ) : 0 < s + γ / 2 := by
  linarith [show 0 < γ + 2 * s from h]
/-- Hard potentials are within the range of the shared trilinear estimate. -/
theorem HardPotential.trilinear_range {K : CollisionKernel 3} {s γ : ℝ}
    (h : HardPotential s γ) (hK : IsPowerLawNonCutoff K s γ) :
    max (-3) (-3 / 2 - 2 * s) < γ :=
  max_lt_iff.mpr ⟨hK.neg_three_lt_gamma, by linarith [show 0 < γ + 2 * s from h]⟩
end KineticTheory.Boltzmann.AMUXY.AA

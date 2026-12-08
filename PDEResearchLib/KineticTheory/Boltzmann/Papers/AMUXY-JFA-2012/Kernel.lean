import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.PowerLaw
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy

/-! # Kernel hypotheses for AMUXY JFA (2012) -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- The soft-potential range used in Theorems 1.3–1.5. -/
def SoftPotential (s γ : ℝ) : Prop := γ + 2 * s ≤ 0

/-- The parameter range of the global existence theorems within the soft range. -/
def AdmissibleSoft (s γ : ℝ) : Prop :=
  SoftPotential s γ ∧ max (-3) (-3 / 2 - 2 * s) < γ

end KineticTheory.Boltzmann.AMUXY.JFA

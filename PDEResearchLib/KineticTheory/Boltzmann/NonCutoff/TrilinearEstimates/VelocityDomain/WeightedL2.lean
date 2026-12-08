import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Density
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-! # Velocity-weighted square integrability -/

open MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Velocity `L²` with multiplier `⟨v⟩^p`, in particular `p = s + γ / 2`. -/
abbrev WeightedVelocityL2 (p : ℝ) :=
  Lp ℝ 2 ((ContinuousWeight.bracketRpow (Vel 3) (2 * p)).measure volume)

end KineticTheory.Boltzmann.AMUXY.JFA

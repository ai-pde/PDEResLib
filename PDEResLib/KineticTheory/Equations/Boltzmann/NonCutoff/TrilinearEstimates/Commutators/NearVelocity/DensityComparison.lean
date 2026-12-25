import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity

/-! # AMUXY JFA 2012 local commutator terms controlled absolutely -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

/-- Angular truncation decreases the local partner-first density. -/
theorem localDensity_truncation_le (K : CollisionKernel 3) (ε γ : ℝ)
    (x : V × V × S) : localDensity (K.angularTruncation ε) γ x ≤ localDensity K γ x := by
  unfold localDensity
  split_ifs with hx
  · exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (K.angularTruncation_ang_le ε _) (Real.rpow_nonneg hx.1.le _))
  · exact le_rfl

end KineticTheory.Boltzmann.AMUXY.JFA

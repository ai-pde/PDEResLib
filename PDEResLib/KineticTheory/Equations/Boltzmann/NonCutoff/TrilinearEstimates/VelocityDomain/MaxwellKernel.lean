import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange

/-! # The Maxwell-molecule background estimate on its velocity form domain -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal FourierTransform SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3

/-- A Maxwell kinetic factor with the same angular profile as the input kernel. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.regularized_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    IsPowerLawNonCutoff (K.regularizedPower 0) s 0 :=
  ⟨hK.s_pos, hK.s_lt_one, by norm_num, hK.forward_supported, hK.measurable_angular,
    hK.angular_mass_finite, fun r _ => by simp [CollisionKernel.regularizedPower],
    hK.grazing_asymptotic⟩

end KineticTheory.Boltzmann.AMUXY.JFA

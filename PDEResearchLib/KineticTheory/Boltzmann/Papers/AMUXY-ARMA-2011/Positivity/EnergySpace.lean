import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.LayerInstance
import PDEResearchLib.KineticTheory.WeakSolutions.DampedEnergy
import PDEResearchLib.KineticTheory.WeakSolutions.Weights

/-! # The plain Boltzmann collision graph for the shared kinetic energy identity -/

open MeasureTheory PDEResLib Set
open scoped ContDiff Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

/-- Use the AA compact core and the JFA spatial translations and velocity cutoffs. -/
def collisionTransportEnergySpace {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) : TransportEnergySpace 3 (PlainCollisionGraph K) where
  toL2 := plainFieldL2 K
  injective_toL2 := plainFieldL2_injective K
  ofTest := hK.smoothGraphLinear 0 0 0
  toL2_ofTest_ae φ := by
    rw [plainFieldL2_representative]
    exact (hK.smoothGraphLinear_spec 0 0 0 φ).1
  denseRange_ofTest := AA.denseRange_plainCollisionCore hK
  translate := plainPositionShift K
  toL2_translate_ae h u := by
    rw [plainFieldL2_plainPositionShift]
    exact Lp.coeFn_compMeasurePreserving _ (shiftPosition_measurePreserving volume h)
  continuous_translate := continuous_plainPositionShift
  cutoff n v := velocityCutoff n (0, v)
  contDiff_cutoff n := (contDiff_velocityCutoff n).comp (contDiff_const.prodMk contDiff_id)
  hasCompactSupport_cutoff n := by
    obtain ⟨S, hS, h⟩ := velocityCutoff_eq_zero_of_notMem n
    exact HasCompactSupport.intro hS fun v hv => h (0, v) hv
  exists_abs_cutoff_le := by
    obtain ⟨A, -, hA, -⟩ := exists_velocityCutoff_bounds
    exact ⟨A, fun n v => hA n (0, v)⟩
  tendsto_cutoff v := tendsto_velocityCutoff (0, v)
  cutoffOp := plainVelocityCutoff hK
  toL2_cutoffOp_ae n u := by
    rw [plainFieldL2_plainVelocityCutoff]
    exact phaseVelocityCutoffL2_apply_ae n _
  tendsto_cutoffOp := tendsto_plainVelocityCutoff hK

end KineticTheory.Boltzmann.AMUXY.ARMA

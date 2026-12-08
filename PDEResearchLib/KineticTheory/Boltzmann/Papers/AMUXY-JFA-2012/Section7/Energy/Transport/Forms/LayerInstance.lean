import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.TransportDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.VelocityMultiplier
import PDEResearchLib.KineticTheory.WeakSolutions.EnergyIdentity

/-! # The plain collision graph as a transport energy space

Validation of the kinetic weak-solution layer `KineticTheory/WeakSolutions/`: in the soft range,
the order-zero collision graph `B⁰` is a `TransportEnergySpace`, and the component energy identity
of `ComponentEnergy.lean` follows from `TransportEnergySpace.IsWeakSolution.ae_energy_eq`.

## Main definitions and results

* `plainTransportEnergySpace`: `B⁰ ↪ L²(ℝ³ × ℝ³)` with the compact smooth core, the position
  translations of `SpatialTranslation.lean` and the velocity cutoffs of `VelocityMultiplier.lean`.
* `componentEnergy_eq_of_transportEnergySpace`: the statement of `componentEnergy_eq`.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "X" => smoothCollisionCore
local notation "W" => PlainCollisionGraph
local notation "H" => PhaseL2 3 3
local notation "J" => plainFieldL2

/-- In the soft range, the plain collision graph is an energy space for free transport. -/
def plainTransportEnergySpace {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hsoft : SoftPotential s γ) : TransportEnergySpace 3 (W K) where
  toL2 := J K
  injective_toL2 := plainFieldL2_injective K
  ofTest := hK.smoothGraphLinear 0 0 0
  toL2_ofTest_ae φ := by
    rw [plainFieldL2_representative]
    exact (hK.smoothGraphLinear_spec 0 0 0 φ).1
  denseRange_ofTest := hK.denseRange_smoothGraphLinear hsoft 0 le_rfl 0
  translate := plainPositionShift K
  toL2_translate_ae h w := by
    rw [plainFieldL2_plainPositionShift]
    exact Lp.coeFn_compMeasurePreserving _ (shiftPosition_measurePreserving volume h)
  continuous_translate := continuous_plainPositionShift
  cutoff n v := velocityCutoff n (0, v)
  contDiff_cutoff n := (contDiff_velocityCutoff n).comp (contDiff_const.prodMk contDiff_id)
  hasCompactSupport_cutoff n := by
    obtain ⟨S, hS, h⟩ := velocityCutoff_eq_zero_of_notMem n
    exact HasCompactSupport.intro hS fun v hv => h (0, v) hv
  exists_abs_cutoff_le := by
    obtain ⟨A₀, -, hA, -⟩ := exists_velocityCutoff_bounds
    exact ⟨A₀, fun n v => hA n (0, v)⟩
  tendsto_cutoff v := tendsto_velocityCutoff (0, v)
  cutoffOp := plainVelocityCutoff hK
  toL2_cutoffOp_ae n w := by
    rw [plainFieldL2_plainVelocityCutoff]
    exact phaseVelocityCutoffL2_apply_ae n _
  tendsto_cutoffOp := tendsto_plainVelocityCutoff hK

/-- The JFA transport of a compact test is the layer's free transport. -/
private theorem phaseTransportCore_eq_transportDeriv (φ : X) :
    (phaseTransportCore φ : Phase → ℝ) = transportDeriv φ.1 := by
  funext z
  rw [phaseTransportCore_apply, transportDeriv, fderiv_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg (z.2 i * ·) ?_
  let L : V →L[ℝ] Phase := (ContinuousLinearMap.id ℝ V).prod 0
  have hL : HasFDerivAt (fun x : V => (x, z.2)) L z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hd := ((φ.property.1.differentiable (by simp) z).hasFDerivAt.comp z.1 hL)
  change HasFDerivAt (fun x => φ.val (x, z.2)) _ z.1 at hd
  rw [hd.fderiv]
  have h := fderiv_smoothPhaseDerivatives φ.property.1 0 (.inl i) z
  rw [smoothPhaseDerivatives_zero, zero_add] at h
  exact h.symm

/-- **Component energy identity** (the statement of `componentEnergy_eq`), obtained from the
energy identity of the kinetic weak-solution layer. -/
theorem componentEnergy_eq_of_transportEnergySpace {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) (hT : 0 < T) (u₀ : H)
    {u : ℝ → W K} {F : ℝ → StrongDual ℝ (W K)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪J K (u t), J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪J K (u t), J K (L (phaseTransportCore φ))⟫) * η t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (u t)‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∫ τ in 0..t, F τ (u τ) := by
  let E := plainTransportEnergySpace hK hsoft
  have hJL (φ : X) : J K (hK.smoothGraphLinear 0 0 0 φ) = phaseTestL2 φ := E.toL2_ofTest φ
  refine TransportEnergySpace.IsWeakSolution.ae_energy_eq E (fun φ η hη hηc hτ => ?_) hT hu hF
  obtain ⟨τ, hτT, hτ0⟩ := hτ
  have e := hEq φ η hη fun t ht => hτ0 t (hτT.le.trans ht)
  have hTr : phaseTransportCore φ = phaseTestTransport φ :=
    Subtype.ext (phaseTransportCore_eq_transportDeriv φ)
  dsimp only at e
  rw [hJL φ, hTr, hJL (phaseTestTransport φ)] at e
  simp only [inner_phaseTestL2, phaseTestTransport_apply] at e
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  exact e

end KineticTheory.Boltzmann.AMUXY.JFA

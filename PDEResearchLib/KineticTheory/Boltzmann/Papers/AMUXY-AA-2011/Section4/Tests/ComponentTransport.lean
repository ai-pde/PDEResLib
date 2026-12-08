import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings
/-! # Free transport in the differentiated fixed-weight equation -/
open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "H" => FixedEnergy
local notation "Ix" => PhaseDerivativeIndex
local notation "J" => plainFieldL2
local notation "A" => PhaseMultiIndex 3 3
local notation "eₓ" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
local notation "eᵥ" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
/-- For a constant weight, exchanging one velocity derivative for a spatial derivative preserves
the weight. This bilinear form is the commutator in AA §4.2. -/
def fixedTransportCommutator {K : CollisionKernel 3} {n : ℕ} {r : ℝ}
    (a : Ix (derivativeOrders n n)) : W K n r →L[ℝ] P K →L[ℝ] ℝ :=
  let B := ContinuousLinearMap.precompR (P K) (innerSL ℝ) |>.flip (J K)
  ∑ i : Fin 3, (a.val (.inr i) : ℝ) •
    B.comp ((J K).comp (PhaseDissipationSpace.plainComponentCLM (transportComponentIndex a i)))
/-- Weighted derivatives are tested by applying the formal adjoint derivative to the compact
phase test. It suffices to pair in ordinary phase (L^2). -/
theorem fixedComponentPairing_eq {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (u : H n r) (a : Ix (derivativeOrders n n)) (φ : X) :
    ⟪u.components a, (compactCoreSchwartz φ).toLp 2 volume⟫ =
      (-1 : ℝ) ^ (∑ i, a.val i) * ∫ z, u.representative z *
        (weightedDerivativePhysicalCore a r φ : Phase → ℝ) z :=
  inner_phaseComponent_eq_integral (fun _ _ => hr) u a (compactCoreSchwartz φ)
/-- Testing the fixed-weight component against free transport leaves precisely the commutator
from `[∂v, v · ∇x]`. -/
theorem fixedComponentTransport_eq {K : CollisionKernel 3} {s γ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hr : 0 ≤ r) (a : Ix (derivativeOrders n n))
    (u : W K n r) (φ : X) :
    let ψ := weightedDerivativePhysicalCore a r φ
    (-1 : ℝ) ^ (∑ i, a.val i) *
        (∫ z, u.toEnergy.representative z * (phaseTransportCore ψ : Phase → ℝ) z) =
      ⟪u.toEnergy.components a, J K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore φ))⟫ -
        fixedTransportCommutator a u (hK.smoothGraphLinear 0 0 0 φ) := by
  intro ψ
  let c := (-1 : ℝ) ^ (∑ j, a.val j)
  let f := u.toEnergy.representative
  let h := smoothCollisionCoreWeight r φ
  let F (i : Fin 3) : X := smoothCollisionCoreDerivative (a.val - eᵥ i + eₓ i) h
  let R := fixedToPlain (n := n) hK hr
  have hL : MemLp (R u).toEnergy.representative 2 volume := by
    rw [← plainCollisionGraph_component_eq (R u) plainZeroIndex]
    exact Lp.memLp _
  have hf : MemLp f 2 volume := hL.ae_eq (fixedToPlain_representative hK hr u)
  have hI (g : X) : Integrable (fun z => f z * g.val z) volume :=
    hf.integrable_mul ((compactCoreSchwartz g).memLp 2 volume)
  have hC : fixedTransportCommutator a u (hK.smoothGraphLinear 0 0 0 φ) =
      c * ∑ i : Fin 3, (a.val (.inr i) : ℝ) * ∫ z, f z * (F i).val z := by
    simp only [fixedTransportCommutator, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.precompR_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a.val (.inr i) = 0
    · simp [hi]
    let b := transportComponentIndex a i
    change (a.val (.inr i) : ℝ) * ⟪u.toEnergy.components b,
      J K (hK.smoothGraphLinear 0 0 0 φ)⟫ = _
    rw [plainFieldL2_smoothGraphLinear_zero hK φ, fixedComponentPairing_eq hr]
    have hb : weightedDerivativePhysicalCore b r φ = F i := by
      change smoothCollisionCoreDerivative b.val h = _
      rw [transportComponentIndex_val a i hi]
    rw [hb, show (∑ j, b.val j) = ∑ j, a.val j from transportComponentIndex_order a i]
    exact mul_left_comm _ _ _
  have hSplit : (∫ z, f z * (weightedDerivativePhysicalCore a r (phaseTransportCore φ)).val z) =
      (∫ z, f z * (phaseTransportCore ψ).val z) +
        ∑ i : Fin 3, (a.val (.inr i) : ℝ) * ∫ z, f z * (F i).val z := by
    let B (i : Fin 3) (z : Phase) := (a.val (.inr i) : ℝ) * (f z * (F i).val z)
    have hB (z : Phase) : f z * (weightedDerivativePhysicalCore a r (phaseTransportCore φ)).val z =
        f z * (phaseTransportCore ψ).val z + ∑ i, B i z := by
      rw [weightedDerivativePhysicalCore_transport, mul_add, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
      change f z * ((a.val (.inr i) : ℝ) * (F i).val z) = B i z
      exact mul_left_comm _ _ _
    have hBI (i : Fin 3) : Integrable (B i) volume := (hI (F i)).const_mul _
    simp_rw [hB]
    rw [integral_add (hI (phaseTransportCore ψ)) (integrable_finsetSum _ fun i _ => hBI i),
      integral_finsetSum _ fun i _ => hBI i]
    simp_rw [B, integral_const_mul]
  rw [plainFieldL2_smoothGraphLinear_zero hK (phaseTransportCore φ),
    fixedComponentPairing_eq hr, hSplit, hC]
  ring
end KineticTheory.Boltzmann.AMUXY.AA

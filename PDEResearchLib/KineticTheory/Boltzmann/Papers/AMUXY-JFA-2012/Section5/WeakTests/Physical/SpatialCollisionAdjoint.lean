import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLeibnizSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialLinearizedAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Spatial.CoreBound

/-!
# The spatial collision pairing against the differential test adjoint

In the spatial energy space the nonlinear term of the energy-space weak equation is
`∑_{|α|≤N} (∂^α_x Γ(f, g), ∂^α_x ψ)`. On smooth compactly supported fields, repeated integration by
parts in `x` turns it into `(Γ(f, g), A* ψ)` with `A* ψ = ∑_{|α|≤N} (−1)^{|α|} ∂^{2α}_x ψ`. The
spatial Leibniz rule for `Γ` (p. 975) and Pascal's rule from `SpatialLeibnizSum` drive the induction
on the derivative word.

## Main results

* `IsPowerLawNonCutoff.spatialEnergyCoreTerm_eq_coreAdjoint`: the spatial trilinear energy term is
  the undifferentiated collision pairing against the adjoint.
-/

open PDEResLib
open scoped ContDiff

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => smoothPhaseDerivatives

/-- Iterating classical phase derivatives adds the multi-indices. -/
private theorem AMUXY.JFA.derivatives_comp_word {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (l : List (Fin 3 ⊕ Fin 3)) (b : A) :
    D (D f b) (phaseWordIndex l) = D f (b + phaseWordIndex l) := by
  induction l with
  | nil => simp [phaseWordIndex]
  | cons i l ih =>
    rw [phaseWordIndex, add_comm (Pi.single i 1) (phaseWordIndex l),
      ← phaseDirectionalDerivative_coordinate_eq (contDiff_smoothPhaseDerivatives hf b),
      ih, phaseDirectionalDerivative_coordinate_eq hf, add_assoc]

/-- One step of the spatial integration by parts: moving one spatial derivative `∂_{xᵢ}` from the
test to the collision form produces the Leibniz sum with one more derivative on `f` or on `g`. -/
private theorem AMUXY.JFA.spatial_leibniz_test_step {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (i : Fin 3) (f g h : S) (a : A) :
    let e : A := Pi.single (Sum.inl i) 1
    let P := phaseBackgroundPairing K (maxwellianDerivative [])
    (-(∑ b ∈ Finset.Iic a, (phaseLeibnizCoefficient a b : ℝ) *
        P (D f b) (D g (a - b)) (D h e)) =
    ∑ b ∈ Finset.Iic (a + e), (phaseLeibnizCoefficient (a + e) b : ℝ) *
      P (D f b) (D g (a + e - b)) h) := by
  intro e P
  rw [← sum_phaseLeibnizCoefficient_add_single (fun b c => P (D f b) (D g c) h) a (Sum.inl i),
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_add, ← mul_neg]
  apply congrArg ((phaseLeibnizCoefficient a b : ℝ) * ·)
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hv : (v, (0 : Vel 3)) = phaseDirection (dx := 3) (dv := 3) (Sum.inl i) := by
    simp [v, phaseDirection, EuclideanSpace.basisFun_apply]
  have z := hK.phaseBackgroundPairing_spatial_lineDeriv [] v
    (contDiff_smoothPhaseDerivatives f.property.1 b)
    (contDiff_smoothPhaseDerivatives g.property.1 (a - b)) h.property.1
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 b)
    (hasCompactSupport_smoothPhaseDerivatives g.property.2 (a - b)) h.property.2
  have hd : phaseDirectionalDerivative (v, 0) h = D h e := by
    rw [hv]
    have h₀ := phaseDirectionalDerivative_coordinate_eq h.property.1 0 (Sum.inl i)
    simpa only [smoothPhaseDerivatives_zero, zero_add, e] using h₀
  rw [hd, hv, phaseDirectionalDerivative_coordinate_eq f.property.1,
    phaseDirectionalDerivative_coordinate_eq g.property.1] at z
  exact z

/-- Iterated version of `spatial_leibniz_test_step` for a purely spatial derivative word: the
Leibniz sum of `∂^α_x Γ(f, g)` tested against `ψ` equals `(−1)^{|α|} (Γ(f, g), ∂^α_x ψ)`. -/
private theorem AMUXY.JFA.spatial_leibniz_test_word {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (l : List (Fin 3 ⊕ Fin 3))
    (hl : ∀ j ∈ l, ∃ i : Fin 3, j = Sum.inl i) (f g h : S) :
    let a := phaseWordIndex l
    let P := phaseBackgroundPairing K (maxwellianDerivative [])
    (∑ b ∈ Finset.Iic a, (phaseLeibnizCoefficient a b : ℝ) * P (D f b) (D g (a - b)) h) =
      (-1 : ℝ) ^ l.length * P f g (D h a) := by
  induction l generalizing h with
  | nil =>
    have hz : Finset.Iic (0 : A) = {0} := Finset.Iic_bot
    simp [phaseWordIndex, hz, phaseLeibnizCoefficient]
  | cons j l ih =>
    obtain ⟨i, rfl⟩ := hl j List.mem_cons_self
    let e : A := Pi.single (Sum.inl i) 1
    let he := smoothCollisionCoreDerivative e h
    have hrec := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) he
    have hco : (he : Phase → ℝ) = D h e := rfl
    dsimp only at hrec
    rw [hco] at hrec
    simp only [phaseWordIndex, List.length_cons]
    rw [add_comm (Pi.single (Sum.inl i) 1), ← spatial_leibniz_test_step hK i f g h]
    rw [hrec, derivatives_comp_word h.property.1, add_comm e (phaseWordIndex l), pow_succ]
    ring

/-- The spatial trilinear energy term tests the undifferentiated
collision operator against the differential adjoint of the energy. -/
theorem NonCutoff.IsPowerLawNonCutoff.spatialEnergyCoreTerm_eq_coreAdjoint
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (N : ℕ) (f g h : S) :
    (∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h) =
      physicalPhaseCollision K f g
        (phaseEnergyTestAdjointCore (derivativeOrders N 0) (fun _ => 0) h)
      := by
  rw [hK.physicalPhaseCollision_phaseEnergyTestAdjointCore]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a.val
  have hWord := spatialWord_of_velocityOrder_zero l
    (hl.symm ▸ Nat.eq_zero_of_le_zero a.property.2)
  have hEq := spatial_leibniz_test_word hK l hWord f g (smoothCollisionCoreDerivative a.val h)
  have hlen : (∑ i, a.val i) = l.length := hl ▸ phaseOrder_wordIndex l
  have hw : phaseBracketMul 0 (D h a.val) = D h a.val := by
    funext z
    simp [phaseBracketMul]
  rw [spatialEnergyCoreTerm_apply, mul_zero, hw, hlen]
  have hco : (smoothCollisionCoreDerivative a.val h : Phase → ℝ) = D h a.val := rfl
  simpa only [hl, hco] using hEq

end KineticTheory.Boltzmann

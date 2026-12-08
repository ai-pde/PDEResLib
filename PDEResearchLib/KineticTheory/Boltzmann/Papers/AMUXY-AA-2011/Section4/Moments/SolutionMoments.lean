import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Moments.SeparatedPrimitives
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentBalance
/-! # Moment primitives of the fixed-weight local solution -/
open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
/-- The fixed-weight evolution supplies the hard-potential total and conserved moment
primitives used in Lemma 4.4, with the same solution as in the local existence theorem. -/
theorem fixedSolution_momentPrimitives {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hn : 6 ≤ n)
    (hℓ : 3 / 2 + 2 * s + γ < ℓ) (c : PhaseMultiIndex 3 3 → ℝ) (hc : ∀ a, 0 < c a) :
    let wt := scalePhaseWeight c hc (fun _ => w ℓ)
    let H := PhaseSobolevSpace (I n n) wt
    let W := PhaseDissipationSpace K (I n n) wt
    let U := (scaleDissipationEquiv (K := K) («I» := I n n) («w» := fun _ => w ℓ) c hc).symm
    let G (f : X) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
    let hp : ∀ a ∈ (I n 0).indices, 0 ≤ (fun _ => ℓ) a :=
      fun _ _ => by linarith [show 0 < γ + 2 * s from hhard]
    ∀ (P : LinearEvolutionData (FixedTest n ℓ s γ) W H)
      (_hInc : P.incWH = PhaseDissipationSpace.toEnergy)
      (_hj : P.ι = (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ))
      (_hSk : ∀ u v, -P.skewForm v (P.ι u) = ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u), P.ι v⟫)
      (L₁ L₂ : W →L[ℝ] W →L[ℝ] ℝ) (Γ : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
      (_h₁ : ∀ f g : X, L₁ (G f) (G g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.first.energyComponentCore hK a.val ℓ f g)
      (_h₂ : ∀ f g : X, L₂ (G f) (G g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.second.energyComponentCore hK a.val ℓ f g)
      (_hΓ : ∀ f g h : X, Γ (G f) (G g) (G h) = ∑ a : Ix (I n n),
        c a.val ^ 2 * collisionFixedComponentCore hK a.val ℓ f g h)
      (_hP : ∀ t u v, P.gardingForm t u v = (L₁ + L₂) u (P.incVW v))
      (u₀ : FixedEnergy n ℓ) (u : ℝ → W) (_hu : MemLp u 2 P.μ)
      (_hF : MemLp (fun t => Γ (u t) (u t)) 2 P.μ)
      (_hsol : P.IsWeakSolution (scaleEnergy c hc u₀) (fun t => Γ (u t) (u t)) u)
      (M : ℝ) (_hM : ∀ᵐ t ∂P.μ, ‖(U (u t)).toEnergy‖ ≤ M),
      HardSpatialMomentPrimitives hK hhard (show 3 ≤ n by omega) P.T
        (spatialEnergyRestriction hp u₀)
        (fun t => spatialDissipationRestriction hK hp (U (u t))) := by
  intro wt H W U G hp P hInc hj hSk L₁ L₂ Γ h₁ h₂ hΓ hP u₀ u hu hF hsol M hM
  have hℓ₀ : 0 ≤ ℓ := by linarith [show 0 < γ + 2 * s from hhard]
  let a : Ix (I n n) := ⟨0, (I n n).zero_mem⟩
  let b : Ix (I n 0) := ⟨0, (I n 0).zero_mem⟩
  let R := spatialDissipationRestriction hK hp (M := n)
  let z (t : ℝ) := U (u t)
  let S := spatialEnergyRestriction hp (M := n)
  let T : FixedEnergy n ℓ →L[ℝ] FixedEnergy n 0 :=
    energyRestriction (fun _ ha => ha) (fun _ _ => hℓ₀)
  have hz : MemLp z 2 P.μ := U.toContinuousLinearMap.comp_memLp' hu
  have hSz : MemLp (fun t => R (z t)) 2 P.μ := R.comp_memLp' hz
  have hSz' : ∀ᵐ t ∂P.μ, ‖(R (z t)).toEnergy‖ ≤ ‖S‖ * M := hM.mono fun t ht => by
    rw [spatialDissipationRestriction_toEnergy]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  apply hardSpatialMomentPrimitives_of_separatedTests hK hhard (by omega) hSz hSz'
  obtain ⟨B₁, hB₁⟩ := exists_fixedLinearizedDerivativeForm hK le_rfl hℓ₀ a .first
  obtain ⟨B₂, hB₂⟩ := exists_fixedLinearizedDerivativeForm hK le_rfl hℓ₀ a .second
  obtain ⟨C, hC, Q, hQ, hCore⟩ := exists_fixedDerivativeCollisionForm hK hhard hn hℓ hℓ₀ a
  have hSource := (((fixedDerivativeSource_memLp hz hM Q hC hQ).sub (B₁.comp_memLp' hz)).sub
    (B₂.comp_memLp' hz)).integrable one_le_two
  apply hardSeparatedMomentTests_of_compactEquation hK (hhard.trilinear_range hK) hℓ₀
    (by omega) B₁ B₂ Q u₀ z hz hB₁ hB₂ hCore hSource
  intro φ η hη hEnd
  have he := fixedSolution_componentTest hK (hhard.trilinear_range hK) le_rfl hℓ₀ c hc P
    hInc hj hSk L₁ L₂ Γ h₁ h₂ hΓ hP a B₁ B₂ Q hB₁ hB₂ hCore u₀ u hu hF hsol φ η
    (hη.of_le (by simp)) hEnd
  have hcomp (x : FixedEnergy n ℓ) : (T x).components a = (S x).components b := by
    apply Lp.ext
    have h₁ := energyRestriction_component (fun _ ha => ha) (fun _ _ => hℓ₀) x a
    have h₂ := energyRestriction_component (spatialDerivativeOrders_subset n n) hp x b
    exact h₁.trans h₂.symm
  have hGraph (x : FixedDissipation K n ℓ) :
      ((restrictFixedDissipation hK hℓ₀ x).toEnergy.components a : PhaseL2 3 3) =
        (R x).toEnergy.components b := by
    change ((dissipationRestriction hK (fun _ ha => ha) (fun _ _ => hℓ₀) x).toEnergy.components a :
      PhaseL2 3 3) = _
    rw [dissipationRestriction_toEnergy hK (fun _ ha => ha) (fun _ _ => hℓ₀) x,
      spatialDissipationRestriction_toEnergy hK hp]
    exact hcomp x.toEnergy
  have hcomm : fixedTransportCommutator (K := K) (r := 0) a = 0 := by
    simp [fixedTransportCommutator, a]
  dsimp only at he
  have hInit : (energyRestriction (fun _ ha => ha) (fun _ _ => hℓ₀) u₀).components a =
      (S u₀).components b := hcomp u₀
  simp only [hGraph, hInit, hcomm, zero_apply, sub_zero] at he
  exact he
end KineticTheory.Boltzmann.AMUXY.AA

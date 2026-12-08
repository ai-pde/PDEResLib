import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.DerivativeLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.TimeRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.TransportAgreement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Continuation.EvolutionTrace
/-! # Testing the fixed-weight solution equation by individual derivatives -/
open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "X" => smoothCollisionCore
local notation "W" => FixedDissipation
local notation "H" => FixedEnergy
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "P₀" => PlainCollisionGraph
local notation "J" => plainFieldL2
/-- Restrict the fixed velocity exponent while retaining the entire derivative family. -/
def restrictFixedDissipation {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ℓ r : ℝ} (hr : r ≤ ℓ) :
    W K n ℓ →L[ℝ] W K n r :=
  dissipationRestriction hK (fun _ ha => ha) (fun _ _ => hr)
private theorem rewrite_tensor_equation {T σ x₀ y₀ : ℝ} {x y F G η : ℝ → ℝ}
    (h : -(∫ t in Ioo 0 T, x t * deriv η t) =
      η 0 * x₀ + ∫ t in Ioo 0 T, F t * η t)
    (h₀ : y₀ = σ * x₀) (h₁ : ∀ t, y t = σ * x t) (h₂ : ∀ t, G t = σ * F t) :
    -(∫ t in Ioo 0 T, y t * deriv η t) =
      η 0 * y₀ + ∫ t in Ioo 0 T, G t * η t := by
  simp_rw [h₀, h₁, h₂, mul_assoc, integral_const_mul]
  have he := congrArg (σ * ·) h
  simpa only [mul_neg, mul_add, mul_left_comm σ (η 0), mul_assoc] using he
/-- The weighted derivative of a fixed-weight local solution satisfies the weak component equation
on tensor tests. Both velocity weights used in (4.7) and (4.8) are instances of this statement. -/
theorem fixedSolution_componentTest {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (hr₀ : 0 ≤ r) (hr : r ≤ ℓ) (c : A → ℝ) (hc : ∀ a, 0 < c a) :
    let wt := scalePhaseWeight c hc (fun _ => w ℓ)
    let H' := PhaseSobolevSpace (I n n) wt
    let W' := PhaseDissipationSpace K (I n n) wt
    let G (f : X) := scaleDissipation c hc (fixedDissipationCore hK n ℓ f)
    ∀ (P : LinearEvolutionData (FixedTest n ℓ s γ) W' H')
      (_hInc : P.incWH = PhaseDissipationSpace.toEnergy)
      (_hj : P.ι = (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ))
      (_hSk : ∀ u v, -P.skewForm v (P.ι u) = ⟪scaleEnergy c hc (fixedTransport n ℓ s γ u), P.ι v⟫)
      (L₁ L₂ : W' →L[ℝ] W' →L[ℝ] ℝ) (Γ : W' →L[ℝ] W' →L[ℝ] W' →L[ℝ] ℝ)
      (_h₁ : ∀ f g : X, L₁ (G f) (G g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.first.energyComponentCore hK a.val ℓ f g)
      (_h₂ : ∀ f g : X, L₂ (G f) (G g) = ∑ a : Ix (I n n), c a.val ^ 2 *
        FixedCollisionInput.second.energyComponentCore hK a.val ℓ f g)
      (_hΓ : ∀ f g h : X, Γ (G f) (G g) (G h) = ∑ a : Ix (I n n),
        c a.val ^ 2 * collisionFixedComponentCore hK a.val ℓ f g h)
      (_hP : ∀ t u v, P.gardingForm t u v = (L₁ + L₂) u (P.incVW v))
      (a : Ix (I n n)) (B₁ B₂ : W K n ℓ →L[ℝ] P₀ K →L[ℝ] ℝ)
      (Q : W K n ℓ →L[ℝ] W K n ℓ →L[ℝ] P₀ K →L[ℝ] ℝ)
      (_hB₁ : ∀ f h : X, B₁ (fixedDissipationCore hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.first.derivativeComponentCore hK a.val r f h)
      (_hB₂ : ∀ f h : X, B₂ (fixedDissipationCore hK n ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val r f h)
      (_hQ : ∀ f g h : X, Q (fixedDissipationCore hK n ℓ f) (fixedDissipationCore hK n ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) = fixedDerivativeCollisionCore hK a r f g h)
      (u₀ : H n ℓ) (u : ℝ → W') (_hu : MemLp u 2 P.μ)
      (_hF : MemLp (fun t => Γ (u t) (u t)) 2 P.μ)
      (_hsol : P.IsWeakSolution (scaleEnergy c hc u₀) (fun t => Γ (u t) (u t)) u)
      (φ : X) (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η) (_hEnd : ∀ t, P.T ≤ t → η t = 0),
      let U := (scaleDissipationEquiv (K := K) («I» := I n n) («w» := fun _ => w ℓ) c hc).symm
      let R := restrictFixedDissipation (n := n) hK hr
      let R₀ : H n ℓ →L[ℝ] H n r := energyRestriction (fun _ hx => hx) (fun _ _ => hr)
      let g (t : ℝ) := (R (U (u t))).toEnergy.components a
      let F (t : ℝ) :=
        Q (U (u t)) (U (u t)) - B₁ (U (u t)) - B₂ (U (u t)) -
          fixedTransportCommutator a (R (U (u t)))
      let j := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 P.T, ⟪g t, J K (j φ)⟫ * deriv η t) =
        η 0 * ⟪(R₀ u₀).components a, J K (j φ)⟫ + ∫ t in Ioo 0 P.T,
          (F t (j φ) + ⟪g t, J K (j (phaseTransportCore φ))⟫) * η t := by
  intro wt H' W' G P hInc hj hSk L₁ L₂ Γ h₁ h₂ hΓ hP a B₁ B₂ Q hB₁ hB₂ hQ
    u₀ u hu hF hSol φ η hη hEnd U R R₀ g F j
  have hℓ := hr₀.trans hr
  let ψ := weightedDerivativePhysicalCore a r φ
  let σ := (-1 : ℝ) ^ (∑ i, a.val i)
  let S := scaleEnergyEquiv («I» := I n n) («w» := fun _ => w ℓ) c hc
  obtain ⟨N, hN, _⟩ := exists_fixedRieszLiftLinear (n := n) (ℓ := ℓ) (s := s) (γ := γ) c hc
  let v := N ψ
  let source (t : ℝ) := Γ (u t) (u t)
  have hJ : PhaseDissipationSpace.toEnergy.comp P.incVW =
      (scaleEnergy c hc).comp (fixedTestToEnergy n ℓ s γ) := hInc ▸ hj
  have hv (t : ℝ) : S (U (u t)).toEnergy = (u t).toEnergy := by
    change scaleEnergy c hc (U (u t)).toEnergy = _
    rw [← scaleDissipation_toEnergy]
    exact congrArg PhaseDissipationSpace.toEnergy (U.symm_apply_apply (u t))
  have hR (x : W K n ℓ) : (R x).toEnergy.representative =ᵐ[volume] x.toEnergy.representative :=
    dissipationRestriction_representative hK _ _ x
  have hRep (t : ℝ) : (u t).toEnergy.representative =ᵐ[volume]
      (U (u t)).toEnergy.representative := by
    have h := scaleEnergy_representative c hc (U (u t)).toEnergy
    change (S (U (u t)).toEnergy).representative =ᵐ[volume] _ at h
    rwa [hv] at h
  have hTrace (x : H n ℓ) : ⟪(R₀ x).components a, J K (j φ)⟫ =
      σ * P.gelfand.j (S x) v := by
    rw [plainFieldL2_smoothGraphLinear_zero hK φ, fixedComponentPairing_eq hr₀]
    change _ = σ * ⟪S x, P.ι v⟫
    rw [hj, ContinuousLinearMap.comp_apply]
    refine congrArg (σ * ·) ?_
    rw [real_inner_comm]
    change _ = ⟪scaleEnergy c hc (fixedTestToEnergy n ℓ s γ (N ψ)), scaleEnergy c hc x⟫
    rw [hN, phasePhysicalTestDual_apply]
    have he : (R₀ x).representative =ᵐ[volume] x.representative :=
      energyRestriction_representative (fun _ hx => hx) (fun _ _ => hr) x
    apply integral_congr_ae
    filter_upwards [he] with z hz
    change (R₀ x).representative z * ψ.val z = ψ.val z * x.representative z
    rw [hz, mul_comm]
  have hTrace' (t : ℝ) : ⟪g t, J K (j φ)⟫ =
      σ * P.gelfand.j (P.incWH (u t)) v := by
    have hR₀ : (R (U (u t))).toEnergy = R₀ (U (u t)).toEnergy :=
      dissipationRestriction_toEnergy hK (fun _ hx => hx) (fun _ _ => hr) (U (u t))
    change ⟪(R (U (u t))).toEnergy.components a, J K (j φ)⟫ = _
    rw [hR₀, hInc, ← hv]
    exact hTrace _
  have hTransport (t : ℝ) : σ * P.skewForm v (P.incWH (u t)) =
      ⟪g t, J K (j (phaseTransportCore φ))⟫ - fixedTransportCommutator a (R (U (u t))) (j φ) := by
    rw [hInc, ← hv]
    change σ * P.skewForm v (scaleEnergy c hc (U (u t)).toEnergy) = _
    have he := fixedRiesz_transport_agreement c hc P.skewForm
      (fun v u => by simpa only [hj, ContinuousLinearMap.comp_apply] using hSk u v)
      ψ v (hN ψ) (U (u t)).toEnergy
    rw [he, phasePhysicalTestDual_apply]
    rw [show (∫ z, (phaseTransportCore ψ : Phase → ℝ) z * (U (u t)).toEnergy.representative z) =
        ∫ z, (R (U (u t))).toEnergy.representative z *
          (phaseTransportCore ψ : Phase → ℝ) z from integral_congr_ae (by
      filter_upwards [hR (U (u t))] with z hz
      rw [hz, mul_comm])]
    exact fixedComponentTransport_eq hK hr₀ a (R (U (u t))) φ
  have hDeriv (t : ℝ) : σ * P.weakSolutionDeriv source u t v =
      F t (j φ) + ⟪g t, J K (j (phaseTransportCore φ))⟫ := by
    let y := U (u t)
    let f := y.toEnergy.representative
    have hm : Measurable f := by
      let a₀ : Ix (I n n) := ⟨0, (I n n).zero_mem⟩
      unfold f PhaseSobolevSpace.representative
      rw [show (0 : A) = a₀.val by rfl, phaseComponentRepresentative_apply]
      exact (continuous_inv_phaseWeight _).measurable.mul (Lp.stronglyMeasurable _).measurable
    have e₁ := scaledLinearized_eq_physical hK hγ hℓ c hc P.incVW hJ .first L₁ h₁ (u t)
      ψ v (hN ψ) hm (hRep t)
    have e₂ := scaledLinearized_eq_physical hK hγ hℓ c hc P.incVW hJ .second L₂ h₂ (u t)
      ψ v (hN ψ) hm (hRep t)
    have eQ := scaledCollision_eq_physical hK hγ hℓ c hc P.incVW hJ Γ hΓ (u t) (u t)
      ψ v (hN ψ) hm hm (hRep t) (hRep t)
    have eB₁ := fixedLinearizedDerivative_eq_physical hK hγ hℓ a .first B₁ hB₁ y φ hm
      EventuallyEq.rfl
    have eB₂ := fixedLinearizedDerivative_eq_physical hK hγ hℓ a .second B₂ hB₂ y φ hm
      EventuallyEq.rfl
    have eF := fixedDerivativeCollision_eq_physical hK hγ hℓ a Q hQ y y φ hm hm
      EventuallyEq.rfl EventuallyEq.rfl
    dsimp only [linearizedPhysicalSlot] at e₁ e₂ eB₁ eB₂
    simp only [LinearEvolutionData.weakSolutionDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_apply, sub_apply, hP, source, F]
    rw [show B₁ (U (u t)) (j φ) = σ * L₁ (u t) (P.incVW v) by
          rw [e₁, mul_neg, ← neg_mul]; exact eB₁,
        show B₂ (U (u t)) (j φ) = σ * L₂ (u t) (P.incVW v) by
          rw [e₂]; rw [mul_neg, ← neg_mul]; exact eB₂,
        show Q (U (u t)) (U (u t)) (j φ) = σ * Γ (u t) (u t) (P.incVW v) by
          rw [eQ]; exact eF]
    linarith only [hTransport t]
  exact rewrite_tensor_equation (P.weakSolution_tensor_test hF hu hSol hη hEnd v)
    (hTrace u₀) hTrace' (fun t => (hDeriv t).symm)
end KineticTheory.Boltzmann.AMUXY.AA

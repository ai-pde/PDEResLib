import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.TimeSchwartzSlice

/-!
# The spatial energy identity on compact smooth physical tests

This file completes the passage from the energy formulation of §5.2 to the paper's physical weak
equation for the local spatial solution. Separated tests `θ(t) φ(x, v)` (from `SpatialWeakEquation`)
are extended to Schwartz spacetime tests by time slicing and approximation, and then restricted to
the compactly supported smooth tests of `PhysicalPhaseTest`.

## Main results

* `inner_spatialBackwardTestLift`: the lifted test pairs with the field in physical coordinates.
* `schwartzFreeDerivative`: `∂_t φ + v·∇_x φ` on Schwartz spacetime tests.
* `spatialNonlinearWeakSolution_schwartz_test`: the physical identity for Schwartz spacetime tests
  vanishing after the final time. Gaussian velocity tests used for the moment equations of Section 6
  belong to this class.
* `spatialNonlinearWeakSolution_physical_test`: the identity for compact smooth physical tests.
-/

open Filter LineDeriv MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff LineDeriv RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "V" => fun N => RegularizedTestSpace N 0 (fun _ => 0)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N => PhaseSobolevSpace (derivativeOrders N 0) (w ∘ (fun _ => 0))
local notation "W" => fun K N => PhaseDissipationSpace K (derivativeOrders N 0) (w ∘ (fun _ => 0))

/-- The lifted test pairs with the physical field in ordinary phase coordinates. -/
theorem inner_spatialBackwardTestLift (N : ℕ) (u : H N) (φ : 𝓢(Phase, ℝ)) :
    ⟪u, regularizedToEnergy N 0 (fun _ => 0) (spatialBackwardTestLift N φ)⟫ =
      ∫ z, u.representative z * φ z := by
  rw [spatialBackwardTestLift, ContinuousLinearMap.comp_apply,
    regularizedToEnergy_schwartzPhaseEnergy, inner_spatialPhysicalTestLift]

/-- The time and free transport differential on a Schwartz spacetime test. -/
def schwartzFreeDerivative (f : 𝓢(ℝ × Phase, ℝ)) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ f (t, z) (1, 0) +
    ∑ j : Fin 3, z.2 j * fderiv ℝ f (t, z) (0, phaseDirection (.inl j))

/-- The spatial iteration satisfies the physical weak identity for spacetime
Schwartz tests that vanish at and after the final time. Gaussian velocity
tests for the moment equations lie in this test class. -/
theorem spatialNonlinearWeakSolution_schwartz_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (V N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (g : ℝ → Phase → ℝ) (hgM : ∀ t, Measurable (g t))
    (hRep : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] g t)
    (f : 𝓢(ℝ × Phase, ℝ)) (hzero : ∀ t ≥ P.T, ∀ z, f (t, z) = 0) :
    let S (t : ℝ) := ∫ z, g t z * schwartzFreeDerivative f t z
    let L (t : ℝ) := physicalLinearizedPairing K (g t) (fun z => f (t, z))
    let Q (t : ℝ) := physicalPhaseCollision K (g t) (g t) (fun z => f (t, z))
    Integrable S P.μ ∧ Integrable L P.μ ∧ Integrable Q P.μ ∧
      (∫ t, -S t + L t - Q t ∂P.μ) = ∫ z, u₀.representative z * f (0, z) := by
  intro S L Q
  let p := schwartzTimeSlice f
  let h (t : ℝ) := spatialBackwardTestLift N (p t)
  let j := P.incVW
  have hh : h ∈ backwardTests (V N) P.T := by
    refine ⟨contDiff_schwartzTimeSlice_comp (spatialBackwardTestLift N) f, ?_⟩
    intro t ht
    have hp : p t = 0 := by
      ext z
      exact hzero t ht z
    simp [h, hp]
  have hd (t : ℝ) : deriv h t =
      spatialBackwardTestLift N (schwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f) t) :=
    (hasDerivAt_schwartzTimeSlice_comp (spatialBackwardTestLift N) f t).deriv
  have hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N 0 (fun _ => 0) := by
    rw [← hP.inc_eq, ← hP.test_eq]
    rfl
  have hg (t : ℝ) : MemLp (u t).toEnergy.representative 2 volume := by
    rw [← rawSpatialField_eq_representative]
    exact (rawSpatialField_finite (u t)).1
  have ht (t : ℝ) :
      ⟪P.incWH (u t), P.ι (deriv h t)⟫ + P.skewForm (h t) (P.incWH (u t)) =
        ∫ z, (u t).toEnergy.representative z * schwartzFreeDerivative f t z := by
    have hσ v v' := hP.skew_eq v v'
    simp_rw [hP.test_eq] at hσ
    rw [hd, hP.inc_eq, hP.test_eq, inner_spatialBackwardTestLift]
    change _ + P.skewForm (spatialBackwardTestLift N (p t)) (u t).toEnergy = _
    unfold spatialBackwardTestLift
    rw [ContinuousLinearMap.comp_apply, spatialPhysicalTestLift_transport N (p t) _ P.skewForm hσ]
    rw [← integral_add]
    · congr 1
      funext z
      rw [← mul_add]
      congr 1
      change (schwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f) t) z +
        schwartzPhaseTransport (p t) z = schwartzFreeDerivative f t z
      simp only [p, schwartzTimeSlice_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        schwartzFreeDerivative, schwartzPhaseTransport_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      have hDeriv := fderiv_smoothPhaseDerivatives ((p t).smooth ⊤) 0 (Sum.inl i) z
      rw [smoothPhaseDerivatives_zero, zero_add] at hDeriv
      rw [← hDeriv]
      have he := congrArg (fun u : 𝓢(Phase, ℝ) => u z)
        (lineDeriv_schwartzTimeSlice f t (phaseDirection (.inl i)))
      change fderiv ℝ (schwartzTimeSlice f t) z (phaseDirection (Sum.inl i)) =
        fderiv ℝ f (t, z) (0, phaseDirection (Sum.inl i))
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzTimeSlice_apply] using he
    · exact (hg t).integrable_mul
        ((schwartzTimeSlice (∂_{((1, 0) : ℝ × Phase)} f) t).memLp 2)
    · exact (hg t).integrable_mul
        ((schwartzPhaseTransport (p t)).memLp 2)
  have hm : MemLp (fun t => j (h t)) 2 P.μ :=
    memLp_of_continuousOn_Icc (P.incVW.continuous.comp hh.1.continuous).continuousOn
  have i₁ := integrable_dual_apply (L₁.comp_memLp' hu) hm
  have i₂ := integrable_dual_apply (L₂.comp_memLp' hu) hm
  have iF := integrable_dual_apply hF hm
  have eL : ∀ᵐ t ∂P.μ, L₁ (u t) (j (h t)) + L₂ (u t) (j (h t)) = L t := by
    filter_upwards [hRep] with t hr
    exact spatialEnergyLinearizedForms_eq_physical_of_ae hK hsoft hγ j hj L₁ L₂ h₁ h₂
      (u t) (p t) (hgM t) hr
  have eQ : ∀ᵐ t ∂P.μ, Γ (u t) (u t) (j (h t)) = Q t := by
    filter_upwards [hRep] with t hr
    exact spatialEnergyCollisionForm_eq_physical_of_ae hK hsoft hγ hN j hj Γ hΓ (u t) (u t)
      (p t) (hgM t) (hgM t) hr hr
  have eA : ∀ᵐ t ∂P.μ, P.adjointDual h t (u t) =
      -S t + L₁ (u t) (j (h t)) := by
    filter_upwards [hRep] with t hr
    have hs : ⟪P.incWH (u t), P.ι (deriv h t)⟫ + P.skewForm (h t) (P.incWH (u t)) = S t :=
      (ht t).trans (integral_congr_ae (hr.mul EventuallyEq.rfl))
    rw [P.adjointDual_apply, hP.form_eq, ← hs]
    simp only [Pi.zero_apply, map_zero, zero_apply, sub_zero]
    ring
  have eF : ∀ᵐ t ∂P.μ, (Γ (u t) (u t) - L₂ (u t)) (j (h t)) =
      Q t - L₂ (u t) (j (h t)) := by
    filter_upwards [eQ] with t ht
    rw [sub_apply, ht]
  have iA := integrable_dual_apply (P.memLp_adjointDual hh) hu
  have he := hSol h hh
  simp_rw [← P.adjointDual_apply, LinearEvolutionData.dataFunctional, hP.test_eq] at he
  rw [inner_spatialBackwardTestLift] at he
  exact physicalWeakIdentity_of_pairing_agreement i₁ i₂ iA iF eA eF eL he

/-- The nonlinear spatial energy solution tested on the approved compact
smooth physical spacetime tests. -/
theorem spatialNonlinearWeakSolution_physical_test
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {N : ℕ} (hN : 3 ≤ N)
    (P : LinearEvolutionData (V N) (W K N) (H N)) {T c R : ℝ}
    (L₁ L₂ : W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (Γ : W K N →L[ℝ] W K N →L[ℝ] W K N →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c R L₁ Γ 0 P)
    (h₁ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₁ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (h₂ : ∀ f h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      L₂ (L f) (L h) = ∑ a : Ix (derivativeOrders N 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X,
      let L := hK.smoothDissipationLinear (derivativeOrders N 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : Ix (derivativeOrders N 0), spatialEnergyCoreTerm hK a f g h)
    {u₀ : H N} {u : ℝ → W K N} (hu : MemLp u 2 P.μ)
    (hF : MemLp (fun t => Γ (u t) (u t) - L₂ (u t)) 2 P.μ)
    (hSol : P.IsWeakSolution u₀ (fun t => Γ (u t) (u t) - L₂ (u t)) u)
    (g : ℝ → Phase → ℝ) (hgM : ∀ t, Measurable (g t))
    (hRep : ∀ᵐ t ∂P.μ, (u t).toEnergy.representative =ᵐ[volume] g t)
    (φ : PhysicalPhaseTest P.T) :
    let S (t : ℝ) := ∫ z, g t z * φ.freeDerivative t z
    let L (t : ℝ) := physicalLinearizedPairing K (g t) (fun z => φ.toFun (t, z))
    let Q (t : ℝ) := physicalPhaseCollision K (g t) (g t) (fun z => φ.toFun (t, z))
    Integrable S P.μ ∧ Integrable L P.μ ∧ Integrable Q P.μ ∧
      (∫ t, -S t + L t - Q t ∂P.μ) = ∫ z, u₀.representative z * φ.toFun (0, z) := by
  let f : 𝓢(ℝ × Phase, ℝ) := φ.compact.toSchwartzMap φ.smooth
  refine spatialNonlinearWeakSolution_schwartz_test hK hsoft hγ hN P L₁ L₂ Γ hP
    h₁ h₂ hΓ hu hF hSol g hgM hRep f ?_
  obtain ⟨τ, hτ, hzero⟩ := φ.vanishesBeforeEnd
  exact fun t ht z => hzero t (hτ.le.trans ht) z

end KineticTheory.Boltzmann.AMUXY.JFA

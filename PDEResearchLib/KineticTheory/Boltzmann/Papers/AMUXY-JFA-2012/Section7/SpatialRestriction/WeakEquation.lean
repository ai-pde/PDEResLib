import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.SeparatedTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.SpatialCompactTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.SpatialRestriction.TracePairings
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.WeightedRepresentative

/-! # Restriction of the modified weighted equation to the spatial graph

The §6.2 argument uses the unweighted estimates of Section 6.1 for the same solution (Proposition
6.5 enters the combination before Proposition 6.7). Since `ℓ ≥ N`, the components of `H̃^N_ℓ` with
`β = 0` carry a weight `W̃_ℓ ≥ 1` (p. 1000). So the modified graph restricts continuously to the
unweighted spatial graph `H^N_x L²_v`.

## Main result

* `IsPowerLawNonCutoff.modifiedSolution_spatialWeakSolution`: if `u` solves the modified weighted
  framework equation, then its spatial restriction solves the spatial framework equation of Section
  6.1 with the restricted source.

The proof checks the spatial equation on separated tests (`SeparatedTrace.lean`). Each spatial test
is the image of a compact physical test. Both equations are identified with the physical weak
equation of (1.3) on that test (`TracePairings.lean`, `WeightedPhysicalForms.lean`).

## Implementation notes

The two frozen records `P` (spatial) and `Q` (modified) have the same time horizon and time measure,
by their `FrozenIterationData`. The restricted curve is square integrable because the restriction is
a continuous linear map. Its representative is that of `u`
(`dissipationRestriction_representative`), so both equations are compared on the same physical
field.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n m p => PhaseSobolevSpace (derivativeOrders n m) (w ∘ p)
local notation "W" => fun K n m p => PhaseDissipationSpace K (derivativeOrders n m) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "pw" => modifiedWeightExponent
local notation "J" => PhaseDerivativeIndex

/-- A modified weighted solution satisfies the spatial framework equation after restriction to its
unweighted spatial components. This allows the macroscopic moments and the unweighted forward energy
estimate of Section 6.1 to apply to it. The proof tests both equations on compact physical tests.
The proof applies `isWeakSolution_of_dense_separated_tests` with the lifts of compact tests. For the
spatial test `x` lifted from `φ` and the modified test `z`, the weighted Riesz lift of `φ`, every
term of the two framework equations is identified: the trace pairings, the initial pairing, the
transport form, the linearized forms and the collision form all equal the same physical pairing with
`φ`. -/
theorem NonCutoff.IsPowerLawNonCutoff.modifiedSolution_spatialWeakSolution
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 3 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (P : LinearEvolutionData (V n 0 (fun _ => 0)) (W K n 0 (fun _ => 0)) (H n 0 (fun _ => 0)))
    (Q : LinearEvolutionData (V n n (pw s γ ℓ)) (W K n n (pw s γ ℓ)) (H n n (pw s γ ℓ)))
    {T c₁ c₂ R₁ R₂ : ℝ}
    (A B : W K n 0 (fun _ => 0) →L[ℝ] W K n 0 (fun _ => 0) →L[ℝ] ℝ)
    (Γ : W K n 0 (fun _ => 0) →L[ℝ] W K n 0 (fun _ => 0) →L[ℝ] W K n 0 (fun _ => 0) →L[ℝ] ℝ)
    (A' B' : W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] ℝ)
    (Γ' : W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] W K n n (pw s γ ℓ) →L[ℝ] ℝ)
    (hP : FrozenIterationData isTransportWeight_spatial T c₁ R₁ A Γ 0 P)
    (hQ : FrozenIterationData (isTransportWeight_modified s γ ℓ) T c₂ R₂ A' Γ' 0 Q)
    (hA : ∀ f h : X, let L := hK.smoothDissipationLinear (derivativeOrders n 0) (fun _ => 0)
      A (L f) (L h) = ∑ a : J (derivativeOrders n 0), -FixedCollisionInput.first.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hB : ∀ f h : X, let L := hK.smoothDissipationLinear (derivativeOrders n 0) (fun _ => 0)
      B (L f) (L h) = ∑ a : J (derivativeOrders n 0), -FixedCollisionInput.second.pairing K [] []
        (smoothPhaseDerivatives f a.val) (smoothPhaseDerivatives h a.val))
    (hΓ : ∀ f g h : X, let L := hK.smoothDissipationLinear (derivativeOrders n 0) (fun _ => 0)
      Γ (L f) (L g) (L h) = ∑ a : J (derivativeOrders n 0), spatialEnergyCoreTerm hK a f g h)
    (hA' : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      A' (L f) (L h) = ∑ a : J (derivativeOrders n n),
        FixedCollisionInput.first.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hB' : ∀ f h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      B' (L f) (L h) = ∑ a : J (derivativeOrders n n),
        FixedCollisionInput.second.energyComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hΓ' : ∀ f g h : X, let L := hK.smoothGraphLinear n |2 * s + γ| ℓ
      Γ' (L f) (L g) (L h) = phaseBackgroundPairing K (maxwellianDerivative []) f g
        (phaseEnergyTestAdjointCore (derivativeOrders n n) (pw s γ ℓ) h))
    {u₀ : H n n (pw s γ ℓ)} {u : ℝ → W K n n (pw s γ ℓ)}
    (hu : MemLp u 2 Q.μ) (hF : MemLp (fun t => Γ' (u t) (u t) - B' (u t)) 2 Q.μ)
    (hSol : Q.IsWeakSolution u₀ (fun t => Γ' (u t) (u t) - B' (u t)) u) :
    let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
    let y (t : ℝ) := spatialDissipationRestriction hK (M := n) hp (u t)
    let f (t : ℝ) := Γ (y t) (y t) - B (y t)
    MemLp f 2 P.μ → P.IsWeakSolution (spatialEnergyRestriction hp (M := n) u₀) f y := by
  intro hp y f hf
  let y₀ := spatialEnergyRestriction hp (M := n) u₀
  let fw (t : ℝ) := Γ' (u t) (u t) - B' (u t)
  have hTime : Q.T = P.T := hQ.time_eq.trans hP.time_eq.symm
  have hμ : Q.μ = P.μ := hQ.measure_eq.trans hP.measure_eq.symm
  have hy : MemLp y 2 P.μ := hμ ▸ (spatialDissipationRestriction hK hp (M := n)).comp_memLp' hu
  have hRep (t : ℝ) : (y t).toEnergy.representative =ᵐ[volume] (u t).toEnergy.representative :=
    dissipationRestriction_representative hK _ hp (u t)
  have hInit := energyRestriction_representative (spatialDerivativeOrders_subset n n) hp u₀
  let L := smoothEnergyLinear (derivativeOrders (n + 1) 1) (fun _ => (0 : ℝ) + 1)
  apply P.isWeakSolution_of_dense_separated_tests L
    (denseRange_smoothEnergyLinear _ (fun _ _ _ => le_rfl)) hy hf
  intro φ η hη hEnd
  let χ := phaseEnergyTestAdjointCore (derivativeOrders n 0) (fun _ => 0) φ
  let ψ := compactCoreSchwartz χ
  let x := spatialBackwardTestLift n ψ
  let z := weightedRieszLiftLinear (N := n) (M := n) (antitone_modifiedWeightExponent s γ ℓ) χ
  have hx : x = L φ := spatialBackwardTestLift_coreAdjoint n φ
  have hj : PhaseDissipationSpace.toEnergy ∘L P.incVW = regularizedToEnergy n 0 (fun _ => 0) := by
    rw [← hP.inc_eq, ← hP.test_eq]
    rfl
  have hj' : (PhaseDissipationSpace.toEnergy : W K n n (pw s γ ℓ) →L[ℝ] H n n (pw s γ ℓ))
      ∘L Q.incVW =
      regularizedToEnergy n n (pw s γ ℓ) := by
    exact hQ.inc_eq.symm ▸ hQ.test_eq
  have hIP (v : H n 0 (fun _ => 0)) : P.gelfand.j v x = ∫ z, v.representative z * ψ z := by
    rw [GelfandTriple.j_apply, LinearEvolutionData.gelfand_ι, hP.test_eq]
    exact inner_spatialBackwardTestLift n v ψ
  have hIq (t : ℝ) : P.gelfand.j (P.incWH (y t)) x = Q.gelfand.j (Q.incWH (u t)) z := by
    rw [hP.inc_eq, hQ.inc_eq, hIP, modifiedTracePairing Q hQ.test_eq]
    exact integral_congr_ae ((hRep t).mul EventuallyEq.rfl)
  have hI₀ : P.gelfand.j y₀ x = Q.gelfand.j u₀ z := by
    rw [hIP, modifiedTracePairing Q hQ.test_eq]
    exact integral_congr_ae (hInit.mul EventuallyEq.rfl)
  have hσ (t : ℝ) : P.skewForm x (P.incWH (y t)) = Q.skewForm z (Q.incWH (u t)) := by
    have hσP v v' := hP.skew_eq v v'
    simp only [hP.test_eq] at hσP
    rw [hP.inc_eq, hQ.inc_eq, modifiedTransportTracePairing Q hQ.test_eq hQ.skew_eq]
    have e := spatialPhysicalTestLift_transport n ψ (y t).toEnergy P.skewForm hσP
    change P.skewForm x (y t).toEnergy = _ at e
    exact e.trans (integral_congr_ae ((hRep t).mul EventuallyEq.rfl))
  have hL (t : ℝ) : A (y t) (P.incVW x) + B (y t) (P.incVW x) =
      A' (u t) (Q.incVW z) + B' (u t) (Q.incVW z) := by
    have hm := measurable_modifiedEnergyRepresentative (u t).toEnergy
    rw [spatialEnergyLinearizedForms_eq_physical_of_ae hK hsoft hγ P.incVW hj A B hA hB
      (y t) ψ hm (hRep t)]
    have ha := hK.modifiedLinearized_eq_physical_of_ae hsoft hγ hℓ Q.incVW hj' .first A' hA'
      (u t) χ hm EventuallyEq.rfl
    have hb := hK.modifiedLinearized_eq_physical_of_ae hsoft hγ hℓ Q.incVW hj' .second B' hB'
      (u t) χ hm EventuallyEq.rfl
    change A' (u t) (Q.incVW z) = _ at ha
    change B' (u t) (Q.incVW z) = _ at hb
    rw [ha, hb]
    exact neg_add _ _
  have hG (t : ℝ) : Γ (y t) (y t) (P.incVW x) = Γ' (u t) (u t) (Q.incVW z) := by
    have hm := measurable_modifiedEnergyRepresentative (u t).toEnergy
    rw [spatialEnergyCollisionForm_eq_physical_of_ae hK hsoft hγ hn P.incVW hj Γ hΓ
      (y t) (y t) ψ hm hm (hRep t) (hRep t)]
    exact (hK.modifiedCollision_eq_physical_of_ae hsoft hγ hn hℓ Q.incVW hj' Γ' hΓ'
      (u t) (u t) χ hm hm EventuallyEq.rfl EventuallyEq.rfl).symm
  have hDP (t : ℝ) : P.gardingForm t (y t) x = A (y t) (P.incVW x) := by
    rw [hP.form_eq, show (0 : ℝ → W K n 0 (fun _ => 0)) t = 0 from rfl,
      map_zero, zero_apply, zero_apply, sub_zero]
  have hDQ (t : ℝ) : Q.gardingForm t (u t) z = A' (u t) (Q.incVW z) := by
    have he := hQ.form_eq t (u t) z
    change _ = A' (u t) (Q.incVW z) - Γ' 0 (u t) (Q.incVW z) at he
    rw [map_zero, zero_apply, zero_apply, sub_zero] at he
    exact he
  have hD (t : ℝ) : P.weakSolutionDeriv f y t x = Q.weakSolutionDeriv fw u t z := by
    simp only [LinearEvolutionData.weakSolutionDeriv, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hDP, hDQ, f, fw]
    rw [hG, hσ]
    linarith only [hL t]
  have hEnd' : ∀ t, Q.T ≤ t → η t = 0 := by rwa [hTime]
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  have he := Q.weakSolution_tensor_test hF hu hSol hη₁ hEnd' z
  rw [← hx]
  change -∫ t in Ioo 0 P.T, P.gelfand.j (P.incWH (y t)) x * deriv η t =
    η 0 * P.gelfand.j y₀ x + ∫ t in Ioo 0 P.T, P.weakSolutionDeriv f y t x * η t
  simp_rw [hIq, hI₀, hD, ← hTime]
  exact he

end KineticTheory.Boltzmann

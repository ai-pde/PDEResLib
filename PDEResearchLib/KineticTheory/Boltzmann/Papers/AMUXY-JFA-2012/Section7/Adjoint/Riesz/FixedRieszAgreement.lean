import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.CutoffEnergyTestBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.CollisionRieszAgreement

/-! # Collision agreement for the three smooth core pairings

This file applies `CollisionRieszAgreement.lean` to the three pairings needed for (1.3): the
trilinear term `Γ(f, g)` with two compact inputs, and the two linearized terms with `√μ` in one
slot. The required uniform bound is the Leibniz expansion (4.4) of the cutoff pairing with the
energy-test adjoint (`CutoffEnergyTestBound.lean`). Each Leibniz term is bounded by the regularized
test norm of `φ`.

## Main result

* `IsPowerLawNonCutoff.fixedCollisionRieszAgreement`.

## Implementation notes

The three cases are handled uniformly through `FixedCutoffField`. Two compact inputs give `Γ`, and a
compact input with the Maxwellian field in either slot gives the two linearized parts.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "SV" => 𝓢(V, ℝ)
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => smoothPhaseDerivatives
local notation "w" => ContinuousWeight.bracketRpow V
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (w ∘ p)

/-- The uniform bound required by `collisionRieszAgreement_of_uniformBound`. The cutoff pairing with
the energy-test adjoint of `φ` is at most `C` times the regularized test norm of `φ`, uniformly in
the angular and relative-speed cutoffs. It is the sum of the component bounds. -/
private theorem exists_cutoffEnergyTest_bound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (f g : FixedCutoffField) (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    {N M : ℕ} {p : A → ℝ} (hp : Antitone p)
    (hp₀ : ∀ a ∈ (derivativeOrders N M).indices, 0 ≤ p a)
    (j : RegularizedTestSpace N M p →L[ℝ] W K N M p)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ R : ℝ, ∀ φ : S,
      ‖phaseBackgroundPairing (relativeSpeedRestriction (K.angularTruncation ε) R)
          (maxwellianDerivative []) f.field g.field (phaseEnergyTestAdjointCore
            (derivativeOrders N M) p φ)‖ ≤
        C * ‖smoothEnergyLinear (derivativeOrders (N + 1) (M + 1)) (fun b => p b + 1) φ‖ := by
  let I := derivativeOrders N M
  let I' := derivativeOrders (N + 1) (M + 1)
  let L := weightedRieszLiftLinear (N := N) (M := M) hp
  choose C hC hBound using fun a : Ix I =>
    hK.exists_cutoffEnergyTestComponent_bound hsoft hk hkin f g hc j hj a
  let C₀ := ∑ a : Ix I, C a
  have hC₀ : C₀ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => hC a
  choose F hF using f.schwartzSlices 0
  choose G hG using g.schwartzSlices 0
  simp only [smoothPhaseDerivatives_zero] at hF hG
  refine ⟨C₀.toReal, ENNReal.toReal_nonneg, fun ε hε R φ => ?_⟩
  let J := relativeSpeedRestriction (K.angularTruncation ε) R
  obtain ⟨u, hu⟩ := hK.exists_cutoffCollision_pivot (R := R) hk hkin hε I p hp₀
    f.smooth g.smooth hc F G hF hG (maxwellianDerivative [])
  let Q : S →ₗ[ℝ] ℝ :=
    (innerSL ℝ u).toLinearMap.comp ((regularizedToEnergy N M p).toLinearMap.comp L)
  have hQ (ψ : S) : Q ψ = phaseBackgroundPairing J (maxwellianDerivative []) f.field g.field ψ := by
    change ⟪u, regularizedToEnergy N M p (L ψ)⟫ = _
    rw [real_inner_comm, weightedRieszLiftLinear_spec hp, (hu ψ).1]
  rw [← hQ, ← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C₀.toReal * ‖(smoothEnergyLinear I'
    (fun b => p b + 1)) φ‖), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hC₀, ofReal_norm, ofReal_norm]
  rw [phaseEnergyTestAdjointCore, LinearMap.sum_apply, map_sum]
  refine (enorm_sum_le _ _).trans ?_
  unfold C₀
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, enorm_mul, show
    ‖(-1 : ℝ) ^ (∑ i, a.val i)‖ₑ = 1 by
      rw [← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow, ENNReal.ofReal_one], one_mul, hQ]
  exact hBound a ε hε R φ

/-- Core collision agreement for the compact pair, and for a compact input paired with the fixed
Maxwellian input of the linearized operator: the continuous form evaluated at the Riesz lift of `φ`
is the physical pairing with `φ`. It is `collisionRieszAgreement_of_uniformBound` with the
integrability of `exists_fixedCutoffField_weightedTest` and the uniform bound
`exists_cutoffEnergyTest_bound`. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.fixedCollisionRieszAgreement
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (f g : FixedCutoffField) (hc : HasCompactSupport f.field ∨ HasCompactSupport g.field)
    {N M : ℕ} {p : A → ℝ} (hp : Antitone p)
    (hp₀ : ∀ a ∈ (derivativeOrders N M).indices, 0 ≤ p a)
    (j : RegularizedTestSpace N M p →L[ℝ] W K N M p)
    (hj : PhaseDissipationSpace.toEnergy ∘L j = regularizedToEnergy N M p)
    (T : StrongDual ℝ (RegularizedTestSpace N M p))
    (hCore : ∀ φ : S, T (smoothEnergyLinear (derivativeOrders (N + 1) (M + 1))
      (fun a => p a + 1) φ) = phaseBackgroundPairing K (maxwellianDerivative [])
        f.field g.field (phaseEnergyTestAdjointCore (derivativeOrders N M) p φ))
    (φ : S) :
    T (weightedRieszLiftLinear hp φ) = phaseBackgroundPairing K (maxwellianDerivative [])
        f.field g.field φ := by
  choose F hF using f.schwartzSlices 0
  choose G hG using g.schwartzSlices 0
  simp only [smoothPhaseDerivatives_zero] at hF hG
  obtain ⟨_, _, h⟩ := hK.exists_fixedCutoffField_weightedTest hsoft f g hc 0 0 [] 0
  have hInt (ψ : S) : Integrable (phaseBackgroundIntegrand (maxwellianDerivative [])
    f.field g.field ψ) ((volume : Measure V).prod K.collisionMeasure) := by
    have he : phaseBracketMul 0 ψ = (ψ : Phase → ℝ) := by
      funext z
      simp [phaseBracketMul]
    simpa only [smoothPhaseDerivatives_zero, he] using (h ψ).1
  obtain ⟨C, hC, hUniform⟩ := exists_cutoffEnergyTest_bound hK hsoft hk hkin f g hc hp hp₀ j hj
  exact hK.collisionRieszAgreement_of_uniformBound hk hkin hp hp₀ f.smooth g.smooth hc F G hF hG
    (maxwellianDerivative []) T hInt hCore hC hUniform φ _ (weightedRieszLiftLinear_spec hp φ)

end KineticTheory.Boltzmann.AMUXY.JFA

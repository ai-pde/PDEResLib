import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.ConjugatedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.InverseWeight
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.PhysicalTestDual
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.VariationalRegularity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.RegularizedTestSpace

/-! # Weighted Hilbert lifts of compact physical tests

For a compact test `φ` and an antitone exponent `p`, this file constructs `v` in the regularized
test space (orders `(N + 1, M + 1)`, exponents `p + 1`) with `⟨v, u⟩_H = ∫ φ u` for every `u` in the
weighted energy `H = H(derivativeOrders N M, ⟨v⟩^p)`. The Riesz representative of `φ` in `H` itself
exists trivially. The point is the gain of one derivative and one bracket power, which the frozen
solver's test space requires.

## Main results

* `exists_weightedRieszLift_on_ball`: the lift with `‖v‖ ≤ C₀ D₀` when `φ` lies in a fixed ball and
  `|φ|, |∇φ| ≤ D₀`.
* `exists_weightedRieszLift`: the lift for one test.

## Proof outline

Fix a slowly varying weight `⟨εv⟩`. Solve the conjugated variational problem
`B(u, w) = (⟨εv⟩ φ, w)`, where `B(u, w) = ⟨⟨εv⟩^{-1} u, ⟨εv⟩ w⟩_H` is coercive for small `ε`
(`Adjoint/Weights/ConjugatedEnergy.lean`). Both `B` and the source have first-order translation
defects, so by Nirenberg's method `u` has one more derivative in every direction
(`Adjoint/Regularity/VariationalRegularity.lean`). Finally `v = ⟨εv⟩^{-1} u` gains one bracket power
(`Adjoint/Weights/InverseWeight.lean`). On the core, `⟨v, w⟩_H = B(u, ⟨εv⟩^{-1} w) = (φ, w)`, and
density gives the identity for every `w`.
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore

/-- `⟨εv⟩ · ⟨εv⟩^{-1} f = f` on the core. -/
private theorem scaledWeightCore_cancel (ε : ℝ) (f : S) :
    scaledWeightCore ε 1 (scaledWeightCore ε (-1) f) = f := by
  apply Subtype.ext
  funext z
  change scaledPhaseWeight ε 1 z * (scaledPhaseWeight ε (-1) z * (f : Phase → ℝ) z) = _
  rw [← mul_assoc, scaledPhaseWeight_mul_neg, one_mul]

/-- Multiplying by `⟨εv⟩` keeps a test in the same ball, and bounds its supremum and derivative by a
constant times those of `φ`. -/
private theorem exists_scaledWeightCore_bounds (ε R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : S), tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ z, ‖(φ : Phase → ℝ) z‖ ≤ D) → (∀ z, ‖fderiv ℝ (φ : Phase → ℝ) z‖ ≤ D) →
      let ψ := scaledWeightCore ε 1 φ
      tsupport (ψ : Phase → ℝ) ⊆ ball 0 R ∧
      (∀ z, ‖(ψ : Phase → ℝ) z‖ ≤ C * D) ∧
      (∀ z, ‖fderiv ℝ (ψ : Phase → ℝ) z‖ ≤ C * D) := by
  let W := scaledPhaseWeight ε 1
  have hW : ContDiff ℝ ∞ W := contDiff_scaledPhaseWeight ε 1
  have hK := isCompact_closedBall (0 : Phase) R
  obtain ⟨M, hM⟩ := (hK.image (hW.continuous.norm.add
    (hW.continuous_fderiv (by simp)).norm)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun φ hφ {D} hD h₀ h₁ => ?_⟩
  let ψ := scaledWeightCore ε 1 φ
  have hs : tsupport (ψ : Phase → ℝ) ⊆ tsupport (φ : Phase → ℝ) :=
    closure_mono (support_mul_subset_right (f := W) (g := (φ : Phase → ℝ)))
  refine ⟨hs.trans hφ, fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ tsupport (φ : Phase → ℝ)
    · have hm : ‖W z‖ + ‖fderiv ℝ W z‖ ≤ max M 0 :=
        (hM ⟨z, ball_subset_closedBall (hφ hz), rfl⟩).trans (le_max_left _ _)
      have h₀' : ‖W z‖ ≤ max M 0 := (le_add_of_nonneg_right (norm_nonneg _)).trans hm
      change ‖W z * (φ : Phase → ℝ) z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul h₀' (h₀ z) (norm_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs hz')), norm_zero]
      positivity
  · by_cases hz : z ∈ tsupport (φ : Phase → ℝ)
    · have hm : ‖W z‖ + ‖fderiv ℝ W z‖ ≤ max M 0 :=
        (hM ⟨z, ball_subset_closedBall (hφ hz), rfl⟩).trans (le_max_left _ _)
      change ‖fderiv ℝ (W * (φ : Phase → ℝ)) z‖ ≤ _
      rw [fderiv_mul (hW.differentiable (by simp) z)
        (φ.property.1.differentiable (by simp) z)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      calc
        _ ≤ ‖W z‖ * D + D * ‖fderiv ℝ W z‖ := add_le_add
          (mul_le_mul_of_nonneg_left (h₁ z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (h₀ z) (norm_nonneg _))
        _ = (‖W z‖ + ‖fderiv ℝ W z‖) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm hD
    · have hn : z ∉ tsupport (fderiv ℝ (ψ : Phase → ℝ)) := fun h =>
        hz (hs (tsupport_fderiv_subset ℝ h))
      have hzero := image_eq_zero_of_notMem_tsupport hn
      change ‖fderiv ℝ (ψ : Phase → ℝ) z‖ ≤ _
      rw [hzero, norm_zero]
      positivity

/-- The opposite scaled weights cancel in the physical pairing on core tests:
`(⟨εv⟩ φ, ⟨εv⟩^{-1} g) = (φ, g)`. -/
private theorem scaledWeightCore_physicalDual_eq
    (I : PhaseDerivativeSet 3 3) (p : A → ℝ) (ε : ℝ) (φ g : S) :
    phasePhysicalTestDual (scaledWeightCore ε 1 φ)
      (smoothEnergyLinear I p (scaledWeightCore ε (-1) g)) =
    phasePhysicalTestDual φ (smoothEnergyLinear I p g) := by
  rw [phasePhysicalTestDual_apply, phasePhysicalTestDual_apply]
  apply integral_congr_ae
  filter_upwards [(smoothEnergyLinear_spec I p (scaledWeightCore ε (-1) g)).1,
    (smoothEnergyLinear_spec I p g).1] with z hgz hg
  rw [hgz, hg]
  change (scaledPhaseWeight ε 1 z * (φ : Phase → ℝ) z) *
    (scaledPhaseWeight ε (-1) z * (g : Phase → ℝ) z) = _
  rw [mul_mul_mul_comm, scaledPhaseWeight_mul_neg, one_mul]

/-- Arithmetic step: resolve the two variational norm terms against the scaled test bound. -/
private theorem weightedRieszLift_normTerms_le {F C C₁ C₂ D₀ : ℝ}
    (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀) (hF : F ≤ C₂ * (C₁ * D₀)) :
    max (F / (1 / 2)) ((C * (F / (1 / 2)) + C₂ * (C₁ * D₀)) / (1 / 2)) ≤
      max (2 * (C₂ * C₁)) (2 * (C * (2 * (C₂ * C₁)) + C₂ * C₁)) * D₀ := by
  let D := C₂ * (C₁ * D₀)
  have hF' : F / (1 / 2) ≤ (2 * (C₂ * C₁)) * D₀ := by
    calc
      _ ≤ D / (1 / 2) := div_le_div_of_nonneg_right hF (by norm_num)
      _ = _ := by dsimp [D]; ring
  have hD' : (C * (F / (1 / 2)) + D) / (1 / 2) ≤
      (2 * (C * (2 * (C₂ * C₁)) + C₂ * C₁)) * D₀ := by
    refine (div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hF' hC) D) (by norm_num)).trans_eq ?_
    dsimp [D]
    ring
  exact max_le
    (hF'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD₀))
    (hD'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD₀))

/-- The weighted Riesz lift gains the orders and weight of the regularized test space, with a bound
in the compact test's order-zero and order-one seminorms, uniform over tests in a fixed ball. The
source is `F = (⟨εv⟩ φ, ·)`, whose norm and translation defect are bounded by
`exists_phasePhysicalTestDual_estimates_of_support` applied to `⟨εv⟩ φ`. -/
theorem exists_weightedRieszLift_on_ball {N M : ℕ} {p : A → ℝ} (hp : Antitone p) (R₀ : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (φ : S), tsupport (φ : Phase → ℝ) ⊆ ball 0 R₀ →
      ∀ {D₀ : ℝ}, 0 ≤ D₀ →
      (∀ z, ‖(φ : Phase → ℝ) z‖ ≤ D₀) → (∀ z, ‖fderiv ℝ (φ : Phase → ℝ) z‖ ≤ D₀) →
      ∃ v : RegularizedTestSpace N M p, ‖v‖ ≤ C₀ * D₀ ∧
        ∀ u, ⟪regularizedToEnergy N M p v, u⟫ = phasePhysicalTestDual φ u := by
  let I := derivativeOrders N M
  let I' := derivativeOrders (N + 1) (M + 1)
  let X := PhaseSobolevSpace I (w ∘ p)
  obtain ⟨ε, hε, hε', B, hB, ⟨C, hC, hTranslation⟩, hCore⟩ := exists_conjugatedPhaseEnergy (I :=
    I) hp
  obtain ⟨L, hL⟩ := exists_scaledInverseEnergyMultiplier I hp hε hε'
  obtain ⟨L', hL'⟩ := exists_scaledInverseEnergyMultiplier I' hp hε hε'
  obtain ⟨C₁, hC₁, hTest⟩ := exists_scaledWeightCore_bounds ε R₀
  obtain ⟨C₂, hC₂, hDual⟩ := exists_phasePhysicalTestDual_estimates_of_support (I := I) (p := p) R₀
  let C₃ := ‖L'‖ * Real.sqrt (Fintype.card (PhaseDerivativeIndex I'))
  let C₀ := C₃ * (max (2 * (C₂ * C₁)) (2 * (C * (2 * (C₂ * C₁)) + C₂ * C₁)))
  refine ⟨C₀, by positivity, fun φ hSupp {D₀} hD₀ hφ hφ' => ?_⟩
  let ψ := scaledWeightCore ε 1 φ
  let F : StrongDual ℝ X := phasePhysicalTestDual ψ
  obtain ⟨hψ, hψ₀, hψ₁⟩ := hTest φ hSupp hD₀ hφ hφ'
  obtain ⟨hFn, hF⟩ := hDual ψ hψ (by positivity : 0 ≤ C₁ * D₀)
    (by positivity : 0 ≤ C₁ * D₀) hψ₀ hψ₁
  let D := C₂ * (C₁ * D₀)
  obtain ⟨u, U, hEq, hU, hUn⟩ := exists_phaseEnergyVariationalSolution_enlargedOrders hp
    (B := B) (F := F) (by norm_num : 0 < (1 / 2 : ℝ)) hC (by positivity : 0 ≤ D)
    hB hTranslation hF
  let v : RegularizedTestSpace N M p := L' U
  let R : PhaseSobolevSpace I (w ∘ fun a => p a + 1) →L[ℝ] X :=
    energyRestriction (fun _ h => h) (fun _ _ => le_add_of_nonneg_right zero_le_one)
  have hRL (z : X) : (R (L z)).representative =ᵐ[volume] fun y =>
      scaledPhaseWeight ε (-1) y * z.representative y :=
    (energyRestriction_representative _ _ _).trans (hL z)
  have hRv : regularizedToEnergy N M p v = R (L u) := by
    apply PhaseSobolevSpace.ext_ae
    refine ((regularizedToEnergy_representative v).trans (hL' U)).trans ?_
    exact (Filter.EventuallyEq.rfl.mul hU :
      (scaledPhaseWeight ε (-1) * U.representative) =ᵐ[volume]
        (scaledPhaseWeight ε (-1) * u.representative)).trans (hRL u).symm
  have hRLcore (f : S) : R (L (smoothEnergyLinear I p f)) =
      smoothEnergyLinear I p (scaledWeightCore ε (-1) f) := by
    apply PhaseSobolevSpace.ext_ae
    refine (hRL _).trans ?_
    exact (Filter.EventuallyEq.rfl.mul (smoothEnergyLinear_spec I p f).1 :
      (scaledPhaseWeight ε (-1) * (smoothEnergyLinear I p f).representative) =ᵐ[volume]
        scaledPhaseWeight ε (-1) * (f : Phase → ℝ)).trans
        (smoothEnergyLinear_spec I p (scaledWeightCore ε (-1) f)).1.symm
  have hPair (g : S) (z : X) :
      B z (smoothEnergyLinear I p (scaledWeightCore ε (-1) g)) =
        ⟪R (L z), smoothEnergyLinear I p g⟫ := by
    let G : X → ℝ := fun z => B z (smoothEnergyLinear I p (scaledWeightCore ε (-1) g))
    let H : X → ℝ := fun z => ⟪R (L z), smoothEnergyLinear I p g⟫
    have hG : Continuous G := B.continuous.clm_apply continuous_const
    have hH : Continuous H := (R.continuous.comp L.continuous).inner continuous_const
    refine congrFun ((denseRange_smoothEnergyLinear I hp).equalizer hG hH (funext fun f => ?_)) z
    change B (smoothEnergyLinear I p f) (smoothEnergyLinear I p (scaledWeightCore ε (-1) g)) =
      ⟪R (L (smoothEnergyLinear I p f)), smoothEnergyLinear I p g⟫
    rw [hCore, scaledWeightCore_cancel, hRLcore]
  have hPhys (g : S) := scaledWeightCore_physicalDual_eq I p ε φ g
  refine ⟨v, ?_, fun z => ?_⟩
  · have hn := (L'.le_opNorm U).trans (mul_le_mul_of_nonneg_left hUn (norm_nonneg _))
    refine hn.trans ?_
    rw [← mul_assoc]
    change C₃ * _ ≤ (C₃ * _) * D₀
    rw [mul_assoc C₃]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C₃)
    exact weightedRieszLift_normTerms_le hC hD₀ hFn
  let G : X → ℝ := fun z => ⟪regularizedToEnergy N M p v, z⟫
  have hG : Continuous G := continuous_const.inner continuous_id
  refine congrFun ((denseRange_smoothEnergyLinear I hp).equalizer hG
    (phasePhysicalTestDual φ).continuous (funext fun g => ?_)) z
  change ⟪regularizedToEnergy N M p v, smoothEnergyLinear I p g⟫ =
    phasePhysicalTestDual φ (smoothEnergyLinear I p g)
  rw [hRv, ← hPair g u, hEq, hPhys]

/-- A compact physical test has its energy Riesz representative in the regularized test space. -/
theorem exists_weightedRieszLift {N M : ℕ} {p : A → ℝ} (hp : Antitone p) (φ : S) :
    ∃ v : RegularizedTestSpace N M p, ∀ u,
      ⟪regularizedToEnergy N M p v, u⟫ = phasePhysicalTestDual φ u := by
  obtain ⟨R, hR⟩ := φ.property.2.isCompact.isBounded.subset_ball (0 : Phase)
  obtain ⟨b, hb⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2
  obtain ⟨d, hd⟩ := (φ.property.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.property.2.fderiv (𝕜 := ℝ))
  obtain ⟨_, _, h⟩ := exists_weightedRieszLift_on_ball (N := N) (M := M) hp R
  obtain ⟨v, _, hv⟩ := h φ hR (D₀ := max (max b d) 0) (le_max_right _ _)
    (fun z => (hb z).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun z => (hd z).trans ((le_max_right _ _).trans (le_max_left _ _)))
  exact ⟨v, hv⟩

end KineticTheory.Boltzmann.AMUXY.JFA

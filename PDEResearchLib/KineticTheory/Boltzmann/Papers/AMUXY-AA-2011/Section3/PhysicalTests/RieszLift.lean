import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.ConjugatedWeights
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section3.PhysicalTests.ScaledTestAdjoint
/-! # Riesz lifts for compact physical tests -/
open Filter Function MeasureTheory Metric PDEResLib
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore
/-- Iterating Part I's inverse multiplier gains any finite integer weight
while preserving the weak derivative graph. -/
private theorem exists_integerInverseMultiplier (I : PhaseDerivativeSet 3 3)
    {p : A → ℝ} (hp : Antitone p) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (m : ℕ) :
    ∃ L : PhaseSobolevSpace I (w ∘ p) →L[ℝ] PhaseSobolevSpace I (w ∘ fun a => p a + m),
      ∀ u, (L u).representative =ᵐ[volume]
        fun z => scaledPhaseWeight ε (-(m : ℝ)) z * u.representative z := by
  induction m with
  | zero =>
    let R : PhaseSobolevSpace I (w ∘ p) →L[ℝ]
        PhaseSobolevSpace I (w ∘ fun a => p a + (0 : ℕ)) :=
      energyRestriction (fun _ h => h) (fun _ _ => by simp)
    refine ⟨R, fun u => (energyRestriction_representative _ _ u).trans
      (Eventually.of_forall fun z => ?_)⟩
    simp [scaledPhaseWeight]
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨U, hU⟩ := exists_scaledInverseEnergyMultiplier I
      (p := fun a => p a + m) (fun _ _ h => add_le_add (hp h) le_rfl) hε hε'
    let R : PhaseSobolevSpace I (w ∘ fun a => p a + m + 1) →L[ℝ]
        PhaseSobolevSpace I (w ∘ fun a => p a + (m + 1 : ℕ)) :=
      energyRestriction (fun _ h => h) (fun _ _ => by push_cast; rw [add_assoc])
    refine ⟨R.comp (U.comp L), fun u => ?_⟩
    have hR : (R (U (L u))).representative =ᵐ[volume] (U (L u)).representative :=
      energyRestriction_representative _ _ _
    filter_upwards [hR, hU (L u), hL u] with z hR hz hzu
    simp only [ContinuousLinearMap.comp_apply, hR, hz, hzu, ← mul_assoc]
    unfold scaledPhaseWeight
    rw [← Real.rpow_add (bracket_pos _)]
    congr 2
    push_cast
    ring
/-- On a fixed compact support, multiplication by the chosen polynomial
weight is bounded in the first two test seminorms. -/
private theorem exists_scaledWeightCore_bounds (ε d R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : S), tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ z, ‖(φ : Phase → ℝ) z‖ ≤ D) → (∀ z, ‖fderiv ℝ (φ : Phase → ℝ) z‖ ≤ D) →
      let ψ := scaledWeightCore ε d φ
      tsupport (ψ : Phase → ℝ) ⊆ ball 0 R ∧
      (∀ z, ‖(ψ : Phase → ℝ) z‖ ≤ C * D) ∧
      (∀ z, ‖fderiv ℝ (ψ : Phase → ℝ) z‖ ≤ C * D) := by
  let W := scaledPhaseWeight ε d
  have hW : ContDiff ℝ ∞ W := contDiff_scaledPhaseWeight ε d
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Phase) R).image
    (hW.continuous.norm.add (hW.continuous_fderiv (by simp)).norm)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun φ hφ {D} hD h₀ h₁ => ?_⟩
  let ψ := scaledWeightCore ε d φ
  have hs : tsupport (ψ : Phase → ℝ) ⊆ tsupport (φ : Phase → ℝ) :=
    closure_mono (support_mul_subset_right (f := W) (g := (φ : Phase → ℝ)))
  have hB {z : Phase} (hz : z ∈ tsupport (φ : Phase → ℝ)) :
      ‖W z‖ + ‖fderiv ℝ W z‖ ≤ max M 0 :=
    (hM ⟨z, ball_subset_closedBall (hφ hz), rfl⟩).trans (le_max_left _ _)
  refine ⟨hs.trans hφ, fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ tsupport (φ : Phase → ℝ)
    · change ‖W z * (φ : Phase → ℝ) z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans (hB hz))
        (h₀ z) (norm_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (hs hz')), norm_zero]
      positivity
  · by_cases hz : z ∈ tsupport (φ : Phase → ℝ)
    · change ‖fderiv ℝ (W * (φ : Phase → ℝ)) z‖ ≤ _
      rw [fderiv_mul (hW.differentiable (by simp) z) (φ.property.1.differentiable (by simp) z)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      calc
        _ ≤ ‖W z‖ * D + D * ‖fderiv ℝ W z‖ := add_le_add
          (mul_le_mul_of_nonneg_left (h₁ z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (h₀ z) (norm_nonneg _))
        _ = (‖W z‖ + ‖fderiv ℝ W z‖) * D := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hB hz) hD
    · have hn : z ∉ tsupport (fderiv ℝ (ψ : Phase → ℝ)) := fun h =>
        hz (hs (tsupport_fderiv_subset ℝ h))
      change ‖fderiv ℝ (ψ : Phase → ℝ) z‖ ≤ _
      rw [image_eq_zero_of_notMem_tsupport hn, norm_zero]
      positivity
/-- The Riesz representative of a compact physical test lies in the
auxiliary domain with one extra derivative and any fixed weight increment. -/
theorem exists_fixedRieszLift_on_ball {n : ℕ} {ℓ d : ℝ} (hd : 0 ≤ d)
    (c : A → ℝ) (hc : ∀ a, 0 < c a) (R₀ : ℝ) :
    let j : FixedEnergy (n + 1) (ℓ + d) →L[ℝ] FixedEnergy n ℓ :=
      energyRestriction (fun _ ha => ⟨ha.1.trans (Nat.le_succ _), ha.2.trans (Nat.le_succ _)⟩)
        (fun _ _ => le_add_of_nonneg_right hd)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : S), tsupport (φ : Phase → ℝ) ⊆ ball 0 R₀ →
      ∀ {D : ℝ}, 0 ≤ D →
      (∀ z, ‖(φ : Phase → ℝ) z‖ ≤ D) → (∀ z, ‖fderiv ℝ (φ : Phase → ℝ) z‖ ≤ D) →
      ∃ v : FixedEnergy (n + 1) (ℓ + d), ‖v‖ ≤ C * D ∧ ∀ u : FixedEnergy n ℓ,
        ⟪scaleEnergy c hc (j v), scaleEnergy c hc u⟫ = phasePhysicalTestDual φ u := by
  intro j
  obtain ⟨m, hm⟩ := exists_nat_ge d
  let p : A → ℝ := fun _ => ℓ
  let I := derivativeOrders n n
  let I' := derivativeOrders (n + 1) (n + 1)
  let X := FixedEnergy n ℓ
  let X' := FixedEnergy (n + 1) ℓ
  obtain ⟨ε, hε, hε', κ, hκ, B, hB, ⟨J, hJ, hLip⟩, hCore⟩ :=
    exists_fixedConjugatedEnergy (I := I) (p := p) antitone_const c hc m
  obtain ⟨L, hL⟩ := exists_integerInverseMultiplier I (p := p) antitone_const hε hε' m
  obtain ⟨L', hL'⟩ := exists_integerInverseMultiplier I' (p := p) antitone_const hε hε' m
  obtain ⟨C₀, hC₀, hTest⟩ := exists_scaledWeightCore_bounds ε m R₀
  obtain ⟨C₁, hC₁, hDual⟩ := exists_phasePhysicalTestDual_estimates_of_support
    (I := I) (p := p) R₀
  let R : FixedEnergy n (ℓ + m) →L[ℝ] X :=
    energyRestriction (fun _ h => h) (fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _))
  let R' : FixedEnergy (n + 1) (ℓ + m) →L[ℝ] FixedEnergy (n + 1) (ℓ + d) :=
    energyRestriction (fun _ h => h) (fun _ _ => add_le_add le_rfl hm)
  let P := C₁ * C₀
  let Q := Real.sqrt (Fintype.card (Ix I')) * max (P / κ) ((J * (P / κ) + P) / κ)
  let C := ‖R'‖ * ‖L'‖ * Q
  refine ⟨C, by unfold C Q P; positivity, fun φ hφ {D} hD h₀ h₁ => ?_⟩
  let ψ := scaledWeightCore ε m φ
  let F : StrongDual ℝ X := phasePhysicalTestDual ψ
  obtain ⟨hψ, hψ₀, hψ₁⟩ := hTest φ hφ hD h₀ h₁
  obtain ⟨hFn, hF⟩ := hDual ψ hψ (by positivity : 0 ≤ C₀ * D)
    (by positivity : 0 ≤ C₀ * D) hψ₀ hψ₁
  have hTranslation : ∀ u : X, ∀ y : Phase, ∀ hy : ‖(-y).2‖ ≤ 1 / 2,
      ‖y‖ ≤ 1 / 2 → |F (phaseEnergyTranslate (-y) hy u) - F u| ≤ P * D * ‖y‖ * ‖u‖ := by
    intro u y hy hy'
    simpa only [F, P, mul_assoc] using hF u y hy hy'
  obtain ⟨u, U, hEq, hU, hUn⟩ := exists_phaseEnergyVariationalSolution_enlargedOrders
    (p := p) antitone_const hκ hJ (show 0 ≤ P * D by unfold P; positivity) hB hLip hTranslation
  let v : FixedEnergy (n + 1) (ℓ + d) := R' (L' U)
  have hV (z : X) : (R (L z)).representative =ᵐ[volume]
      fun y => scaledPhaseWeight ε (-(m : ℝ)) y * z.representative y :=
    (energyRestriction_representative _ _ _).trans (hL z)
  have hv : j v = R (L u) := by
    apply PhaseSobolevSpace.ext_ae
    refine ((energyRestriction_representative _ _ v).trans
      ((energyRestriction_representative _ _ (L' U)).trans (hL' U))).trans ?_
    exact (EventuallyEq.rfl.mul hU :
      (fun y => scaledPhaseWeight ε (-(m : ℝ)) y * U.representative y) =ᵐ[volume]
        fun y => scaledPhaseWeight ε (-(m : ℝ)) y * u.representative y).trans (hV u).symm
  have hCoreV (f : S) : R (L (smoothEnergyLinear I p f)) =
      smoothEnergyLinear I p (scaledWeightCore ε (-(m : ℝ)) f) := by
    apply PhaseSobolevSpace.ext_ae
    refine (hV _).trans ?_
    exact ((EventuallyEq.rfl.mul (smoothEnergyLinear_spec I p f).1) :
      (fun y => scaledPhaseWeight ε (-(m : ℝ)) y *
        (smoothEnergyLinear I p f).representative y) =ᵐ[volume]
        fun y => scaledPhaseWeight ε (-(m : ℝ)) y * (f : Phase → ℝ) y).trans
        (smoothEnergyLinear_spec I p (scaledWeightCore ε (-(m : ℝ)) f)).1.symm
  have hCancel (g : S) : scaledWeightCore ε m (scaledWeightCore ε (-(m : ℝ)) g) = g := by
    apply Subtype.ext
    funext z
    change scaledPhaseWeight ε m z * (scaledPhaseWeight ε (-(m : ℝ)) z *
      (g : Phase → ℝ) z) = _
    rw [← mul_assoc, scaledPhaseWeight_mul_neg, one_mul]
  have hPair (g : S) (z : X) :
      B z (smoothEnergyLinear I p (scaledWeightCore ε (-(m : ℝ)) g)) =
        ⟪scaleEnergy c hc (R (L z)), scaleEnergy c hc (smoothEnergyLinear I p g)⟫ := by
    let G : X → ℝ := fun z => B z (smoothEnergyLinear I p (scaledWeightCore ε (-(m : ℝ)) g))
    let H : X → ℝ := fun z =>
      ⟪scaleEnergy c hc (R (L z)), scaleEnergy c hc (smoothEnergyLinear I p g)⟫
    have hG : Continuous G := B.continuous.clm_apply continuous_const
    have hH : Continuous H :=
      ((scaleEnergy c hc).continuous.comp (R.continuous.comp L.continuous)).inner continuous_const
    apply congrFun ((denseRange_smoothEnergyLinear I antitone_const).equalizer hG hH ?_) z
    funext f
    dsimp only [Function.comp_apply, G, H]
    rw [hCore, hCoreV, hCancel]
  have hLift (g : S) :
      ⟪scaleEnergy c hc (j v), scaleEnergy c hc (smoothEnergyLinear I p g)⟫ =
        phasePhysicalTestDual φ (smoothEnergyLinear I p g) := by
    rw [hv, ← hPair, hEq]
    change phasePhysicalTestDual ψ
      (smoothEnergyLinear I p (scaledWeightCore ε (-(m : ℝ)) g)) = _
    rw [phasePhysicalTestDual_apply, phasePhysicalTestDual_apply]
    apply integral_congr_ae
    filter_upwards [(smoothEnergyLinear_spec I p g).1,
      (smoothEnergyLinear_spec I p (scaledWeightCore ε (-(m : ℝ)) g)).1] with z hz hz'
    rw [hz, hz']
    change (scaledPhaseWeight ε m z * (φ : Phase → ℝ) z) *
      (scaledPhaseWeight ε (-(m : ℝ)) z * (g : Phase → ℝ) z) = _
    rw [mul_mul_mul_comm, scaledPhaseWeight_mul_neg, one_mul]
  refine ⟨v, ?_, fun z => ?_⟩
  · have hFn' : ‖F‖ ≤ P * D := by simpa only [F, P, mul_assoc] using hFn
    have hUn' : ‖U‖ ≤ Q * D := by
      have h₁ : ‖F‖ / κ ≤ (P / κ) * D := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hFn' hκ.le
      have h₂ : (J * (‖F‖ / κ) + P * D) / κ ≤ ((J * (P / κ) + P) / κ) * D := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hκ.le
        rw [add_mul]
        exact add_le_add ((mul_le_mul_of_nonneg_left h₁ hJ).trans_eq (mul_assoc ..).symm) le_rfl
      unfold Q
      rw [mul_assoc, max_mul_of_nonneg _ _ hD]
      exact hUn.trans (mul_le_mul_of_nonneg_left (max_le_max h₁ h₂) (Real.sqrt_nonneg _))
    refine (R'.le_opNorm (L' U)).trans ?_
    calc
      _ ≤ ‖R'‖ * (‖L'‖ * (Q * D)) :=
        mul_le_mul_of_nonneg_left ((L'.le_opNorm U).trans
          (mul_le_mul_of_nonneg_left hUn' (norm_nonneg _))) (norm_nonneg _)
      _ = C * D := by unfold C; ring
  · let G : X → ℝ := fun z => ⟪scaleEnergy c hc (j v), scaleEnergy c hc z⟫
    have hG : Continuous G := continuous_const.inner (scaleEnergy c hc).continuous
    exact congrFun ((denseRange_smoothEnergyLinear I antitone_const).equalizer hG
      (phasePhysicalTestDual φ).continuous (funext hLift)) z
end KineticTheory.Boltzmann.AMUXY.AA

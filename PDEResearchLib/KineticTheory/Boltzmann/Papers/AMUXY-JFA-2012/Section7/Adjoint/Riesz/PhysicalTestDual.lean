import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.ComponentForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.SmoothCollisionCore
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-! # Physical testing of a weighted phase energy field

A compact smooth test `φ` defines the functional `u ↦ ∫ φ u` on the weighted energy graph
`H(I, ⟨v⟩^p)`. It reads only the order-zero coordinate `⟨v⟩^{p(0)} u`, so on a ball it is bounded by
`C sup |φ|`. Its translation defect is bounded by `C sup |∇φ| · |d|`. These are the source estimates
in the variational problem that constructs the weighted Riesz lift (`WeightedRieszLift.lean`).

## Main results

* `phasePhysicalTestDual`: the functional `u ↦ ∫ φ u`.
* `exists_phasePhysicalTestDual_estimates_of_support`: the two bounds, uniform over tests supported
  in a fixed ball.
* `exists_phasePhysicalTestDual_translation_bound`: the translation bound for one test.

## Proof outline

The functional reads the order-zero component: `u = ⟨v⟩^{-p(0)} u₀` with `‖u₀‖_{L²} ≤ ‖u‖`. So
`∫ φ u = ⟨⟨v⟩^{-p(0)} φ, u₀⟩`. On the ball `B(0, R + 1)` the inverse weight is bounded, which gives
`C sup |φ|` (`physicalTestDual_coordinate_norm`). For the translation bound, the change of variables
moves the translation onto the test. Then `φ(· + d) - φ` is supported in `B(0, R + 1)` and bounded
by `sup |∇φ| · |d|` (`physicalTestDual_translation_support`).
-/

open Filter Function MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace I (w ∘ p)
local notation "S" => smoothCollisionCore

/-! ### The physical test functional -/

/-- Physical pairing `u ↦ ∫ φ u` with a smooth compact test, through the order-zero coordinate. -/
def phasePhysicalTestDual (φ : S) : StrongDual ℝ X :=
  (innerSL ℝ (weightedPhaseTest (w (p 0)) φ φ.property.1.continuous φ.property.2)).comp
    (phaseComponentCLM ⟨0, I.zero_mem⟩)

/-- `phasePhysicalTestDual φ u = ∫ φ(z) u(z) dz` on the physical representative. -/
theorem phasePhysicalTestDual_apply (φ : S) (u : X) :
    phasePhysicalTestDual φ u = ∫ z, (φ : Phase → ℝ) z * u.representative z := by
  let a : PhaseDerivativeIndex I := ⟨0, I.zero_mem⟩
  change ⟪weightedPhaseTest (w (p 0)) φ φ.property.1.continuous φ.property.2, u.components a⟫ = _
  rw [inner_weightedPhaseTest]
  have he : u.representative = unweightPhase (w (p 0)) (u.components a) :=
    phaseComponentRepresentative_apply _ _ a
  rw [he]

/-! ### Uniform bounds on a fixed ball -/

/-- Relate the norm in physical tests to the component norms: dividing a continuous `g` supported in
`B(0, R + 1)` by the order-zero weight gives an `L²` function of norm at most `C sup |g|`. -/
private theorem physicalTestDual_coordinate_norm {p : A → ℝ} (R : ℝ) :
    let W := w (p 0)
    let K := closedBall (0 : Phase) (R + 1)
    ∀ B₁ ∈ upperBounds ((fun x => ‖(W x.2)⁻¹‖) '' K),
      let B₂ := max B₁ 0
      let E := volume K ^ (1 / 2 : ℝ)
      E ≠ ⊤ → let C := E.toReal * B₂
      ∀ (g : Phase → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g),
        support g ⊆ K → ∀ {r : ℝ}, 0 ≤ r → (∀ z, ‖g z‖ ≤ r) →
          ‖weightedPhaseTest W g hg hgc‖ ≤ C * r := by
  intro W K B₁ hB₁ B₂ E hE C g hg hgc hgs r hr hgr
  let L := weightedPhaseTest W g hg hgc
  have hLe : ⇑L =ᵐ[volume] fun z => g z * (W z.2)⁻¹ := MemLp.coeFn_toLp _
  have hS : support (fun z => g z * (W z.2)⁻¹) ⊆ K :=
    (support_mul_subset_left _ _).trans hgs
  have he (z : Phase) : ‖g z * (W z.2)⁻¹‖ ≤ B₂ * r := by
    by_cases hz : z ∈ K
    · rw [norm_mul]
      have hW : ‖(W z.2)⁻¹‖ ≤ B₂ := (hB₁ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
      exact (mul_le_mul (hgr z) hW (norm_nonneg _) hr).trans_eq (mul_comm _ _)
    · have hz' : g z = 0 := by by_contra hn; exact hz (hgs hn)
      rw [hz', zero_mul, norm_zero]
      positivity
  have ht := eLpNorm_le_of_norm_le_of_support_subset (ν := volume) hS (ae_of_all _ he) 2
  rw [← eLpNorm_congr_ae hLe, ← Lp.enorm_def] at ht
  have ht' : ‖L‖ₑ ≤ E * ENNReal.ofReal (B₂ * r) := by
    simpa only [E, ENNReal.toReal_ofNat, one_div] using ht
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top) ht'
  rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at h

/-- A translation by at most one half keeps the support of `φ(· + d) - φ` in the enlarged ball
`B(0, R + 1)`. -/
private theorem physicalTestDual_translation_support (R : ℝ) (φ : S)
    (hR : tsupport (φ : Phase → ℝ) ⊆ ball 0 R) (d : Phase) (hsmall : ‖d‖ ≤ 1 / 2) :
    let K := closedBall (0 : Phase) (R + 1)
    let ψ (z : Phase) := (φ : Phase → ℝ) (z + d) - (φ : Phase → ℝ) z
    support ψ ⊆ K := by
  intro K ψ z hz
  have hz : ψ z ≠ 0 := hz
  by_cases hs : z ∈ tsupport (φ : Phase → ℝ)
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hR hs)
  · have hsd : z + d ∈ tsupport (φ : Phase → ℝ) := by
      by_contra hb
      exact hz (by simp [ψ, image_eq_zero_of_notMem_tsupport hs, image_eq_zero_of_notMem_tsupport
        hb])
    have hb : ‖z + d‖ < R := mem_ball_zero_iff.mp (hR hsd)
    have hle : ‖z‖ ≤ ‖z + d‖ + ‖d‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (z + d) d
    exact mem_closedBall_zero_iff.mpr (by linarith)

/-- The energy dual on a bounded phase support has a bound uniform in the supremum norm of the test,
and an order-one translation bound uniform in the supremum norm of its derivative. -/
theorem exists_phasePhysicalTestDual_estimates_of_support (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : S), tsupport (φ : Phase → ℝ) ⊆ ball 0 R →
      ∀ {A₀ B : ℝ}, 0 ≤ A₀ → 0 ≤ B →
      (∀ z, ‖(φ : Phase → ℝ) z‖ ≤ A₀) → (∀ z, ‖fderiv ℝ (φ : Phase → ℝ) z‖ ≤ B) →
      ‖(phasePhysicalTestDual φ : StrongDual ℝ X)‖ ≤ C * A₀ ∧
      ∀ (u : X) (d : Phase) (hd : ‖(-d).2‖ ≤ 1 / 2), ‖d‖ ≤ 1 / 2 →
        |phasePhysicalTestDual φ (phaseEnergyTranslate (-d) hd u) - phasePhysicalTestDual φ u| ≤
          (C * B) * ‖d‖ * ‖u‖ := by
  let a : PhaseDerivativeIndex I := ⟨0, I.zero_mem⟩
  let W := w (p 0)
  let K := closedBall (0 : Phase) (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B₁, hB₁⟩ := hK.bddAbove_image ((continuous_inv_phaseWeight (dx := 3) W).norm.continuousOn)
  let B₂ := max B₁ 0
  let E : ℝ≥0∞ := volume K ^ (1 / 2 : ℝ)
  have hE : E ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_ne_top
  let C := E.toReal * B₂
  have hC : 0 ≤ C := by positivity
  have normTest (g : Phase → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
      (hgs : support g ⊆ K) {r : ℝ} (hr : 0 ≤ r) (hgr : ∀ z, ‖g z‖ ≤ r) :
      ‖weightedPhaseTest W g hg hgc‖ ≤ C * r := by
    exact @physicalTestDual_coordinate_norm p R B₁ hB₁ hE g hg hgc hgs r hr hgr
  refine ⟨C, hC, fun φ hR {A₀ B} hA hB hφ hD => ⟨?_, fun u d hd hsmall => ?_⟩⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hA)
    intro u
    have hs : support (φ : Phase → ℝ) ⊆ K :=
      (subset_tsupport _).trans (hR.trans
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    change ‖⟪weightedPhaseTest W φ φ.property.1.continuous φ.property.2, u.components a⟫‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (normTest _ _ _ hs hA hφ) (PiLp.norm_apply_le _ a) (norm_nonneg _) (mul_nonneg hC hA))
  let ψ (z : Phase) := (φ : Phase → ℝ) (z + d) - (φ : Phase → ℝ) z
  have hψ : Continuous ψ := (φ.property.1.continuous.comp (continuous_id.add continuous_const)).sub
    φ.property.1.continuous
  have hψs : support ψ ⊆ K := by
    exact @physicalTestDual_translation_support R φ hR d hsmall
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hK hψs
  let L := weightedPhaseTest W ψ hψ hψc
  have hL : ‖L‖ ≤ C * B * ‖d‖ := by
    have hdBound (z : Phase) : ‖ψ z‖ ≤ B * ‖d‖ := by
      simpa only [ψ, add_sub_cancel_left] using
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => φ.property.1.differentiable (by simp) z) (fun z _ => hD z)
          (convex_univ : Convex ℝ (univ : Set Phase)) (mem_univ z) (mem_univ (z + d))
    exact (normTest _ _ _ hψs (by positivity) hdBound).trans_eq (by simp [C, mul_assoc])
  have he : phasePhysicalTestDual φ (phaseEnergyTranslate (-d) hd u) =
      ∫ z, (φ : Phase → ℝ) (z + d) * u.representative z := by
    rw [phasePhysicalTestDual_apply]
    calc
      _ = ∫ z, (φ : Phase → ℝ) z * u.representative (z + -d) := by
        apply integral_congr_ae
        exact (phaseEnergyTranslate_representative (-d) hd u).mono fun z hz => by
          dsimp only
          rw [hz]
      _ = _ := by
        let f (z : Phase) := (φ : Phase → ℝ) (z + d) * u.representative z
        rw [← (phaseTranslationPreserving (-d)).integral_comp (Homeomorph.addRight
          (-d)).measurableEmbedding f]
        change (∫ z, (φ : Phase → ℝ) z * u.representative (z + -d)) =
          ∫ z, (φ : Phase → ℝ) (z + -d + d) * u.representative (z + -d)
        simp only [neg_add_cancel_right]
  have hRep : u.representative = unweightPhase W (u.components a) :=
    phaseComponentRepresentative_apply _ _ a
  have hInt (g : Phase → ℝ) (hg : Continuous g) (hc : HasCompactSupport g) :
      Integrable (fun z => g z * u.representative z) := by
    refine (L2.integrable_inner (weightedPhaseTest W g hg hc) (u.components a)).congr ?_
    have he : ⇑(weightedPhaseTest W g hg hc) =ᵐ[volume] fun z => g z * (W z.2)⁻¹ :=
      MemLp.coeFn_toLp _
    filter_upwards [he] with z hz
    rw [Real.inner_apply, hz, mul_assoc, hRep]
    rfl
  have hShift : HasCompactSupport (fun z : Phase => (φ : Phase → ℝ) (z + d)) :=
    φ.property.2.comp_homeomorph (Homeomorph.addRight d)
  have hIshift : Integrable (fun z => (φ : Phase → ℝ) (z + d) * u.representative z) :=
    hInt _ (φ.property.1.continuous.comp (continuous_id.add continuous_const)) hShift
  rw [he, phasePhysicalTestDual_apply, ← integral_sub hIshift
    (hInt φ φ.property.1.continuous φ.property.2)]
  have hPair : (∫ z, (φ : Phase → ℝ) (z + d) * u.representative z - (φ :
    Phase → ℝ) z * u.representative z) =
      ⟪L, u.components a⟫ := by
    rw [inner_weightedPhaseTest]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change _ = ψ z * unweightPhase W (u.components a) z
      rw [← hRep]
      exact (sub_mul _ _ _).symm
  rw [hPair]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hL (PiLp.norm_apply_le _ a) (norm_nonneg _) (by positivity))

/-- A small translation of a compact test produces an order-one defect `C |d| ‖u‖` in the dual of
the weighted energy. -/
theorem exists_phasePhysicalTestDual_translation_bound (φ : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : X) (d : Phase) (hd : ‖(-d).2‖ ≤ 1 / 2),
      ‖d‖ ≤ 1 / 2 →
      |phasePhysicalTestDual φ (phaseEnergyTranslate (-d) hd u) - phasePhysicalTestDual φ u| ≤
        C * ‖d‖ * ‖u‖ := by
  obtain ⟨R, hR⟩ := φ.property.2.isCompact.isBounded.subset_ball (0 : Phase)
  obtain ⟨A₀, hA⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2
  obtain ⟨B, hB⟩ := (φ.property.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.property.2.fderiv (𝕜 := ℝ))
  obtain ⟨C, hC, h⟩ := exists_phasePhysicalTestDual_estimates_of_support (I := I) (p := p) R
  exact ⟨C * max B 0, by positivity,
    (h φ hR (A₀ := max A₀ 0) (B := max B 0) (by positivity) (by positivity)
      (fun z => (hA z).trans (le_max_left _ _)) (fun z => (hB z).trans (le_max_left _ _))).2⟩

end KineticTheory.Boltzmann.AMUXY.JFA

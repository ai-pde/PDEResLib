import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Localization
import PDEResearchLib.Toolkit.PDE.LinearEvolution.Duality.Limit

/-! # The localized forward Gårding inequality for (E1) -/

open MeasureTheory PDEResLib Set
open scoped NNReal ENNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace

/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "E[" m "," k "]" => forwardEnergySubmodule 0 m k

/-- The pivot pairing induced by the shifted operator `M • A - rate • ContinuousLinearMap.id ℝ H`.
-/
private def forwardPivotForm {V W H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : W →L[ℝ] H) (J : V →L[ℝ] H) (A : H →L[ℝ] H) (M rate : ℝ) :
    W →L[ℝ] V →L[ℝ] ℝ :=
  let B := M • A - rate • ContinuousLinearMap.id ℝ H
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip J).comp ((innerSL ℝ).comp (B.comp L))

/-- `forwardPivotForm L J A M rate u v` equals `M * ⟪A (L u), J v⟫_ℝ - rate * ⟪L u, J v⟫_ℝ`. -/
private theorem forwardPivotForm_apply {V W H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : W →L[ℝ] H) (J : V →L[ℝ] H) (A : H →L[ℝ] H) (M rate : ℝ) (u : W) (v : V) :
    forwardPivotForm L J A M rate u v = M * ⟪A (L u), J v⟫_ℝ - rate * ⟪L u, J v⟫_ℝ := by
  change ⟪M • A (L u) - rate • L u, J v⟫_ℝ = _
  simp only [inner_sub_left, real_inner_smul_left]

set_option maxHeartbeats 725000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pivot part of the polynomial Gårding form after exponential conjugation.
The time weight introduces the term with coefficient `-rate`. -/
def forwardLocalizedForm {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (M rate : ℝ) :
    W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ :=
  let L := forwardDissipationToEnergy m₀ k hs hγ
  let J := L.comp (forwardTrialToDissipation m₀ k hs₁ hγ₁)
  forwardPivotForm L J (forwardLocalization R hk) M rate

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The localized forward form is the localization pairing scaled by `M` minus the pivot pairing
scaled by the rate. -/
theorem forwardLocalizedForm_apply {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (M rate : ℝ)
    (u : W[s, γ, m₀, k]) (v : ForwardTrialSpace m₀ k) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let z := L (forwardTrialToDissipation m₀ k hs₁ hγ₁ v)
    forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate u v =
      M * ⟪forwardLocalization R hk (L u), z⟫_ℝ - rate * ⟪L u, z⟫_ℝ := by
  intro L z
  exact forwardPivotForm_apply L (L.comp (forwardTrialToDissipation m₀ k hs₁ hγ₁))
    (forwardLocalization R hk) M rate u v

/-- Assume `0 ≤ e`, `rate ≤ 1`, `q + a * z + β * j ≤ (D + C) * e`, and `(D + 1) * e ≤ a * z + M *
χ`. Then `β * j - C * e` is bounded above by `-q + (M * χ - rate * e)`. -/
private theorem localization_garding_arithmetic {D C a β rate M q e j z χ : ℝ}
    (he : 0 ≤ e) (hrate : rate ≤ 1)
    (hQ : q + a * z + β * j ≤ (D + C) * e)
    (hCut : (D + 1) * e ≤ a * z + M * χ) :
    β * j - C * e ≤ -q + (M * χ - rate * e) := by
  have h := mul_le_mul_of_nonneg_right hrate he
  linear_combination hQ + hCut + h

set_option maxHeartbeats 675000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On a trial vector the localized diagonal correction splits into a localization quadratic form
and a multiple of the squared pivot norm. -/
private theorem forwardLocalizedForm_self_apply {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (M rate : ℝ)
    (Q : W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (v : ForwardTrialSpace m₀ k) :
    let u := forwardTrialToDissipation m₀ k hs₁ hγ₁ v
    let z := forwardDissipationToEnergy m₀ k hs hγ u
    (-Q + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate) u v =
      -Q u v + (M * ⟪forwardLocalization R hk z, z⟫_ℝ - rate * ‖z‖ ^ 2) := by
  intro u z
  have hLoc := forwardLocalizedForm_apply hs hs₁ hγ hγ₁ R hk M rate u v
  have hMass : ⟪z, z⟫_ℝ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq _
  change -Q u v + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate u v = _
  exact congrArg (-Q u v + ·) (hLoc.trans (congrArg
    (fun x => M * ⟪forwardLocalization R hk z, z⟫_ℝ - rate * x) hMass))

/-- Assume `0 < N`, `0 ≤ β`, and `x ≤ N * E`. Then `β / N * x` is bounded above by `β * E`. -/
private theorem scaled_energy_controls_norm {N β x E : ℝ}
    (hN : 0 < N) (hβ : 0 ≤ β) (h : x ≤ N * E) : β / N * x ≤ β * E := by
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hN).2 (by nlinarith only [mul_le_mul_of_nonneg_left h hβ])

set_option maxHeartbeats 775000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The trial-vector estimate gives the Gårding bound for the sum of the collision and localized
forward forms. -/
private theorem forwardGarding_at_trial {s γ k a β D N rate C M : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (hN : 0 < N) (hβ : 0 ≤ β) (hrate : rate ≤ 1)
    (Q : W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
    (v : ForwardTrialSpace m₀ k) :
    let u := forwardTrialToDissipation m₀ k hs₁ hγ₁ v
    let z := forwardDissipationToEnergy m₀ k hs hγ u
    let J := WeightedJet.inclusion (s := 0) (t := s) (k := k + γ / 2)
      (l := k + γ / 2) hs le_rfl
    (D + 1) * ‖z‖ ^ 2 ≤ a * (J u.val).energy + M * ⟪forwardLocalization R hk z, z⟫_ℝ →
    ‖u‖ ^ 2 ≤ N * u.val.energy →
    Q u v + a * (J u.val).energy + β * u.val.energy ≤ (D + C) * ‖z‖ ^ 2 →
    β / N * ‖u‖ ^ 2 - C * ‖z‖ ^ 2 ≤
      (-Q + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate) u v := by
  intro u z J hCut hNorm hQ
  have h := localization_garding_arithmetic (sq_nonneg ‖z‖) hrate hQ hCut
  have he := scaled_energy_controls_norm hN hβ hNorm
  have hRHS := forwardLocalizedForm_self_apply hs hs₁ hγ hγ₁ R hk M rate Q v
  exact (sub_le_sub_right he _).trans (h.trans_eq hRHS.symm)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward Gårding bound for a continuous collision form with its diagonal estimate. -/
def ForwardGardingBound {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (a β D M c : ℝ) : Prop :=
  let L := forwardDissipationToEnergy m₀ k hs hγ
  let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
  let J := WeightedJet.inclusion (s := 0) (t := s) (k := k + γ / 2)
    (l := k + γ / 2) hs le_rfl
  ∀ (rate C : ℝ), rate ≤ 1 →
    ∀ (Q : W[s, γ, m₀, k] →L[ℝ] ForwardTrialSpace m₀ k →L[ℝ] ℝ)
      (v : ForwardTrialSpace m₀ k),
      let u := I v
      Q u v + a * (J u.val).energy + β * u.val.energy ≤ (D + C) * ‖L u‖ ^ 2 →
      c * ‖u‖ ^ 2 - C * ‖L u‖ ^ 2 ≤
        -Q u v + forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate u v

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two velocity dissipations in the collision diagonal and the cutoff absorption give
the forward Gårding inequality, with no constant term left in its time-dependent coefficient. -/
theorem exists_forwardGarding_of_collision_diagonal {s γ k a β D : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 < γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hk : 0 ≤ k - 2 * m₀) (ha : 0 < a) (hβ : 0 < β) :
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∃ c > (0 : ℝ),
      ForwardGardingBound hs hs₁ hγ.le hγ₁ R hk a β D M c := by
  have hCut := @exists_forwardLocalization_absorption s γ k a (D + 1) m₀ hs hγ ha hk
  dsimp only at hCut
  obtain ⟨R, M, hM, hCut⟩ := hCut
  obtain ⟨N, hN, hNorm⟩ := @exists_norm_sq_le_energy s m₀ (k + γ / 2)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  refine ⟨R, M, hM, β / N, div_pos hβ hN₀, ?_⟩
  intro rate C hrate Q v u hQ
  exact @forwardGarding_at_trial s γ k a β D N rate C M m₀ hs hs₁ hγ.le hγ₁ R hk
    hN₀ hβ.le hrate Q v (hCut u) (hNorm u.val).2 hQ

end KineticTheory.Boltzmann.AMSY

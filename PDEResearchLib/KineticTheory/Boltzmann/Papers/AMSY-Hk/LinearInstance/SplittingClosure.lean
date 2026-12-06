import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSplittingClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalBootstrap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardSolution

/-! # Closing the forward and Gaussian energy bounds for Theorem 1.2 -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

set_option synthInstance.maxHeartbeats 150000 in
/-- The bounds of (E1) and (E2) after identifying the polynomial solution.
The two mixed terms contribute through the weighted Gaussian dissipation
and the weighted polynomial supremum. -/
def FrameworkSplittingProfiles (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (ρ rate η A b N P Q B : ℝ) : Prop :=
  ∀ {T δ : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
    0 < T → δ ≤ ρ → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
    let ν := volume.restrict (Ioo 0 T)
    ∃ (p q : ℝ → WeightedJet 0 m₀ k) (E D G : ℝ),
      f =ᵐ[ν] (fun t => p t + q t) ∧ 0 ≤ E ∧ 0 ≤ D ∧ G ≤ A * D ∧
      E ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧ b * D ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧
      (∀ᵐ t ∂ν, (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤ E) ∧
      (∀ S ≥ 0, (∀ᵐ t ∂ν, ‖p t‖ ≤ Real.exp (-rate * t) * S) →
        ∀ᵐ t ∂ν, ‖q t‖ ≤ B * (Real.exp (-rate * t) * S)) ∧
      (∀ R > P * D, HasVelocityDissipation s γ T p R) ∧
      (∀ R > Q * G, HasVelocityDissipation s γ T q R)

/-- Choose a local radius for the two absorptions in the framework splitting. -/
theorem exists_framework_absorption_radius {δ C A b : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ρ ≤ 1 ∧ 4 * (C * ρ ^ 2) ≤ 1 ∧
      4 * (C * ρ ^ 2) * A ≤ b := by
  let x := 4 * (C + 1)
  let y := x * (A + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  let ρ := min δ (min 1 (min (1 / x) (b / y)))
  have hρ : 0 < ρ :=
    lt_min hδ (lt_min zero_lt_one (lt_min (div_pos zero_lt_one hx) (div_pos hb hy)))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ₁ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρx : ρ * x ≤ 1 := (le_div_iff₀ hx).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρy : ρ * y ≤ b := (le_div_iff₀ hy).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ.le]
  have hc : 4 * C ≤ x := by dsimp [x]; linarith
  have ha : (4 * C) * A ≤ y := by
    dsimp only [y]
    exact (mul_le_mul_of_nonneg_right hc hA).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx.le)
  have h₁ := mul_le_mul hc hsq (sq_nonneg ρ) hx.le
  have h₂ := mul_le_mul ha hsq (sq_nonneg ρ) hy.le
  exact ⟨ρ, hρ, hρδ, hρ₁, by nlinarith only [h₁, hρx], by nlinarith only [h₂, hρy]⟩

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The framework profiles supply the splitting premise of the continuation argument. -/
theorem finiteHorizonSplittingEstimate_of_framework_profiles {K : CollisionKernel 3}
    {s γ k ρ rate η A b N P Q B : ℝ} {m₀ : ℝ≥0}
    (hRate : 0 < rate) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hA : 0 ≤ A) (hb : 0 < b) (hN : 0 < N)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hSmallE : 4 * η ≤ 1) (hSmallD : 4 * η * A ≤ b)
    (hF : FrameworkSplittingProfiles K s γ m₀ k ρ rate η A b N P Q B) :
    FiniteHorizonSplittingEstimate K s γ m₀ k ρ := by
  apply finiteHorizonSplittingEstimate_of_energy_bounds
    (C := 0) (N := 4 * N) hRate hρ le_rfl hA hb (by positivity) hP hQ hB
    (by simp only [zero_mul]; positivity)
  intro T δ f₀ f hT hδ hzero hloc
  obtain ⟨p, q, E, D, G, he, hE, hD, hG, hSup, hDiss, hp, hq, hpD, hqD⟩ :=
    hF hT hδ hzero hloc
  have h := forward_absorb_gaussian_sup hE hD hη hG hSmallE hSmallD hSup hDiss
  have hED : E + b * D ≤ (4 * N) * ‖f₀‖ ^ 2 := h.trans_eq (by ring)
  have hE' := (le_add_of_nonneg_right (mul_nonneg hb.le hD)).trans hED
  refine ⟨p, q, fun _ => E, D, G, he, hD, hG, hE, ?_, ?_, hp, hq, hpD, hqD⟩
  · simpa only [zero_mul, add_zero] using hED
  · intro t ht
    simpa only [zero_mul, add_zero] using hE'

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The global conclusion of Theorem 1.2 conditional on the finite-horizon framework profiles. -/
theorem globalStabilityDecay_of_framework_profiles
    {K : CollisionKernel 3} {s γ a c C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ))
    (hProfiles : ∃ k₀ : ℝ, ∀ k ≥ k₀, ∃ ρ rate η A b N P Q B₀ : ℝ,
      0 < ρ ∧ 0 < rate ∧ 0 ≤ η ∧ 0 ≤ A ∧ 0 < b ∧ 0 < N ∧ 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧
      4 * η ≤ 1 ∧ 4 * η * A ≤ b ∧ FrameworkSplittingProfiles K s γ m₀ k ρ rate η A b N P Q B₀) :
    GlobalStabilityDecay K s γ m₀ := by
  apply globalStabilityDecay_of_splittingEstimate hK hfwd hk hkin hs₀ hs hγ hγ₁ ha hc hC hang hm₀
  obtain ⟨k₀, h⟩ := hProfiles
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨ρ, rate, η, A, b, N, P, Q, B₀, hρ, hRate, hη, hA, hb, hN, hP, hQ, hB, hS, hD, hF⟩ :=
    h k hk₀
  exact ⟨ρ, hρ,
    finiteHorizonSplittingEstimate_of_framework_profiles hRate hρ.le hη hA hb hN hP hQ hB hS hD hF⟩

end KineticTheory.Boltzmann.AMSY

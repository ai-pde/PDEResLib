import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Bootstrap.SplittingClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Bootstrap.Continuation
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.ForwardSolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # Closing the forward and Gaussian energy bounds for Theorem 1.2 -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- The bounds of (E1) and (E2) after identifying the polynomial solution.
The two mixed terms contribute through the weighted Gaussian dissipation
and the weighted polynomial supremum. -/
def FrameworkSplittingProfiles (K : CollisionKernel 3) (s γ : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (ρ rate η A b N P Q B : ℝ) : Prop :=
  ∀ {T δ : ℝ} {f₀ : PhaseSobolev 0 m₀ k} {f : ℝ → PhaseSobolev 0 m₀ k},
    0 < T → δ ≤ ρ → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
    let ν := volume.restrict (Ioo 0 T)
    ∃ (p q : ℝ → PhaseSobolev 0 m₀ k) (E D G : ℝ),
      f =ᵐ[ν] (fun t => p t + q t) ∧ 0 ≤ E ∧ 0 ≤ D ∧ G ≤ A * D ∧
      E ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧ b * D ≤ N * ‖f₀‖ ^ 2 + η * (G + E) ∧
      (∀ᵐ t ∂ν, (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤ E) ∧
      (∀ S ≥ 0, (∀ᵐ t ∂ν, ‖p t‖ ≤ Real.exp (-rate * t) * S) →
        ∀ᵐ t ∂ν, ‖q t‖ ≤ B * (Real.exp (-rate * t) * S)) ∧
      (∀ R > P * D, HasVelocityDissipation s γ T p R) ∧
      (∀ R > Q * G, HasVelocityDissipation s γ T q R)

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

/-- The global conclusion of Theorem 1.2 conditional on the finite-horizon framework profiles. -/
theorem globalStabilityDecay_of_framework_profiles
    {K : CollisionKernel 3} {s γ : ℝ} {m₀ : ℝ≥0}
    (hK : AMSYKernel K s γ)
    (hm₀ : max (4 * s) 1 < (m₀ : ℝ))
    (hProfiles : ∃ k₀ : ℝ, ∀ k ≥ k₀, ∃ ρ rate η A b N P Q B₀ : ℝ,
      0 < ρ ∧ 0 < rate ∧ 0 ≤ η ∧ 0 ≤ A ∧ 0 < b ∧ 0 < N ∧ 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧
      4 * η ≤ 1 ∧ 4 * η * A ≤ b ∧ FrameworkSplittingProfiles K s γ m₀ k ρ rate η A b N P Q B₀) :
    ComplexGlobalStabilityDecay K s γ m₀ := by
  apply globalStabilityDecay_of_splittingEstimate hK hm₀
  obtain ⟨k₀, h⟩ := hProfiles
  refine ⟨k₀, fun k hk₀ => ?_⟩
  obtain ⟨ρ, rate, η, A, b, N, P, Q, B₀, hρ, hRate, hη, hA, hb, hN, hP, hQ, hB, hS, hD, hF⟩ :=
    h k hk₀
  exact ⟨ρ, hρ,
    finiteHorizonSplittingEstimate_of_framework_profiles hRate hρ.le hη hA hb hN hP hQ hB hS hD hF⟩

end KineticTheory.Boltzmann.AMSY

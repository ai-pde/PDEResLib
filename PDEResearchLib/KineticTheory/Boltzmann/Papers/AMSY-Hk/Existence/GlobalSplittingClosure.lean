import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalBootstrap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalSplittingDissipation

/-! # Closing the finite-horizon energy and reconstructing the local solution -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `(Real.exp (rate * t) * ‖u‖) ^ 2 ≤ B`, then the norm of `u` is bounded above by `Real.exp
(-rate * t) * Real.sqrt B`. -/
private theorem decay_norm_of_weighted_sq {X : Type*} [NormedAddCommGroup X]
    {rate t B : ℝ} {u : X} (h : (Real.exp (rate * t) * ‖u‖) ^ 2 ≤ B) :
    ‖u‖ ≤ Real.exp (-rate * t) * Real.sqrt B := by
  have hB : 0 ≤ B := (sq_nonneg _).trans h
  have hh := le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt hB).symm) (Real.sqrt_nonneg B)
  have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (-rate * t))
  rwa [← mul_assoc, ← Real.exp_add, show -rate * t + rate * t = 0 by ring,
    Real.exp_zero, one_mul] at hmul

/-- Splitting the dissipation estimate into its component budgets yields the velocity dissipation
bound. -/
private theorem dissipation_budget_of_splitting {s γ T k D G P Q A : ℝ} {m₀ : ℝ≥0}
    {f p q : ℝ → WeightedJet 0 m₀ k}
    (hf : f =ᵐ[volume.restrict (Ioo 0 T)] fun t => p t + q t)
    (hp : ∀ R > P * D, HasVelocityDissipation s γ T p R)
    (hq : ∀ R > Q * G, HasVelocityDissipation s γ T q R)
    (hA : 2 * (P * D + Q * G) < A) :
    HasVelocityDissipation s γ T f A := by
  let ε := (A - 2 * (P * D + Q * G)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨u, hu, hEq, hD⟩ := (hp (P * D + ε) (by linarith)).add_splitting
    (hq (Q * G + ε) (by linarith))
  refine ⟨u, hu, ?_, hD.trans_le ?_⟩
  · filter_upwards [hf, hEq] with t ht he
    rw [ht]
    exact he
  · dsimp [ε]
    linarith

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The estimates (E1), (E2) and the Gaussian decay comparison imply the
finite-horizon bound required for continuation in Theorem 1.2. -/
theorem finiteHorizonSplittingEstimate_of_energy_bounds {K : CollisionKernel 3}
    {s γ k ρ rate C A b N P Q B : ℝ} {m₀ : ℝ≥0}
    (hRate : 0 < rate) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hb : 0 < b) (hN : 0 < N)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hSmall : C * ρ * (1 + A) ≤ b / 2)
    (hSplit : ∀ {T δ : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
      0 < T → δ ≤ ρ → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
      let ν := volume.restrict (Ioo 0 T)
      ∃ (p q : ℝ → WeightedJet 0 m₀ k) (E : ℝ → ℝ) (D G : ℝ),
        f =ᵐ[ν] (fun t => p t + q t) ∧ 0 ≤ D ∧
        G ≤ A * D ∧ 0 ≤ E T ∧
        E T + b * D ≤ N * ‖f₀‖ ^ 2 + C * ρ * (D + G) ∧
        (∀ t ∈ Ioo 0 T, E t ≤ N * ‖f₀‖ ^ 2 + C * ρ * (D + G)) ∧
        (∀ᵐ t ∂ν, (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤ E t) ∧
        (∀ S ≥ 0, (∀ᵐ t ∂ν, ‖p t‖ ≤ Real.exp (-rate * t) * S) →
          ∀ᵐ t ∂ν, ‖q t‖ ≤ B * (Real.exp (-rate * t) * S)) ∧
        (∀ R > P * D, HasVelocityDissipation s γ T p R) ∧
        (∀ R > Q * G, HasVelocityDissipation s γ T q R)) :
    FiniteHorizonSplittingEstimate K s γ m₀ k ρ := by
  let L := (1 + B) * Real.sqrt (2 * N)
  let D₀ := 1 + 2 * (P + Q * A) * (2 / b) * N
  refine ⟨rate, hRate, L, ?_, D₀, ?_, ?_⟩
  · dsimp [L]
    exact mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  · dsimp [D₀]
    positivity
  intro T δ f₀ f hT hδ hzero hlocal
  obtain ⟨p, q, E, D, G, heq, hD, hG, hET, hETD, hE, hp, hq, hpD, hqD⟩ :=
    hSplit hT hδ hzero hlocal
  obtain ⟨hd, henergy⟩ := splitting_energy_sup_and_integral_le
    (mul_nonneg hN.le (sq_nonneg ‖f₀‖)) hD hC hρ hb hG hSmall hET hETD hE
  let S := Real.sqrt (2 * N) * ‖f₀‖
  have hS : 0 ≤ S := by positivity
  have hp' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖p t‖ ≤ Real.exp (-rate * t) * S := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht htT
    have h := decay_norm_of_weighted_sq (ht.trans (henergy t htT))
    rw [show 2 * (N * ‖f₀‖ ^ 2) = (2 * N) * ‖f₀‖ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  refine ⟨?_, fun R hR => dissipation_budget_of_splitting heq hpD hqD ?_⟩
  · filter_upwards [heq, hp', hq S hS hp'] with t ht hpt hqt
    rw [ht]
    refine (norm_add_le _ _).trans ((add_le_add hpt hqt).trans_eq ?_)
    dsimp [L, S]
    ring
  · have hG' := mul_le_mul_of_nonneg_left hG hQ
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ P + Q * A by positivity)
    have hc : 2 * (P * D + Q * G) ≤ D₀ * ‖f₀‖ ^ 2 := by
      calc
        _ ≤ 2 * (P * D + Q * (A * D)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hG') (by norm_num)
        _ = 2 * ((P + Q * A) * D) := by ring
        _ ≤ 2 * ((P + Q * A) * (2 / b * (N * ‖f₀‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hd' (by norm_num)
        _ = (2 * (P + Q * A) * (2 / b) * N) * ‖f₀‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D₀]; linarith) (sq_nonneg _)
    exact hc.trans_lt hR

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weak-limit estimates used in (E1) may be passed separately for the
energy supremum and the full-horizon dissipation. The closure needs no
terminal trace of the weak limit at the highest velocity weight. -/
theorem finiteHorizonSplittingEstimate_of_separate_bounds {K : CollisionKernel 3}
    {s γ k ρ rate C A b N P Q B : ℝ} {m₀ : ℝ≥0}
    (hRate : 0 < rate) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hb : 0 < b) (hN : 0 < N)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hSmall : C * ρ * (1 + A) ≤ b / 2)
    (hSplit : ∀ {T δ : ℝ} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k},
      0 < T → δ ≤ ρ → f₀.HasZeroHydroMoments → IsLocalSolution K s γ T δ f₀ f →
      let ν := volume.restrict (Ioo 0 T)
      ∃ (p q : ℝ → WeightedJet 0 m₀ k) (D G : ℝ),
        f =ᵐ[ν] (fun t => p t + q t) ∧ 0 ≤ D ∧ G ≤ A * D ∧
        b * D ≤ N * ‖f₀‖ ^ 2 + C * ρ * (D + G) ∧
        (∀ᵐ t ∂ν, (Real.exp (rate * t) * ‖p t‖) ^ 2 ≤
          N * ‖f₀‖ ^ 2 + C * ρ * (D + G)) ∧
        (∀ S ≥ 0, (∀ᵐ t ∂ν, ‖p t‖ ≤ Real.exp (-rate * t) * S) →
          ∀ᵐ t ∂ν, ‖q t‖ ≤ B * (Real.exp (-rate * t) * S)) ∧
        (∀ R > P * D, HasVelocityDissipation s γ T p R) ∧
        (∀ R > Q * G, HasVelocityDissipation s γ T q R)) :
    FiniteHorizonSplittingEstimate K s γ m₀ k ρ := by
  apply finiteHorizonSplittingEstimate_of_energy_bounds hRate hρ hC hA hb hN hP hQ hB hSmall
  intro T δ f₀ f hT hδ hzero hlocal
  obtain ⟨p, q, D, G, he, hD, hG, hED, hp, hq, hpD, hqD⟩ := hSplit hT hδ hzero hlocal
  let U := N * ‖f₀‖ ^ 2 + C * ρ * (D + G)
  let E (t : ℝ) := if t < T then U else 0
  have hET : E T = 0 := if_neg (lt_irrefl T)
  have hE (t : ℝ) (ht : t ∈ Ioo 0 T) : E t = U := if_pos ht.2
  refine ⟨p, q, E, D, G, he, hD, hG, hET.ge, ?_, fun t ht => (hE t ht).le, ?_, hq, hpD, hqD⟩
  · simpa only [hET, zero_add] using hED
  · filter_upwards [hp, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htT
    exact ht.trans_eq (hE t htT).symm

end KineticTheory.Boltzmann.AMSY

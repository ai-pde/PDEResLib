import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightTransfer

/-! # Separating the kinetic factor in AMSY Lemma B.2 -/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {d : ℕ}

/-- Assume `‖σ‖ = 1`, `0 ≤ ⟪v - w, σ⟫`, and `0 ≤ γ`. Then `‖v - w‖ ^ γ` is bounded above by `4 ^ γ
* (bracket (postVel v w σ) ^ γ + bracket w ^ γ)`. -/
private theorem rpow_relative_le_bracket_postVel_add {v w σ : Vel d}
    (hσ : ‖σ‖ = 1) (hfwd : 0 ≤ ⟪v - w, σ⟫) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖v - w‖ ^ γ ≤
      4 ^ γ * (bracket (postVel v w σ) ^ γ + bracket w ^ γ) := by
  let p := postVel v w σ
  let A := bracket p
  let B := bracket w
  have h := half_norm_le_norm_postVel_zero hσ hfwd
  rw [← postVel_sub] at h
  have hr : ‖v - w‖ ≤ 4 * max A B := by
    linarith [norm_sub_le p w, norm_le_bracket p, norm_le_bracket w,
      le_max_left A B, le_max_right A B]
  refine (Real.rpow_le_rpow (norm_nonneg _) hr hγ).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (le_trans (bracket_pos p).le (le_max_left A B))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total A B with hab | hba
  · rw [max_eq_right hab]
    exact le_add_of_nonneg_left (bracket_rpow_nonneg _ _)
  · rw [max_eq_left hba]
    exact le_add_of_nonneg_right (bracket_rpow_nonneg _ _)

/-- Pointwise splitting of the integrand in Lemma B.2. The two main differences
carry the Maxwell-molecule kernel. The error costs only the second angular
moment and two powers of the background velocity. -/
theorem kinetic_mul_difference_sq_le {v w σ : Vel d} (hσ : ‖σ‖ = 1)
    (hfwd : 0 ≤ ⟪v - w, σ⟫) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₂ : γ ≤ 2)
    (g : Vel d → ℝ) :
    let p := postVel v w σ
    let u (x : Vel d) := bracket x ^ (γ / 2) * g x
    let θ := deviationAngle (v - w) σ
    ‖v - w‖ ^ γ * (g p - g v) ^ 2 ≤
      (2 * 4 ^ γ) * ((u p - u v) ^ 2 + bracket w ^ γ * (g p - g v) ^ 2 +
        (5 * (γ / 2)) ^ 2 * (u v) ^ 2 * bracket w ^ 2 * Real.sin (θ / 2) ^ 2) := by
  intro p u θ
  let a := γ / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hγa : a + a = γ := by dsimp [a]; ring
  have hwp (x : Vel d) : (bracket x ^ a) ^ 2 = bracket x ^ γ := by
    rw [pow_two, ← Real.rpow_add (bracket_pos x), hγa]
  have he : bracket p ^ a * (g p - g v) =
      (u p - u v) - (bracket p ^ a - bracket v ^ a) * g v := by
    dsimp only [u, a]
    ring
  have hsplit : bracket p ^ γ * (g p - g v) ^ 2 ≤
      2 * ((u p - u v) ^ 2 + ((bracket p ^ a - bracket v ^ a) * g v) ^ 2) := by
    rw [← hwp p, ← mul_pow, he]
    nlinarith only [sq_nonneg ((u p - u v) + (bracket p ^ a - bracket v ^ a) * g v)]
  have herror : ((bracket p ^ a - bracket v ^ a) * g v) ^ 2 ≤
      (5 * a) ^ 2 * (u v) ^ 2 * bracket w ^ 2 * Real.sin (θ / 2) ^ 2 := by
    have h := abs_bracket_rpow_postVel_sub_le_sin_half hσ hfwd ha ha'
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_
    simp only [u, a, θ, mul_pow]
    ring
  calc
    _ ≤ (4 ^ γ * (bracket p ^ γ + bracket w ^ γ)) * (g p - g v) ^ 2 :=
      mul_le_mul_of_nonneg_right (rpow_relative_le_bracket_postVel_add hσ hfwd hγ) (sq_nonneg _)
    _ = 4 ^ γ * (bracket p ^ γ * (g p - g v) ^ 2 + bracket w ^ γ * (g p - g v) ^ 2) := by ring
    _ ≤ 4 ^ γ * (2 * ((u p - u v) ^ 2 + bracket w ^ γ * (g p - g v) ^ 2 +
        (5 * a) ^ 2 * (u v) ^ 2 * bracket w ^ 2 * Real.sin (θ / 2) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hx := add_le_add_left
        (hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add_right herror _) (by norm_num)))
        (bracket w ^ γ * (g p - g v) ^ 2)
      have hn : 0 ≤ bracket w ^ γ * (g p - g v) ^ 2 :=
        mul_nonneg (bracket_rpow_nonneg _ _) (sq_nonneg _)
      linarith only [hx, hn]
    _ = _ := by dsimp [a]; ring

end KineticTheory.Boltzmann.AMSY

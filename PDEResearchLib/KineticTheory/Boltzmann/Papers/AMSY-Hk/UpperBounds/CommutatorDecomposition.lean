import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.WeightCommutatorGeometry
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightExpansion

/-! # Decomposition of the polynomial weight in AMSY Proposition 3.1 -/

open MeasureTheory PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- After subtracting the pure partner weight, the incoming diagonal weight,
and the odd displacement, the commutator has two mixed remainder monomials
and one regular angular term. This uses the mixed Taylor bound already for
(k ≥ 4). -/
theorem exists_abs_postVel_commutator_remainder_le {d : ℕ} {k : ℝ} (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : Vel d), ‖σ‖ = 1 →
      let θ := deviationAngle (v - w) σ
      let a := Real.cos (θ / 2)
      let b := Real.sin (θ / 2)
      let x := bracket v * a
      let y := bracket w * b
      |bracket (postVel v w σ) ^ k - x ^ k - y ^ k -
          k * bracket v ^ (k - 2) * a ^ k * ⟪w, postVel v w σ - v⟫| ≤
        C * (x ^ (k - 2) * y ^ 2 + x * y ^ (k - 1)) +
          k * x ^ (k - 2) * b ^ 2 * ‖w‖ * ‖v - w‖ := by
  obtain ⟨C, hC, hrem⟩ := exists_abs_postVel_weight_remainder_le
    (d := d) (p := k / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro v w σ hσ θ a b x y
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have ha : 0 ≤ a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [Real.pi_pos])
  have hx : 0 ≤ x := mul_nonneg (bracket_pos v).le ha
  have hy : 0 ≤ y := mul_nonneg (bracket_pos w).le hb
  have hsq (u : ℝ) (hu : 0 ≤ u) (p : ℝ) : (u ^ (2 : ℕ)) ^ p = u ^ (2 * p) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu]
    norm_num
  have hxy : x ^ (k - 2) = bracket v ^ (k - 2) * a ^ (k - 2) :=
    Real.mul_rpow (bracket_pos v).le ha
  have ha' : a ^ (k - 2) * a ^ (2 : ℕ) = a ^ k := by
    rw [← Real.rpow_natCast a 2,
      ← Real.rpow_add' ha (by push_cast; linarith : k - 2 + (2 : ℕ) ≠ 0)]
    congr 1
    norm_num
  have hy' : y ^ (k - 2) * y = y ^ (k - 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one y]
    rw [← Real.rpow_add' hy (by linarith : (k - 2) + 1 ≠ 0)]
    congr 1
    ring
  have hterm := hrem v w σ hσ
  dsimp only at hterm
  change |(bracket (postVel v w σ) ^ 2) ^ (k / 2) - (x ^ 2) ^ (k / 2) -
      (y ^ 2) ^ (k / 2) - k / 2 * (x ^ 2) ^ (k / 2 - 1) *
        (2 * ⟪v, tangentialDisplacement v w σ⟫)| ≤
    C * ((x ^ 2) ^ (k / 2 - 1) * y ^ 2 + x * ((y ^ 2) ^ (k / 2 - 1) * y)) at hterm
  rw [hsq _ (bracket_pos _).le, hsq _ hx, hsq _ hy, hsq _ hx, hsq _ hy,
    show (2 : ℝ) * (k / 2) = k by ring,
    show (2 : ℝ) * (k / 2 - 1) = k - 2 by ring, hy'] at hterm
  let p := postVel v w σ
  have hw : ⟪v, tangentialDisplacement v w σ⟫ = ⟪w, tangentialDisplacement v w σ⟫ :=
    sub_eq_zero.mp (by simpa only [inner_sub_left] using inner_tangentialDisplacement v w σ hσ)
  have ht : tangentialDisplacement v w σ = b ^ 2 • (p - w) + a ^ 2 • (p - v) :=
    tangentialDisplacement_eq_outgoing_sub v w σ
  have hsplit : k / 2 * x ^ (k - 2) * (2 * ⟪v, tangentialDisplacement v w σ⟫) =
      k * x ^ (k - 2) * b ^ 2 * ⟪w, p - w⟫ +
        k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫ := by
    rw [hw, ht, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have he : x ^ (k - 2) * a ^ 2 = bracket v ^ (k - 2) * a ^ k := by
      rw [hxy, mul_assoc, ha']
    calc
      _ = k * x ^ (k - 2) * b ^ 2 * ⟪w, p - w⟫ + k * (x ^ (k - 2) * a ^ 2) * ⟪w, p - v⟫ := by
        ring
      _ = _ := by rw [he]; ring
  rw [hsplit] at hterm
  let R := bracket p ^ k - x ^ k - y ^ k -
    (k * x ^ (k - 2) * b ^ 2 * ⟪w, p - w⟫ + k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫)
  let E := k * x ^ (k - 2) * b ^ 2
  have he : bracket p ^ k - x ^ k - y ^ k -
      k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫ = R + E * ⟪w, p - w⟫ := by
    unfold R E
    ring
  have hE : 0 ≤ E := mul_nonneg
    (mul_nonneg (by linarith) (Real.rpow_nonneg hx _)) (sq_nonneg _)
  change |bracket p ^ k - x ^ k - y ^ k -
      k * bracket v ^ (k - 2) * a ^ k * ⟪w, p - v⟫| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hterm ?_)
  rw [abs_mul, abs_of_nonneg hE, mul_assoc E]
  apply mul_le_mul_of_nonneg_left _ hE
  have hp : ‖p - w‖ ≤ ‖v - w‖ := by
    rw [show p - w = postVel (v - w) 0 σ from postVel_sub v w σ]
    exact norm_postVel_zero_le hσ
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

/-- The mixed terms and the even first-order term after absorbing the
hard-potential kinetic factor. One angular power is assigned to the singular
partner change and one to the regular incoming gain pairing. -/
theorem exists_kinetic_mul_abs_postVel_commutator_remainder_le {d : ℕ} {k γ : ℝ}
    (hk : 4 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : Vel d), ‖σ‖ = 1 →
      let θ := deviationAngle (v - w) σ
      let a := Real.cos (θ / 2)
      let b := Real.sin (θ / 2)
      ‖v - w‖ ^ γ * |bracket (postVel v w σ) ^ k - (bracket v * a) ^ k -
          (bracket w * b) ^ k - k * bracket v ^ (k - 2) * a ^ k * ⟪w, postVel v w σ - v⟫| ≤
        C * (θ ^ 2 * bracket v ^ k * bracket w ^ (2 + γ) +
          b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ k) := by
  obtain ⟨C, hC, h⟩ := exists_abs_postVel_commutator_remainder_le (d := d) hk
  have hk₀ : 0 ≤ k := by linarith
  refine ⟨C + k, add_nonneg hC hk₀, ?_⟩
  intro v w σ hσ θ a b
  let r := ‖v - w‖
  let x := bracket v * a
  let y := bracket w * b
  let A := θ ^ 2 * bracket v ^ k * bracket w ^ (2 + γ)
  let B := b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ k
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have ha : 0 ≤ a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hx : 0 ≤ x := mul_nonneg (bracket_pos _).le ha
  have hxle : x ≤ bracket v := mul_le_of_le_one_right (bracket_pos _).le (Real.cos_le_one _)
  have hs : b ≤ θ := (Real.sin_le (by linarith : 0 ≤ θ / 2)).trans (by linarith)
  have hθsq : b ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hb hs 2
  have hxp := Real.rpow_le_rpow hx hxle (by linarith : 0 ≤ k - 2)
  have hr : 0 ≤ r := norm_nonneg _
  have hrp : 0 ≤ r ^ γ := Real.rpow_nonneg hr _
  have hvp (q : ℝ) : 0 ≤ bracket v ^ q := bracket_rpow_nonneg _ _
  have hwp (q : ℝ) : 0 ≤ bracket w ^ q := bracket_rpow_nonneg _ _
  have hbp (q : ℝ) : 0 ≤ b ^ q := Real.rpow_nonneg hb _
  have hxp₀ (q : ℝ) : 0 ≤ x ^ q := Real.rpow_nonneg hx _
  have hB₀ : 0 ≤ B := mul_nonneg (mul_nonneg (hbp _) (hvp _)) (hwp _)
  have hrw (p : ℝ) (hp : 0 ≤ p) : r ^ p ≤ bracket v ^ p * bracket w ^ p := by
    rw [← Real.mul_rpow (bracket_pos v).le (bracket_pos w).le]
    exact Real.rpow_le_rpow hr (norm_sub_le_bracket_mul v w) hp
  have hA : r ^ γ * (x ^ (k - 2) * y ^ 2) ≤ A := by
    calc
      _ ≤ (bracket v ^ γ * bracket w ^ γ) * (bracket v ^ (k - 2) *
          (bracket w ^ 2 * θ ^ 2)) := by
        unfold y
        rw [mul_pow]
        exact mul_le_mul (hrw γ hγ₀)
          (mul_le_mul hxp (mul_le_mul_of_nonneg_left hθsq (sq_nonneg (bracket w)))
            (by positivity) (hvp _))
          (mul_nonneg (hxp₀ _) (by positivity)) (mul_nonneg (hvp _) (hwp _))
      _ = θ ^ 2 * bracket v ^ (k - 2 + γ) * bracket w ^ (2 + γ) := by
        rw [Real.rpow_add (bracket_pos v), Real.rpow_add (bracket_pos w), Real.rpow_two]
        ring
      _ ≤ A := by
        unfold A
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (bracket_rpow_mono (by linarith)) (sq_nonneg _)) (hwp _)
  have hB : r ^ γ * (x * y ^ (k - 1)) ≤ B := by
    calc
      _ ≤ (bracket v ^ γ * bracket w ^ γ) * (bracket v *
          (bracket w ^ (k - 1) * b ^ (k - 1))) := by
        unfold y
        rw [Real.mul_rpow (bracket_pos w).le hb]
        exact mul_le_mul (hrw γ hγ₀)
          (mul_le_mul_of_nonneg_right hxle (mul_nonneg (hwp _) (hbp _)))
          (mul_nonneg hx (mul_nonneg (hwp _) (hbp _))) (mul_nonneg (hvp _) (hwp _))
      _ = b ^ (k - 1) * bracket v ^ (1 + γ) * bracket w ^ (k - 1 + γ) := by
        rw [Real.rpow_add (bracket_pos v), Real.rpow_add (bracket_pos w), Real.rpow_one]
        ring
      _ ≤ B := by
        unfold B
        exact mul_le_mul_of_nonneg_left (bracket_rpow_mono (by linarith))
          (mul_nonneg (hbp _) (hvp _))
  have hEven : r ^ γ * (x ^ (k - 2) * b ^ 2 * ‖w‖ * r) ≤ A := by
    have he : r ^ γ * r = r ^ (γ + 1) := by
      rw [Real.rpow_add' hr (by linarith : γ + 1 ≠ 0), Real.rpow_one]
    calc
      _ = r ^ (γ + 1) * (x ^ (k - 2) * b ^ 2 * ‖w‖) := by rw [← he]; ring
      _ ≤ (bracket v ^ (γ + 1) * bracket w ^ (γ + 1)) *
          (bracket v ^ (k - 2) * θ ^ 2 * bracket w) := by
        exact mul_le_mul (hrw (γ + 1) (by linarith))
          (mul_le_mul (mul_le_mul hxp hθsq (sq_nonneg _) (hvp _)) (norm_le_bracket _)
            (norm_nonneg _) (mul_nonneg (hvp _) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg (hxp₀ _) (sq_nonneg _)) (norm_nonneg _))
          (mul_nonneg (hvp _) (hwp _))
      _ = θ ^ 2 * (bracket v ^ (k - 2) * bracket v ^ (γ + 1)) *
          (bracket w ^ (γ + 1) * bracket w) := by ring
      _ = θ ^ 2 * bracket v ^ (k - 2 + (γ + 1)) * bracket w ^ (2 + γ) := by
        rw [← Real.rpow_add (bracket_pos v), ← Real.rpow_add_one (bracket_pos w).ne',
          show (γ + 1) + 1 = 2 + γ by ring]
      _ ≤ A := by
        unfold A
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (bracket_rpow_mono (by linarith)) (sq_nonneg _)) (hwp _)
  refine (mul_le_mul_of_nonneg_left (h v w σ hσ) hrp).trans ?_
  change r ^ γ * (C * (x ^ (k - 2) * y ^ 2 + x * y ^ (k - 1)) +
    k * x ^ (k - 2) * b ^ 2 * ‖w‖ * r) ≤ (C + k) * (A + B)
  calc
    _ = C * (r ^ γ * (x ^ (k - 2) * y ^ 2) + r ^ γ * (x * y ^ (k - 1))) +
        k * (r ^ γ * (x ^ (k - 2) * b ^ 2 * ‖w‖ * r)) := by ring
    _ ≤ C * (A + B) + k * A := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hA hB) hC) (mul_le_mul_of_nonneg_left hEven hk₀)
    _ ≤ (C + k) * (A + B) := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB₀) hk₀)

end KineticTheory.Boltzmann.AMSY

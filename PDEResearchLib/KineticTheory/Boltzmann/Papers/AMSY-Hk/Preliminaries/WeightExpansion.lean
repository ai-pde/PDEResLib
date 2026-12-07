import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorSegment

/-! # Taylor expansion of the weight in AMSY (2.5) -/

open Set PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `z ∈ uIcc a b`, then the norm of `z - a` is bounded above by the norm of `b - a`. -/
private theorem norm_sub_left_le_of_mem_uIcc {a b z : ℝ} (hz : z ∈ uIcc a b) :
    ‖z - a‖ ≤ ‖b - a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact sub_le_sub_right hz.2 _
  · rw [uIcc_comm a b, uIcc_of_le hba] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hba),
      neg_sub, neg_sub]
    exact sub_le_sub_left hz.1 _

/-- First-order Taylor expansion for a nonnegative real power on the interval between
its two arguments. The quadratic error uses only the larger endpoint. -/
private theorem abs_rpow_sub_sub_linear_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 2 ≤ p) :
    |b ^ p - a ^ p - p * a ^ (p - 1) * (b - a)| ≤
      p * (p - 1) * (max a b) ^ (p - 2) * (b - a) ^ 2 := by
  let S := uIcc a b
  let C := p * (p - 1) * (max a b) ^ (p - 2)
  let D (z : ℝ) := p * z ^ (p - 1)
  let R (z : ℝ) := z ^ p - a ^ p - D a * (z - a)
  have hD (z : ℝ) : HasDerivAt D (p * ((p - 1) * z ^ (p - 1 - 1))) z :=
    (Real.hasDerivAt_rpow_const (p := p - 1) (x := z) (Or.inr (by linarith))).const_mul p
  have hcoef : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  have hDle (z : ℝ) (hz : z ∈ S) : ‖p * ((p - 1) * z ^ (p - 1 - 1))‖ ≤ C := by
    have hz₀ : 0 ≤ z := (le_min ha hb).trans hz.1
    have hp₂ : 0 ≤ p - 2 := by linarith
    rw [show p - 1 - 1 = p - 2 by ring, ← mul_assoc]
    rw [Real.norm_of_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hz₀ _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz₀ hz.2 hp₂) hcoef
  have hR (z : ℝ) : HasDerivAt R (D z - D a) z := by
    have hpow := Real.hasDerivAt_rpow_const (p := p) (x := z) (Or.inr (by linarith))
    have hlin : HasDerivAt (fun x : ℝ => D a * (x - a)) (D a) z := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id z).sub_const a).const_mul (D a)
    exact (hpow.sub_const (a ^ p)).sub hlin
  have hRle (z : ℝ) (hz : z ∈ S) : ‖D z - D a‖ ≤ C * ‖b - a‖ := by
    have he := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hD x).hasDerivWithinAt) hDle left_mem_uIcc hz
    have hC : 0 ≤ C := mul_nonneg hcoef (Real.rpow_nonneg (ha.trans (le_max_left a b)) _)
    exact he.trans (mul_le_mul_of_nonneg_left (norm_sub_left_le_of_mem_uIcc hz) hC)
  have hrem := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hR z).hasDerivWithinAt) hRle left_mem_uIcc right_mem_uIcc
  have hzero : R a = 0 := by simp [R]
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at hrem
  exact hrem

/-- AMSY (2.5), in endpoint remainder form. The linear term separates into the
incoming partner's contribution and the perpendicular displacement. -/
theorem abs_postVel_weight_taylor_le {d : ℕ} (v w σ : Vel d) (hσ : ‖σ‖ = 1)
    {p : ℝ} (hp : 2 ≤ p) :
    let θ := deviationAngle (v - w) σ
    let A := bracket v ^ 2 * Real.cos (θ / 2) ^ 2
    let B := bracket (postVel v w σ) ^ 2
    let D := bracket w ^ 2 * Real.sin (θ / 2) ^ 2 + 2 * ⟪v, tangentialDisplacement v w σ⟫
    |B ^ p - A ^ p - p * A ^ (p - 1) * D| ≤
      p * (p - 1) * (max A B) ^ (p - 2) * D ^ 2 := by
  intro θ A B D
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ B := sq_nonneg _
  have hD : B - A = D := by
    dsimp [A, B, D, θ]
    linarith only [bracket_sq_postVel v w σ hσ]
  simpa only [hD] using abs_rpow_sub_sub_linear_le ha hb hp

/-- Assume `0 ≤ a`, `0 ≤ b`, and `1 ≤ p`. Then the absolute value of `b ^ p - a ^ p` is bounded
above by `p * (max a b) ^ (p - 1) * |b - a|`. -/
private theorem abs_rpow_sub_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    |b ^ p - a ^ p| ≤ p * (max a b) ^ (p - 1) * |b - a| := by
  have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x := by
    exact Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have hbnd (x : ℝ) (hx : x ∈ uIcc a b) :
      ‖p * x ^ (p - 1)‖ ≤ p * (max a b) ^ (p - 1) := by
    have hx₀ : 0 ≤ x := (le_min ha hb).trans hx.1
    have hp₀ : 0 ≤ p := zero_le_one.trans hp
    rw [Real.norm_of_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg hx₀ _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀ hx.2 (sub_nonneg.mpr hp)) hp₀
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hderiv x).hasDerivWithinAt) hbnd left_mem_uIcc right_mem_uIcc

/-- A two-term remainder bound. Comparing the two squared weights before
Taylor expansion isolates the large partner-velocity monomial. -/
private theorem exists_abs_rpow_mixed_remainder_le {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x y e B : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ B →
      B = x ^ 2 + y ^ 2 + e → |e| ≤ 4 * x * y →
      |B ^ p - (x ^ 2) ^ p - (y ^ 2) ^ p - p * (x ^ 2) ^ (p - 1) * e| ≤
        C * ((x ^ 2) ^ (p - 1) * y ^ 2 + x * ((y ^ 2) ^ (p - 1) * y)) := by
  have hp₀ : 0 ≤ p := by linarith
  have hp₁ : 0 ≤ p - 1 := by linarith
  have hp₂ : 0 ≤ p - 2 := by linarith
  let C₁ := p * (p - 1) * 6 ^ (p - 2) * 25 + p + 1
  let C₂ := p * 6 ^ (p - 1) * 5 + 1 + 4 * p
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro x y e B hx hy hB₀ hB he
  have hBdiff₁ : B - x ^ 2 = y ^ 2 + e := by linarith
  have hBdiff₂ : B - y ^ 2 = x ^ 2 + e := by linarith
  have he' : e ≤ 4 * x * y := (le_abs_self e).trans he
  have hxp : 0 ≤ (x ^ 2) ^ (p - 1) := Real.rpow_nonneg (sq_nonneg _) _
  have hyp : 0 ≤ (y ^ 2) ^ (p - 1) := Real.rpow_nonneg (sq_nonneg _) _
  have hpw (z : ℝ) : (z ^ 2) ^ p = (z ^ 2) ^ (p - 1) * z ^ 2 := by
    nth_rw 1 [show p = p - 1 + 1 by ring]
    rw [Real.rpow_add' (sq_nonneg _) (by linarith), Real.rpow_one]
  rcases le_total y x with hyx | hxy
  · have hySq : y ^ 2 ≤ x * y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hyx)]
    have hxySq : x * y ≤ x ^ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hyx)]
    have hmax : max (x ^ 2) B ≤ 6 * x ^ 2 := max_le (by nlinarith) (by linarith)
    have hdiff : |B - x ^ 2| ≤ 5 * x * y := by
      rw [hBdiff₁]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    have hmaxpow : (max (x ^ 2) B) ^ (p - 2) ≤ 6 ^ (p - 2) * (x ^ 2) ^ (p - 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg _)]
      exact Real.rpow_le_rpow ((sq_nonneg x).trans (le_max_left _ _)) hmax hp₂
    have hdiffsq : (B - x ^ 2) ^ 2 ≤ (5 * x * y) ^ 2 := by
      rw [← sq_abs (B - x ^ 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have htail : (y ^ 2) ^ p ≤ (x ^ 2) ^ (p - 1) * y ^ 2 := by
      rw [hpw]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sq_nonneg _) (hySq.trans hxySq) hp₁) (sq_nonneg _)
    have hTaylor := abs_rpow_sub_sub_linear_le (sq_nonneg x) hB₀ hp
    have hr : (x ^ 2) ^ (p - 2) * x ^ 2 = (x ^ 2) ^ (p - 1) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add' (sq_nonneg _) (by linarith),
        Real.rpow_one]
    have hT : |B ^ p - (x ^ 2) ^ p - p * (x ^ 2) ^ (p - 1) * (B - x ^ 2)| ≤
        (p * (p - 1) * 6 ^ (p - 2) * 25) * ((x ^ 2) ^ (p - 1) * y ^ 2) := by
      refine hTaylor.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hmaxpow
        (mul_nonneg hp₀ hp₁)) hdiffsq (sq_nonneg _) (by positivity)).trans_eq ?_)
      calc
        _ = (p * (p - 1) * 6 ^ (p - 2) * 25) * (((x ^ 2) ^ (p - 2) * x ^ 2) * y ^ 2) :=
          by ring
        _ = _ := by rw [hr]
    calc
      _ = |(B ^ p - (x ^ 2) ^ p - p * (x ^ 2) ^ (p - 1) * (B - x ^ 2)) +
          (p * (x ^ 2) ^ (p - 1) * y ^ 2 - (y ^ 2) ^ p)| := by rw [hBdiff₁]; ring_nf
      _ ≤ _ + |p * (x ^ 2) ^ (p - 1) * y ^ 2 - (y ^ 2) ^ p| := abs_add_le _ _
      _ ≤ C₁ * ((x ^ 2) ^ (p - 1) * y ^ 2) := by
        refine (add_le_add hT (abs_sub _ _)).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ p * (x ^ 2) ^ (p - 1) * y ^ 2),
          abs_of_nonneg (Real.rpow_nonneg (sq_nonneg y) _)]
        exact (add_le_add le_rfl (add_le_add le_rfl htail)).trans_eq (by unfold C₁; ring)
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right hC₂)
        (le_add_of_nonneg_right (by positivity)) (by positivity) (add_nonneg hC₁ hC₂)
  · have hxSq : x ^ 2 ≤ x * y := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
    have hxySq : x * y ≤ y ^ 2 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hxy)]
    have hmax : max (y ^ 2) B ≤ 6 * y ^ 2 := max_le (by nlinarith) (by linarith)
    have hdiff : |B - y ^ 2| ≤ 5 * x * y := by
      rw [hBdiff₂]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    have hmaxpow : (max (y ^ 2) B) ^ (p - 1) ≤ 6 ^ (p - 1) * (y ^ 2) ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg _)]
      exact Real.rpow_le_rpow ((sq_nonneg y).trans (le_max_left _ _)) hmax hp₁
    have hpowle : (x ^ 2) ^ (p - 1) ≤ (y ^ 2) ^ (p - 1) :=
      Real.rpow_le_rpow (sq_nonneg _) (hxSq.trans hxySq) hp₁
    have htail : (x ^ 2) ^ p ≤ x * ((y ^ 2) ^ (p - 1) * y) := by
      rw [hpw]
      exact (mul_le_mul hpowle hxSq (sq_nonneg _) hyp).trans_eq (by ring)
    have hlin : |p * (x ^ 2) ^ (p - 1) * e| ≤ 4 * p * (x * ((y ^ 2) ^ (p - 1) * y)) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hp₀ hxp)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpowle hp₀) he (abs_nonneg _)
        (mul_nonneg hp₀ hyp)).trans_eq (by ring)
    have hT : |B ^ p - (y ^ 2) ^ p| ≤
        (p * 6 ^ (p - 1) * 5) * (x * ((y ^ 2) ^ (p - 1) * y)) := by
      refine (abs_rpow_sub_le (sq_nonneg y) hB₀ (by linarith)).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hmaxpow hp₀) hdiff (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    calc
      _ = |(B ^ p - (y ^ 2) ^ p) - (x ^ 2) ^ p - p * (x ^ 2) ^ (p - 1) * e| := by ring_nf
      _ ≤ _ + |p * (x ^ 2) ^ (p - 1) * e| := abs_sub _ _
      _ ≤ C₂ * (x * ((y ^ 2) ^ (p - 1) * y)) := by
        refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg x) _)]
        exact (add_le_add (add_le_add hT htail) hlin).trans_eq (by unfold C₂; ring)
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC₁)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (add_nonneg hC₁ hC₂)

/-- AMSY (2.3)–(2.4) in the form needed by Proposition 3.1. With the two
pure powers and the first angular term removed, only the two mixed
monomials remain. The higher-angle power in the first monomial is retained. -/
theorem exists_abs_postVel_weight_remainder_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v w σ : Vel d), ‖σ‖ = 1 →
      let θ := deviationAngle (v - w) σ
      let x := bracket v * Real.cos (θ / 2)
      let y := bracket w * Real.sin (θ / 2)
      let e := 2 * ⟪v, tangentialDisplacement v w σ⟫
      |(bracket (postVel v w σ) ^ 2) ^ p - (x ^ 2) ^ p - (y ^ 2) ^ p -
          p * (x ^ 2) ^ (p - 1) * e| ≤
        C * ((x ^ 2) ^ (p - 1) * y ^ 2 + x * ((y ^ 2) ^ (p - 1) * y)) := by
  obtain ⟨C, hC, h⟩ := exists_abs_rpow_mixed_remainder_le hp
  refine ⟨C, hC, ?_⟩
  intro v w σ hσ θ x y e
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hx : 0 ≤ x := mul_nonneg (bracket_pos v).le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hy : 0 ≤ y := mul_nonneg (bracket_pos w).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  refine h hx hy (sq_nonneg _) ?_ (abs_twice_inner_tangentialDisplacement_le v w σ hσ)
  simpa only [x, y, e, θ, mul_pow] using bracket_sq_postVel v w σ hσ

/-- The incoming diagonal term in (3.7) has a quadratic angular factor. -/
theorem abs_bracket_cos_rpow_sub_le {d : ℕ} (v : Vel d) {k θ : ℝ}
    (hk : 1 ≤ k) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi) :
    |(bracket v * Real.cos (θ / 2)) ^ k - bracket v ^ k| ≤
      k / 8 * θ ^ 2 * bracket v ^ k := by
  let c := Real.cos (θ / 2)
  have hc : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hce : c ≤ 1 := Real.cos_le_one _
  have h := abs_rpow_sub_le (a := 1) (b := c) zero_le_one hc hk
  rw [max_eq_left hce, Real.one_rpow, Real.one_rpow, mul_one,
    abs_of_nonpos (sub_nonpos.mpr hce), neg_sub] at h
  have hcθ : 1 - c ≤ θ ^ 2 / 8 := by
    have he := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
    dsimp [c]
    linarith
  change |(bracket v * c) ^ k - bracket v ^ k| ≤ _
  rw [Real.mul_rpow (bracket_pos v).le hc, ← mul_sub_one, abs_mul,
    abs_of_nonneg (bracket_rpow_nonneg v k)]
  have he : |c ^ k - 1| ≤ k * (θ ^ 2 / 8) :=
    h.trans (mul_le_mul_of_nonneg_left hcθ (zero_le_one.trans hk))
  exact (mul_le_mul_of_nonneg_left he (bracket_rpow_nonneg v k)).trans_eq (by ring)

end KineticTheory.Boltzmann.AMSY

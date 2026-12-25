import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

/-!
# Longitudinal Gaussian averages

A bounded translation preserves arbitrary polynomial decay of a Gaussian.
Integration against an integrable power on the tail gives decay of that
same order. These are the longitudinal bounds used in AMUXY JFA (2012),
Proposition 2.10.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PDEResLib

/-- A Gaussian with a shift of magnitude at most one has uniform polynomial decay. -/
theorem exists_exp_sub_sq_le_bracket_rpow (q : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a t : ℝ, |t| ≤ 1 →
      Real.exp (-(ρ * (a - t) ^ 2)) ≤ C * bracket a ^ (-q) := by
  obtain ⟨D, hD, hdec⟩ := bracket_pow_mul_exp_le (E := ℝ) (2 * ⌈|q|⌉₊)
    (show 0 < ρ / 2 by positivity)
  refine ⟨Real.exp ρ * D, by positivity, fun a t ht => ?_⟩
  have hsq : a ^ 2 / 2 ≤ (a - t) ^ 2 + 1 := by
    have ht2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, one_pow] at ht2
    nlinarith [sq_nonneg (a - 2 * t)]
  have he : Real.exp (-(ρ * (a - t) ^ 2)) ≤ Real.exp ρ * Real.exp (-(ρ / 2 * a ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hρ.le]
  have hbr : bracket a ^ q * Real.exp (-(ρ / 2 * a ^ 2)) ≤ D := by
    have hda := hdec a
    simp only [Real.norm_eq_abs, sq_abs] at hda
    exact (mul_le_mul_of_nonneg_right (bracket_rpow_le_pow a q) (Real.exp_nonneg _)).trans
      (hda.trans (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg a))))))
  have hbound : Real.exp (-(ρ / 2 * a ^ 2)) ≤ D * bracket a ^ (-q) := by
    rw [Real.rpow_neg (bracket_pos a).le, ← div_eq_mul_inv, le_div_iff₀ (bracket_rpow_pos _ _)]
    simpa only [mul_comm] using hbr
  exact he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _))

/-- Integrating the Gaussian over collision lengths below one preserves
any prescribed polynomial decay, including after translation by the length. -/
theorem exists_lintegral_Ioo_rpow_mul_exp_sub_sq_le {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (q : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a : ℝ,
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal
        (t ^ (δ - 1) * (Real.exp (-(ρ * (a - t) ^ 2)) + Real.exp (-(ρ * a ^ 2))))) ≤
        C * ENNReal.ofReal (bracket a ^ (-q)) := by
  obtain ⟨D, hD, hd⟩ := exists_exp_sub_sq_le_bracket_rpow q hρ
  refine ⟨ENNReal.ofReal (2 * D) * ENNReal.ofReal (1 / δ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun a => ?_⟩
  have hzero : Real.exp (-(ρ * a ^ 2)) ≤ D * bracket a ^ (-q) := by
    simpa only [sub_zero] using hd a 0 (by simp)
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (δ - 1)) := by fun_prop
  calc
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (δ - 1)) *
        (ENNReal.ofReal (2 * D) * ENNReal.ofReal (bracket a ^ (-q))) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      have ht' : |t| ≤ 1 := by simpa only [abs_of_pos ht.1] using ht.2.le
      have hh := add_le_add (hd a t ht') hzero
      rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hD),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith)
        (Real.rpow_nonneg ht.1.le _))
    _ = _ := by
      rw [lintegral_mul_const _ hm, lintegral_Ioo_rpow (by linarith) one_pos]
      rw [Real.one_rpow, show δ - 1 + 1 = δ by ring]
      ac_rfl

/-- Integrating the Gaussian over lengths exceeding one against an
integrable power gives decay of that same order. -/
theorem exists_lintegral_Ioi_rpow_mul_exp_sub_sq_le {q ρ : ℝ} (hq : 1 < q) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ a : ℝ,
      (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal
        (t ^ (-q) * (Real.exp (-(ρ * (a - t) ^ 2)) + Real.exp (-(ρ * a ^ 2))))) ≤
        C * ENNReal.ofReal (bracket a ^ (-q)) := by
  obtain ⟨D, hD, hd⟩ := exists_exp_sub_sq_le_bracket_rpow q hρ
  obtain ⟨B, hB, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := ℝ) 0 (-q) 0 (by simp) hρ
  let T := ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-q))
  have hT : T ≠ ⊤ := by
    simpa only [T, lintegral_Ioi_rpow (show -q < -1 by linarith) one_pos] using
      ENNReal.ofReal_ne_top
  let C := ENNReal.ofReal ((2 : ℝ) ^ q)
  refine ⟨C * B + T * ENNReal.ofReal D,
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB,
      ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top⟩, fun a => ?_⟩
  let P (t : ℝ) := ENNReal.ofReal (t ^ (-q) * Real.exp (-(ρ * (a - t) ^ 2)))
  let Q (t : ℝ) := ENNReal.ofReal (t ^ (-q) * Real.exp (-(ρ * a ^ 2)))
  have hP : Measurable P := by unfold P; fun_prop
  have hsum (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : ENNReal.ofReal
      (t ^ (-q) * (Real.exp (-(ρ * (a - t) ^ 2)) + Real.exp (-(ρ * a ^ 2)))) =
        P t + Q t := by
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    rw [mul_add, ENNReal.ofReal_add
      (mul_nonneg (Real.rpow_nonneg ht' _) (Real.exp_nonneg _))
      (mul_nonneg (Real.rpow_nonneg ht' _) (Real.exp_nonneg _))]
  have hshift : (∫⁻ t in Ioi (1 : ℝ), P t) ≤ C * B * ENNReal.ofReal (bracket a ^ (-q)) := by
    let F (t : ℝ) := ENNReal.ofReal (bracket t ^ (-q) * Real.exp (-(ρ * (a - t) ^ 2)))
    have hF : Measurable F :=
      ((continuous_bracket_rpow _).measurable.mul (by fun_prop)).ennreal_ofReal
    have hpt (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : P t ≤ C * F t := by
      have ht' : 0 < t := zero_lt_one.trans ht
      have hbr : bracket t ≤ 2 * t := by
        have hn : 1 ≤ ‖t‖ := by simpa [Real.norm_eq_abs, abs_of_pos ht'] using ht.le
        simpa [Real.norm_eq_abs, abs_of_pos ht'] using bracket_le_two_mul_norm hn
      have hp := Real.rpow_le_rpow_of_nonpos (div_pos (bracket_pos _) (by norm_num))
        (by linarith : bracket t / 2 ≤ t) (by linarith : -q ≤ 0)
      rw [Real.div_rpow (bracket_pos _).le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num), neg_neg] at hp
      dsimp only [P, C, F]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (bracket t ^ (-q) * 2 ^ q) * Real.exp (-(ρ * (a - t) ^ 2)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), C * F t := setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ ∫⁻ t : ℝ, C * F t := setLIntegral_le_lintegral _ _
      _ ≤ _ := by
        rw [lintegral_const_mul _ hF, ← lintegral_neg_eq_self F, mul_assoc]
        apply mul_le_mul_right
        simpa only [F, bracket_neg, Real.rpow_zero, zero_add, one_mul, mul_one,
          sub_neg_eq_add, add_comm a, Real.norm_eq_abs, sq_abs] using hb a
  have hplain : (∫⁻ t in Ioi (1 : ℝ), Q t) ≤ T * ENNReal.ofReal D *
      ENNReal.ofReal (bracket a ^ (-q)) := by
    have he : (∫⁻ t in Ioi (1 : ℝ), Q t) =
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-q)) * ENNReal.ofReal
          (Real.exp (-(ρ * a ^ 2))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-q)) := by fun_prop
    rw [he, lintegral_mul_const _ hm, mul_assoc, ← ENNReal.ofReal_mul hD]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa using hd a 0 (by simp))) _
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum]
  rw [lintegral_add_left hP, add_mul]
  exact add_le_add hshift hplain

end PDEResLib

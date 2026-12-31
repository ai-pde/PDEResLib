import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.GaussianLocalization.GaussianInputEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedGaussianEstimate

/-!
# Quartic Gaussian coefficient in the perturbative pairing

The test-side remainder in AMUXY JFA (2012), Proposition 3.7.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- The standard Maxwellian in dimension `d`. -/
local notation "M" => stdMaxwellian d

/-- Squared pre/post increment of the quartic Gaussian coefficient.
The third power of the relative displacement lost in differentiating the
quartic factor still suffices for the whole locally integrable range. -/
theorem exists_quartic_maxwellian_rpow_mul_post_sub_sq_le {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      ((M (postVel v vs σ) ^ a - M (postVelStar v vs σ) ^ a) ^ 4 *
        M (postVelStar v vs σ) ^ b - (M v ^ a - M vs ^ a) ^ 4 * M vs ^ b) ^ 2 ≤
      C * (min ‖v - vs‖ 1) ^ 6 * min (‖postVel v vs σ - v‖ ^ 2) 1 *
        (M vs ^ b + M (postVelStar v vs σ) ^ b) := by
  obtain ⟨A, hA, ha₀⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := d) ha
  obtain ⟨D, hD, hquartic⟩ := exists_abs_maxwellian_rpow_sub_pow_four_post_sub_le (d := d) ha
  obtain ⟨B, hB, hgauss⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d 0 hb
  obtain ⟨N, hN, hb₀⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) hb
  refine ⟨2 * (D ^ 2 * B + A ^ 8 * N), by positivity, fun v vs σ ↦ ?_⟩
  let w := postVel v vs σ
  let ws := postVelStar v vs σ
  let u := M w ^ a - M ws ^ a
  let t := M v ^ a - M vs ^ a
  let m := M vs ^ b
  let n := M ws ^ b
  let R := min ‖v - vs‖ 1
  let T := min (‖w - v‖ ^ 2) 1
  have hR : 0 ≤ R := le_min (norm_nonneg _) zero_le_one
  have hR₁ : R ≤ 1 := min_le_right _ _
  have hT : 0 ≤ T := le_min (sq_nonneg _) zero_le_one
  have hm : 0 ≤ m := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hn : 0 ≤ n := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hnB : n ≤ B := by simpa [n] using hgauss 0 ws
  have hnsq : n ^ 2 ≤ B * (m + n) := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right hnB hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hB)
  have ht : t ^ 8 ≤ A ^ 8 * R ^ 6 := by
    have ht₀ : |t| ≤ A * R := ha₀ vs v
    have h₈ := pow_le_pow_left₀ (abs_nonneg _) ht₀ 8
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t ^ 8), mul_pow] at h₈
    refine h₈.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [one_pow] using pow_le_pow_left₀ hR hR₁ 2)
  have hqu : (u ^ 4 - t ^ 4) ^ 2 ≤ D ^ 2 * R ^ 6 * T := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (hquartic v vs σ) 2
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply le_min
    · exact pow_le_pow_left₀ (le_min (norm_nonneg _) zero_le_one) (min_le_left _ _) 2
    · exact le_trans (pow_le_pow_left₀ (le_min (norm_nonneg _) zero_le_one)
        (min_le_right _ _) 2) (by norm_num)
  have hdis : ‖ws - vs‖ = ‖w - v‖ := by
    unfold w ws
    rw [postVelStar_sub_self, norm_neg]
  have hmn : (n - m) ^ 2 ≤ N * T * (m + n) := by
    have he := hb₀ vs ws
    rw [hdis] at he
    change (n - m) ^ 2 ≤ N * T * (n + m) at he
    rwa [add_comm n m] at he
  change (u ^ 4 * n - t ^ 4 * m) ^ 2 ≤ _
  rw [show u ^ 4 * n - t ^ 4 * m = (u ^ 4 - t ^ 4) * n + t ^ 4 * (n - m) by ring]
  calc
    _ ≤ 2 * (((u ^ 4 - t ^ 4) * n) ^ 2 + (t ^ 4 * (n - m)) ^ 2) := by
      nlinarith [sq_nonneg ((u ^ 4 - t ^ 4) * n - t ^ 4 * (n - m))]
    _ ≤ 2 * ((D ^ 2 * R ^ 6 * T) * (B * (m + n)) +
          (A ^ 8 * R ^ 6) * (N * T * (m + n))) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hqu hnsq (sq_nonneg _) (by positivity))
        (mul_le_mul ht hmn (sq_nonneg _) (by positivity))) (by norm_num)
    _ = _ := by ring

/-- If `-6 ≤ p` and `0 ≤ r`, then `r ^ p * min r 1 ^ 6` is bounded above by `2 ^ |p| * bracket r ^
p`. -/
private theorem rpow_mul_min_pow_six_le_bracket_rpow {p r : ℝ}
    (hp : -6 ≤ p) (hr : 0 ≤ r) :
    r ^ p * min r 1 ^ 6 ≤ 2 ^ |p| * bracket r ^ p := by
  rcases eq_or_lt_of_le hr with rfl | hr₀
  · simp only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), zero_pow (by decide : (6 : ℕ) ≠ 0),
      mul_zero]
    exact mul_nonneg (by positivity) (bracket_rpow_nonneg _ _)
  have hn : ‖r‖ = r := Real.norm_of_nonneg hr
  have hbr : r ≤ bracket r := by simpa only [hn] using norm_le_bracket r
  by_cases h₀ : 0 ≤ p
  · refine (mul_le_of_le_one_right (Real.rpow_nonneg hr p) ?_).trans ?_
    · exact (pow_le_pow_left₀ (le_min hr zero_le_one) (min_le_right _ _) 6).trans_eq
        (one_pow 6)
    · exact (Real.rpow_le_rpow hr hbr h₀).trans
        (le_mul_of_one_le_left (bracket_rpow_nonneg _ _)
          (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  have hp₀ : p ≤ 0 := le_of_not_ge h₀
  by_cases hsmall : r ≤ 1
  · rw [min_eq_left hsmall, ← Real.rpow_natCast, ← Real.rpow_add hr₀]
    have hB : bracket r ≤ 2 := bracket_le_two_of_norm_le_one (by rw [hn]; exact hsmall)
    have hBpow := Real.rpow_le_rpow_of_nonpos (bracket_pos r) hB hp₀
    have hOne : 1 ≤ 2 ^ |p| * bracket r ^ p := by
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hBpow (by positivity))
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), abs_of_nonpos hp₀, neg_add_cancel,
        Real.rpow_zero]
    have hp6 : 0 ≤ p + (6 : ℝ) := by linarith
    simpa only [Nat.cast_ofNat] using (Real.rpow_le_one hr hsmall hp6).trans hOne
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hsmall)), one_pow, mul_one]
    have hB : bracket r ≤ 2 * r := by
      have hr₁ : 1 ≤ ‖r‖ := by rw [hn]; exact le_of_lt (lt_of_not_ge hsmall)
      simpa only [hn] using bracket_le_two_mul_norm hr₁
    have hBpow := Real.rpow_le_rpow_of_nonpos (bracket_pos r) hB hp₀
    rw [Real.mul_rpow (by norm_num) hr] at hBpow
    have h := mul_le_mul_of_nonneg_left hBpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) |p|)
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      abs_of_nonpos hp₀, neg_add_cancel, Real.rpow_zero, one_mul] at h
    simpa only [abs_of_nonpos hp₀] using h

/-- The relative power in the square of the quartic test coefficient
is bounded by the regularized kinetic power. -/
theorem kineticPower_sq_div_regularized_mul_min_pow_six_le {γ r : ℝ}
    (hγ : -3 < γ) (hr : 0 ≤ r) :
    (r ^ γ) ^ 2 / bracket r ^ γ * min r 1 ^ 6 ≤ 2 ^ |2 * γ| * bracket r ^ γ := by
  rcases eq_or_lt_of_le hr with rfl | hr₀
  · simp only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), zero_pow (by decide : (6 : ℕ) ≠ 0),
      mul_zero]
    exact mul_nonneg (by positivity) (bracket_rpow_nonneg _ _)
  have h₁ : (r ^ γ) ^ 2 = r ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, mul_comm]
    norm_num
  have h₂ : bracket r ^ (2 * γ) = (bracket r ^ γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le, mul_comm]
    norm_num
  rw [h₁, div_mul_eq_mul_div, div_le_iff₀ (bracket_rpow_pos _ _)]
  simpa only [h₂, pow_two, mul_assoc] using rpow_mul_min_pow_six_le_bracket_rpow
    (p := 2 * γ) (by linarith) hr

/-- The quartic pre/post coefficient error, including the squared kinetic
ratio, is bounded by the regularized collision moment with pre- and
post-collisional Gaussian backgrounds. -/
theorem exists_kineticPower_sq_div_regularized_mul_quartic_post_sub_sq_le
    {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : -3 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      let r := ‖v - vs‖
      let w := postVel v vs σ
      let ws := postVelStar v vs σ
      (r ^ γ) ^ 2 / bracket r ^ γ *
        ((M w ^ a - M ws ^ a) ^ 4 * M ws ^ b - (M v ^ a - M vs ^ a) ^ 4 * M vs ^ b) ^ 2 ≤
        C * bracket r ^ γ * min (‖w - v‖ ^ 2) 1 * (M vs ^ b + M ws ^ b) := by
  obtain ⟨A, hA, hquartic⟩ := exists_quartic_maxwellian_rpow_mul_post_sub_sq_le
    (d := d) ha hb
  have h2 : 0 ≤ (2 : ℝ) ^ |2 * γ| := by positivity
  refine ⟨A * 2 ^ |2 * γ|, mul_nonneg hA h2, fun v vs σ ↦ ?_⟩
  dsimp only
  let r := ‖v - vs‖
  let w := postVel v vs σ
  let ws := postVelStar v vs σ
  let K := (r ^ γ) ^ 2 / bracket r ^ γ
  let T := min (‖w - v‖ ^ 2) 1
  let G := M vs ^ b + M ws ^ b
  have hT : 0 ≤ T := le_min (sq_nonneg _) zero_le_one
  have hG : 0 ≤ G := add_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
    (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (bracket_rpow_nonneg _ _)
  change K * _ ≤ _
  calc
    _ ≤ K * (A * (min r 1) ^ 6 * T * G) := mul_le_mul_of_nonneg_left (hquartic v vs σ) hK
    _ = (K * (min r 1) ^ 6) * (A * T * G) := by ring
    _ ≤ (2 ^ |2 * γ| * bracket r ^ γ) * (A * T * G) :=
      mul_le_mul_of_nonneg_right (kineticPower_sq_div_regularized_mul_min_pow_six_le hγ
        (norm_nonneg _)) (mul_nonneg (mul_nonneg hA hT) hG)
    _ = _ := by ring

/-- The collision kernel with kinetic factor `|r|^a` and the angular factor of `K`. -/
private def quarticPowerKernel (K : CollisionKernel d) (a : ℝ) : CollisionKernel d :=
  ⟨fun r ↦ |r| ^ a, K.ang, fun r ↦ Real.rpow_nonneg (abs_nonneg r) _, K.ang_nonneg⟩

/-- The moment of a Gaussian against a power-law kernel grows like the power `a + 2s` of the
bracket. -/
private theorem exists_quarticGaussian_moment_power [NeZero d] {K : CollisionKernel d}
    {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {b : ℝ} (hb : 0 < b)
    (a : ℝ) (ha : -(d : ℝ) < a + 2 * s) :
    let S := sphere (0 : Vel d) 1
    let q (v : Vel d) := Real.exp (-(b / 2 * ‖v‖ ^ 2))
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ vs : Vel d,
      (∫⁻ v : Vel d, ∫⁻ σ : S, ENNReal.ofReal
        ((quarticPowerKernel K a).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
          (q v + q (postVel v vs σ))) ∂sphereMeasure d) ≤
          D * ENNReal.ofReal (bracket vs ^ (a + 2 * s)) := by
  intro S q
  let P := quarticPowerKernel K
  have hP : HasAngularTailBound (P a) s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hkin (r : ℝ) (hr : 0 ≤ r) : (P a).kin r = r ^ a := by
    simp [P, quarticPowerKernel, abs_of_nonneg hr]
  obtain ⟨A, hA, hpre⟩ := hP.exists_lintegral_min_mul_gaussian_le hd hs ha hkin
    (ρ := b / 2) (by positivity)
  obtain ⟨B, hB, hpost⟩ := hP.exists_lintegral_min_mul_postGaussian_le hfwd hd hs₀ hs ha hkin
    (ρ := b / 2) (by positivity)
  refine ⟨A + B, by finiteness, fun vs ↦ ?_⟩
  let U (v : Vel d) (σ : S) :=
    (P a).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1
  have hU₀ (v : Vel d) (σ : S) : 0 ≤ U v σ :=
    mul_nonneg ((P a).B_nonneg _ _) (le_min (sq_nonneg _) zero_le_one)
  have hU : Measurable (Function.uncurry U) :=
    ((P a).measurable_B_comp (continuous_abs.measurable.pow_const _) h.measurable_ang
      (by fun_prop) (by fun_prop)).mul (by fun_prop)
  have hqm : Measurable q := by unfold q; fun_prop
  have hpreM : Measurable (Function.uncurry fun v σ ↦ ENNReal.ofReal (U v σ * q v)) :=
    (hU.mul (hqm.comp measurable_fst)).ennreal_ofReal
  have hpre' : (∫⁻ v : Vel d, ∫⁻ σ : S, ENNReal.ofReal (U v σ * q v)
      ∂sphereMeasure d) ≤ A * ENNReal.ofReal (bracket vs ^ (a + 2 * s)) := by
    rw [← (measurePreserving_add_right (volume : Measure (Vel d)) vs).lintegral_comp
      hpreM.lintegral_prod_right]
    simpa only [U, q, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg] using hpre vs
  have he (v : Vel d) (σ : S) :
      ENNReal.ofReal (U v σ * (q v + q (postVel v vs σ))) =
        ENNReal.ofReal (U v σ * q v) +
          ENNReal.ofReal (U v σ * q (postVel v vs σ)) := by
    rw [mul_add, ENNReal.ofReal_add (mul_nonneg (hU₀ _ _) (Real.exp_nonneg _))
      (mul_nonneg (hU₀ _ _) (Real.exp_nonneg _))]
  change (∫⁻ v : Vel d, ∫⁻ σ : S, ENNReal.ofReal (U v σ * (q v + q (postVel v vs σ)))
    ∂sphereMeasure d) ≤ _
  simp_rw [he]
  have hin (v : Vel d) :
      (∫⁻ σ : S, (ENNReal.ofReal (U v σ * q v) +
        ENNReal.ofReal (U v σ * q (postVel v vs σ))) ∂sphereMeasure d) =
        (∫⁻ σ : S, ENNReal.ofReal (U v σ * q v) ∂sphereMeasure d) +
        ∫⁻ σ : S, ENNReal.ofReal (U v σ * q (postVel v vs σ)) ∂sphereMeasure d :=
    lintegral_add_left (hpreM.of_uncurry_left (x := v)) _
  simp_rw [hin]
  rw [lintegral_add_left hpreM.lintegral_prod_right, add_mul]
  exact add_le_add hpre' (hpost vs)

/-- The Gaussian moment bound for the regularized kinetic factor. -/
private theorem quarticGaussian_moment_regularized {K : CollisionKernel d}
    {s γ b : ℝ} (hk : Measurable K.ang) {A B : ℝ≥0∞} (vs : Vel d)
    (ha :
      let q (v : Vel d) := Real.exp (-(b / 2 * ‖v‖ ^ 2))
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
        ((quarticPowerKernel K γ).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
          (q v + q (postVel v vs σ))) ∂sphereMeasure d) ≤
        A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)))
    (hb' :
      let q (v : Vel d) := Real.exp (-(b / 2 * ‖v‖ ^ 2))
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
        ((quarticPowerKernel K (min γ 0)).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
          (q v + q (postVel v vs σ))) ∂sphereMeasure d) ≤
            B * ENNReal.ofReal (bracket vs ^ (min γ 0 + 2 * s))) :
    let q (v : Vel d) := Real.exp (-(b / 2 * ‖v‖ ^ 2))
    (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal ((K.regularizedPower γ).B (v - vs) σ) *
        ENNReal.ofReal (min (‖postVel v vs σ - v‖ ^ 2) 1 *
          (q v + q (postVel v vs σ))) ∂sphereMeasure d) ≤
      ENNReal.ofReal (2 ^ |γ|) * (A + B) * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
  intro q
  let S := sphere (0 : Vel d) 1
  let R := K.regularizedPower γ
  let P := quarticPowerKernel K
  let η := min γ 0
  let L : ℝ := 2 ^ |γ|
  have hL : 0 ≤ L := by unfold L; positivity
  let F (v : Vel d) (σ : S) := ENNReal.ofReal (R.B (v - vs) σ) *
    ENNReal.ofReal (min (‖postVel v vs σ - v‖ ^ 2) 1 * (q v + q (postVel v vs σ)))
  change (∫⁻ v : Vel d, ∫⁻ σ : S, F v σ ∂sphereMeasure d) ≤ _
  let F' (a : ℝ) (v : Vel d) (σ : S) := ENNReal.ofReal
    ((P a).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
      (q v + q (postVel v vs σ)))
  have hFm (a : ℝ) : Measurable (Function.uncurry (F' a)) := by
    have hB : Measurable (fun x : Vel d × S ↦ (P a).B (x.1 - vs) x.2) :=
      (P a).measurable_B_comp (continuous_abs.measurable.pow_const _) hk
        (by fun_prop) (by fun_prop)
    have hqM : Measurable q := by unfold q; fun_prop
    exact ((hB.mul (by fun_prop)).mul (by fun_prop)).ennreal_ofReal
  have hpt (v : Vel d) (σ : S) : F v σ ≤ ENNReal.ofReal L * (F' γ v σ + F' η v σ) := by
    by_cases hz : v = vs
    · subst v
      have heq : postVel vs vs σ = vs := by
        apply sub_eq_zero.mp
        rw [postVel_sub_self_eq_neg, sub_self]
        simp [postVelStar]
      simp [F, heq]
    have hz₀ : 0 < ‖v - vs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hB : R.B (v - vs) σ ≤ L * ((P γ).B (v - vs) σ + (P η).B (v - vs) σ) := by
      unfold CollisionKernel.B
      simp only [R, P, quarticPowerKernel, CollisionKernel.regularizedPower,
        abs_of_nonneg hz₀.le, ← add_mul]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (K.ang_nonneg _)
      simpa only [bracket_rpow_eq, Real.norm_eq_abs, sq_abs] using
        (bracket_real_rpow_le_two_mul_add hz₀ γ)
    dsimp only [F, F']
    have Q : 0 ≤ min (‖postVel v vs σ - v‖ ^ 2) 1 * (q v + q (postVel v vs σ)) :=
      mul_nonneg (le_min (sq_nonneg _) zero_le_one) (by unfold q; positivity)
    rw [← ENNReal.ofReal_mul (R.B_nonneg _ _)]
    have hp (a : ℝ) : 0 ≤ (P a).B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
        (q v + q (postVel v vs σ)) := by
      exact mul_nonneg (mul_nonneg ((P a).B_nonneg _ _) (le_min (sq_nonneg _) zero_le_one))
        (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    rw [← ENNReal.ofReal_add (hp γ) (hp η), ← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hB Q).trans_eq ?_
    ring
  refine (lintegral_mono fun v ↦ lintegral_mono (hpt v)).trans ?_
  have hout (v : Vel d) :
      (∫⁻ σ : S, ENNReal.ofReal L * (F' γ v σ + F' η v σ) ∂sphereMeasure d) =
        ENNReal.ofReal L * ((∫⁻ σ : S, F' γ v σ ∂sphereMeasure d) +
          ∫⁻ σ : S, F' η v σ ∂sphereMeasure d) := by
    have hg₀ : Measurable (F' γ v) := (hFm γ).of_uncurry_left
    have hη₀ : Measurable (F' η v) := (hFm η).of_uncurry_left
    rw [lintegral_const_mul _ (show Measurable (fun σ ↦ F' γ v σ + F' η v σ) from
      hg₀.add hη₀), lintegral_add_left hg₀]
  simp_rw [hout]
  have hsum : Measurable (fun v : Vel d ↦ (∫⁻ σ : S, F' γ v σ ∂sphereMeasure d) +
      ∫⁻ σ : S, F' η v σ ∂sphereMeasure d) :=
    (hFm γ).lintegral_prod_right.add (hFm η).lintegral_prod_right
  rw [lintegral_const_mul _ hsum, lintegral_add_left (hFm γ).lintegral_prod_right,
    mul_assoc, add_mul]
  apply mul_le_mul_right
  have hpow : ENNReal.ofReal (bracket vs ^ (η + 2 * s)) ≤
      ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) :=
    ENNReal.ofReal_le_ofReal (bracket_rpow_mono (add_le_add_left (min_le_left _ _) _))
  exact add_le_add ha (hb'.trans (mul_le_mul_right hpow _))

/-- The pre- and post-collisional Gaussian angular moments for regularized
kinetic powers are bounded by the common weighted squared L² norm. -/
theorem HasAngularTailBound.exists_lintegral_regularized_min_maxwellian_sum_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1, ENNReal.ofReal
        ((M x.1.1 ^ b + M (postVel x.1.1 x.1.2 x.2) ^ b) *
          min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * g x.1.2 ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤
          D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  let S := sphere (0 : Vel d) 1
  let Z := (Vel d × Vel d) × S
  let R := K.regularizedPower γ
  let q (v : Vel d) := Real.exp (-(b / 2 * ‖v‖ ^ 2))
  let c : ℝ := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ b
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq (v : Vel d) : M v ^ b = c * q v := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    change c * Real.exp ((-‖v‖ ^ 2 / 2) * b) = c * Real.exp (-(b / 2 * ‖v‖ ^ 2))
    congr 2
    ring
  have hl := exists_quarticGaussian_moment_power h hfwd hd hs₀ hs hb
  let η := min γ 0
  have hη : -(d : ℝ) < η + 2 * s := by
    unfold η
    rw [← min_add_add_right]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    exact lt_min hγ (by linarith)
  obtain ⟨A, hA, hA₀⟩ := hl γ hγ
  obtain ⟨B, hB, hB₀⟩ := hl η hη
  let L : ℝ := 2 ^ |γ|
  refine ⟨ENNReal.ofReal c * ENNReal.ofReal L * (A + B), by finiteness, fun {g} hg ↦ ?_⟩
  let U (x : Z) := ENNReal.ofReal (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
    (q x.1.1 + q (postVel x.1.1 x.1.2 x.2)))
  let H (x : Z) := ENNReal.ofReal (g x.1.2 ^ 2)
  let W (x : Z) := ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2)
  have hU : Measurable U := by unfold U q; fun_prop
  have hH : Measurable H := by unfold H; fun_prop
  have hkin : Measurable R.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hW : Measurable W :=
    (R.measurable_B_comp hkin h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hUH : Measurable (fun x ↦ U x * H x) := hU.mul hH
  have hWU : Measurable (fun x ↦ W x * U x) := hW.mul hU
  have he (x : Z) : ENNReal.ofReal
        ((M x.1.1 ^ b + M (postVel x.1.1 x.1.2 x.2) ^ b) *
          min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * g x.1.2 ^ 2) =
      ENNReal.ofReal c * (U x * H x) := by
    rw [hq, hq, ← mul_add]
    dsimp only [U, H]
    have hnonneg : 0 ≤ min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        (q x.1.1 + q (postVel x.1.1 x.1.2 x.2)) := by
      unfold q
      positivity
    rw [← ENNReal.ofReal_mul hnonneg, ← ENNReal.ofReal_mul hc]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul _ hUH, mul_assoc, mul_assoc]
  apply mul_le_mul_right
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hUH]
  simp only [Pi.mul_apply, ← mul_assoc]
  have hWUH : Measurable (fun x : Z ↦ (W x * U x) * H x) := hWU.mul hH
  rw [lintegral_prod _ hWUH.aemeasurable, lintegral_prod_symm' _ hWUH.lintegral_prod_right']
  have hG : Measurable (fun v : Vel d ↦ ENNReal.ofReal
    (bracket v ^ (γ + 2 * s) * g v ^ 2)) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  rw [← lintegral_const_mul _ hG]
  apply lintegral_mono
  intro vs
  let F (v : Vel d) (σ : S) := W ((v, vs), σ) * U ((v, vs), σ)
  have hF : Measurable (Function.uncurry F) :=
    hWU.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  change (∫⁻ v : Vel d, ∫⁻ σ : S, F v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) ≤ _
  have hin (v : Vel d) : (∫⁻ σ : S, F v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) =
      (∫⁻ σ : S, F v σ ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) :=
    lintegral_mul_const _ (hF.of_uncurry_left (x := v))
  simp_rw [hin]
  rw [lintegral_mul_const _ hF.lintegral_prod_right,
    ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  apply mul_le_mul_left
  exact quarticGaussian_moment_regularized h.measurable_ang vs (hA₀ vs) (hB₀ vs)

/-- The squared test-side coefficient error (E) in AMUXY Proposition 3.7. -/
theorem HasAngularTailBound.exists_lintegral_quartic_post_sub_sq_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -3 < γ) (hγs : -(d : ℝ) < γ + 2 * s) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        let r := ‖x.1.1 - x.1.2‖
        let w := postVel x.1.1 x.1.2 x.2
        let ws := postVelStar x.1.1 x.1.2 x.2
        ENNReal.ofReal (((r ^ γ) / bracket r ^ γ) ^ 2 *
          ((M w ^ a - M ws ^ a) ^ 4 * M ws ^ b -
            (M x.1.1 ^ a - M x.1.2 ^ a) ^ 4 * M x.1.2 ^ b) ^ 2 * g x.1.1 ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) := by
  obtain ⟨A, hA, hquartic⟩ :=
    exists_kineticPower_sq_div_regularized_mul_quartic_post_sub_sq_le (d := d) ha hb hγ
  obtain ⟨B, hB, hmoment⟩ :=
    h.exists_lintegral_regularized_min_maxwellian_sum_le hfwd hd hs₀ hs hγs hb
  refine ⟨ENNReal.ofReal A * B, by finiteness, fun {g} hg ↦ ?_⟩
  let P := Vel d × Vel d
  let Z := P × sphere (0 : Vel d) 1
  let R := K.regularizedPower γ
  let F (x : P × P) := ENNReal.ofReal ((M x.1.1 ^ b + M x.2.1 ^ b) *
    min (‖x.2.1 - x.1.1‖ ^ 2) 1 * g x.1.2 ^ 2)
  have hM : Continuous (M : Vel d → ℝ) := continuous_maxwellian
  have hMr : Measurable (fun v : Vel d ↦ M v ^ b) := hM.measurable.pow_const _
  have hF : Measurable F := by
    unfold F
    have hdisp : Measurable (fun x : P × P ↦ min (‖x.2.1 - x.1.1‖ ^ 2) 1) := by
      dsimp [P]
      fun_prop
    exact ((((hMr.comp (measurable_fst.comp measurable_fst)).add
      (hMr.comp (measurable_fst.comp measurable_snd))).mul hdisp).mul
        ((hg.comp (measurable_snd.comp measurable_fst)).pow_const 2)).ennreal_ofReal
  have hk : Measurable R.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  let T (x : Z) := F ((collisionPair x).1.swap, (collisionPair x).2.swap)
  have hT : Measurable T := hF.comp (by
    have hp := (continuous_collisionPair (d := d)).measurable
    exact (measurable_swap.comp (measurable_fst.comp hp)).prodMk
      (measurable_swap.comp (measurable_snd.comp hp)))
  have hswap : (∫⁻ x : Z, T x ∂ R.collisionMeasure) =
      ∫⁻ x : Z, F (collisionPair x) ∂ R.collisionMeasure :=
    (lintegral_collisionPair_swap_labels R hk h.measurable_ang hF).symm
  refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal A * T x) ?_).trans ?_
  · intro x
    let v := x.1.1
    let u := x.1.2
    let r := ‖v - u‖
    let w := postVel v u x.2
    let ws := postVelStar v u x.2
    let Δ := (M w ^ a - M ws ^ a) ^ 4 * M ws ^ b -
      (M v ^ a - M u ^ a) ^ 4 * M u ^ b
    have hr : 0 < bracket r ^ γ := bracket_rpow_pos _ _
    have hdu : ‖ws - u‖ = ‖w - v‖ := by
      rw [show ws - u = -(w - v) from postVelStar_sub_self v u x.2, norm_neg]
    change ENNReal.ofReal ((r ^ γ / bracket r ^ γ) ^ 2 * Δ ^ 2 * g v ^ 2) ≤ _
    have hbnd := mul_le_mul_of_nonneg_right (hquartic v u x.2)
      (div_nonneg (sq_nonneg (g v)) hr.le)
    have he₁ : (r ^ γ) ^ 2 / bracket r ^ γ * Δ ^ 2 * (g v ^ 2 / bracket r ^ γ) =
        (r ^ γ / bracket r ^ γ) ^ 2 * Δ ^ 2 * g v ^ 2 := by ring
    have he₂ : A * bracket r ^ γ * min (‖w - v‖ ^ 2) 1 * (M u ^ b + M ws ^ b) *
        (g v ^ 2 / bracket r ^ γ) = A * ((M u ^ b + M ws ^ b) *
          min (‖w - v‖ ^ 2) 1 * g v ^ 2) := by
      field_simp [hr.ne']
    change _ ≤ ENNReal.ofReal A * ENNReal.ofReal
      ((M u ^ b + M ws ^ b) * min (‖ws - u‖ ^ 2) 1 * g v ^ 2)
    rw [← ENNReal.ofReal_mul hA, hdu]
    exact ENNReal.ofReal_le_ofReal (he₁ ▸ (he₂ ▸ hbnd))
  · rw [lintegral_const_mul _ hT, hswap, mul_assoc]
    exact mul_le_mul_right (hmoment hg) _

/-- Pointwise bound for the difference of a Gaussian-weighted test function. -/
private theorem regularized_test_product_pointwise {A b : ℝ} (hA : 0 ≤ A)
    (hgauss : ∀ v w : Vel d, (M w ^ b - M v ^ b) ^ 2 ≤
      A * min (‖w - v‖ ^ 2) 1 * (M w ^ b + M v ^ b))
    (g : Vel d → ℝ) (x : (Vel d × Vel d) × sphere (0 : Vel d) 1) :
    let v := x.1.1
    let vs := x.1.2
    let w := postVel v vs x.2
    let ws := postVelStar v vs x.2
    let m (v : Vel d) := M v ^ b
    ENNReal.ofReal ((m vs * g v - m ws * g w) ^ 2) ≤
      2 * ENNReal.ofReal (M vs ^ (2 * b) * (g w - g v) ^ 2) +
        ENNReal.ofReal (2 * A) *
          ENNReal.ofReal ((m ws + m vs) * min (‖vs - ws‖ ^ 2) 1 * g w ^ 2) := by
  intro v vs w ws m
  have hm₀ (y : Vel d) : 0 ≤ m y := Real.rpow_nonneg (stdMaxwellian_pos _).le _
  have hdisp : ‖vs - ws‖ = ‖w - v‖ := by
    rw [norm_sub_rev, show ws - vs = -(w - v) from postVelStar_sub_self v vs x.2, norm_neg]
  have hp : m vs ^ 2 = M vs ^ (2 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
    congr 1
    ring
  have hJ₀ : 0 ≤ M vs ^ (2 * b) * (g w - g v) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (stdMaxwellian_pos _).le _) (sq_nonneg _)
  have hT₀ : 0 ≤ (m ws + m vs) * min (‖vs - ws‖ ^ 2) 1 * g w ^ 2 :=
    mul_nonneg (mul_nonneg (add_nonneg (hm₀ _) (hm₀ _))
      (le_min (sq_nonneg _) zero_le_one)) (sq_nonneg _)
  change ENNReal.ofReal ((m vs * g v - m ws * g w) ^ 2) ≤
    2 * ENNReal.ofReal (M vs ^ (2 * b) * (g w - g v) ^ 2) +
      ENNReal.ofReal (2 * A) *
        ENNReal.ofReal ((m ws + m vs) * min (‖vs - ws‖ ^ 2) 1 * g w ^ 2)
  have he : ENNReal.ofReal (2 * (M vs ^ (2 * b) * (g w - g v) ^ 2)) =
      2 * ENNReal.ofReal (M vs ^ (2 * b) * (g w - g v) ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have h2A : 0 ≤ 2 * A := by positivity
  rw [← he, ← ENNReal.ofReal_mul h2A,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hJ₀)
      (mul_nonneg h2A hT₀), hdisp, ← hp]
  apply ENNReal.ofReal_le_ofReal
  have hgauss' := mul_le_mul_of_nonneg_right (hgauss vs ws) (sq_nonneg (g w))
  change (m ws - m vs) ^ 2 * g w ^ 2 ≤
    A * min (‖ws - vs‖ ^ 2) 1 * (m ws + m vs) * g w ^ 2 at hgauss'
  rw [norm_sub_rev ws vs, hdisp] at hgauss'
  calc
    _ ≤ 2 * (m vs * (g v - g w)) ^ 2 + 2 * ((m ws - m vs) * g w) ^ 2 := by
      nlinarith [sq_nonneg (m vs * (g v - g w) + (m ws - m vs) * g w)]
    _ = 2 * (m vs ^ 2 * (g w - g v) ^ 2) + 2 * ((m ws - m vs) ^ 2 * g w ^ 2) := by ring
    _ ≤ _ := by linarith [hgauss']

/-- The regularized square of the Gaussian-weighted test difference is
controlled by the test collision energy and its weighted velocity norm. -/
theorem HasAngularTailBound.exists_lintegral_regularized_test_product_sub_sq_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγs : -(d : ℝ) < γ + 2 * s) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {g : Vel d → ℝ}, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        ENNReal.ofReal ((M x.1.2 ^ b * g x.1.1 -
          M (postVelStar x.1.1 x.1.2 x.2) ^ b * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤
        2 * collisionDifferenceEnergyWith (K.regularizedPower γ)
          (fun v ↦ M v ^ (2 * b)) g +
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  obtain ⟨A, hA, hgauss⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) hb
  obtain ⟨B, hB, hmoment⟩ :=
    h.exists_lintegral_regularized_min_maxwellian_sum_le hfwd hd hs₀ hs hγs hb
  refine ⟨ENNReal.ofReal (2 * A) * B, by finiteness, fun {g} hg ↦ ?_⟩
  let P := Vel d × Vel d
  let Z := P × sphere (0 : Vel d) 1
  let R := K.regularizedPower γ
  let m (v : Vel d) := M v ^ b
  let F (x : P × P) := ENNReal.ofReal ((m x.1.1 + m x.2.1) *
    min (‖x.2.1 - x.1.1‖ ^ 2) 1 * g x.1.2 ^ 2)
  have hm : Measurable m := continuous_maxwellian.measurable.pow_const _
  have hF : Measurable F := by
    unfold F
    have hdisp : Measurable (fun x : P × P ↦ min (‖x.2.1 - x.1.1‖ ^ 2) 1) := by
      dsimp [P]
      fun_prop
    exact ((((hm.comp (measurable_fst.comp measurable_fst)).add
      (hm.comp (measurable_fst.comp measurable_snd))).mul hdisp).mul
        ((hg.comp (measurable_snd.comp measurable_fst)).pow_const 2)).ennreal_ofReal
  have hk : Measurable R.kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  let T (x : Z) := F ((collisionPair x).2.swap, (collisionPair x).1.swap)
  have hT : Measurable T := hF.comp (by
    have hp := (continuous_collisionPair (d := d)).measurable
    exact (measurable_swap.comp (measurable_snd.comp hp)).prodMk
      (measurable_swap.comp (measurable_fst.comp hp)))
  have hswap : (∫⁻ x : Z, T x ∂ R.collisionMeasure) =
      ∫⁻ x : Z, F (collisionPair x) ∂ R.collisionMeasure :=
    lintegral_collisionPair_reverse_eq R hk h.measurable_ang hF
  let J (x : Z) := ENNReal.ofReal (M x.1.2 ^ (2 * b) *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  have hJ : Measurable J := by
    unfold J
    have hMb : Measurable (fun v : Vel d ↦ M v ^ (2 * b)) :=
      continuous_maxwellian.measurable.pow_const _
    have hsnd : Measurable (fun x : Z ↦ x.1.2) := measurable_snd.comp measurable_fst
    have hdiff : Measurable (fun x : Z ↦
        g (postVel x.1.1 x.1.2 x.2) - g x.1.1) := by
      have hw : Measurable (fun x : Z ↦ postVel x.1.1 x.1.2 x.2) :=
        measurable_fst.comp (measurable_snd.comp continuous_collisionPair.measurable)
      exact (hg.comp hw).sub (hg.comp (measurable_fst.comp measurable_fst))
    exact ((hMb.comp hsnd).mul (hdiff.pow_const 2)).ennreal_ofReal
  let c := ENNReal.ofReal (2 * A)
  refine (lintegral_mono (g := fun x ↦ 2 * J x + c * T x) fun x ↦ ?_).trans ?_
  · exact regularized_test_product_pointwise hA hgauss g x
  · rw [lintegral_add_left (hJ.const_mul _), lintegral_const_mul _ hJ,
      lintegral_const_mul _ hT, hswap, mul_assoc]
    apply add_le_add le_rfl
    exact mul_le_mul_right (hmoment hg) _

/-- The square of the regularized kinetic ratio times the quartic
coefficient is bounded on the full locally integrable range. -/
theorem exists_kineticPower_div_regularized_mul_quartic_sq_le {a γ : ℝ}
    (ha : 0 < a) (hγ : -3 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v vs : Vel d,
      (‖v - vs‖ ^ γ / bracket ‖v - vs‖ ^ γ) ^ 2 *
        ((M v ^ a - M vs ^ a) ^ 4) ^ 2 ≤ C := by
  obtain ⟨D, hD, hdiff⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := d) ha
  refine ⟨D ^ 8 * 2 ^ |2 * γ|, by positivity, fun v vs ↦ ?_⟩
  let r := ‖v - vs‖
  let q := M v ^ a - M vs ^ a
  have hdiff' : |q| ≤ D * min r 1 := by simpa only [r, q, norm_sub_rev vs v] using hdiff vs v
  have hq := pow_le_pow_left₀ (abs_nonneg q) hdiff' 8
  have hq' : (q ^ 4) ^ 2 ≤ D ^ 8 * (min r 1) ^ 6 := by
    rw [mul_pow] at hq
    have hr : 0 ≤ min r 1 := le_min (norm_nonneg _) zero_le_one
    have hpow := pow_le_pow_of_le_one hr (min_le_right r 1) (by decide : 6 ≤ 8)
    have he : (q ^ 4) ^ 2 = |q| ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, sq_abs]
      ring
    rw [he]
    exact hq.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hbr : 0 < bracket r ^ γ := bracket_rpow_pos _ _
  have hr := kineticPower_sq_div_regularized_mul_min_pow_six_le hγ (norm_nonneg (v - vs))
  change (r ^ γ) ^ 2 / bracket r ^ γ * (min r 1) ^ 6 ≤ _ at hr
  change (r ^ γ / bracket r ^ γ) ^ 2 * (q ^ 4) ^ 2 ≤ _
  calc
    _ ≤ (r ^ γ / bracket r ^ γ) ^ 2 * (D ^ 8 * (min r 1) ^ 6) :=
      mul_le_mul_of_nonneg_left hq' (sq_nonneg _)
    _ = D ^ 8 * (((r ^ γ) ^ 2 / bracket r ^ γ * (min r 1) ^ 6) / bracket r ^ γ) := by
      field_simp [hbr.ne']
    _ ≤ D ^ 8 * ((2 ^ |2 * γ| * bracket r ^ γ) / bracket r ^ γ) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hbr).mpr hr) (by positivity)
    _ = _ := by rw [mul_div_cancel_right₀ _ hbr.ne']

end KineticTheory.Boltzmann.NonCutoff

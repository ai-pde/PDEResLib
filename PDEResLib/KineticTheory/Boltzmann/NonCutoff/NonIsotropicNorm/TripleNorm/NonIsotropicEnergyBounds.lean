import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.GaussianDecomposition
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

/-!
# Bounds for the Maxwellian-difference part of the non-isotropic energy

The Gaussian difference estimate and the two collision integrals in
AMUXY JFA (2012), Lemma 2.6.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Splits the squared Maxwellian difference into the two Gaussian
weights at the endpoints of a collision. -/
theorem exists_stdMaxwellian_rpow_sub_sq_le_min {a : ℝ} (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v w : Vel d,
      (stdMaxwellian d w ^ a - stdMaxwellian d v ^ a) ^ 2 ≤
        A * min (‖w - v‖ ^ 2) 1 * (stdMaxwellian d w ^ a +
          stdMaxwellian d v ^ a) := by
  let q (v : Vel d) := stdMaxwellian d v ^ (a / 2)
  have hq (v : Vel d) : q v ^ 2 = stdMaxwellian d v ^ a := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos v).le]
    congr 1
    norm_num
  obtain ⟨L, hL⟩ := exists_lipschitzWith_stdMaxwellian_rpow (d := d)
    (a := a / 2) (by positivity)
  let M := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ (a / 2)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hq₀ (v : Vel d) : 0 ≤ q v := Real.rpow_nonneg (stdMaxwellian_pos v).le _
  have hqM (v : Vel d) : q v ≤ M := by
    unfold q M
    apply Real.rpow_le_rpow (stdMaxwellian_pos v).le _ (by positivity)
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖v‖]))
  let D := max ((L : ℝ) ^ 2) ((2 * M) ^ 2)
  have hD : 0 ≤ D := (sq_nonneg (L : ℝ)).trans (le_max_left _ _)
  refine ⟨2 * D, by positivity, fun v w => ?_⟩
  have hl := hL.dist_le_mul w v
  change dist (q w) (q v) ≤ (L : ℝ) * dist w v at hl
  rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm] at hl
  have hnear : (q w - q v) ^ 2 ≤ D * ‖w - v‖ ^ 2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hfar : (q w - q v) ^ 2 ≤ D := by
    have hm : |q w - q v| ≤ 2 * M := by
      rw [abs_le]
      constructor <;> linarith [hq₀ v, hq₀ w, hqM v, hqM w]
    have he := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at he
    exact he.trans (le_max_right _ _)
  have hmin : (q w - q v) ^ 2 ≤ D * min (‖w - v‖ ^ 2) 1 := by
    rw [mul_min_of_nonneg _ _ hD]
    exact le_min hnear (by simpa only [mul_one] using hfar)
  rw [← hq w, ← hq v]
  calc
    _ = (q w - q v) ^ 2 * (q w + q v) ^ 2 := by ring
    _ ≤ (D * min (‖w - v‖ ^ 2) 1) * (2 * (q w ^ 2 + q v ^ 2)) := by
      apply mul_le_mul hmin _ (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (q w - q v)]
    _ = _ := by ring

/-- Splits the squared Maxwellian difference into the two Gaussian
weights at the endpoints of a collision. -/
theorem exists_sqrt_stdMaxwellian_sub_sq_le_min :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v w : Vel d,
      (Real.sqrt (stdMaxwellian d w) - Real.sqrt (stdMaxwellian d v)) ^ 2 ≤
        A * min (‖w - v‖ ^ 2) 1 * (Real.sqrt (stdMaxwellian d w) +
          Real.sqrt (stdMaxwellian d v)) := by
  simpa only [Real.sqrt_eq_rpow] using
    exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) (a := 1 / 2) (by norm_num)

/-- The pre-collisional Gaussian contribution to Lemma 2.6. It uses the
angular upper tail bound and the local integrability of the relative power. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_min_mul_gaussian_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ vs : Vel d,
      (∫⁻ z : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B z σ * min (‖postVelStar z 0 σ‖ ^ 2) 1 *
          Real.exp (-(ρ * ‖z + vs‖ ^ 2))) ∂sphereMeasure d) ≤
        B * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) (γ + 2 * s) 0 0
    (by simpa only [finrank_euclideanSpace_fin] using hγ) hρ
  let D : ℝ≥0∞ := C * ENNReal.ofReal (NonCutoff.angularMomentConst d s)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨D * A, ENNReal.mul_ne_top hD hA, fun vs => ?_⟩
  let p (z : Vel d) := Real.exp (-(ρ * ‖z + vs‖ ^ 2))
  have hpoint (z : Vel d) :
      (∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B z σ * min (‖postVelStar z 0 σ‖ ^ 2) 1 * p z) ∂sphereMeasure d) ≤
      D * ENNReal.ofReal (‖z‖ ^ (γ + 2 * s) * p z) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [postVelStar]
    have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let U (σ : sphere (0 : Vel d) 1) := ENNReal.ofReal
      (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) 1)
    have hU : Measurable U := (h.measurable_ang.comp (by fun_prop)).mul (by fun_prop)
      |>.ennreal_ofReal
    have hEq (σ : sphere (0 : Vel d) 1) :
        ENNReal.ofReal (K.B z σ * min (‖postVelStar z 0 σ‖ ^ 2) 1 * p z) =
          U σ * ENNReal.ofReal (‖z‖ ^ γ * p z) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (K.ang_nonneg _) (le_min (sq_nonneg _) zero_le_one))]
      unfold CollisionKernel.B
      rw [hkin _ hz₀.le]
      congr 1
      ring
    simp_rw [hEq]
    rw [lintegral_mul_const _ hU]
    have ha := h.lintegral_sphere_min_postVelStar_le hd hs z one_pos
    simp only [one_pow, Real.one_rpow, mul_one] at ha
    calc
      _ ≤ (C * ENNReal.ofReal (NonCutoff.angularMomentConst d s * ‖z‖ ^ (2 * s))) *
          ENNReal.ofReal (‖z‖ ^ γ * p z) := mul_le_mul_left ha _
      _ = _ := by
        have he : ENNReal.ofReal (‖z‖ ^ (2 * s)) * ENNReal.ofReal (‖z‖ ^ γ * p z) =
            ENNReal.ofReal (‖z‖ ^ (γ + 2 * s) * p z) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz₀.le _),
            ← mul_assoc, ← Real.rpow_add hz₀, add_comm (2 * s) γ]
        unfold D
        rw [ENNReal.ofReal_mul (NonCutoff.angularMomentConst_nonneg (d := d) hs),
          mul_assoc, mul_assoc, he, ← mul_assoc]
  have hp : Measurable fun z : Vel d => ENNReal.ofReal (‖z‖ ^ (γ + 2 * s) * p z) := by
    unfold p
    fun_prop
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hp]
  have hG : (∫⁻ z : Vel d, ENNReal.ofReal (‖z‖ ^ (γ + 2 * s) * p z)) ≤
      A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
    simpa only [Real.rpow_zero, one_mul, mul_one, add_zero, p] using hbound vs
  exact (mul_le_mul_right hG D).trans_eq (by ac_rfl)

/-- The post-collisional Gaussian contribution to Lemma 2.6. The power
at the endpoint is interpreted in the extended nonnegative reals, so
even a negative power gives a continuous test for the segment estimate. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_min_mul_postGaussian_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ vs : Vel d,
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
          Real.exp (-(ρ * ‖postVel v vs σ‖ ^ 2))) ∂sphereMeasure d) ≤
        B * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
  let β := γ + 2 * s
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) β 0 0 (by simpa only [β, finrank_euclideanSpace_fin] using hγ) hρ
  let D : ℝ≥0∞ := 2 ^ d * (C * ENNReal.ofReal
    ((2 ^ (1 - s) + 2 ^ s) * NonCutoff.angularMomentConst d s))
  let L : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ |β|)
  have hD : D ≠ ⊤ := by dsimp only [D]; finiteness
  have hL : L ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨L * D * A, ENNReal.mul_ne_top (ENNReal.mul_ne_top hL hD) hA, fun vs => ?_⟩
  let G (v : Vel d) := ENNReal.ofReal (Real.exp (-(ρ * ‖v‖ ^ 2)))
  let F (v : Vel d) := ‖v - vs‖ₑ ^ β * G v
  have hG : Continuous G := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hF : Continuous F := by
    have hpow : Continuous fun v : Vel d => ‖v - vs‖ₑ ^ β :=
      ENNReal.continuous_rpow_const.comp
        (continuous_enorm.comp (continuous_id.sub continuous_const))
    exact hpow.ennreal_mul hG
      (fun _ => Or.inr ENNReal.ofReal_ne_top)
      (fun _ => Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))
  have hvel := h.lintegral_lintegral_relative_min_comp_postVel_le hfwd hd hs₀ hs vs
    (r := 1) one_pos hF (κ := 1) (by simp)
  simp only [AffineMap.lineMap_apply_one, one_pow, Real.one_rpow, mul_one] at hvel
  have hrad : (∫⁻ v, F v) ≤ A * ENNReal.ofReal (bracket vs ^ β) := by
    have ht : (∫⁻ v, F v) = ∫⁻ z : Vel d, F (z + vs) :=
      ((measurePreserving_add_right (volume : Measure (Vel d)) vs).lintegral_comp
        hF.measurable).symm
    rw [ht]
    have he : (∫⁻ z : Vel d, F (z + vs)) =
        ∫⁻ z : Vel d, ENNReal.ofReal (‖z‖ ^ β * Real.exp (-(ρ * ‖z + vs‖ ^ 2))) := by
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure (Vel d)) 0] with z hz
      have hpos := norm_pos_iff.mpr hz
      simp only [F, G, add_sub_cancel_right]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [he]
    simpa only [Real.rpow_zero, one_mul, mul_one, add_zero] using hbound vs
  let S := sphere (0 : Vel d) 1
  let U (v : Vel d) (σ : S) :=
    ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
      min (‖postVel v vs σ - v‖ ^ 2) 1) *
        (ENNReal.ofReal (‖v - vs‖ ^ (-2 * s)) * F (postVel v vs σ))
  have hU : Measurable (Function.uncurry U) := by
    unfold Function.uncurry U
    apply Measurable.mul
    · apply Measurable.ennreal_ofReal
      exact (h.measurable_ang.comp (by fun_prop)).mul (by fun_prop)
    · exact ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hF.measurable.comp (by fun_prop)))
  have hpt (v : Vel d) (σ : S) :
      ENNReal.ofReal (K.B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1 *
          Real.exp (-(ρ * ‖postVel v vs σ‖ ^ 2))) ≤ L * U v σ := by
    let z := v - vs
    have hσ := norm_eq_of_mem_sphere σ
    by_cases hz : z = 0
    · have hv : v = vs := sub_eq_zero.mp hz
      subst v
      have he : postVel vs vs σ = vs := by
        apply sub_eq_zero.mp
        rw [postVel_sub, sub_self]
        simp [postVel]
      simp [he]
    by_cases hf : 0 ≤ ⟪z, (σ : Vel d)⟫
    · have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hpos : 0 < ‖postVel v vs σ - vs‖ := by
        rw [postVel_sub]
        exact (half_pos hz₀).trans_le (half_norm_le_norm_postVel_zero hσ hf)
      have hle : ‖z‖ ^ β ≤ (2 : ℝ) ^ |β| * ‖postVel v vs σ - vs‖ ^ β := by
        rw [postVel_sub]
        rcases le_or_gt 0 β with hβ | hβ
        · have he : ‖z‖ ≤ 2 * ‖postVel z 0 σ‖ := by
            linarith [half_norm_le_norm_postVel_zero hσ hf]
          have hh := Real.rpow_le_rpow hz₀.le he hβ
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hh
          simpa only [abs_of_nonneg hβ] using hh
        · have hp : 0 < ‖postVel z 0 σ‖ := by simpa only [postVel_sub] using hpos
          have he := Real.rpow_le_rpow_of_nonpos hp (norm_postVel_zero_le hσ) hβ.le
          exact he.trans (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
      have hr : ‖z‖ ^ γ ≤ (2 : ℝ) ^ |β| * (‖z‖ ^ (-2 * s) * ‖postVel v vs σ - vs‖ ^ β) := by
        calc
          _ = ‖z‖ ^ (-2 * s) * ‖z‖ ^ β := by
            rw [← Real.rpow_add hz₀]
            congr 1
            dsimp only [β]
            ring
          _ ≤ ‖z‖ ^ (-2 * s) * ((2 : ℝ) ^ |β| * ‖postVel v vs σ - vs‖ ^ β) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hz₀.le _)
          _ = _ := by ring
      let m := min (‖postVel v vs σ - v‖ ^ 2) 1
      let e := Real.exp (-(ρ * ‖postVel v vs σ‖ ^ 2))
      let b := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
      let l := (2 : ℝ) ^ |β|
      let r₁ := ‖z‖ ^ (-2 * s)
      let r₂ := ‖postVel v vs σ - vs‖ ^ β
      have hm : 0 ≤ m := le_min (sq_nonneg _) zero_le_one
      have hb : 0 ≤ b := K.ang_nonneg _
      have hl : 0 ≤ l := Real.rpow_nonneg (by norm_num) _
      have heq : L * U v σ = ENNReal.ofReal (((l * (r₁ * r₂)) * b) * m * e) := by
        change ENNReal.ofReal l * (ENNReal.ofReal (b * m) *
          (ENNReal.ofReal r₁ * (‖postVel v vs σ - vs‖ₑ ^ β * ENNReal.ofReal e))) = _
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos,
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
            (mul_nonneg hl (mul_nonneg (Real.rpow_nonneg hz₀.le _)
              (Real.rpow_nonneg hpos.le _))) hb) hm),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hl (mul_nonneg
            (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hpos.le _))) hb),
          ENNReal.ofReal_mul (mul_nonneg hl (mul_nonneg
            (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hpos.le _))),
          ENNReal.ofReal_mul hl, ENNReal.ofReal_mul (Real.rpow_nonneg hz₀.le _),
          ENNReal.ofReal_mul hb]
        simp only [r₁, mul_comm (-2 : ℝ) s]
        ac_rfl
      rw [heq]
      change ENNReal.ofReal (K.kin ‖z‖ * b * m * e) ≤ _
      rw [hkin _ hz₀.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hb) hm) (Real.exp_nonneg _))
    · have hn := hfwd.ang_div_norm_eq_zero_of_inner_neg hσ (lt_of_not_ge hf)
      change K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) = 0 at hn
      simp [CollisionKernel.B, hn]
  have hσm (v : Vel d) : Measurable (U v) := hU.of_uncurry_left (x := v)
  have hinner : Measurable (fun v : Vel d => ∫⁻ σ, U v σ ∂sphereMeasure d) :=
    hU.lintegral_prod_right'
  refine le_trans (b := ∫⁻ v : Vel d, ∫⁻ σ : S, L * U v σ ∂sphereMeasure d) ?_ ?_
  · exact lintegral_mono fun v => lintegral_mono (hpt v)
  · have hf (v : Vel d) : (∫⁻ σ, L * U v σ ∂sphereMeasure d) =
        L * ∫⁻ σ, U v σ ∂sphereMeasure d := lintegral_const_mul _ (hσm v)
    have he : (∫⁻ v : Vel d, ∫⁻ σ : S, L * U v σ ∂sphereMeasure d) =
        ∫⁻ v : Vel d, L * ∫⁻ σ : S, U v σ ∂sphereMeasure d := lintegral_congr hf
    rw [he, lintegral_const_mul _ hinner]
    change (∫⁻ v, ∫⁻ σ, U v σ ∂sphereMeasure d) ≤ D * ∫⁻ v, F v at hvel
    have hh : (∫⁻ v, ∫⁻ σ, U v σ ∂sphereMeasure d) ≤
        D * (A * ENNReal.ofReal (bracket vs ^ β)) := hvel.trans (mul_le_mul_right hrad D)
    exact (mul_le_mul_right hh L).trans_eq (by
      simp only [β, mul_comm (2 : ℝ) s]
      ac_rfl)

/-- The angularly integrated Maxwellian difference, with the velocity
of the other particle kept fixed. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_maxwellianPowerDifference_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ vs : Vel d,
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (stdMaxwellian d (postVel v vs σ) ^ a - stdMaxwellian d v ^ a) ^ 2)
          ∂sphereMeasure d) ≤ B * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
  obtain ⟨A, hA, hpre⟩ := h.exists_lintegral_min_mul_gaussian_le hd hs hγ hkin
    (ρ := a / 2) (by positivity)
  obtain ⟨B, hB, hpost⟩ := h.exists_lintegral_min_mul_postGaussian_le hfwd hd hs₀ hs hγ hkin
    (ρ := a / 2) (by positivity)
  obtain ⟨L, hL, hdiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) ha
  let c := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a
  have hc : 0 ≤ c := by positivity
  let q (v : Vel d) := Real.exp (-(a / 2 * ‖v‖ ^ 2))
  have hq (v : Vel d) : stdMaxwellian d v ^ a = c * q v := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ← Real.exp_mul]
    congr 1
    unfold q
    congr 1
    ring
  refine ⟨ENNReal.ofReal (L * c) * (A + B),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩),
    fun vs => ?_⟩
  let S := sphere (0 : Vel d) 1
  let P (v : Vel d) (σ : S) := K.B (v - vs) σ * min (‖postVel v vs σ - v‖ ^ 2) 1
  let U (v : Vel d) (σ : S) := ENNReal.ofReal (P v σ * q v)
  let V (v : Vel d) (σ : S) := ENNReal.ofReal (P v σ * q (postVel v vs σ))
  have hb' : Measurable fun p : Vel d × S => K.B (p.1 - vs) p.2 := by
    unfold CollisionKernel.B
    have hn : Measurable fun p : Vel d × S => K.kin ‖p.1 - vs‖ := by
      simp_rw [hkin _ (norm_nonneg _)]
      fun_prop
    exact hn.mul (h.measurable_ang.comp (by fun_prop))
  have hP : Measurable (Function.uncurry P) := by
    exact hb'.mul (by unfold postVel; fun_prop)
  have hU : Measurable (Function.uncurry U) :=
    (hP.mul (by unfold q; fun_prop)).ennreal_ofReal
  have hV : Measurable (Function.uncurry V) :=
    (hP.mul (by unfold q postVel; fun_prop)).ennreal_ofReal
  have hm (v : Vel d) (σ : S) : 0 ≤ P v σ :=
    mul_nonneg (K.B_nonneg _ _) (le_min (sq_nonneg _) zero_le_one)
  have hpt (v : Vel d) (σ : S) :
      ENNReal.ofReal (K.B (v - vs) σ *
        (stdMaxwellian d (postVel v vs σ) ^ a - stdMaxwellian d v ^ a) ^ 2) ≤
      ENNReal.ofReal (L * c) * (U v σ + V v σ) := by
    have hh := hdiff v (postVel v vs σ)
    rw [hq, hq] at hh
    rw [hq, hq]
    refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hh (K.B_nonneg _ _))).trans_eq ?_
    unfold U V
    rw [← ENNReal.ofReal_add (mul_nonneg (hm _ _) (Real.exp_nonneg _))
      (mul_nonneg (hm _ _) (Real.exp_nonneg _)), ← ENNReal.ofReal_mul (mul_nonneg hL hc)]
    congr 1
    unfold P
    ring
  refine le_trans (b := ∫⁻ v : Vel d, ∫⁻ σ : S,
    ENNReal.ofReal (L * c) * (U v σ + V v σ) ∂sphereMeasure d) ?_ ?_
  · exact lintegral_mono fun v => lintegral_mono (hpt v)
  · have hinner (v : Vel d) : Measurable (U v) := hU.of_uncurry_left (x := v)
    have hinner' (v : Vel d) : Measurable (V v) := hV.of_uncurry_left (x := v)
    have houter : Measurable fun v : Vel d => ∫⁻ σ, U v σ ∂sphereMeasure d :=
      hU.lintegral_prod_right'
    have houter' : Measurable fun v : Vel d => ∫⁻ σ, V v σ ∂sphereMeasure d :=
      hV.lintegral_prod_right'
    have hsplit (v : Vel d) :
        (∫⁻ σ, ENNReal.ofReal (L * c) * (U v σ + V v σ) ∂sphereMeasure d) =
          ENNReal.ofReal (L * c) *
            ((∫⁻ σ, U v σ ∂sphereMeasure d) + ∫⁻ σ, V v σ ∂sphereMeasure d) := by
      have hm : Measurable fun σ => U v σ + V v σ := (hinner v).add (hinner' v)
      rw [lintegral_const_mul _ hm, lintegral_add_left (hinner v)]
    have he : (∫⁻ v : Vel d, ∫⁻ σ : S,
        ENNReal.ofReal (L * c) * (U v σ + V v σ) ∂sphereMeasure d) =
          ∫⁻ v : Vel d, ENNReal.ofReal (L * c) *
            ((∫⁻ σ : S, U v σ ∂sphereMeasure d) + ∫⁻ σ : S, V v σ ∂sphereMeasure d) :=
      lintegral_congr hsplit
    rw [he]
    have hm : Measurable fun v =>
        (∫⁻ σ, U v σ ∂sphereMeasure d) + ∫⁻ σ, V v σ ∂sphereMeasure d := houter.add houter'
    rw [lintegral_const_mul _ hm, lintegral_add_left houter, mul_assoc]
    apply mul_le_mul_right
    have hUbound : (∫⁻ v, ∫⁻ σ, U v σ ∂sphereMeasure d) ≤
        A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
      rw [← (measurePreserving_add_right (volume : Measure (Vel d)) vs).lintegral_comp houter]
      simp only [U, P, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg, q]
      exact hpre vs
    exact (add_le_add hUbound (hpost vs)).trans_eq (by rw [add_mul])

/-- The angularly integrated Maxwellian difference, with the velocity
of the other particle kept fixed. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_maxwellianDifference_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ vs : Vel d,
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d) ≤ B * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) := by
  simpa only [Real.sqrt_eq_rpow] using
    h.exists_lintegral_maxwellianPowerDifference_le hfwd hd hs₀ hs hγ hkin
      (a := 1 / 2) (by norm_num)

/-- Tonelli's identity for the velocity difference weighted by the test square, with the
second velocity as the outer variable. -/
theorem lintegral_weightedDifference_eq_of_measurable {K : CollisionKernel d}
    (hb : Measurable K.ang) (hk : Measurable fun p : Vel d × Vel d => K.kin ‖p.1 - p.2‖)
    {q g : Vel d → ℝ} (hq : Measurable q) (hg : Measurable g) :
    (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      ENNReal.ofReal (g x.1.2 ^ 2 *
        (q (postVel x.1.1 x.1.2 x.2) -
          q x.1.1) ^ 2) ∂K.collisionMeasure) =
      ∫⁻ vs : Vel d, (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ *
          (q (postVel v vs σ) - q v) ^ 2)
          ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) := by
  let S := sphere (0 : Vel d) 1
  let X := (Vel d × Vel d) × S
  let b (x : X) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let T (x : X) := ENNReal.ofReal ((q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2)
  let G (x : X) := ENNReal.ofReal (g x.1.2 ^ 2)
  have hbmeas : Measurable b :=
    (hk.comp measurable_fst |>.mul (hb.comp (by fun_prop))).ennreal_ofReal
  have hT : Measurable T := by unfold T; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hprod : Measurable (b * T) := hbmeas.mul hT
  have he (x : X) : ENNReal.ofReal (g x.1.2 ^ 2 *
      (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2) = (T * G) x := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [T, G, Pi.mul_apply]
    exact mul_comm _ _
  change (∫⁻ x : X, ENNReal.ofReal (g x.1.2 ^ 2 *
    (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2) ∂K.collisionMeasure) = _
  simp_rw [he]
  change (∫⁻ x, (T * G) x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity b) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hbmeas (hT.mul hG),
    lintegral_prod _ (hbmeas.mul (hT.mul hG)).aemeasurable,
    lintegral_prod_symm' _ (hbmeas.mul (hT.mul hG)).lintegral_prod_right']
  apply lintegral_congr
  intro vs
  let W (v : Vel d) (σ : S) := (b * T) ((v, vs), σ)
  have hcomp : Measurable (fun p : Vel d × S => ((p.1, vs), p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hm : Measurable (Function.uncurry W) := hprod.comp hcomp
  have hslice (v : Vel d) : Measurable (W v) :=
    hm.of_uncurry_left (x := v)
  have hprod' : Measurable fun v : Vel d => ∫⁻ σ, W v σ ∂sphereMeasure d :=
    hm.lintegral_prod_right'
  have heq (v : Vel d) (σ : S) : (b * (T * G)) ((v, vs), σ) =
      W v σ * ENNReal.ofReal (g vs ^ 2) := by
    simp only [W, G, Pi.mul_apply, mul_assoc]
  simp_rw [heq]
  have hslice' (v : Vel d) : (∫⁻ σ, W v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) =
      (∫⁻ σ, W v σ ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) :=
    lintegral_mul_const _ (hslice v)
  have hEq' : (∫⁻ v : Vel d, ∫⁻ σ : S, W v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) =
      ∫⁻ v : Vel d, (∫⁻ σ : S, W v σ ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) :=
    lintegral_congr hslice'
  rw [hEq', lintegral_mul_const _ hprod']
  congr 1
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro σ
  change ENNReal.ofReal (K.B (v - vs) σ) *
    ENNReal.ofReal ((q (postVel v vs σ) - q v) ^ 2) = _
  rw [← ENNReal.ofReal_mul (K.B_nonneg _ _)]

/-- Tonelli's identity for the Maxwellian-difference energy, with the
second velocity as the outer variable. -/
theorem lintegral_maxwellianDifferenceEnergy_eq_of_measurable {K : CollisionKernel d}
    (hb : Measurable K.ang) (hk : Measurable fun p : Vel d × Vel d => K.kin ‖p.1 - p.2‖)
    {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      ENNReal.ofReal (g x.1.2 ^ 2 *
        (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
          Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure) =
      ∫⁻ vs : Vel d, (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ *
          (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) := by
  let q (v : Vel d) := Real.sqrt (stdMaxwellian d v)
  have hq : Measurable q := (Real.continuous_sqrt.comp continuous_maxwellian).measurable
  change (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      ENNReal.ofReal (g x.1.2 ^ 2 * (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2)
        ∂K.collisionMeasure) =
    ∫⁻ vs : Vel d, (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.B (v - vs) σ * (q (postVel v vs σ) - q v) ^ 2) ∂sphereMeasure d) *
        ENNReal.ofReal (g vs ^ 2)
  exact lintegral_weightedDifference_eq_of_measurable (K := K) (q := q) (g := g) hb hk hq hg

/-- Tonelli's identity for the Maxwellian-difference energy with a radial power. -/
theorem lintegral_maxwellianDifferenceEnergy_eq {K : CollisionKernel d}
    (hb : Measurable K.ang) {γ : ℝ} (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
      ENNReal.ofReal (g x.1.2 ^ 2 *
        (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
          Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure) =
      ∫⁻ vs : Vel d, (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ *
          (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) := by
  apply lintegral_maxwellianDifferenceEnergy_eq_of_measurable hb _ hg
  simp_rw [hkin _ (norm_nonneg _)]
  fun_prop

/-- AMUXY JFA (2012), Lemma 2.6. Only the angular upper tail bound is
needed for the upper estimate of the Maxwellian-difference energy. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_maxwellianPowerDifferenceEnergy_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        ENNReal.ofReal (g x.1.2 ^ 2 *
          (stdMaxwellian d (postVel x.1.1 x.1.2 x.2) ^ a -
            stdMaxwellian d x.1.1 ^ a) ^ 2) ∂K.collisionMeasure) ≤
        B * ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) := by
  obtain ⟨B, hB, hb⟩ := h.exists_lintegral_maxwellianPowerDifference_le hfwd hd hs₀ hs hγ hkin ha
  refine ⟨B, hB, fun g hg => ?_⟩
  have hk : Measurable fun p : Vel d × Vel d => K.kin ‖p.1 - p.2‖ := by
    simp_rw [hkin _ (norm_nonneg _)]
    fun_prop
  have hq : Measurable fun v : Vel d => stdMaxwellian d v ^ a :=
    continuous_maxwellian.measurable.pow_const a
  rw [lintegral_weightedDifference_eq_of_measurable h.measurable_ang hk hq hg]
  have hm : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro v
  dsimp only
  rw [ENNReal.ofReal_mul (bracket_rpow_pos _ _).le, ← mul_assoc]
  exact mul_le_mul_left (hb v) _

/-- AMUXY JFA (2012), Lemma 2.6. Only the angular upper tail bound is
needed for the upper estimate of the Maxwellian-difference energy. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_maxwellianDifferenceEnergy_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hfwd : NonCutoff.IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        ENNReal.ofReal (g x.1.2 ^ 2 *
          (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
            Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure) ≤
        B * ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) := by
  simpa only [Real.sqrt_eq_rpow] using
    h.exists_lintegral_maxwellianPowerDifferenceEnergy_le hfwd hd hs₀ hs hγ hkin
      (a := 1 / 2) (by norm_num)

/-- A bounded square displacement costs only weighted L² when the other
incoming velocity carries a Gaussian. This is the remainder in localizing
the first collision difference by a Gaussian multiplier. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_min_postVel_mul_stdMaxwellian_le
    [NeZero d] {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    (hγ : -(d : ℝ) < γ + 2 * s) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1, ENNReal.ofReal
        (stdMaxwellian d x.1.1 * min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
          g x.1.2 ^ 2) ∂K.collisionMeasure) ≤
        B * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
  obtain ⟨D, hD, hh⟩ := h.exists_lintegral_min_mul_gaussian_le hd hs hγ hkin
    (ρ := 1 / 2) (by norm_num)
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨ENNReal.ofReal c * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, fun g hg => ?_⟩
  let S := sphere (0 : Vel d) 1
  let Z := (Vel d × Vel d) × S
  let W (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let U (x : Z) := ENNReal.ofReal
    (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * Real.exp (-(1 / 2 * ‖x.1.1‖ ^ 2)))
  let G (x : Z) := ENNReal.ofReal (g x.1.2 ^ 2)
  have hk : Measurable fun x : Z => K.kin ‖x.1.1 - x.1.2‖ := by
    simp_rw [hkin _ (norm_nonneg _)]
    fun_prop
  have hW : Measurable W := (hk.mul (h.measurable_ang.comp (by fun_prop))).ennreal_ofReal
  have hU : Measurable U := by unfold U; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have he (x : Z) :
      ENNReal.ofReal (stdMaxwellian d x.1.1 *
        min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * g x.1.2 ^ 2) =
      ENNReal.ofReal c * (U x * G x) := by
    rw [stdMaxwellian_def]
    dsimp only [U, G, c]
    rw [← ENNReal.ofReal_mul (mul_nonneg (le_min (sq_nonneg _) zero_le_one)
        (Real.exp_nonneg _)), ← ENNReal.ofReal_mul hc]
    congr 1
    rw [show -‖x.1.1‖ ^ 2 / 2 = -(1 / 2 * ‖x.1.1‖ ^ 2) by ring]
    ring
  simp_rw [he]
  have hUG : Measurable fun x => U x * G x := hU.mul hG
  have hWUG : Measurable fun x => W x * (U x * G x) := hW.mul hUG
  rw [lintegral_const_mul _ hUG, mul_assoc]
  apply mul_le_mul_right
  change (∫⁻ x : Z, U x * G x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity W) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hUG]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hWUG.aemeasurable,
    lintegral_prod_symm' _ hWUG.lintegral_prod_right']
  have hM : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  rw [← lintegral_const_mul _ hM]
  apply lintegral_mono
  intro vs
  let F (v : Vel d) (σ : S) := W ((v, vs), σ) * U ((v, vs), σ)
  have hF : Measurable (Function.uncurry F) :=
    (hW.mul hU).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  change (∫⁻ v : Vel d, ∫⁻ σ : S, W ((v, vs), σ) * (U ((v, vs), σ) *
      ENNReal.ofReal (g vs ^ 2)) ∂sphereMeasure d) ≤ _
  simp_rw [← mul_assoc (W _) (U _)]
  change (∫⁻ v : Vel d, ∫⁻ σ : S, F v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) ≤ _
  have hf (v : Vel d) :
      (∫⁻ σ : S, F v σ * ENNReal.ofReal (g vs ^ 2) ∂sphereMeasure d) =
        (∫⁻ σ : S, F v σ ∂sphereMeasure d) * ENNReal.ofReal (g vs ^ 2) :=
    lintegral_mul_const _ (hF.of_uncurry_left (x := v))
  simp_rw [hf]
  have houter : Measurable fun v => ∫⁻ σ : S, F v σ ∂sphereMeasure d :=
    hF.lintegral_prod_right'
  rw [lintegral_mul_const _ houter, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  apply mul_le_mul_left
  rw [← (measurePreserving_add_right (volume : Measure (Vel d)) vs).lintegral_comp houter]
  refine (le_of_eq (lintegral_congr fun v => lintegral_congr fun σ => ?_)).trans (hh vs)
  simp only [F, W, U, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg]
  rw [← ENNReal.ofReal_mul (K.B_nonneg _ _), mul_assoc]

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementFrequency

/-! # The incoming diagonal on an annular displacement window -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal Classical

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- If `2 ≤ ‖v‖` and `‖vs‖ ≤ 1`, then `(4 : ℝ) ^ (-|p|) * bracket v ^ p` is bounded above by `‖v -
vs‖ ^ p`. -/
private theorem relative_speed_rpow_ge_of_partner_le_one (p : ℝ)
    {v vs : Vel d} (hv : 2 ≤ ‖v‖) (hvs : ‖vs‖ ≤ 1) :
    (4 : ℝ) ^ (-|p|) * bracket v ^ p ≤ ‖v - vs‖ ^ p := by
  have hr : 1 ≤ ‖v - vs‖ := by linarith [norm_le_insert' v vs]
  have hlow : bracket v / 4 ≤ ‖v - vs‖ := by
    linarith [bracket_le_one_add v, norm_le_insert' v vs]
  have hupp : ‖v - vs‖ ≤ 4 * bracket v := by
    linarith [norm_sub_le v vs, norm_le_bracket v, one_le_bracket v]
  by_cases hp : 0 ≤ p
  · rw [abs_of_nonneg hp, Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), mul_comm,
      ← div_eq_mul_inv, ← Real.div_rpow (bracket_pos v).le (by norm_num : 0 ≤ (4 : ℝ))]
    exact Real.rpow_le_rpow (div_nonneg (bracket_pos v).le (by norm_num)) hlow hp
  · rw [abs_of_neg (lt_of_not_ge hp), neg_neg, ← Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ))
      (bracket_pos v).le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hupp (le_of_not_ge hp)

/-- On collisions with incoming partner in the unit ball, the annular loss frequency
retains the angular scale R ^ (d − 1) and the velocity weight at large incoming velocities. -/
theorem exists_displacementWindow_incoming_frequency_ge (hd : 2 ≤ d) (p : ℝ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ {θ₀ R : ℝ}, 0 < θ₀ → 0 < R →
      ∀ v : Vel d, max 2 (1 + 6 * R / min θ₀ 1) ≤ ‖v‖ →
      c * ENNReal.ofReal (R ^ (d - 1)) * ENNReal.ofReal (bracket v ^ p) ≤
        ∫⁻ vs : Vel d, if ‖vs‖ ≤ 1 then
          (∫⁻ σ : sphere (0 : Vel d) 1,
            displacementWindowDensity (p + (d - 1 : ℕ)) θ₀ R (4 * R) ((v, vs), σ)
              ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs) else 0 := by
  let B : Set (Vel d) := closedBall 0 1
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 2)
  let A : ℝ := UnitSphereArea.unitSphereArea (d - 1) * (2 * (8 / Real.pi) ^ (d - 2))
  have hm : 0 < m := by dsimp [m]; positivity
  have hS : 0 < UnitSphereArea.unitSphereArea (d - 1) := by
    rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
    have hdp : (0 : ℝ) < (d - 1 : ℕ) := by
      exact_mod_cast (show 0 < d - 1 by omega)
    have hΓ := Real.Gamma_pos_of_pos (half_pos hdp)
    positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let D := ENNReal.ofReal (A * (4 : ℝ) ^ (-|p|) * m)
  have hD : 0 < D := ENNReal.ofReal_pos.mpr (by positivity)
  have hB : 0 < volume B := by
    apply Measure.measure_pos_of_mem_nhds volume (x := (0 : Vel d))
    exact closedBall_mem_nhds _ one_pos
  refine ⟨D * volume B, ENNReal.mul_pos hD.ne' hB.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne,
    fun {θ₀ R} hθ₀ hR v hv => ?_⟩
  let U := D * ENNReal.ofReal (R ^ (d - 1)) * ENNReal.ofReal (bracket v ^ p)
  have hU : D * volume B * ENNReal.ofReal (R ^ (d - 1)) * ENNReal.ofReal (bracket v ^ p) =
      ∫⁻ vs, B.indicator (fun _ => U) vs := by
    rw [lintegral_indicator measurableSet_closedBall, lintegral_const, Measure.restrict_apply_univ]
    unfold U
    ac_rfl
  rw [hU]
  apply lintegral_mono
  intro vs
  dsimp only []
  by_cases hvs : vs ∈ B
  · have hs : ‖vs‖ ≤ 1 := by simpa only [B, mem_closedBall, dist_zero_right] using hvs
    rw [indicator_of_mem hvs, if_pos hs]
    have hv₂ := (le_max_left _ _).trans hv
    have hrel : 1 ≤ ‖v - vs‖ := by linarith [norm_le_insert' v vs]
    have hr : 0 < ‖v - vs‖ := zero_lt_one.trans_le hrel
    have hτ : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
    have hrt : 6 * R / ‖v - vs‖ ≤ min θ₀ 1 := by
      rw [div_le_iff₀ hr, ← div_le_iff₀' hτ]
      linarith [(le_max_right (2 : ℝ) (1 + 6 * R / min θ₀ 1)).trans hv, norm_le_insert' v vs]
    have ha := displacementWindowAngularMass_ge hd (p + (d - 1 : ℕ)) hR hr hrt
    have he : ENNReal.ofReal (A * R ^ (d - 1) * ‖v - vs‖ ^ p) =
        ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
          ((ENNReal.ofReal (2 * R / ‖v - vs‖) *
            ENNReal.ofReal ((8 * R / (Real.pi * ‖v - vs‖)) ^ (d - 2))) *
            ENNReal.ofReal (‖v - vs‖ ^ (p + (d - 1 : ℕ)))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R / ‖v - vs‖),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R / ‖v - vs‖ *
          (8 * R / (Real.pi * ‖v - vs‖)) ^ (d - 2)), ← ENNReal.ofReal_mul hS.le]
      congr 1
      rw [Real.rpow_add hr, Real.rpow_natCast,
        show 8 * R / (Real.pi * ‖v - vs‖) = (8 / Real.pi) * (R / ‖v - vs‖) by
          field_simp, mul_pow,
        show 2 * R / ‖v - vs‖ = 2 * (R / ‖v - vs‖) by ring]
      have hpow : (R / ‖v - vs‖) ^ (d - 2) * (R / ‖v - vs‖) *
          ‖v - vs‖ ^ (d - 1) = R ^ (d - 1) := by
        rw [← pow_succ, show d - 2 + 1 = d - 1 by omega, div_pow,
          div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
      unfold A
      rw [← hpow]
      ring
    have hμ : m ≤ stdMaxwellian d vs := by
      unfold m
      rw [stdMaxwellian_def]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [(sq_le_sq₀ (norm_nonneg vs) zero_le_one).2 hs]
    refine le_trans ?_ (mul_le_mul' (he.trans_le ha) (ENNReal.ofReal_le_ofReal hμ))
    unfold U D
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A * (4 : ℝ) ^ (-|p|) * m),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤
        A * (4 : ℝ) ^ (-|p|) * m * R ^ (d - 1)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA.le (pow_nonneg hR.le _))
        (Real.rpow_nonneg hr.le _))]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (relative_speed_rpow_ge_of_partner_le_one p hv₂ hs)
      (show 0 ≤ A * R ^ (d - 1) * m by positivity)
    linarith
  · rw [indicator_of_notMem hvs]
    exact bot_le

end KineticTheory.Boltzmann

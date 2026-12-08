import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.RadialMoment
import PDEResearchLib.Toolkit.HarmonicAnalysis.Riesz.RieszPotentialFourierTransform
/-! # Velocity moment integrals for the Gaussian correction -/
open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
local notation "V" => Vel 3
local notation "N" => fun (p : ℝ) (f : V → ℝ) =>
  eLpNorm (fun v => bracket v ^ p * f v) 2 volume
/-- The inverse speed on the unit ball is square integrable in
three velocity dimensions. -/
private theorem memLp_localInverseSpeed : MemLp localInverseSpeed 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm measurable_localInverseSpeed.aestronglyMeasurable).mpr
  have h : IntegrableOn (fun v : V => ‖v‖ ^ (-2 : ℝ)) (ball (0 : V) 2) :=
    RieszPotentialFT.integrableOn_norm_rpow_neg_ball (by norm_num [Vel]) (by norm_num)
  have h' := h.mono_set (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have he : (fun v : V => ‖localInverseSpeed v‖ ^ 2) =
      (closedBall (0 : V) 1).indicator (fun v => ‖v‖ ^ (-2 : ℝ)) := by
    funext v
    by_cases hv : v ∈ closedBall (0 : V) 1
    · rw [localInverseSpeed, indicator_of_mem hv, indicator_of_mem hv,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow]
    · simp [localInverseSpeed, indicator_of_notMem, hv]
  rw [he, integrable_indicator_iff isClosed_closedBall.measurableSet]
  exact h'
/-- Weighted (L^2) controls the velocity moment when the surplus
polynomial exponent exceeds half the dimension. -/
private theorem exists_weightedL1_le (η : ℝ) (hη : 3 / 2 < η) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ β : ℝ, ∀ {f : V → ℝ}, Measurable f →
      eLpNorm (fun v => bracket v ^ β * f v) 1 volume ≤ A * N (β + η) f := by
  let a (v : V) := bracket v ^ (-η)
  have ha : Measurable a := (continuous_bracket_rpow _).measurable
  have hA : MemLp a 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr
    have hdim : (Module.finrank ℝ V : ℝ) < 2 * η := by norm_num [Vel]; linarith
    have hint := integrable_rpow_neg_one_add_norm_sq
      (E := V) (μ := (volume : Measure V)) hdim
    have he (v : V) : ‖a v‖ ^ 2 = (1 + ‖v‖ ^ 2) ^ (-η) := by
      rw [Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
      simp only [bracket_rpow_eq]
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show -η / 2 * 2 = -η by ring]
    refine hint.congr (ae_of_all _ fun v => ?_)
    change (1 + ‖v‖ ^ 2) ^ (-(2 * η) / 2) = ‖a v‖ ^ 2
    rw [he, show -(2 * η) / 2 = -η by ring]
  refine ⟨eLpNorm a 2 volume, hA.eLpNorm_ne_top, ?_⟩
  intro β f hf
  let b (v : V) := bracket v ^ (β + η) * f v
  have hb : Measurable b := (continuous_bracket_rpow _).measurable.mul hf
  have he : (fun v => bracket v ^ β * f v) = a * b := by
    funext v
    change bracket v ^ β * f v = bracket v ^ (-η) * (bracket v ^ (β + η) * f v)
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), show -η + (β + η) = β by ring]
  rw [he]
  change eLpNorm (a • b) 1 volume ≤ eLpNorm a 2 volume * eLpNorm b 2 volume
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hb.aestronglyMeasurable ha.aestronglyMeasurable
/-- The radial correction is integrable in the first input, with the same
moment loss as the first term of Proposition 2.4. -/
theorem exists_radialMoment_le (β η : ℝ) (hβ : 0 ≤ β) (hη : 3 / 2 < η) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f → ∀ x : V,
      (∫⁻ v, ENNReal.ofReal ((localInverseSpeed (x - v) + bracket (x - v) ^ β) * |f v|))
        ≤ A * N (β + η) f * ENNReal.ofReal (bracket x ^ β) := by
  obtain ⟨B, hB, hMoment⟩ := exists_weightedL1_le η hη
  let E := eLpNorm localInverseSpeed 2 volume
  let C := ENNReal.ofReal ((2 : ℝ) ^ β)
  refine ⟨E + C * B, ENNReal.add_ne_top.mpr
    ⟨memLp_localInverseSpeed.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB⟩, ?_⟩
  intro f hf x
  let F (v : V) := localInverseSpeed (x - v)
  have hF : Measurable F := measurable_localInverseSpeed.comp (measurable_const.sub measurable_id)
  have hL : eLpNorm (f • F) 1 volume ≤ E * N (β + η) f := by
    have he : eLpNorm F 2 volume = E :=
      eLpNorm_comp_measurePreserving measurable_localInverseSpeed.aestronglyMeasurable
        ((volume : Measure V).measurePreserving_sub_left x)
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hF.aestronglyMeasurable hf.aestronglyMeasurable).trans ?_
    rw [he, mul_comm _ E]
    apply mul_le_mul_right _ _
    apply eLpNorm_mono_ae
    refine ae_of_all _ fun v => ?_
    change ‖f v‖ ≤ ‖bracket v ^ (β + η) * f v‖
    rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := v)
        (by linarith : 0 ≤ β + η))
  have hLoc : (∫⁻ v, ENNReal.ofReal (F v * |f v|)) = eLpNorm (f • F) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    apply lintegral_congr
    intro v
    rw [← ofReal_norm]
    change ENNReal.ofReal (F v * |f v|) = ENNReal.ofReal ‖f v * F v‖
    rw [norm_mul, Real.norm_of_nonneg (localInverseSpeed_nonneg _), Real.norm_eq_abs, mul_comm]
  have hFar : (∫⁻ v, ENNReal.ofReal (bracket (x - v) ^ β * |f v|)) ≤
      C * B * N (β + η) f * ENNReal.ofReal (bracket x ^ β) := by
    have hbr (v : V) : bracket (x - v) ^ β ≤
        (2 : ℝ) ^ β * bracket x ^ β * bracket v ^ β := by
      have hsub : bracket (x - v) ≤ bracket x + bracket v := by
        have h := bracket_le_add_norm_sub (x - v) x
        rw [show x - v - x = -v by abel, norm_neg] at h
        exact h.trans (add_le_add_right (norm_le_bracket v) _)
      have hb₁ := le_mul_of_one_le_right (bracket_pos x).le (one_le_bracket v)
      have hb₂ := le_mul_of_one_le_left (bracket_pos v).le (one_le_bracket x)
      have hmul : bracket (x - v) ≤ 2 * bracket x * bracket v :=
        hsub.trans ((add_le_add hb₁ hb₂).trans_eq (by ring))
      have h := Real.rpow_le_rpow (bracket_pos (x - v)).le hmul hβ
      rwa [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos x).le) (bracket_pos v).le,
        Real.mul_rpow (by norm_num) (bracket_pos x).le] at h
    calc
      _ ≤ (∫⁻ v, (C * ENNReal.ofReal (bracket x ^ β)) *
          ENNReal.ofReal (bracket v ^ β * |f v|)) := by
        apply lintegral_mono
        intro v
        change ENNReal.ofReal (bracket (x - v) ^ β * |f v|) ≤
          (ENNReal.ofReal ((2 : ℝ) ^ β) * ENNReal.ofReal (bracket x ^ β)) *
            ENNReal.ofReal (bracket v ^ β * |f v|)
        have htwo : 0 ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
        rw [← ENNReal.ofReal_mul htwo,
          ← ENNReal.ofReal_mul (mul_nonneg htwo (bracket_rpow_nonneg _ _))]
        refine ENNReal.ofReal_le_ofReal ?_
        exact (mul_le_mul_of_nonneg_right (hbr v) (abs_nonneg _)).trans_eq (by ring)
      _ = (C * ENNReal.ofReal (bracket x ^ β)) *
          eLpNorm (fun v => bracket v ^ β * f v) 1 volume := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), eLpNorm_one_eq_lintegral_enorm]
        congr 1
        apply lintegral_congr fun v => ?_
        rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg _ _),
          Real.norm_eq_abs]
      _ ≤ _ := by
        exact (mul_le_mul_right (hMoment β hf) _).trans_eq (by ring)
  simp_rw [add_mul, ENNReal.ofReal_add
    (mul_nonneg (localInverseSpeed_nonneg _) (abs_nonneg _))
    (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _))]
  have hFL : Measurable (fun v : V =>
      ENNReal.ofReal (localInverseSpeed (x - v) * |f v|)) :=
    (hF.mul (continuous_abs.measurable.comp hf)).ennreal_ofReal
  rw [lintegral_add_left hFL, hLoc]
  refine add_le_add (hL.trans ?_) hFar
  have hx : (1 : ℝ) ≤ bracket x ^ β := by
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := x) hβ
  apply le_mul_of_one_le_right'
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hx
end KineticTheory.Boltzmann.AMUXY.AA

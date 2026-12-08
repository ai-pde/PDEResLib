import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
import PDEResearchLib.Toolkit.MeasureTheory.Lp.WeightedLpIntersection

/-! # The relative-speed convolution in AMSY (3.18) -/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- Assume `0 ≤ γ`, `g` is measurable, and `fun w => bracket w ^ γ * |g w|` is integrable. Then
`fun w => ‖v - w‖ ^ γ * g w` is integrable. -/
private theorem integrable_kinetic_mul {γ : ℝ} (hγ : 0 ≤ γ) (v : V)
    {g : V → ℝ} (hg : Measurable g) (hgi : Integrable (fun w => bracket w ^ γ * |g w|)) :
    Integrable (fun w => ‖v - w‖ ^ γ * g w) := by
  refine (hgi.const_mul (bracket v ^ γ)).mono'
    (((by fun_prop : Measurable fun w : V => ‖v - w‖ ^ γ).mul hg).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  have hp := Real.rpow_le_rpow (norm_nonneg (v - w)) (norm_sub_le_bracket_mul v w) hγ
  rw [Real.mul_rpow (bracket_pos v).le (bracket_pos w).le] at hp
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (by ring)

/-- `(fun w : V => bracket w ^ γ * |stdMaxwellian 3 w|)` is integrable. -/
private theorem integrable_abs_weighted_stdMaxwellian (γ : ℝ) :
    Integrable (fun w : V => bracket w ^ γ * |stdMaxwellian 3 w|) := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  exact ((weightedSchwartzCLM γ M).integrable (μ := volume)).congr (ae_of_all _ fun w => by
    change weightedSchwartzCLM γ M w = bracket w ^ γ * |stdMaxwellian 3 w|
    rw [weightedSchwartzCLM_apply, stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one,
      abs_of_nonneg (stdMaxwellian_pos w).le])

/-- `∫ w in ball a 1, stdMaxwellian 3 w` is positive. -/
private theorem integral_stdMaxwellian_ball_pos (a : V) :
    0 < ∫ w in ball a 1, stdMaxwellian 3 w := by
  have hm : Integrable (stdMaxwellian 3) := integrable_maxwellian one_pos
  apply (integral_pos_iff_support_of_nonneg (stdMaxwellian_pos (d := 3) · |>.le)
    hm.integrableOn).mpr
  have hs : Function.support (stdMaxwellian 3) = Set.univ := by
    ext w
    simp [Function.mem_support, (stdMaxwellian_pos w).ne']
  rw [hs, Measure.restrict_apply_univ]
  exact measure_ball_pos volume a zero_lt_one

/-- The Maxwellian relative-speed convolution controls the full velocity weight
in the moment term of (3.18). -/
theorem exists_pos_bracket_rpow_le_integral_kinetic_stdMaxwellian
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ c > 0, ∀ v : V, c * bracket v ^ γ ≤ ∫ w : V, ‖v - w‖ ^ γ * stdMaxwellian 3 w := by
  obtain ⟨a, ha⟩ := exists_norm_eq V (by norm_num : 0 ≤ (4 : ℝ))
  let m (c : V) := ∫ w in ball c 1, stdMaxwellian 3 w
  let c := (1 / 4 : ℝ) ^ γ * min (m 0) (m a)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (lt_min (integral_stdMaxwellian_ball_pos _) (integral_stdMaxwellian_ball_pos _))
  have hm : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hmi := integrable_abs_weighted_stdMaxwellian γ
  refine ⟨c, hc, fun v => ?_⟩
  have hI := integrable_kinetic_mul hγ v hm hmi
  have hball (b : V) (hb : ∀ w ∈ ball b 1, bracket v / 4 ≤ ‖v - w‖)
      (hm' : min (m 0) (m a) ≤ m b) :
      c * bracket v ^ γ ≤ ∫ w : V, ‖v - w‖ ^ γ * stdMaxwellian 3 w := by
    have hcoef : bracket v ^ γ * (1 / 4 : ℝ) ^ γ = (bracket v / 4) ^ γ := by
      rw [show bracket v / 4 = bracket v * (1 / 4) by ring,
        Real.mul_rpow (bracket_pos v).le (by norm_num)]
    have hv₀ : 0 ≤ bracket v / 4 := div_nonneg (bracket_pos v).le (by norm_num)
    calc
      _ ≤ (bracket v / 4) ^ γ * m b := by
        unfold c
        rw [mul_right_comm, mul_comm ((1 / 4 : ℝ) ^ γ), hcoef]
        exact mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg hv₀ _)
      _ = ∫ w in ball b 1, (bracket v / 4) ^ γ * stdMaxwellian 3 w := by
        rw [integral_const_mul]
      _ ≤ ∫ w in ball b 1, ‖v - w‖ ^ γ * stdMaxwellian 3 w := by
        refine setIntegral_mono_on ((integrable_maxwellian one_pos).const_mul _).integrableOn
          hI.integrableOn measurableSet_ball fun w hw => ?_
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hv₀ (hb w hw) hγ) (stdMaxwellian_pos w).le
      _ ≤ _ := setIntegral_le_integral hI (ae_of_all _ fun _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (stdMaxwellian_pos _).le)
  by_cases hv : 2 ≤ ‖v‖
  · refine hball 0 (fun w hw => ?_) (min_le_left _ _)
    have hw₁ : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
    have hrel := norm_sub_norm_le v w
    linarith [bracket_le_two_mul_norm (show 1 ≤ ‖v‖ by linarith)]
  · refine hball a (fun w hw => ?_) (min_le_right _ _)
    have hw₁ : ‖w - a‖ < 1 := mem_ball_iff_norm.mp hw
    have hw₂ := norm_sub_norm_le a w
    have hrel := norm_sub_norm_le w v
    rw [norm_sub_rev a] at hw₂
    rw [norm_sub_rev w] at hrel
    linarith [bracket_le_one_add v]

/-- Adding a perturbation reduces the coefficient in (3.18) by at most its
(L^1_gamma) norm. -/
theorem exists_integral_kinetic_perturbation_ge {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ c > 0, ∀ {g : V → ℝ}, Measurable g →
      Integrable (fun w => bracket w ^ γ * |g w|) → ∀ v : V,
      (c - ∫ w, bracket w ^ γ * |g w|) * bracket v ^ γ ≤
        ∫ w, ‖v - w‖ ^ γ * (stdMaxwellian 3 w + g w) := by
  obtain ⟨c, hc, hm⟩ := exists_pos_bracket_rpow_le_integral_kinetic_stdMaxwellian hγ
  refine ⟨c, hc, fun {g} hg hgi v => ?_⟩
  have hM : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hMi := integrable_abs_weighted_stdMaxwellian γ
  have hIv := integrable_kinetic_mul hγ v hg hgi
  have hIm := integrable_kinetic_mul hγ v hM hMi
  have hb : -(∫ w, bracket w ^ γ * |g w|) * bracket v ^ γ ≤ ∫ w, ‖v - w‖ ^ γ * g w := by
    rw [neg_mul, mul_comm _ (bracket v ^ γ), ← integral_const_mul, ← integral_neg]
    refine integral_mono ((hgi.const_mul _).neg) hIv fun w => ?_
    have hp := Real.rpow_le_rpow (norm_nonneg (v - w)) (norm_sub_le_bracket_mul v w) hγ
    rw [Real.mul_rpow (bracket_pos v).le (bracket_pos w).le] at hp
    have hP := mul_le_mul_of_nonneg_right hp (abs_nonneg (g w))
    have hQ := mul_le_mul_of_nonneg_left (neg_abs_le (g w))
      (Real.rpow_nonneg (norm_nonneg (v - w)) γ)
    linarith only [hP, hQ]
  simp_rw [mul_add]
  rw [integral_add hIm hIv, sub_mul]
  linarith only [hm v, hb]

/-- The double-integral version of the relative-speed lower bound used in (3.18). -/
theorem exists_integral_kinetic_perturbation_sq_ge {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ c > 0, ∀ {g u : V → ℝ}, Measurable g → Measurable u →
      Integrable (fun w => bracket w ^ γ * |g w|) →
      Integrable (fun v => bracket v ^ γ * u v ^ 2) →
      (c - ∫ w, bracket w ^ γ * |g w|) * (∫ v, bracket v ^ γ * u v ^ 2) ≤
        ∫ w : V, (stdMaxwellian 3 w + g w) * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_integral_kinetic_perturbation_ge hγ
  refine ⟨c, hc, fun {g u} hg hu hgi hui => ?_⟩
  let F (w : V) := stdMaxwellian 3 w + g w
  have hF : Measurable F := continuous_maxwellian.measurable.add hg
  have hFi : Integrable (fun w => bracket w ^ γ * |F w|) := by
    refine ((integrable_abs_weighted_stdMaxwellian γ).add hgi).mono'
      (((continuous_bracket_rpow _).measurable.mul
        (continuous_abs.measurable.comp hF)).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (abs_nonneg _)), Pi.add_apply,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (bracket_rpow_nonneg _ _)
  let Q (x : V × V) := ‖x.1 - x.2‖ ^ γ * F x.2 * u x.1 ^ 2
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hQi : Integrable Q ((volume : Measure V).prod volume) := by
    refine (hui.mul_prod hFi).mono' hQ.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Q, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x.1))]
    have h := Real.rpow_le_rpow (norm_nonneg (x.1 - x.2))
      (norm_sub_le_bracket_mul x.1 x.2) hγ
    rw [Real.mul_rpow (bracket_pos _).le (bracket_pos _).le] at h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
      (sq_nonneg _)).trans_eq (by ring)
  have hEq : (∫ w : V, F w * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2) =
      ∫ v : V, (∫ w : V, ‖v - w‖ ^ γ * F w) * u v ^ 2 := by
    calc
      _ = ∫ w : V, ∫ v : V, Q (v, w) := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun v => by unfold Q; ring)
      _ = ∫ x, Q x ∂volume.prod volume := (integral_prod_symm Q hQi).symm
      _ = _ := by
        rw [integral_prod Q hQi]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        rw [← integral_mul_const]
  rw [hEq, ← integral_const_mul]
  refine integral_mono (hui.const_mul _) ?_ fun v => ?_
  · have hI := hQi.integral_prod_left
    refine hI.congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← integral_mul_const]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlow hg hgi v) (sq_nonneg _)

/-- For the energy estimate, keep the mass-one coefficient of the Maxwellian
in the weighted velocity term. The error from the relative speed is bounded
by the unshifted square integral. -/
theorem kinetic_perturbation_sq_ge_half_weight_sub {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {g u : V → ℝ} (hg : Measurable g) (hu : Measurable u)
    (hgi : Integrable (fun w => bracket w ^ γ * |g w|))
    (hui : Integrable (fun v => bracket v ^ γ * u v ^ 2))
    (hsmall : (∫ w, bracket w ^ γ * |g w|) ≤ 1 / 2)
    (hnon : ∀ w, 0 ≤ stdMaxwellian 3 w + g w) :
    (1 / 2 : ℝ) * (∫ v, bracket v ^ γ * u v ^ 2) -
        ((∫ w, bracket w ^ γ * stdMaxwellian 3 w) + 1 / 2) * (∫ v, u v ^ 2) ≤
      ∫ w : V, (stdMaxwellian 3 w + g w) * ∫ v : V, ‖v - w‖ ^ γ * u v ^ 2 := by
  let F (w : V) := stdMaxwellian 3 w + g w
  let M (w : V) := bracket w ^ γ * stdMaxwellian 3 w
  let W := ∫ v, bracket v ^ γ * u v ^ 2
  let U := ∫ v, u v ^ 2
  have hW : 0 ≤ W := integral_nonneg fun v =>
    mul_nonneg (bracket_rpow_nonneg v γ) (sq_nonneg _)
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hbr (v : V) : 1 ≤ bracket v ^ γ :=
    Real.one_le_rpow (one_le_bracket v) hγ
  have hu₂ : Integrable (fun v => u v ^ 2) :=
    hui.mono' (hu.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_mul_of_one_le_left (sq_nonneg _) (hbr _))
  have hg₁ : Integrable g :=
    hgi.mono' hg.aestronglyMeasurable (ae_of_all _ fun w =>
      le_mul_of_one_le_left (abs_nonneg _) (hbr _))
  have hμ : Integrable (stdMaxwellian 3) := integrable_maxwellian one_pos
  have hFi : Integrable F := hμ.add hg₁
  have hMi : Integrable M := (integrable_abs_weighted_stdMaxwellian γ).congr
    (ae_of_all _ fun w => by simp only [M, abs_of_nonneg (stdMaxwellian_pos w).le])
  have hFg : Integrable (fun w => bracket w ^ γ * F w) := by
    have hgi' : Integrable (fun w => bracket w ^ γ * g w) :=
      hgi.mono' ((continuous_bracket_rpow _).measurable.mul hg).aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [norm_mul, Real.norm_of_nonneg (bracket_rpow_nonneg w γ), Real.norm_eq_abs])
    refine (hMi.add hgi').congr (ae_of_all _ fun w => ?_)
    simp only [M, F, Pi.add_apply, mul_add]
  have hmass : (1 / 2 : ℝ) ≤ ∫ w, F w := by
    change (1 / 2 : ℝ) ≤ ∫ w, stdMaxwellian 3 w + g w
    rw [integral_add hμ hg₁, integral_stdMaxwellian]
    have hh := integral_mono hgi.neg hg₁ fun w =>
      (neg_le_neg (le_mul_of_one_le_left (abs_nonneg (g w)) (hbr w))).trans (neg_abs_le _)
    simp only [Pi.neg_apply, integral_neg] at hh
    linarith
  have hmoment : (∫ w, bracket w ^ γ * F w) ≤ (∫ w, M w) + 1 / 2 := by
    refine (integral_mono hFg (hMi.add hgi) fun w => ?_).trans ?_
    · dsimp only [F, M, Pi.add_apply]
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (le_abs_self (g w))
        (bracket_rpow_nonneg w γ)) _
    · simp only [Pi.add_apply, integral_add hMi hgi]
      exact add_le_add_right hsmall _
  let A (v w : V) := ‖v - w‖ ^ γ * u v ^ 2
  have hA (v w : V) : 0 ≤ A v w := by unfold A; positivity
  have hAb (v w : V) : A v w ≤ bracket w ^ γ * (bracket v ^ γ * u v ^ 2) := by
    have h := Real.rpow_le_rpow (norm_nonneg (v - w)) (norm_sub_le_bracket_mul v w) hγ
    rw [Real.mul_rpow (bracket_pos v).le (bracket_pos w).le] at h
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)
  have hAi (w : V) : Integrable (fun v => A v w) :=
    (hui.const_mul _).mono' (by unfold A; fun_prop)
      (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hA v w)]; exact hAb v w)
  have hI (w : V) : W - bracket w ^ γ * U ≤ ∫ v, A v w := by
    change (∫ v, bracket v ^ γ * u v ^ 2) - bracket w ^ γ * (∫ v, u v ^ 2) ≤ _
    rw [← integral_const_mul, ← integral_sub hui (hu₂.const_mul _)]
    refine integral_mono (hui.sub (hu₂.const_mul _)) (hAi w) fun v => ?_
    have hb := Real.rpow_le_rpow (bracket_pos v).le (bracket_le_add_norm_sub v w) hγ
    have hp := Real.rpow_add_le_add_rpow (bracket_pos w).le (norm_nonneg (v - w)) hγ hγ₁
    change bracket v ^ γ * u v ^ 2 - bracket w ^ γ * u v ^ 2 ≤ ‖v - w‖ ^ γ * u v ^ 2
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hb.trans hp]) (sq_nonneg (u v))
  have hInt : Integrable (fun w => F w * ∫ v, A v w) := by
    have hmeas' : Measurable (fun x : V × V => A x.2 x.1) := by unfold A; fun_prop
    have hmeas : Measurable (fun w => ∫ v, A v w) :=
      (hmeas'.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    refine (hFg.mul_const W).mono'
      ((continuous_maxwellian.measurable.add hg).mul hmeas).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hnon _) (integral_nonneg fun v => hA v w))]
    have hbound := integral_mono (hAi w) (hui.const_mul _) (fun v => hAb v w)
    rw [integral_const_mul] at hbound
    exact (mul_le_mul_of_nonneg_left hbound (hnon w)).trans_eq (by ring)
  have hlower : (∫ w, F w) * W - (∫ w, bracket w ^ γ * F w) * U ≤
      ∫ w, F w * ∫ v, A v w := by
    rw [← integral_mul_const, ← integral_mul_const,
      ← integral_sub (hFi.mul_const W) (hFg.mul_const U)]
    refine integral_mono ((hFi.mul_const W).sub (hFg.mul_const U)) hInt fun w => ?_
    exact (show _ = F w * (W - bracket w ^ γ * U) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hI w) (hnon w))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hmass hW)
    (mul_le_mul_of_nonneg_right hmoment hU)).trans hlower

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.Maxwellian
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.PlancherelIntegrable

/-!
# Angular estimates for the Maxwellian energy comparison

The Fourier argument in AMUXY JFA (2012), Lemma 2.17, uses the angular
weight multiplied by the bounded square of the minus displacement.
-/

open MeasureTheory Metric Set PDEResLib ComplexConjugate
open scoped FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- The bounded square of the minus displacement controls a Fourier
test at the incoming frequency and at the plus frequency. -/
theorem HasAngularTailBound.exists_lintegral_min_postVelStar_mul_add_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ F : Vel d → ℝ≥0∞, Continuous F →
      (∫⁻ ξ : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.ang (⟪ξ, σ⟫ / ‖ξ‖) *
          min (‖postVelStar ξ 0 σ‖ ^ 2) 1) *
          (F ξ + F (postVel ξ 0 σ)) ∂sphereMeasure d) ≤
        D * (∫⁻ ξ : Vel d, ENNReal.ofReal (bracket ξ ^ (2 * s)) * F ξ) := by
  let A := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst d s)
  let B := (2 : ℝ≥0∞) ^ d *
    ((C : ℝ≥0∞) * ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s))
  let L := ENNReal.ofReal ((2 : ℝ) ^ (2 * s))
  refine ⟨A + L * B, by dsimp [A, B, L]; finiteness, fun F hF => ?_⟩
  let S := sphere (0 : Vel d) 1
  let W (ξ : Vel d) (σ : S) := ENNReal.ofReal
    (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) * min (‖postVelStar ξ 0 σ‖ ^ 2) 1)
  let H (ξ : Vel d) := ENNReal.ofReal (bracket ξ ^ (2 * s)) * F ξ
  have hH : Continuous H := by
    apply Continuous.ennreal_mul
      (ENNReal.continuous_ofReal.comp (continuous_bracket_rpow _)) hF
    · exact fun _ => Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (bracket_rpow_pos _ _))
    · exact fun _ => Or.inr ENNReal.ofReal_ne_top
  have hW : Measurable (Function.uncurry W) := by
    unfold W Function.uncurry
    exact ((h.measurable_ang.comp (by fun_prop)).mul (by fun_prop)).ennreal_ofReal
  have hpre (ξ : Vel d) :
      (∫⁻ σ : S, W ξ σ * F ξ ∂sphereMeasure d) ≤ A * H ξ := by
    rw [lintegral_mul_const _ (hW.of_uncurry_left (x := ξ))]
    have ha := h.lintegral_sphere_min_postVelStar_le hd hs ξ one_pos
    simp only [one_pow, Real.one_rpow, mul_one] at ha
    refine (mul_le_mul_left ha _).trans ?_
    rw [ENNReal.ofReal_mul (angularMomentConst_nonneg (d := d) hs), ← mul_assoc]
    unfold A H
    rw [mul_assoc]
    apply mul_le_mul_right
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (norm_le_bracket _) (by positivity))) _
  have hpost := h.lintegral_lintegral_relative_min_comp_postVel_le hfwd hd hs₀ hs
    (0 : Vel d) (r := 1) one_pos hH (κ := 1) (by simp)
  simp only [AffineMap.lineMap_apply_one, sub_zero, one_pow, Real.one_rpow,
    mul_one, postVel_sub_self_eq_neg, norm_neg] at hpost
  have hpt (ξ : Vel d) (σ : S) : W ξ σ * F (postVel ξ 0 σ) ≤
      L * (W ξ σ * (ENNReal.ofReal (‖ξ‖ ^ (-2 * s)) * H (postVel ξ 0 σ))) := by
    by_cases hz : ξ = 0
    · subst ξ
      simp [W, postVelStar]
    by_cases hfront : 0 ≤ ⟪ξ, (σ : Vel d)⟫
    · have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hz
      have hnorm : ‖ξ‖ ≤ 2 * bracket (postVel ξ 0 σ) := by
        linarith [half_norm_le_norm_postVel_zero (norm_eq_of_mem_sphere σ) hfront,
          norm_le_bracket (postVel ξ 0 σ)]
      have hpw := Real.rpow_le_rpow hp.le hnorm (show 0 ≤ 2 * s by positivity)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (bracket_pos _).le] at hpw
      have hle : 1 ≤ (2 : ℝ) ^ (2 * s) *
          (‖ξ‖ ^ (-2 * s) * bracket (postVel ξ 0 σ) ^ (2 * s)) := by
        have hh := mul_le_mul_of_nonneg_left hpw (Real.rpow_nonneg hp.le (-2 * s))
        rw [← Real.rpow_add hp, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero] at hh
        exact hh.trans_eq (by ring)
      have hle' : (1 : ℝ≥0∞) ≤ L *
          (ENNReal.ofReal (‖ξ‖ ^ (-2 * s)) *
            ENNReal.ofReal (bracket (postVel ξ 0 σ) ^ (2 * s))) := by
        unfold L
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle
      have hprod := mul_le_mul_right (mul_le_mul_left hle' (F (postVel ξ 0 σ))) (W ξ σ)
      simpa only [H, one_mul, mul_left_comm, mul_comm, mul_assoc] using hprod
    · have hzang := hfwd.ang_div_norm_eq_zero_of_inner_neg
        (norm_eq_of_mem_sphere σ) (lt_of_not_ge hfront)
      simp [W, hzang]
  have hpost' : (∫⁻ ξ : Vel d, ∫⁻ σ : S, W ξ σ * F (postVel ξ 0 σ) ∂sphereMeasure d) ≤
      L * B * ∫⁻ ξ : Vel d, H ξ := by
    refine (lintegral_mono fun ξ => lintegral_mono (hpt ξ)).trans ?_
    simp_rw [lintegral_const_mul' L _ ENNReal.ofReal_ne_top]
    rw [mul_assoc]
    exact mul_le_mul_right hpost L
  have hsum (ξ : Vel d) :
      (∫⁻ σ : S, W ξ σ * (F ξ + F (postVel ξ 0 σ)) ∂sphereMeasure d) =
        (∫⁻ σ : S, W ξ σ * F ξ ∂sphereMeasure d) +
        ∫⁻ σ : S, W ξ σ * F (postVel ξ 0 σ) ∂sphereMeasure d := by
    simp_rw [mul_add]
    exact lintegral_add_left ((hW.of_uncurry_left (x := ξ)).mul measurable_const) _
  change (∫⁻ ξ : Vel d, ∫⁻ σ : S, W ξ σ * (F ξ + F (postVel ξ 0 σ)) ∂sphereMeasure d) ≤
    (A + L * B) * ∫⁻ ξ : Vel d, H ξ
  simp_rw [hsum]
  have hm : Measurable fun ξ : Vel d => ∫⁻ σ : S, W ξ σ * F ξ ∂sphereMeasure d :=
    (hW.mul (hF.measurable.comp measurable_fst)).lintegral_prod_right'
  rw [lintegral_add_left hm, add_mul]
  refine add_le_add ?_ hpost'
  exact (lintegral_mono hpre).trans_eq (lintegral_const_mul _ hH.measurable)

/-- Fourier gain pairing with a multiplier that vanishes quadratically at
zero. This controls the equal-mass Gaussian difference in (2.21). -/
theorem HasAngularTailBound.exists_lintegral_maxwellian_gain_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (G m : Vel d → ℂ) (L : ℝ≥0), Continuous G →
      (∀ ξ, ‖m ξ‖ ≤ L * min (‖ξ‖ ^ 2) 1) →
      (∫⁻ ξ : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.ang (⟪ξ, σ⟫ / ‖ξ‖) * ‖m (postVelStar ξ 0 σ)‖ *
          ‖G ξ‖ * ‖G (postVel ξ 0 σ)‖) ∂sphereMeasure d) ≤
        ((L : ℝ≥0∞) * D) *
          ∫⁻ ξ : Vel d, ENNReal.ofReal (bracket ξ ^ (2 * s)) * ENNReal.ofReal (‖G ξ‖ ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := h.exists_lintegral_min_postVelStar_mul_add_le hfwd hd hs₀ hs
  refine ⟨D, hD, fun G m L hG hm => ?_⟩
  let F (ξ : Vel d) := ENNReal.ofReal (‖G ξ‖ ^ 2)
  let W (ξ : Vel d) (σ : sphere (0 : Vel d) 1) :=
    ENNReal.ofReal (K.ang (⟪ξ, σ⟫ / ‖ξ‖) * min (‖postVelStar ξ 0 σ‖ ^ 2) 1)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (hG.norm.pow _)
  have hpt (ξ : Vel d) (σ : sphere (0 : Vel d) 1) : ENNReal.ofReal
      (K.ang (⟪ξ, σ⟫ / ‖ξ‖) * ‖m (postVelStar ξ 0 σ)‖ * ‖G ξ‖ * ‖G (postVel ξ 0 σ)‖) ≤
      (L : ℝ≥0∞) * (W ξ σ * (F ξ + F (postVel ξ 0 σ))) := by
    let b := K.ang (⟪ξ, σ⟫ / ‖ξ‖)
    let r := min (‖postVelStar ξ 0 σ‖ ^ 2) 1
    let u := ‖G ξ‖
    let v := ‖G (postVel ξ 0 σ)‖
    have hb : 0 ≤ b := K.ang_nonneg _
    have hr : 0 ≤ r := le_min (sq_nonneg _) zero_le_one
    have huv : u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
    change ENNReal.ofReal (b * ‖m (postVelStar ξ 0 σ)‖ * u * v) ≤ _
    unfold W F
    change _ ≤ (L : ℝ≥0∞) *
      (ENNReal.ofReal (b * r) * (ENNReal.ofReal (u ^ 2) + ENNReal.ofReal (v ^ 2)))
    have hL : ENNReal.ofReal (L : ℝ) = (L : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have hmul (z : ℝ) : (L : ℝ≥0∞) * ENNReal.ofReal z = ENNReal.ofReal ((L : ℝ) * z) := by
      calc
        _ = ENNReal.ofReal (L : ℝ) * ENNReal.ofReal z :=
          congrArg (fun t => t * ENNReal.ofReal z) hL.symm
        _ = _ := (ENNReal.ofReal_mul (show (0 : ℝ) ≤ (L : ℝ) from L.2)).symm
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg hb hr), hmul]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ b * ((L : ℝ) * r) * u * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm _) hb) (norm_nonneg _)) (norm_nonneg _)
      _ = (L : ℝ) * (b * r) * (u * v) := by ring
      _ ≤ _ := by
        have hL₀ : (0 : ℝ) ≤ (L : ℝ) := L.2
        have hh : (L : ℝ) * (b * r) * (u * v) ≤ (L : ℝ) * (b * r) * (u ^ 2 + v ^ 2) :=
          mul_le_mul_of_nonneg_left huv (mul_nonneg hL₀ (mul_nonneg hb hr))
        convert hh using 1; ring
  refine (lintegral_mono fun ξ => lintegral_mono (hpt ξ)).trans ?_
  simp_rw [lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top]
  rw [mul_assoc]
  exact mul_le_mul_right (hbound F hF) _

/-- The gain-only Fourier pairing at a Maxwell kinetic factor and zero
background mass, with a quadratic bound on the background transform. -/
theorem HasAngularTailBound.exists_enorm_integral_maxwellian_gain_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (R : CollisionKernel d), (∀ t, R.ang t ≤ K.ang t) →
      ∀ (G m : Vel d → ℂ) (L : ℝ≥0), Continuous G →
      (∀ ξ, ‖m ξ‖ ≤ L * min (‖ξ‖ ^ 2) 1) →
      ‖∫ ξ : Vel d, conj (G ξ) * ∫ σ : sphere (0 : Vel d) 1,
        R.ang (⟪ξ, σ⟫ / ‖ξ‖) • (m (postVelStar ξ 0 σ) * G (postVel ξ 0 σ))
          ∂sphereMeasure d‖ₑ ≤
        ((L : ℝ≥0∞) * D) *
          ∫⁻ ξ : Vel d, ENNReal.ofReal (bracket ξ ^ (2 * s)) *
            ENNReal.ofReal (‖G ξ‖ ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := h.exists_lintegral_maxwellian_gain_le hfwd hd hs₀ hs
  refine ⟨D, hD, fun R hR G m L hG hm => ?_⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine le_trans ?_ (hbound G m L hG hm)
  apply lintegral_mono
  intro ξ
  dsimp only
  rw [enorm_mul]
  refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
  rw [← lintegral_const_mul' _ _ (enorm_ne_top)]
  apply lintegral_mono
  intro σ
  dsimp only
  simp only [← ofReal_norm, norm_mul, Complex.norm_conj, norm_smul,
    Real.norm_of_nonneg (R.ang_nonneg _)]
  rw [← ENNReal.ofReal_mul (norm_nonneg (G ξ))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = R.ang (⟪ξ, σ⟫ / ‖ξ‖) * (‖m (postVelStar ξ 0 σ)‖ *
        ‖G ξ‖ * ‖G (postVel ξ 0 σ)‖) := by ring
    _ ≤ K.ang (⟪ξ, σ⟫ / ‖ξ‖) * (‖m (postVelStar ξ 0 σ)‖ *
        ‖G ξ‖ * ‖G (postVel ξ 0 σ)‖) :=
      mul_le_mul_of_nonneg_right (hR _) (by positivity)
    _ = _ := by ring

/-- The cutoff Maxwellian weak pairing for a mass-zero background, in the
form used to compare two Gaussian backgrounds. The background transform
must have a bounded quadratic zero, as it does for normalized Gaussians. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_maxwellian_of_fourier_zero
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (R : CollisionKernel d), Cutoff.IsGradCutoff R →
      (∀ r, R.kin r = 1) → Measurable R.ang → (∀ t, R.ang t ≤ K.ang t) →
      ∀ (f g : Vel d → ℝ) (L : ℝ≥0), Integrable f → Integrable g → Continuous g →
        Integrable (𝓕 (fun v => (g v : ℂ))) →
        𝓕 (fun v => (f v : ℂ)) (0 : Vel d) = 0 →
        (∀ ξ, ‖𝓕 (fun v => (f v : ℂ)) ξ‖ ≤ L * min (‖ξ‖ ^ 2) 1) →
        ‖Cutoff.weakCollision R f g (fun v => (g v : ℂ))‖ₑ ≤
          ((L : ℝ≥0∞) * D) * ∫⁻ ξ : Vel d, ENNReal.ofReal (bracket ξ ^ (2 * s)) *
            ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := h.exists_enorm_integral_maxwellian_gain_le hfwd hd hs₀ hs
  refine ⟨D, hD, fun R hR hkin hb hang f g L hf hg hgc hgF hfzero hfF => ?_⟩
  have hg' : Integrable (fun v => (g v : ℂ)) := hg.ofReal
  have hgc' : Continuous (fun v => (g v : ℂ)) := Complex.continuous_ofReal.comp hgc
  have he := Cutoff.weakCollision_conj_eq_integral_fourier_of_kin_eq_one
    hR hb hkin hf hg hg' hgF hgc'
  simp only [Complex.conj_ofReal, hfzero, zero_mul, sub_zero] at he
  rw [he]
  exact hbound R hang _ _ L (FourierL2.continuous_fourier_of_integrable hg') hfF

/-- Equal-mass Gaussian Fourier profiles differ by a bounded quadratic
factor at the origin. -/
theorem exists_norm_gaussian_fourierProfile_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ L : ℝ≥0, ∀ ξ : Vel d,
      ‖(Real.exp (-(a * ‖ξ‖ ^ 2)) : ℂ) - (Real.exp (-(b * ‖ξ‖ ^ 2)) : ℂ)‖ ≤
        L * min (‖ξ‖ ^ 2) 1 := by
  refine ⟨⟨max (a + b) 1, zero_le_one.trans (le_max_right _ _)⟩, fun ξ => ?_⟩
  let x := ‖ξ‖ ^ 2
  let u := Real.exp (-(a * x))
  let v := Real.exp (-(b * x))
  have hx : 0 ≤ x := sq_nonneg _
  have hu : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hx))
  have hv : v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hx))
  have hu' : 1 - a * x ≤ u := by linarith [Real.add_one_le_exp (-(a * x))]
  have hv' : 1 - b * x ≤ v := by linarith [Real.add_one_le_exp (-(b * x))]
  have hnear : |u - v| ≤ (a + b) * x := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ha hx, mul_nonneg hb hx]
  have hfar : |u - v| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [Real.exp_pos (-(a * x))], by linarith [Real.exp_pos (-(b * x))]⟩
  rw [← Complex.ofReal_sub, Complex.norm_real]
  change |u - v| ≤ max (a + b) 1 * min x 1
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans (le_max_right _ _)), mul_one]
  exact le_min (hnear.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
    (hfar.trans (le_max_right _ _))

/-- The positive Fourier quadratic form in the Maxwellian square-difference
identity is uniformly comparable at two Gaussian temperatures. -/
theorem exists_gaussian_fourier_square_comparable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0, ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → X ≤ 2 * Y →
      Real.exp (-(a * x)) * X + (1 - Real.exp (-(a * x))) * Y ≤
        C * (Real.exp (-(b * x)) * X + (1 - Real.exp (-(b * x))) * Y) := by
  let c := b / (1 + b)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨2 + max a 1 / c, by positivity, fun x hx X Y hX hY hXY => ?_⟩
  let u := Real.exp (-(a * x))
  let v := Real.exp (-(b * x))
  let E := v * X + (1 - v) * Y
  have huv : u ≤ 1 ∧ v ≤ 1 := ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hx)),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hx))⟩
  have hA : 1 - u ≤ max a 1 * min x 1 := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans (le_max_right _ _)), mul_one]
    refine le_min ?_ (by linarith [le_max_right a (1 : ℝ), Real.exp_pos (-(a * x))])
    have hh := Real.add_one_le_exp (-(a * x))
    exact (show 1 - u ≤ a * x by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have hB : c * min x 1 ≤ 1 - v := by
    have ht : 0 < 1 + b * x := by positivity
    have hh : v ≤ (1 + b * x)⁻¹ := by
      unfold v
      rw [Real.exp_neg]
      exact inv_anti₀ ht (by simpa only [add_comm] using Real.add_one_le_exp (b * x))
    refine le_trans ?_ (sub_le_sub_left hh 1)
    have hid : 1 - (1 + b * x)⁻¹ = b * x / (1 + b * x) := by
      field_simp
      ring
    rw [hid]
    dsimp only [c]
    by_cases hx' : x ≤ 1
    · rw [min_eq_left hx', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hb.le hx) ht (by nlinarith)
    · rw [min_eq_right (le_of_not_ge hx'), mul_one]
      rw [div_le_div_iff₀ (by positivity) ht]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (le_of_not_ge hx'))]
  have hXE : X ≤ 2 * E := by
    unfold E
    nlinarith [mul_nonneg (sub_nonneg.mpr huv.2) (sub_nonneg.mpr hXY),
      mul_nonneg (show 0 ≤ v from Real.exp_nonneg _) hX]
  have hYE : min x 1 * Y ≤ E / c := by
    apply (le_div_iff₀ hc).2
    rw [mul_right_comm, mul_comm (min x 1) c]
    exact (mul_le_mul_of_nonneg_right hB hY).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hX))
  change u * X + (1 - u) * Y ≤ (2 + max a 1 / c) * E
  calc
    _ ≤ X + max a 1 * (min x 1 * Y) := by
      rw [← mul_assoc (max a 1)]
      exact add_le_add (mul_le_of_le_one_left hX huv.1) (mul_le_mul_of_nonneg_right hA hY)
    _ ≤ 2 * E + max a 1 * (E / c) :=
      add_le_add hXE (mul_le_mul_of_nonneg_left hYE (zero_le_one.trans (le_max_right _ _)))
    _ = _ := by ring

/-- The Fourier transform of a centered unit-mass Maxwellian. The
normalization is obtained from its mass at frequency zero. -/
theorem fourier_centered_unit_maxwellian {θ : ℝ} (hθ : 0 < θ) (ξ : Vel d) :
    𝓕 (fun v : Vel d => (maxwellian 1 0 θ v : ℂ)) ξ =
      (Real.exp (- (2 * θ * Real.pi ^ 2 * ‖ξ‖ ^ 2)) : ℂ) := by
  let b : ℝ := (2 * θ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let c : ℂ := ((2 * Real.pi * θ) ^ (-(d : ℝ) / 2) : ℝ)
  let D : ℂ := c * (Real.pi / (b : ℂ)) ^ (Module.finrank ℝ (Vel d) / 2 : ℂ)
  have he (w : Vel d) : 𝓕 (fun v : Vel d => (maxwellian 1 0 θ v : ℂ)) w =
      D * Complex.exp (- (Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (b : ℂ)) := by
    have hfun : (fun v : Vel d => (maxwellian 1 0 θ v : ℂ)) =
        fun v => c • Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      funext v
      rw [maxwellian_def, one_mul, sub_zero, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_exp]
      dsimp only [c, b]
      push_cast
      congr 2
      ring
    rw [hfun, FourierSchwartz.fourier_const_smul_apply,
      fourier_gaussian_innerProductSpace (show 0 < (b : ℂ).re from hb), smul_eq_mul]
    unfold D
    rw [mul_assoc]
  have hD : D = 1 := by
    have hzero : 𝓕 (fun v : Vel d => (maxwellian 1 0 θ v : ℂ)) (0 : Vel d) = 1 := by
      rw [Real.fourier_eq]
      simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
        integral_complex_ofReal, integral_maxwellian hθ, Complex.ofReal_one]
    simpa only [norm_zero, Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, Complex.exp_zero, mul_one, hzero] using (he 0).symm
  rw [he ξ, hD, one_mul, Complex.ofReal_exp]
  congr 1
  dsimp only [b]
  push_cast
  rw [div_inv_eq_mul]
  ring

/-- The normalized Gaussian difference satisfies the two hypotheses on the
Fourier transform in the mass-zero Maxwellian gain bound. -/
theorem exists_fourier_centered_unit_maxwellian_sub_le {θ θ' : ℝ} (hθ : 0 < θ) (hθ' : 0 < θ') :
    let f (v : Vel d) := (maxwellian 1 0 θ v - maxwellian 1 0 θ' v : ℝ)
    𝓕 (fun v => (f v : ℂ)) (0 : Vel d) = 0 ∧ ∃ L : ℝ≥0, ∀ ξ : Vel d,
      ‖𝓕 (fun v => (f v : ℂ)) ξ‖ ≤ L * min (‖ξ‖ ^ 2) 1 := by
  let M (t : ℝ) (v : Vel d) := (maxwellian 1 0 t v : ℂ)
  have hM (t : ℝ) (ht : 0 < t) : Integrable (M t) := (integrable_maxwellian ht).ofReal
  have he (ξ : Vel d) :
      𝓕 (fun v : Vel d => ((maxwellian 1 0 θ v - maxwellian 1 0 θ' v : ℝ) : ℂ)) ξ =
        𝓕 (M θ) ξ - 𝓕 (M θ') ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hp (t : ℝ) (ht : 0 < t) :
        Integrable fun v : Vel d => (𝐞 (-⟪v, ξ⟫) : ℂ) * M t v := by
      refine ((hM t ht).mul_bdd (g := fun v : Vel d => (𝐞 (-⟪v, ξ⟫) : ℂ)) ?_
        (ae_of_all _ fun v => (Circle.norm_coe (𝐞 (-⟪v, ξ⟫))).le)).congr ?_
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · exact ae_of_all _ fun _ => mul_comm _ _
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_sub, mul_sub]
    exact integral_sub (hp θ hθ) (hp θ' hθ')
  change 𝓕 (fun v : Vel d => ((maxwellian 1 0 θ v - maxwellian 1 0 θ' v : ℝ) : ℂ)) 0 = 0 ∧ _
  constructor
  · rw [he]
    simp only [M, fourier_centered_unit_maxwellian hθ, fourier_centered_unit_maxwellian hθ',
      norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, Real.exp_zero, sub_self]
  · obtain ⟨L, hL⟩ := exists_norm_gaussian_fourierProfile_sub_le (d := d)
      (a := 2 * θ * Real.pi ^ 2) (b := 2 * θ' * Real.pi ^ 2) (by positivity) (by positivity)
    refine ⟨L, fun ξ => ?_⟩
    change ‖𝓕 (fun v : Vel d => ((maxwellian 1 0 θ v - maxwellian 1 0 θ' v : ℝ) : ℂ)) ξ‖ ≤ _
    rw [he]
    simpa only [M, fourier_centered_unit_maxwellian hθ, fourier_centered_unit_maxwellian hθ']
      using hL ξ

/-- The weak collision pairing of the difference of two centered
unit-mass Maxwellians. The bound is uniform over angular cutoffs. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_centered_maxwellian_sub_le
    {K : CollisionKernel d} {s θ θ' : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (R : CollisionKernel d), Cutoff.IsGradCutoff R →
      (∀ r, R.kin r = 1) → Measurable R.ang → (∀ t, R.ang t ≤ K.ang t) →
      ∀ (g : Vel d → ℝ), Integrable g → Continuous g →
        Integrable (𝓕 (fun v => (g v : ℂ))) →
        ‖Cutoff.weakCollision R (fun v => maxwellian 1 0 θ v - maxwellian 1 0 θ' v) g
          (fun v => (g v : ℂ))‖ₑ ≤
          D * ∫⁻ ξ : Vel d, ENNReal.ofReal (bracket ξ ^ (2 * s)) *
            ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2) := by
  obtain ⟨D, hD, hb⟩ := h.exists_enorm_weakCollision_maxwellian_of_fourier_zero hfwd hd hs₀ hs
  obtain ⟨hmass, L, hL⟩ := exists_fourier_centered_unit_maxwellian_sub_le (d := d) hθ hθ'
  refine ⟨(L : ℝ≥0∞) * D, ENNReal.mul_ne_top ENNReal.coe_ne_top hD,
    fun R hR hkin hmeas hang g hg hgc hgF => ?_⟩
  exact hb R hR hkin hmeas hang _ g L ((integrable_maxwellian hθ).sub
    (integrable_maxwellian hθ')) hg hgc hgF hmass hL

/-- For a Maxwell kinetic factor, the cancellation symbol at a fixed partner
velocity is constant. Thus its pairing vanishes for a background of mass zero.
This is the cancellation of the square-test term in the width comparison. -/
theorem integral_mul_maxwellian_squareTest_eq_zero
    {K : CollisionKernel d} (hd : 2 ≤ d) (hfwd : IsForwardSupported K)
    (hb : Measurable K.ang) {ε : ℝ} (hε : 0 ≤ ε) {f p : Vel d → ℝ}
    (hp : Measurable p) (hzero : ∫ vs : Vel d, f vs = 0)
    (hgain : ∀ᵐ vs : Vel d, Integrable (fun x : Vel d × sphere (0 : Vel d) 1 =>
      (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖) *
        p (postVel x.1 vs x.2)) (volume.prod (sphereMeasure d)))
    (hloss : ∀ᵐ vs : Vel d, Integrable (fun x : Vel d × sphere (0 : Vel d) 1 =>
      (K.angularTruncation ε).ang (⟪x.1 - vs, x.2⟫ / ‖x.1 - vs‖) * p x.1)
      (volume.prod (sphereMeasure d))) :
    (∫ vs : Vel d, f vs * ∫ v : Vel d, ∫ σ : sphere (0 : Vel d) 1,
      (K.angularTruncation ε).ang (⟪v - vs, σ⟫ / ‖v - vs‖) *
        (p (postVel v vs σ) - p v) ∂sphereMeasure d) = 0 := by
  let c := cancellationKernel d (fun _ t => K.ang t) ε 0
  have hc (r : ℝ) : cancellationKernel d (fun _ t => K.ang t) ε r = c := rfl
  have he : ∀ᵐ vs : Vel d,
      (∫ v : Vel d, ∫ σ : sphere (0 : Vel d) 1,
        (K.angularTruncation ε).ang (⟪v - vs, σ⟫ / ‖v - vs‖) *
          (p (postVel v vs σ) - p v) ∂sphereMeasure d) =
        ∫ v : Vel d, p v * c := by
    filter_upwards [hgain, hloss] with vs hg hl
    have hh := integral_cutoff_productDifference_eq_cancellationKernel hd hfwd hb hε
      (fun _ => 1) measurable_const vs hp
      (by simpa only [one_mul] using hg) (by simpa only [one_mul] using hl)
    simpa only [one_mul, hc] using hh
  calc
    _ = ∫ vs : Vel d, f vs * (∫ v : Vel d, p v * c) :=
      integral_congr_ae (he.mono fun _ hh => by rw [hh])
    _ = 0 := by rw [integral_mul_const, hzero, zero_mul]

end KineticTheory.Boltzmann.NonCutoff

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Local notation for `((Vel d × Vel d) × sphere (0 : Vel d) 1)`. -/
local notation "Z" => ((Vel d × Vel d) × sphere (0 : Vel d) 1)

/-- Local notation for `Measure.prod (Measure.prod (volume : Measure (Vel d)) volume)
(sphereMeasure d)`. -/
local notation "ν" =>
  Measure.prod (Measure.prod (volume : Measure (Vel d)) volume) (sphereMeasure d)

/-- Assume `f` is integrable, `F` is measurable, `∀ w, Integrable (fun y => F (w, y)) μ`, `∀ w, ∫
y, F (w, y) ∂μ = A`, and `∀ w, ∫ y, ‖F (w, y)‖ ∂μ = B`. Then `(fun x : Vel d × S => f x.1 * F x)`
is integrable with respect to `volume.prod μ` and `(∫ x : Vel d × S, f x.1 * F x ∂(volume.prod
μ))` equals `(∫ w, f w) * A`. -/
private theorem integrable_and_integral_partner_factor
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    {f : Vel d → ℝ} (hfi : Integrable f) {F : Vel d × S → ℝ} (hF : Measurable F)
    (hFi : ∀ w, Integrable (fun y => F (w, y)) μ)
    {A B : ℝ} (hA : ∀ w, ∫ y, F (w, y) ∂μ = A)
    (hB : ∀ w, ∫ y, ‖F (w, y)‖ ∂μ = B) :
    Integrable (fun x : Vel d × S => f x.1 * F x) (volume.prod μ) ∧
      (∫ x : Vel d × S, f x.1 * F x ∂(volume.prod μ)) = (∫ w, f w) * A := by
  have hInt : Integrable (fun x : Vel d × S => f x.1 * F x) (volume.prod μ) := by
    have hfm : AEStronglyMeasurable (fun x : Vel d × S => f x.1) (volume.prod μ) :=
      hfi.1.comp_fst
    have hm : AEStronglyMeasurable (fun x : Vel d × S => f x.1 * F x) (volume.prod μ) :=
      hfm.mul hF.aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun w => (hFi w).const_mul (f w)
    · refine (hfi.norm.mul_const B).congr (ae_of_all _ fun w => ?_)
      simp only [norm_mul, integral_const_mul, hB]
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  simp only [integral_const_mul, hA, integral_mul_const]

/-- The cutoff Maxwell gain and loss integrals are determined by the
background mass and the test mass. Both integrals are absolutely convergent
when the gain and loss angular profiles are integrable. -/
theorem integrable_and_integral_maxwellian_gain_loss
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t, 0 ≤ b t)
    (hfwd : ∀ t < 0, b t = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {f p : Vel d → ℝ} (hfi : Integrable f) (hp : Measurable p) (hpi : Integrable p)
    (hG : IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2))) :
    let A := UnitSphereArea.unitSphereArea (d - 1) *
      ∫ θ in Ioc ε (Real.pi / 2), cancellationGain d (fun _ t => b t) 0 θ
    let B := UnitSphereArea.unitSphereArea (d - 1) *
      ∫ θ in Ioc ε (Real.pi / 2), cancellationLoss d (fun _ t => b t) 0 θ
    let W (x : Z) := angularTruncation (fun _ t => b t) ε ‖x.1.1 - x.1.2‖
      (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) * f x.1.2
    let G (x : Z) := W x * p (postVel x.1.1 x.1.2 x.2)
    let L (x : Z) := W x * p x.1.1
    Integrable G ν ∧ Integrable L ν ∧
      (∫ x, G x ∂ν) = (∫ w, f w) * (A * ∫ w, p w) ∧
      (∫ x, L x ∂ν) = (∫ w, f w) * (B * ∫ w, p w) := by
  dsimp only
  let S := sphere (0 : Vel d) 1
  let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  let T : Z ≃ᵐ Vel d × (Vel d × S) :=
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc
  have hT : MeasurePreserving T ν (volume.prod μ) :=
    (measurePreserving_prodAssoc volume volume (sphereMeasure d)).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
  have hTx (x : Z) : T x = (x.1.2, (x.1.1, x.2)) := rfl
  let W (x : Vel d × (Vel d × S)) :=
    angularTruncation (fun _ t => b t) ε ‖x.2.1 - x.1‖
      (⟪x.2.1 - x.1, (x.2.2 : Vel d)⟫ / ‖x.2.1 - x.1‖)
  have hW : Measurable W :=
    Measurable.ite (measurableSet_lt measurable_const (Real.continuous_arccos.measurable.comp
      (by fun_prop))) (hb.comp (by fun_prop)) measurable_const
  have hW₀ (x) : 0 ≤ W x := by unfold W angularTruncation; split_ifs; exacts [hb₀ _, le_rfl]
  let G (x : Vel d × (Vel d × S)) := W x * p (postVel x.2.1 x.1 x.2.2)
  let L (x : Vel d × (Vel d × S)) := W x * p x.2.1
  have hGm : Measurable G := hW.mul (hp.comp (by fun_prop))
  have hLm : Measurable L := hW.mul (hp.comp (by fun_prop))
  have hslice (q : Vel d → ℝ) (hq : Measurable q) (hqi : Integrable q) (vs : Vel d) :=
    integrable_angularTruncation_maxwell_gain_loss hd hb hfwd hε vs hq hqi hG hL
  have hGi (vs : Vel d) : Integrable (fun x => G (vs, x)) μ := (hslice p hp hpi vs).1
  have hLi (vs : Vel d) : Integrable (fun x => L (vs, x)) μ := (hslice p hp hpi vs).2
  have hgain (q : Vel d → ℝ) (hq : Measurable q) (hqi : Integrable q) (vs : Vel d) :
      (∫ x : Vel d × S, W (vs, x) * q (postVel x.1 vs x.2) ∂μ) =
        (UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioc ε (Real.pi / 2),
          cancellationGain d (fun _ t => b t) 0 θ) * ∫ w, q w := by
    rw [integral_prod _ (hslice q hq hqi vs).1]
    exact integral_angularTruncation_maxwell_gain_eq hd hb hfwd hε vs hq
      (hslice q hq hqi vs).1
  have hloss (q : Vel d → ℝ) (hq : Measurable q) (hqi : Integrable q) (vs : Vel d) :
      (∫ x : Vel d × S, W (vs, x) * q x.1 ∂μ) =
        (UnitSphereArea.unitSphereArea (d - 1) * ∫ θ in Ioc ε (Real.pi / 2),
          cancellationLoss d (fun _ t => b t) 0 θ) * ∫ w, q w := by
    rw [integral_prod _ (hslice q hq hqi vs).2]
    exact integral_angularTruncation_maxwell_loss_eq hd hb hfwd hε vs q
  have hGa (vs : Vel d) :
      (∫ x, ‖G (vs, x)‖ ∂μ) = (UnitSphereArea.unitSphereArea (d - 1) *
        ∫ θ in Ioc ε (Real.pi / 2), cancellationGain d (fun _ t => b t) 0 θ) *
        ∫ w : Vel d, ‖p w‖ := by
    simp only [G, norm_mul, Real.norm_of_nonneg (hW₀ _)]
    exact hgain _ hp.norm hpi.norm vs
  have hLa (vs : Vel d) :
      (∫ x, ‖L (vs, x)‖ ∂μ) = (UnitSphereArea.unitSphereArea (d - 1) *
        ∫ θ in Ioc ε (Real.pi / 2), cancellationLoss d (fun _ t => b t) 0 θ) *
        ∫ w : Vel d, ‖p w‖ := by
    simp only [L, norm_mul, Real.norm_of_nonneg (hW₀ _)]
    exact hloss _ hp.norm hpi.norm vs
  have h1 := integrable_and_integral_partner_factor hfi hGm hGi (hgain p hp hpi) hGa
  have h2 := integrable_and_integral_partner_factor hfi hLm hLi (hloss p hp hpi) hLa
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hT.integrable_comp_emb T.measurableEmbedding).2 h1.1 |>.congr
      (ae_of_all _ fun x => by
        change f (T x).1 * _ = _
        rw [hTx]
        dsimp only [G, L, W]
        ring)
  · exact (hT.integrable_comp_emb T.measurableEmbedding).2 h2.1 |>.congr
      (ae_of_all _ fun x => by
        change f (T x).1 * _ = _
        rw [hTx]
        dsimp only [G, L, W]
        ring)
  · calc
      _ = ∫ x : Z, f (T x).1 * G (T x) ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [hTx]
          dsimp only [G, W]
          ring
      _ = _ := (hT.integral_comp' (fun x => f x.1 * G x)).trans h1.2
  · calc
      _ = ∫ x : Z, f (T x).1 * L (T x) ∂ν := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [hTx]
          dsimp only [L, W]
          ring
      _ = _ := (hT.integral_comp' (fun x => f x.1 * L x)).trans h2.2

/-- The two diagonal terms in the cutoff Maxwellian energy agree with the
corresponding frequency terms by Plancherel. They depend only on the mass
of the background. -/
theorem integral_maxwellian_gain_loss_sq_eq_fourier
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t, 0 ≤ b t)
    (hfwd : ∀ t < 0, b t = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {f g : Vel d → ℝ} (hfi : Integrable f) (hmass : ∫ x, f x = 1)
    (hgm : Measurable g) (hgi : Integrable g) (hg₂ : Integrable (fun x => g x ^ 2))
    (hG : IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2))) :
    let G := 𝓕 (fun v => (g v : ℂ))
    let W (x : Z) := angularTruncation (fun _ t => b t) ε ‖x.1.1 - x.1.2‖
      (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) * f x.1.2
    let A (ξ : Vel d) (σ : sphere (0 : Vel d) 1) :=
      angularTruncation (fun _ t => b t) ε ‖ξ‖ (⟪ξ, σ⟫ / ‖ξ‖)
    (∫ x : Z, W x * g (postVel x.1.1 x.1.2 x.2) ^ 2 ∂ν) =
      (∫ ξ : Vel d, ∫ σ : sphere (0 : Vel d) 1,
        A ξ σ * ‖G (postVel ξ 0 σ)‖ ^ 2 ∂sphereMeasure d) ∧
    (∫ x : Z, W x * g x.1.1 ^ 2 ∂ν) =
      ∫ ξ : Vel d, ∫ σ : sphere (0 : Vel d) 1,
        A ξ σ * ‖G ξ‖ ^ 2 ∂sphereMeasure d := by
  dsimp only
  let F (v : Vel d) := (g v : ℂ)
  let p (ξ : Vel d) := ‖𝓕 F ξ‖ ^ 2
  have hFi : Integrable F := hgi.ofReal
  have hF₂ : Integrable (fun v => ‖F v‖ ^ 2) := by
    simpa only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg₂
  have hpm : Measurable p :=
    ((FourierL2.continuous_fourier_of_integrable hFi).norm.pow _).measurable
  have hpi : Integrable p := FourierL2.integrable_norm_sq_fourier_of_integrable hFi hF₂
  have he : ∫ ξ, p ξ = ∫ v : Vel d, g v ^ 2 := by
    simpa only [p, F, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      FourierL2.integral_norm_sq_fourier_eq_of_integrable hFi hF₂
  obtain ⟨_, _, hgain, hloss⟩ :=
    integrable_and_integral_maxwellian_gain_loss hd hb hb₀ hfwd hε hfi
      (hgm.pow_const 2) hg₂ hG hL
  have hs := integrable_angularTruncation_maxwell_gain_loss hd hb hfwd hε (0 : Vel d)
    hpm hpi hG hL
  rw [hgain, hloss, hmass, one_mul, one_mul, ← he]
  constructor
  · exact (by simpa only [sub_zero, p, F] using
      (integral_angularTruncation_maxwell_gain_eq hd hb hfwd hε (0 : Vel d) hpm hs.1).symm)
  · exact (by simpa only [sub_zero, p, F] using
      (integral_angularTruncation_maxwell_loss_eq hd hb hfwd hε (0 : Vel d) p).symm)

/-- The signed collision-difference square is the square-test cancellation
term minus twice the weak collision pairing. This is the physical-space
identity before taking the Fourier transform in (2.21). -/
theorem Cutoff.integral_collisionDifference_sq_eq (K : CollisionKernel d)
    (f g : Vel d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    (hpre : Integrable (fun x : Z => K.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1 ^ 2) ν)
    (hpost : Integrable (fun x : Z => K.B (x.1.1 - x.1.2) x.2 * f x.1.2 *
      g (postVel x.1.1 x.1.2 x.2) ^ 2) ν) :
    (∫ x : Z, K.B (x.1.1 - x.1.2) x.2 * f x.1.2 *
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν) =
    (∫ x : Z, K.B (x.1.1 - x.1.2) x.2 * f x.1.2 *
      (g (postVel x.1.1 x.1.2 x.2) ^ 2 - g x.1.1 ^ 2) ∂ν) -
      2 * Cutoff.weakCollision K f g g := by
  let W (x : Z) := K.B (x.1.1 - x.1.2) x.2 * f x.1.2
  let u (x : Z) := g x.1.1
  let v (x : Z) := g (postVel x.1.1 x.1.2 x.2)
  have hW : Measurable W :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).mul
      (hf.comp (measurable_snd.comp measurable_fst))
  have hu : Measurable u := hg.comp (measurable_fst.comp measurable_fst)
  have hv : Measurable v := hg.comp (by fun_prop)
  have hm : Integrable (fun x => W x * u x * v x) ν := by
    refine ((hpre.norm.add hpost.norm).const_mul (1 / 2 : ℝ)).mono'
      ((hW.mul hu).mul hv).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖W x * u x * v x‖ ≤ (1 / 2 : ℝ) * (‖W x * u x ^ 2‖ + ‖W x * v x ^ 2‖)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u x)),
      abs_of_nonneg (sq_nonneg (v x))]
    calc
      _ = |W x| * (|u x| * |v x|) := by ring
      _ ≤ |W x| * ((u x ^ 2 + v x ^ 2) / 2) := mul_le_mul_of_nonneg_left (by
        nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]) (abs_nonneg (W x))
      _ = _ := by ring
  have hw : Integrable (fun x => W x * u x * (v x - u x)) ν := by
    refine (hm.sub hpre).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hweak : Cutoff.weakCollision K f g g =
      ∫ x : Z, W x * u x * (v x - u x) ∂ν := by
    rw [← integral_integral_integral_eq_integral_prod hw]
    rfl
  have hc : Integrable (fun x => W x * (v x ^ 2 - u x ^ 2)) ν := by
    refine (hpost.sub hpre).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, W, u, v, mul_sub]
  change (∫ x : Z, W x * (v x - u x) ^ 2 ∂ν) =
    (∫ x : Z, W x * (v x ^ 2 - u x ^ 2) ∂ν) - 2 * Cutoff.weakCollision K f g g
  rw [hweak, ← integral_const_mul, ← integral_sub hc (hw.const_mul 2)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

/-- The cutoff Fourier identity used in AMUXY JFA (2012), Lemma 2.17,
for a nonnegative background of mass one. -/
theorem integral_collisionDifference_sq_eq_fourier_of_mass_one
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t, 0 ≤ b t)
    (hfwd : ∀ t < 0, b t = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {R : CollisionKernel d} (hR : Cutoff.IsGradCutoff R) (hk : ∀ r, R.kin r = 1)
    (hang : ∀ t, R.ang t = angularTruncation (fun _ u => b u) ε 0 t)
    {M g : Vel d → ℝ} (hMi : Integrable M) (hMm : Measurable M)
    (hM₀ : ∀ w, 0 ≤ M w) (hmass : ∫ w, M w = 1) (hgc : Continuous g) (hgi : Integrable g)
    (hg₂ : Integrable (fun v => g v ^ 2)) (hgF : Integrable (𝓕 (fun v => (g v : ℂ))))
    (hG : IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2))) :
    let F := 𝓕 (fun v => (g v : ℂ))
    let H := 𝓕 (fun v => (M v : ℂ))
    let S := sphere (0 : Vel d) 1
    let Q (x : Vel d × S) :=
      R.ang (⟪x.1, (x.2 : Vel d)⟫ / ‖x.1‖) *
        (‖F x.1‖ ^ 2 + ‖F (postVel x.1 0 x.2)‖ ^ 2 -
          2 * (H (postVelStar x.1 0 x.2) * F (postVel x.1 0 x.2) * conj (F x.1)).re)
    Integrable Q (volume.prod (sphereMeasure d)) ∧
      (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * M x.1.2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν) =
        ∫ x : Vel d × S, Q x ∂(volume.prod (sphereMeasure d)) := by
  dsimp only
  let f (v : Vel d) := (g v : ℂ)
  let F := 𝓕 f
  let S := sphere (0 : Vel d) 1
  let μ := (volume : Measure (Vel d)).prod (sphereMeasure d)
  let A (x : Vel d × S) := R.ang (⟪x.1, (x.2 : Vel d)⟫ / ‖x.1‖)
  let H := 𝓕 (fun v => (M v : ℂ))
  let P (x : Vel d × S) := H (postVelStar x.1 0 x.2)
  let u (x : Vel d × S) := F x.1
  let v (x : Vel d × S) := F (postVel x.1 0 x.2)
  let U (x : Vel d × S) := A x * ‖u x‖ ^ 2
  let V (x : Vel d × S) := A x * ‖v x‖ ^ 2
  let T (x : Vel d × S) := (A x : ℂ) * (P x * v x * conj (u x))
  let Q (x : Vel d × S) := A x * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 - 2 * (P x * v x * conj (u x)).re)
  have hH₀ : 𝓕 (fun w => (M w : ℂ)) (0 : Vel d) = 1 := by
    simp only [Real.fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
      one_smul, integral_complex_ofReal, hmass, Complex.ofReal_one]
  have hH₁ (w : Vel d) : ‖H w‖ ≤ 1 := by
    refine (FourierL2.norm_fourier_le (fun v => (M v : ℂ)) w).trans_eq ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM₀ _)] using hmass
  have hk' : Measurable R.kin := by
    rw [show R.kin = fun _ => 1 from funext hk]
    exact measurable_const
  have hb' : Measurable R.ang := by
    have he : R.ang = fun t => if ε < Real.arccos t then b t else 0 := funext hang
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const Real.continuous_arccos.measurable)
      hb measurable_const
  have hfi : Integrable f := hgi.ofReal
  have hf₂ : Integrable (fun w => ‖f w‖ ^ 2) := by
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg₂
  have hFc : Continuous F := FourierL2.continuous_fourier_of_integrable hfi
  have hp : Integrable (fun w => ‖F w‖ ^ 2) :=
    FourierL2.integrable_norm_sq_fourier_of_integrable hfi hf₂
  have hR_B (x : Z) : R.B (x.1.1 - x.1.2) x.2 =
      angularTruncation (fun _ t => b t) ε ‖x.1.1 - x.1.2‖
        (⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖) := by
    simp only [CollisionKernel.B, hk, one_mul, hang]
    rfl
  obtain ⟨hVi, hUi, _, _⟩ := integrable_and_integral_maxwellian_gain_loss
    hd hb hb₀ hfwd hε hMi (hgc.measurable.pow_const 2) hg₂ hG hL
  have hDi := integral_maxwellian_gain_loss_sq_eq_fourier hd hb hb₀ hfwd hε hMi hmass
    hgc.measurable hgi hg₂ hG hL
  have hs := integrable_angularTruncation_maxwell_gain_loss hd hb hfwd hε (0 : Vel d)
    ((hFc.norm.pow 2).measurable) hp hG hL
  have hV : Integrable V μ := by
    simpa only [V, A, v, sub_zero, hang, Pi.pow_apply, angularTruncation] using hs.1
  have hU : Integrable U μ := by
    simpa only [U, A, u, sub_zero, hang, Pi.pow_apply, angularTruncation] using hs.2
  have hT : Integrable T μ := by
    have hAm : Measurable A := hb'.comp (by fun_prop)
    have hHc : Continuous H := FourierL2.continuous_fourier_of_integrable hMi.ofReal
    have hPm : Measurable P := hHc.measurable.comp (by fun_prop)
    have hu : Measurable u := hFc.measurable.comp measurable_fst
    have hv : Measurable v := hFc.measurable.comp (by fun_prop)
    refine (hU.add hV).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp hAm).mul
        ((hPm.mul hv).mul
          (Complex.continuous_conj.measurable.comp hu))).aestronglyMeasurable
    · have hP₁ : ‖P x‖ ≤ 1 := hH₁ _
      have hAx : 0 ≤ A x := R.ang_nonneg _
      change ‖T x‖ ≤ U x + V x
      simp only [T, U, V, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hAx, Complex.norm_conj, ← mul_add]
      calc
        _ ≤ A x * (‖v x‖ * ‖u x‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg (v x)) hP₁)
            (norm_nonneg (u x))) hAx
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hAx
          nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), mul_nonneg (norm_nonneg (u x)) (norm_nonneg (v x))]
  have hΔ (x : Vel d × S) : Q x = V x + U x - 2 * (T x).re := by
    dsimp only [Q, V, U, T]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  have hQ : Integrable Q μ :=
    ((hV.add hU).sub (hT.re.const_mul 2)).congr (ae_of_all _ fun x => (hΔ x).symm)
  refine ⟨hQ, ?_⟩
  change _ = ∫ x, Q x ∂μ
  have hC := Cutoff.integral_collisionDifference_sq_eq R M g hMm hgc.measurable hk' hb'
    (by simpa only [hR_B] using hUi) (by simpa only [hR_B] using hVi)
  have hW := Cutoff.weakCollision_conj_eq_integral_fourier_of_kin_eq_one
    hR hb' hk hMi hgi hfi hgF (Complex.continuous_ofReal.comp hgc)
  have hre : (Cutoff.weakCollision R M g (fun w => (g w : ℂ))) =
      ((Cutoff.weakCollision R M g g : ℝ) : ℂ) := by
    unfold Cutoff.weakCollision
    simp only [← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
      integral_complex_ofReal, smul_eq_mul]
  rw [hC]
  have hi₁ : Integrable (fun x : Z => R.B (x.1.1 - x.1.2) x.2 * M x.1.2 *
      g (postVel x.1.1 x.1.2 x.2) ^ 2) ν := by simpa only [hR_B] using hVi
  have hi₂ : Integrable (fun x : Z => R.B (x.1.1 - x.1.2) x.2 * M x.1.2 *
      g x.1.1 ^ 2) ν := by simpa only [hR_B] using hUi
  simp_rw [mul_sub]
  rw [integral_sub hi₁ hi₂]
  have hUeq : (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * M x.1.2 *
      g x.1.1 ^ 2 ∂ν) = ∫ x, U x ∂μ := by
    rw [integral_prod _ hU]
    simpa only [hR_B, U, A, u, F, f, hang, angularTruncation] using hDi.2
  have hVeq : (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * M x.1.2 *
      g (postVel x.1.1 x.1.2 x.2) ^ 2 ∂ν) = ∫ x, V x ∂μ := by
    rw [integral_prod _ hV]
    simpa only [hR_B, V, A, v, F, f, hang, angularTruncation] using hDi.1
  rw [hVeq, hUeq]
  have hFourierU : Integrable (fun x : Vel d × S => (U x : ℂ)) μ := hU.ofReal
  have hFourier : Integrable (fun x : Vel d × S => T x - (U x : ℂ)) μ := hT.sub hFourierU
  have hformula : Cutoff.weakCollision R M g (fun w => (g w : ℂ)) =
      ∫ x : Vel d × S, (T x - (U x : ℂ)) ∂μ := by
    change Cutoff.weakCollision R M g (fun w => conj (f w)) = _ at hW
    simp only [f, Complex.conj_ofReal, hH₀, one_mul] at hW
    rw [hW, integral_prod _ hFourier]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    simp only [T, U, A, P, H, u, v, F, f, Complex.real_smul, Complex.ofReal_mul]
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [postVelStar, sub_zero]
    ring
  have hc : Cutoff.weakCollision R M g g =
      (∫ x, (T x).re ∂μ) - ∫ x, U x ∂μ := by
    rw [integral_sub hT hFourierU, integral_complex_ofReal, hre] at hformula
    have hh := congrArg Complex.re hformula
    have hrt : (∫ x, T x ∂μ).re = ∫ x, (T x).re ∂μ := (integral_re hT).symm
    rw [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re, hrt] at hh
    exact hh
  rw [hc]
  have hInt : (∫ x, Q x ∂μ) =
      (∫ x, V x ∂μ) + (∫ x, U x ∂μ) - 2 * ∫ x, (T x).re ∂μ := by
    simp_rw [hΔ]
    have hVU : Integrable (fun x => V x + U x) μ := hV.add hU
    have hTr : Integrable (fun x => 2 * (T x).re) μ := hT.re.const_mul 2
    rw [integral_sub hVU hTr, integral_add hV hU, integral_const_mul]
  change _ = ∫ x, Q x ∂μ
  rw [hInt]
  ring

set_option maxHeartbeats 400000 in
/-- AMUXY JFA (2012), (2.21), at angular cutoff. A centered unit-mass
Maxwellian gives a positive Fourier quadratic form. -/
theorem integral_maxwellian_collisionDifference_sq_eq_fourier
    (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : Measurable b) (hb₀ : ∀ t, 0 ≤ b t)
    (hfwd : ∀ t < 0, b t = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {R : CollisionKernel d} (hR : Cutoff.IsGradCutoff R) (hk : ∀ r, R.kin r = 1)
    (hang : ∀ t, R.ang t = angularTruncation (fun _ u => b u) ε 0 t)
    {θ : ℝ} (hθ : 0 < θ) {g : Vel d → ℝ} (hgc : Continuous g) (hgi : Integrable g)
    (hg₂ : Integrable (fun v => g v ^ 2)) (hgF : Integrable (𝓕 (fun v => (g v : ℂ))))
    (hG : IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)))
    (hL : IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2))) :
    let F := 𝓕 (fun v => (g v : ℂ))
    let S := sphere (0 : Vel d) 1
    let P (x : Vel d × S) := Real.exp (-(2 * θ * Real.pi ^ 2 * ‖postVelStar x.1 0 x.2‖ ^ 2))
    let Q (x : Vel d × S) :=
      R.ang (⟪x.1, (x.2 : Vel d)⟫ / ‖x.1‖) *
        (P x * ‖F x.1 - F (postVel x.1 0 x.2)‖ ^ 2 +
          (1 - P x) * (‖F x.1‖ ^ 2 + ‖F (postVel x.1 0 x.2)‖ ^ 2))
    Integrable Q (volume.prod (sphereMeasure d)) ∧
      (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * maxwellian 1 0 θ x.1.2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν) =
        ∫ x : Vel d × S, Q x ∂(volume.prod (sphereMeasure d)) := by
  dsimp only
  obtain ⟨hi, he⟩ := integral_collisionDifference_sq_eq_fourier_of_mass_one hd hb hb₀ hfwd hε
    hR hk hang (M := maxwellian 1 0 θ) (integrable_maxwellian hθ)
    continuous_maxwellian.measurable
    (maxwellian_nonneg zero_le_one hθ.le) (integral_maxwellian hθ) hgc hgi hg₂ hgF hG hL
  dsimp only at hi he
  simp only [NonCutoff.fourier_centered_unit_maxwellian hθ] at hi he
  let F := 𝓕 (fun v => (g v : ℂ))
  let S := sphere (0 : Vel d) 1
  have hpoint (x : Vel d × S) :
      let A := R.ang (⟪x.1, (x.2 : Vel d)⟫ / ‖x.1‖)
      let p := Real.exp (-(2 * θ * Real.pi ^ 2 * ‖postVelStar x.1 0 x.2‖ ^ 2))
      let u := F x.1
      let v := F (postVel x.1 0 x.2)
      A * (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ((p : ℂ) * v * conj u).re) =
        A * (p * ‖u - v‖ ^ 2 + (1 - p) * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
    dsimp only
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  exact ⟨hi.congr (ae_of_all _ hpoint), he.trans (integral_congr_ae (ae_of_all _ hpoint))⟩

/-- The Maxwellian collision energies at two temperatures are comparable
at every angular cutoff. The constant is independent of the cutoff,
the angular factor, and the test function. -/
theorem exists_integral_maxwellian_collisionDifference_sq_le {θ θ' : ℝ}
    (hθ : 0 < θ) (hθ' : 0 < θ') :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ → ℝ}, Measurable b → (∀ t, 0 ≤ b t) →
      (∀ t < 0, b t = 0) → 2 ≤ d → ∀ {ε : ℝ}, 0 ≤ ε →
      ∀ {R : CollisionKernel d}, Cutoff.IsGradCutoff R → (∀ r, R.kin r = 1) →
      (∀ t, R.ang t = angularTruncation (fun _ u => b u) ε 0 t) →
      IntegrableOn (cancellationGain d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)) →
      IntegrableOn (cancellationLoss d (fun _ t => b t) 0) (Ioc ε (Real.pi / 2)) →
      ∀ {g : Vel d → ℝ}, Continuous g → Integrable g → Integrable (fun v => g v ^ 2) →
        Integrable (𝓕 (fun v => (g v : ℂ))) →
        (∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * maxwellian 1 0 θ x.1.2 *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν) ≤
        C * ∫ x : Z, R.B (x.1.1 - x.1.2) x.2 * maxwellian 1 0 θ' x.1.2 *
          (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2 ∂ν := by
  obtain ⟨C, hC, hc⟩ := NonCutoff.exists_gaussian_fourier_square_comparable
    (a := 2 * θ * Real.pi ^ 2) (b := 2 * θ' * Real.pi ^ 2) (by positivity) (by positivity)
  refine ⟨C, hC, fun {b} hb hb₀ hfwd hd {ε} hε {R} hR hk hang hG hL {g} hgc hgi hg₂ hgF => ?_⟩
  obtain ⟨h₁, e₁⟩ := integral_maxwellian_collisionDifference_sq_eq_fourier
    hd hb hb₀ hfwd hε hR hk hang hθ hgc hgi hg₂ hgF hG hL
  obtain ⟨h₂, e₂⟩ := integral_maxwellian_collisionDifference_sq_eq_fourier
    hd hb hb₀ hfwd hε hR hk hang hθ' hgc hgi hg₂ hgF hG hL
  rw [e₁, e₂, ← integral_const_mul]
  refine integral_mono h₁ (h₂.const_mul _) ?_
  intro x
  dsimp only
  let u := 𝓕 (fun v => (g v : ℂ)) x.1
  let v := 𝓕 (fun v => (g v : ℂ)) (postVel x.1 0 x.2)
  have huv : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hp := hc (‖postVelStar x.1 0 x.2‖ ^ 2) (sq_nonneg _) (‖u - v‖ ^ 2)
    (‖u‖ ^ 2 + ‖v‖ ^ 2) (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)) huv
  convert mul_le_mul_of_nonneg_left hp (R.ang_nonneg
    (⟪x.1, (x.2 : Vel d)⟫ / ‖x.1‖)) using 1; ring

/-- The angular coefficients in the cutoff Maxwellian energy identity
are integrable under the non-cutoff upper tail bound. -/
theorem NonCutoff.HasAngularTailBound.integrableOn_maxwellian_cancellationGain_loss
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C)
    {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) :
    IntegrableOn (cancellationGain d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2)) ∧
    IntegrableOn (cancellationLoss d (fun _ t => K.ang t) 0) (Ioc ε (Real.pi / 2)) := by
  let L (θ : ℝ) := Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)
  have hLm : Measurable L := (Real.continuous_sin.measurable.pow_const _).mul
    (h.measurable_ang.comp Real.continuous_cos.measurable)
  have hL₀ : 0 ≤ᵐ[volume.restrict (Ioc ε Real.pi)] L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ ht
    exact mul_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (hε.1.trans ht.1).le ht.2) _) (K.ang_nonneg _)
  have hL : IntegrableOn L (Ioc ε Real.pi) :=
    ⟨hLm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hL₀).2
      (lt_of_le_of_lt (h.lintegral_Ioc_le ε hε) (by finiteness))⟩
  have hπ : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hLoss := hL.mono_set (Ioc_subset_Ioc_right hπ)
  refine ⟨?_, hLoss⟩
  let G (θ : ℝ) := cancellationGain d (fun _ t => K.ang t) 0 θ
  have hGm : Measurable G := by
    change Measurable (fun θ => Real.sin θ ^ (d - 2) *
      ((Real.cos (θ / 2))⁻¹ ^ d * K.ang (Real.cos θ)))
    exact (Real.continuous_sin.measurable.pow_const _).mul
      ((((Real.continuous_cos.measurable.comp (measurable_id.div_const _)).inv).pow_const _).mul
        (h.measurable_ang.comp Real.continuous_cos.measurable))
  refine (hLoss.const_mul ((2 : ℝ) ^ d)).mono' hGm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ ht
  have hc : 1 / 2 ≤ Real.cos (θ / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hε.1, ht.1])
      (by linarith [Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
  have hs : 0 ≤ Real.sin θ ^ (d - 2) :=
    pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hε.1.trans ht.1).le (ht.2.trans hπ)) _
  have hB := K.ang_nonneg (Real.cos θ)
  have hcp : 0 < Real.cos (θ / 2) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hc
  have hh : (Real.cos (θ / 2))⁻¹ ^ d ≤ (2 : ℝ) ^ d := by
    apply pow_le_pow_left₀ (inv_nonneg.mpr hcp.le)
    simpa only [inv_div, div_one] using
      inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hc
  change ‖Real.sin θ ^ (d - 2) * ((Real.cos (θ / 2))⁻¹ ^ d * K.ang (Real.cos θ))‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hs (mul_nonneg (pow_nonneg (inv_nonneg.mpr hcp.le) _) hB))]
  change _ ≤ 2 ^ d * (Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
  refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh (mul_nonneg hs hB))

end KineticTheory.Boltzmann

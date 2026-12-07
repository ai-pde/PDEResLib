import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-! # The strictly positive angular coefficient for polynomial moment gain -/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- If `θ ∈ Ioc 0 (Real.pi / 2)`, then `Real.cos (θ / 2)` is positive. -/
private theorem cos_half_pos {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < Real.cos (θ / 2) :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
    by linarith [hθ.2, Real.pi_pos]⟩)

/-- If `1 ≤ p` and `θ ∈ Ioc 0 (Real.pi / 2)`, then `1 - Real.cos (θ / 2) ^ p` is bounded above by
`p * θ ^ 2 / 8`. -/
private theorem one_sub_cos_rpow_le {p θ : ℝ} (hp : 1 ≤ p)
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    1 - Real.cos (θ / 2) ^ p ≤ p * θ ^ 2 / 8 := by
  have hcos := (cos_half_pos hθ).le
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hderle (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖p * x ^ (p - 1)‖ ≤ p := by
    rw [Real.norm_of_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg hx.1 _))]
    exact mul_le_of_le_one_right hp₀ (Real.rpow_le_one hx.1 hx.2 (sub_nonneg.mpr hp))
  have he := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hder x).hasDerivWithinAt) hderle ⟨hcos, Real.cos_le_one _⟩
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [Real.one_rpow, Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    Real.norm_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one hcos (Real.cos_le_one _) hp₀))] at he
  have ht := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
  calc
    _ ≤ p * (1 - Real.cos (θ / 2)) := he
    _ ≤ p * ((θ / 2) ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hp₀
    _ = _ := by ring

/-- The polar angular integral in AMSY (3.17), before multiplication by the
positive Maxwellian and surface-measure constants. -/
def angularWeightDissipation (K : CollisionKernel 3) (p : ℝ) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2),
    Real.sin θ * K.ang (Real.cos θ) * (1 - Real.cos (θ / 2) ^ p)

/-- Assume `NonCutoff.HasAngularTailBound K s C`, `s < 1`, and `1 ≤ p`. Then `fun θ => Real.sin θ
* K.ang (Real.cos θ) * (1 - Real.cos (θ / 2) ^ p)` is integrable on `Ioc 0 (Real.pi / 2)`. -/
private theorem integrableOn_angularWeightDissipation {K : CollisionKernel 3}
    {s p : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hs : s < 1)
    (hp : 1 ≤ p) :
    IntegrableOn (fun θ => Real.sin θ * K.ang (Real.cos θ) *
      (1 - Real.cos (θ / 2) ^ p)) (Ioc 0 (Real.pi / 2)) := by
  let G (θ : ℝ) := Real.sin θ * K.ang (Real.cos θ)
  let F (θ : ℝ) := G θ * (1 - Real.cos (θ / 2) ^ p)
  have hG : Measurable G :=
    Real.continuous_sin.measurable.mul (h.measurable_ang.comp Real.continuous_cos.measurable)
  have hF : Measurable F := hG.mul (measurable_const.sub
    ((Real.continuous_cos.comp (continuous_id.div_const 2)).measurable.pow_const p))
  refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hpoint (θ : ℝ) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
      ‖F θ‖ₑ ≤ ENNReal.ofReal (p / 8) *
        (ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (G θ)) := by
    have hG₀ : 0 ≤ G θ := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (by linarith [hθ.2, Real.pi_pos])) (K.ang_nonneg _)
    have hp₀ : 0 ≤ p := zero_le_one.trans hp
    have hcos : 0 ≤ 1 - Real.cos (θ / 2) ^ p :=
      sub_nonneg.mpr (Real.rpow_le_one (cos_half_pos hθ).le (Real.cos_le_one _) hp₀)
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hG₀ hcos), Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (one_sub_cos_rpow_le hp hθ) hG₀).trans_eq (by ring))
  refine (setLIntegral_mono' measurableSet_Ioc hpoint).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have he := h.lintegral_Ioc_rpow_mul_le (a := 2) (by norm_num) (by linarith)
    (y := Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  simp only [show (3 - 2 : ℕ) = 1 by decide, pow_one] at he
  exact he.trans_lt (by finiteness)

/-- A local positive angular lower bound produces a single positive lower bound on the
moment-gain coefficient, valid for every exponent at least one. The upper hypothesis
is only the integrated angular tail. -/
theorem exists_pos_le_angularWeightDissipation {K : CollisionKernel 3}
    {s a c : ℝ} {C : ℝ≥0} (h : NonCutoff.HasAngularTailBound K s C) (hs : s < 1)
    (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ A > 0, ∀ p ≥ 1, A ≤ angularWeightDissipation K p := by
  let I := Ioc 0 (Real.pi / 2)
  let F (p θ : ℝ) := Real.sin θ * K.ang (Real.cos θ) * (1 - Real.cos (θ / 2) ^ p)
  have hG (θ : ℝ) (hθ : θ ∈ I) : 0 ≤ Real.sin θ * K.ang (Real.cos θ) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (by linarith [hθ.2, Real.pi_pos])) (K.ang_nonneg _)
  have hI (p : ℝ) (hp : 1 ≤ p) : IntegrableOn (F p) I :=
    integrableOn_angularWeightDissipation h hs hp
  refine ⟨angularWeightDissipation K 1, ?_, fun p hp => ?_⟩
  · have hf : 0 ≤ᵐ[(volume : Measure ℝ).restrict I] F 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      simp only [F, Real.rpow_one]
      exact mul_nonneg (hG θ hθ) (sub_nonneg.mpr (Real.cos_le_one _))
    apply (setIntegral_pos_iff_support_of_nonneg_ae hf (hI 1 le_rfl)).mpr
    let b := min a (Real.pi / 2)
    have hb : 0 < b := lt_min ha (by positivity)
    have hsub : Ioc 0 b ⊆ Function.support (F 1) ∩ I := by
      intro θ hθ
      have hθ' : θ ∈ I := ⟨hθ.1, hθ.2.trans (min_le_right _ _)⟩
      have hlo := hlow θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩
      have hpos := (mul_pos hc (Real.rpow_pos_of_pos hθ.1 _)).trans_le hlo
      have hcos : Real.cos (θ / 2) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by linarith [hθ'.2, Real.pi_pos]) (by linarith [hθ.1])
      refine ⟨Function.mem_support.mpr ?_, hθ'⟩
      simpa only [F, Real.rpow_one] using (mul_pos hpos (sub_pos.mpr hcos)).ne'
    exact (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.mpr hb :
      (0 : ℝ≥0∞) < volume (Ioc 0 b)).trans_le (measure_mono hsub)
  · refine setIntegral_mono_on (hI 1 le_rfl) (hI p hp) measurableSet_Ioc fun θ hθ => ?_
    have he : Real.cos (θ / 2) ^ p ≤ Real.cos (θ / 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (cos_half_pos hθ)
        (Real.cos_le_one _) hp
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (hG θ hθ)

/-- The angular loss increases with the cosine exponent in the integrable range. -/
theorem angularWeightDissipation_mono {K : CollisionKernel 3} {s p q : ℝ}
    {C : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s C) (hs : s < 1)
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    angularWeightDissipation K p ≤ angularWeightDissipation K q := by
  unfold angularWeightDissipation
  refine setIntegral_mono_on (integrableOn_angularWeightDissipation hK hs hp)
    (integrableOn_angularWeightDissipation hK hs (hp.trans hpq)) measurableSet_Ioc
    fun θ hθ => ?_
  have hpow := Real.rpow_le_rpow_of_exponent_ge' (cos_half_pos hθ).le
    (Real.cos_le_one _) (zero_le_one.trans hp) hpq
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
    (hθ.2.trans (by linarith [Real.pi_pos]))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpow _)
    (mul_nonneg hsin (K.ang_nonneg _))

end KineticTheory.Boltzmann.AMSY

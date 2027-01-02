import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
import PDEResLib.EllipticRegularity.Kinetic.Regularity.LocalBound

/-!
# Local boundedness of kinetic subsolutions by small powers

The local bound by the `L²` norm of the positive part holds with a small power in place of the
square. The local bound between the balls of radii `s < t` has a factor `(t - s)^{-(2d + 1)}`, and
this is enough for the general step to small exponents, `exists_ae_le_of_lintegral_rpow_le`.

## Main results

* `exists_ae_le_of_eLpNorm_le`: local boundedness, with the dependence on the radii.
* `exists_ae_le_lintegral_rpow_of_isEllipticSub`: local boundedness by small powers.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

/-- **Local boundedness between two balls**, with the dependence on the radii. -/
theorem exists_ae_le_of_eLpNorm_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (p : Phase d) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A s t a : ℝ),
      0 ≤ A → IsEllipticSub (ball p R) lam Lam f H S (fun _ ↦ A) → s < t → t ≤ R → 0 ≤ a →
      eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball p t)) ≤ ENNReal.ofReal a →
      ∀ᵐ z ∂volume.restrict (ball p s), f z ≤ C * ((t - s) ^ (-(2 * d + 1 : ℝ)) * a + A) := by
  obtain ⟨C, hC, hb⟩ := exists_ae_le_of_isEllipticSub d hlam hLam one_pos
  set M := ‖p‖ + R
  have hM : 0 < 1 + M := by positivity
  set c := ((1 + M)⁻¹) ^ (-(2 * d + 1 : ℝ))
  have hc : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))) (neg_nonpos.2 (by positivity))
  refine ⟨C * c, by positivity, fun f H S A s t a hA h hst ht ha hf ↦
    ae_restrict_of_forall_nhds measurableSet_ball fun z hz ↦ ?_⟩
  have hts : 0 < t - s := sub_pos.2 hst
  obtain ⟨hzM, hρ, hρ1, hT⟩ := mapsTo_kinetic_map_ball_ball hz hst ht
  set ρ := (t - s) / (1 + M)
  have hfm := ((h.mono (ball_subset_ball ht)).sub.aestronglyMeasurable isOpen_ball).sup
    (aestronglyMeasurable_const (b := (0 : ℝ)))
  have hn := ((kinetic d).eLpNorm_comp_map_le hρ hT ENNReal.ofNat_ne_top hfm).trans
    (mul_le_mul_right hf _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hn
  have he : ρ ^ (-(kinetic d).dim / (2 : ℝ≥0∞).toReal) = (t - s) ^ (-(2 * d + 1 : ℝ)) * c := by
    rw [← Real.mul_rpow hts.le (by positivity), ← div_eq_mul_inv]
    congr 1
    simp only [kinetic, ENNReal.toReal_ofNat]
    ring
  rw [he] at hn
  have hm : MemLp ((fun z ↦ max (f z) 0) ∘ (kinetic d).map z ρ) 2 (volume.restrict (ball 0 1)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hn.trans_lt ENNReal.ofReal_lt_top)
  have key := hb _ _ _ _ (by positivity) (h.comp_map hLam hρ hρ1
    (hT.mono_right (ball_subset_ball ht))) hm
  refine ⟨_, ball_mem_nhds z (by positivity), (kinetic d).ae_restrict_of_comp_map hρ
    (preimage_kinetic_map_ball_subset hρ hρ1 hzM (1 / 2)) (key.mono fun y hy ↦ hy.trans ?_)⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) hn)
    (mul_le_mul (pow_le_one₀ hρ.le hρ1) le_rfl hA zero_le_one)).trans ?_) hC.le
  nlinarith

/-- **Local boundedness by small powers**: a subsolution is bounded above on the ball of half the
radius by `(∫ f₊^ε)^{1/ε}` and the bound of the source, for `0 < ε < 2`. -/
theorem exists_ae_le_lintegral_rpow_of_isEllipticSub (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) (p : Phase d) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A : ℝ),
      0 ≤ A → IsEllipticSub (ball p R) lam Lam f H S (fun _ ↦ A) →
      ∀ᵐ z ∂volume.restrict (ball p (R / 2)), ENNReal.ofReal (f z) ≤ ENNReal.ofReal C *
        ((∫⁻ y in ball p R, ENNReal.ofReal (max (f y) 0 ^ ε)) ^ (1 / ε) + ENNReal.ofReal A) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_ae_le_of_eLpNorm_le d hlam hLam p hR
  obtain ⟨C, hC, hsmall⟩ := exists_ae_le_of_lintegral_rpow_le (n := 2 * d + 1) (C₀ := C₀)
    (by positivity) hε hε2 hC₀
  have hr : 0 < 3 / 4 * R - R / 2 := by linarith
  set c := (3 / 4 * R - R / 2) ^ (-((2 * d + 1) * 2 / ε)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C * (c + 1), by positivity, fun f H S A hA h ↦ ?_⟩
  set J := (∫⁻ y in ball p R, ENNReal.ofReal (max (f y) 0 ^ ε)) ^ (1 / ε) with hJ
  rcases eq_or_ne J ⊤ with hJt | hJt
  · exact .of_forall fun z ↦ by simp [hJt, ENNReal.mul_top, show 0 < C * (c + 1) by positivity]
  have hm (t : ℝ) (ht : t ≤ R) : AEStronglyMeasurable f (volume.restrict (ball p t)) :=
    (h.mono (ball_subset_ball ht)).sub.aestronglyMeasurable isOpen_ball
  have hL2 : eLpNorm (fun z ↦ max (f z) 0) 2 (volume.restrict (ball p (7 / 8 * R))) ≠ ⊤ :=
    ((h.sub.memLp _ (closedBall_subset_ball (by linarith)) (isCompact_closedBall p _)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).pos_part.eLpNorm_ne_top
  refine (hsmall volume (ball p) f A (R / 2) (3 / 4 * R) J.toReal (fun _ _ ↦ ball_subset_ball) hA
    (by linarith) ENNReal.toReal_nonneg ⟨_, hb f H S A (3 / 4 * R) _ _ hA h (by linarith)
      (by linarith) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hL2).ge⟩
    (fun s t a M _ hst ht ha hM hint _ ↦ ?_) ?_).mono fun z hz ↦ ?_
  · refine (hb f H S A s t a hA h hst (by linarith) ha ?_).mono fun z hz ↦ by linarith
    have e := eLpNorm_two_max_sub (hm t (by linarith)) 0
    simp only [sub_zero] at e
    rw [e]
    refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul ha]
    norm_num
  · refine (lintegral_mono_set (t := ball p R) (ball_subset_ball (by linarith))).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hJt, hJ,
      ← ENNReal.rpow_mul, one_div_mul_cancel hε.ne', ENNReal.rpow_one]
  · rw [← ENNReal.ofReal_toReal hJt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hA,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine ENNReal.ofReal_le_ofReal (hz.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
    have : 0 ≤ c * A + J.toReal := by positivity
    linarith

end EllipticRegularity.Kinetic

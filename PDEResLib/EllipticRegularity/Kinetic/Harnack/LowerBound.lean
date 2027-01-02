import PDEResLib.EllipticRegularity.Kinetic.Geometry.ForwardCovering
import PDEResLib.EllipticRegularity.Kinetic.Regularity.MeasureToPointwise

/-!
# Lower bounds of kinetic supersolutions at later times

Let `h ≥ 0` be a supersolution, that is, let `-h` be a subsolution. If `h ≥ t` on a proportion `ν`
of a set of earlier times, then `h ≥ θ t` at later times, for a constant `θ` which depends on `ν`.
This is the measure-to-pointwise estimate for the subsolution `1 - h / t`.

## Main results

* `exists_ae_le_of_isEllipticSub_neg`: the lower bound near the origin.
* `exists_cyl_freeFlow_ae_le`: the lower bound on the cylinder of half the radius that follows a
  kinetic cylinder.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ}

/-- **The lower bound near the origin**: a nonnegative supersolution with values above `t` on a
proportion `ν` of the set of earlier times is at least `θ t` near the origin. -/
theorem exists_ae_le_of_isEllipticSub_neg (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ}
    (hLam : 0 ≤ Lam) :
    ∃ R : ℝ, 10 ≤ R ∧ ∀ ν : ℝ, 0 < ν → ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (h : Phase d → ℝ)
      (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A t : ℝ), 0 ≤ A → 0 < t → A ≤ δ * t →
      IsEllipticSub (ball 0 R) lam Lam (-h) H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict (ball 0 R), 0 ≤ h z) →
      ENNReal.ofReal ν * volume (pastCylinder d) ≤ volume {z ∈ pastCylinder d | t ≤ h z} →
      ∀ᵐ z ∂volume.restrict (ball 0 (1 / 2)), θ * t ≤ h z := by
  obtain ⟨R, hR, hMP⟩ := exists_ae_le_one_sub_of_isEllipticSub d hlam hLam
  refine ⟨R, hR, fun ν hν ↦ ?_⟩
  obtain ⟨θ, δ, hθ, hθ1, hδ, hMP⟩ := hMP ν hν
  refine ⟨θ, δ, hθ, hθ1, hδ, fun h H S A t hA ht hAt hh h0 hv ↦ ?_⟩
  have e (z) : t⁻¹ * (-h) z + 1 = 1 - h z / t := by simp only [Pi.neg_apply]; ring
  have key := hMP _ _ _ _ (by positivity) ((inv_mul_le_iff₀' ht).2 hAt)
    (hh.const_mul_add (inv_nonneg.2 ht.le) 1) (h0.mono fun z hz ↦ ?_) (hv.trans_eq ?_)
  · filter_upwards [key] with z hz
    rw [e] at hz
    exact (le_div_iff₀ ht).1 (by linarith)
  · rw [e]
    linarith [div_nonneg hz ht.le]
  · simp only [e, sub_nonpos, one_le_div ht]

/-- The scaling around a later point in the coordinates of a cylinder. -/
theorem kinetic_map_freeFlow_mem_cyl (w : Phase d) {r : ℝ} (hr : 0 < r) (a s : ℝ)
    (q : Phase d) : (kinetic d).map (freeFlow w (a * r ^ 2)) r q ∈ cyl w (r * s) ↔
      -a - s ^ 2 < q.1 ∧ q.1 ≤ -a ∧ ‖q.2.1‖ < s ^ 3 ∧ ‖q.2.2‖ < s := by
  have hr2 := pow_pos hr 2
  have e : ((kinetic d).map (freeFlow w (a * r ^ 2)) r q).2.1 - w.2.1 -
      (((kinetic d).map (freeFlow w (a * r ^ 2)) r q).1 - w.1) • w.2.2 = r ^ 3 • q.2.1 := by
    simp only [kinetic, freeFlow]
    module
  rw [mem_cyl, e, mul_pow r s 3, norm_smul_lt_mul_iff (pow_pos hr 3)]
  simp only [kinetic, freeFlow, add_sub_cancel_left, norm_smul_lt_mul_iff hr, mul_pow]
  refine and_congr ?_ (and_congr_left' ?_) <;> constructor <;> intro h <;> nlinarith

/-- The cylinder `Q_{r/2}(z)` in the coordinates of the scaling `T_{z,r}`. -/
theorem preimage_kinetic_map_cyl_subset (z : Phase d) {r : ℝ} (hr : 0 < r) :
    (kinetic d).map z r ⁻¹' cyl z (r / 2) ⊆ ball 0 (1 / 2) := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := (kinetic_map_freeFlow_mem_cyl z hr 0 (1 / 2) q).1
    (by simpa [← div_eq_mul_inv] using hq)
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, h4⟩

/-- The cylinder `Q_{1/2}` lies in every ball of radius at least `1/2`. -/
theorem cyl_zero_half_subset_ball (d : ℕ) {R : ℝ} (hR : 1 / 2 ≤ R) :
    cyl (0 : Phase d) (1 / 2) ⊆ ball 0 R := fun z hz ↦ ball_subset_ball hR
  (preimage_kinetic_map_cyl_subset (0 : Phase d) one_pos (by simpa [kinetic] using hz))

/-- The scaling `T_{z,r}` multiplies the measure by `r^{4d+2}`. -/
private theorem volume_preimage_kinetic_map (z : Phase d) {r : ℝ} (hr : 0 < r)
    (s : Set (Phase d)) : ENNReal.ofReal (r ^ (4 * (d : ℝ) + 2)) *
      volume ((kinetic d).map z r ⁻¹' s) = volume s := by
  rw [← ((kinetic d).measurableEmbedding_map z r hr).map_apply, (kinetic d).map_measure z r hr,
    smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (kinetic d).dim = 4 * (d : ℝ) + 2 from rfl, ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- **The lower bound on the following cylinder**: a nonnegative supersolution with values above `t`
on a proportion `ν` of the cylinder `Q_r(w)` is at least `θ t` on `Q_{r/2}(w ∘ (5r², 0, 0))`. -/
theorem exists_cyl_freeFlow_ae_le (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {Lam : ℝ} (hLam : 0 ≤ Lam) :
    ∃ R : ℝ, 10 ≤ R ∧ ∀ ν : ℝ, 0 < ν → ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ ∀ (U : Set (Phase d))
      (h : Phase d → ℝ) (H S : Phase d → EuclideanSpace ℝ (Fin d)) (A t : ℝ) (w : Phase d) (r : ℝ),
      0 ≤ A → 0 < t → A ≤ δ * t → IsEllipticSub U lam Lam (-h) H S (fun _ ↦ A) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ h z) → 0 < r → r ≤ 1 →
      MapsTo ((kinetic d).map (freeFlow w (5 * r ^ 2)) r) (ball 0 R) U →
      ENNReal.ofReal ν * volume (cyl w r) ≤ volume ({z | t ≤ h z} ∩ cyl w r) →
      ∀ᵐ z ∂volume.restrict (cyl (freeFlow w (5 * r ^ 2)) (r / 2)), θ * t ≤ h z := by
  obtain ⟨R, hR, hmain⟩ := exists_ae_le_of_isEllipticSub_neg d hlam hLam
  obtain ⟨hP0, hPt⟩ := volume_pastCylinder_pos_lt_top d
  set κ := volume (cyl (0 : Phase d) 1)
  have hκt : κ ≠ ⊤ := (kinetic d).measure_cyl_lt_top.ne
  have hκ : 0 < κ.toReal := ENNReal.toReal_pos (kinetic d).measure_cyl_pos.ne' hκt
  refine ⟨R, hR, fun ν hν ↦ ?_⟩
  obtain ⟨θ, δ, hθ, hθ1, hδ, hmain⟩ := hmain (ν * κ.toReal / (volume (pastCylinder d)).toReal)
    (div_pos (mul_pos hν hκ) (ENNReal.toReal_pos hP0.ne' hPt.ne))
  refine ⟨θ, δ, hθ, hθ1, hδ, fun U h H S A t w r hA ht hAt hh h0 hr hr1 hU hv ↦ ?_⟩
  set T := (kinetic d).map (freeFlow w (5 * r ^ 2)) r
  have hr2 : r ^ 2 * A ≤ A := mul_le_of_le_one_left hA (pow_le_one₀ hr.le hr1)
  refine (kinetic d).ae_restrict_of_comp_map hr (preimage_kinetic_map_cyl_subset _ hr)
    (hmain _ _ _ _ t (by positivity) ht (hr2.trans hAt) (hh.comp_map hLam hr hr1 hU)
      ((kinetic d).ae_restrict_comp_map hr hU h0) ?_)
  have hsub : T ⁻¹' ({z | t ≤ h z} ∩ cyl w r) ⊆ {z ∈ pastCylinder d | t ≤ h (T z)} := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := (kinetic_map_freeFlow_mem_cyl w hr 5 1 q).1 (by simpa using hq.2)
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, hq.1⟩ <;> rw [mem_ball_zero_iff]
    exacts [by simpa using h3, h4]
  refine le_trans ?_ (measure_mono hsub)
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hP0.ne' hPt.ne), ENNReal.ofReal_toReal hPt.ne,
    ENNReal.div_mul_cancel hP0.ne' hPt.ne, ENNReal.ofReal_mul hν.le,
    ENNReal.ofReal_toReal hκt]
  have hc : 0 < r ^ (4 * (d : ℝ) + 2) := by positivity
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 ?_
  rwa [volume_preimage_kinetic_map _ hr, mul_left_comm, ← volume_cyl w hr]

end EllipticRegularity.Kinetic

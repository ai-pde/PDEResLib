import PDEResLib.EllipticRegularity.Kinetic.Geometry.GalileanGroup
import PDEResLib.EllipticRegularity.Kinetic.Equation.Scaling

/-!
# Dilations for diffusion of order `2s`

The maps `y ↦ z ∘ (r²ˢ t, r¹⁺²ˢ x, r v)`, `y = (t, x, v)`, that transform the equation of order `2s`
into an equation of the same type.

## Main definitions

* `scaleMap s z r`: the map.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

/-- A small positive number whose positive power, times a constant, is small. -/
theorem exists_rpow_mul_le {a ε : ℝ} (ha : 0 < a) (C : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ^ a * C ≤ ε := by
  have h : Tendsto (fun r : ℝ ↦ r ^ a * C) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.mul_const C
  obtain ⟨r, h1, h2⟩ := ((h.mono_left nhdsWithin_le_nhds).eventually_le_const hε |>.and
    (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨r, h2.1, h2.2, h1⟩

/-- The map `y ↦ z ∘ (r²ˢ t, r¹⁺²ˢ x, r v)`. -/
def scaleMap (s : ℝ) (z : Phase d) (r : ℝ) (y : Phase d) : Phase d :=
  kmul z (r ^ (2 * s) * y.1, r ^ (1 + 2 * s) • y.2.1, r • y.2.2)

/-- The map is smooth. -/
theorem contDiff_scaleMap (z : Phase d) (r : ℝ) : ContDiff ℝ ∞ (scaleMap s z r) := by
  unfold scaleMap; fun_prop

/-- The map is a homeomorphism. -/
theorem isHomeomorph_scaleMap (z : Phase d) {r : ℝ} (hr : 0 < r) :
    IsHomeomorph (scaleMap s z r) := by
  have h (a : ℝ) : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
  refine (Homeomorph.mk ⟨scaleMap s z r, fun q ↦ ((r ^ (2 * s))⁻¹ * (kmul (kinv z) q).1,
    (r ^ (1 + 2 * s))⁻¹ • (kmul (kinv z) q).2.1, r⁻¹ • (kmul (kinv z) q).2.2), fun y ↦ ?_,
    fun q ↦ ?_⟩ (contDiff_scaleMap z r).continuous (by fun_prop)).isHomeomorph
  · simp [scaleMap, ← kmul_assoc, h, hr.ne', inv_smul_smul₀]
  · simp [scaleMap, smul_inv_smul₀, h, hr.ne', ← kmul_assoc]

/-- The Lebesgue measure is multiplied by `r^{-(2s + 2d(1+s))}`. -/
theorem map_scaleMap_volume (z : Phase d) {r : ℝ} (hr : 0 < r) :
    Measure.map (scaleMap s z r) volume =
      ENNReal.ofReal (r ^ (-(2 * s + 2 * d * (1 + s)))) • volume := by
  have h (a : ℝ) := Real.rpow_pos_of_pos hr a
  have hd : Measure.map (Prod.map (fun t : ℝ ↦ 0 + r ^ (2 * s) • t) (Prod.map
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 0 + r ^ (1 + 2 * s) • x)
      fun v : EuclideanSpace ℝ (Fin d) ↦ 0 + r • v)) volume =
        ENNReal.ofReal (r ^ (-(2 * s + 2 * d * (1 + s)))) • volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (EuclideanSpace ℝ (Fin d)),
      map_prodMap_of_map_eq (by fun_prop) (by fun_prop) (map_affine_addHaar volume 0 (h _))
        (map_prodMap_of_map_eq (by fun_prop) (by fun_prop) (map_affine_addHaar volume 0 (h _))
          (map_affine_addHaar volume 0 hr)),
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, mul_neg, mul_neg, ofReal_rpow_neg_mul hr,
      ofReal_rpow_neg_mul hr]
    simp only [Module.finrank_self, finrank_euclideanSpace_fin, Nat.cast_one]
    congr 3
    ring
  have he : scaleMap s z r = kmul z ∘ Prod.map (fun t : ℝ ↦ 0 + r ^ (2 * s) • t)
      (Prod.map (fun x ↦ 0 + r ^ (1 + 2 * s) • x) fun v ↦ 0 + r • v) := by
    funext y; simp [scaleMap, Prod.map]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hd,
    Measure.map_smul _ (by fun_prop : Measurable (kmul z)).aemeasurable,
    (measurePreserving_kmul_left z).map_eq]

/-- Composition of two dilations at the same centre. -/
theorem scaleMap_scaleMap_zero (z : Phase d) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (y : Phase d) :
    scaleMap s z r (scaleMap s 0 ρ y) = scaleMap s z (r * ρ) y := by
  refine congrArg (kmul z) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [scaleMap, kmul, Real.mul_rpow hr hρ, mul_assoc, mul_smul]

/-- A property that holds almost everywhere on `V` holds almost everywhere after composition. -/
theorem ae_restrict_comp_scaleMap {z : Phase d} {r : ℝ} (hr : 0 < r) {U V : Set (Phase d)}
    (hV : MapsTo (scaleMap s z r) U V) {P : Phase d → Prop}
    (h : ∀ᵐ y ∂volume.restrict V, P y) :
    ∀ᵐ y ∂volume.restrict U, P (scaleMap s z r y) := by
  have hm := (isHomeomorph_scaleMap (s := s) z hr).isClosedEmbedding.measurableEmbedding
  refine ae_restrict_of_ae_restrict_of_subset hV.subset_preimage (hm.ae_map_iff.1 ?_)
  rw [← hm.restrict_map, map_scaleMap_volume z hr, Measure.restrict_smul]
  exact Measure.ae_smul_measure h _

/-- A property that holds almost everywhere after composition holds almost everywhere. -/
theorem ae_restrict_of_comp_scaleMap {z : Phase d} {r : ℝ} (hr : 0 < r) {U V : Set (Phase d)}
    (hV : scaleMap s z r ⁻¹' V ⊆ U) {P : Phase d → Prop}
    (h : ∀ᵐ y ∂volume.restrict U, P (scaleMap s z r y)) : ∀ᵐ y ∂volume.restrict V, P y := by
  have hm := (isHomeomorph_scaleMap (s := s) z hr).isClosedEmbedding.measurableEmbedding
  have h1 := hm.ae_map_iff.2 (ae_restrict_of_ae_restrict_of_subset hV h)
  rwa [← hm.restrict_map, map_scaleMap_volume z hr, Measure.restrict_smul,
    Measure.ae_ennreal_smul_measure_iff
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'] at h1

/-- The norm of a point with a shear of its position by a multiple of the velocity of `z`. -/
private theorem norm_shear_le {a t m M : ℝ} {b c : EuclideanSpace ℝ (Fin d)} {z : Phase d}
    (hz : ‖z‖ ≤ M) (ha : |a| ≤ m) (ht : |t| ≤ m) (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) :
    ‖((a, b + t • z.2.2, c) : Phase d)‖ ≤ (1 + M) * m := by
  have hm : 0 ≤ m := (abs_nonneg a).trans ha
  have hM := (norm_nonneg z).trans hz
  have hmz : m ≤ (1 + M) * m := le_mul_of_one_le_left hm (by linarith)
  refine norm_phase_le_iff.2 ⟨ha.trans hmz, (norm_add_le _ _).trans ?_, hc.trans hmz⟩
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul, mul_comm M]
  gcongr
  exact (norm_phase_le_iff.1 hz).2.2

/-- For `r ≤ 1` and `‖z‖ ≤ M`, balls are mapped into balls of radius `C r^{min(1, 2s)}`. -/
theorem mapsTo_scaleMap_ball (hs : 0 < s) {z : Phase d} {M r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : ‖z‖ ≤ M) (ρ : ℝ) :
    MapsTo (scaleMap s z r) (ball 0 ρ) (ball z (r ^ min 1 (2 * s) * (1 + M) * ρ)) := fun y hy ↦ by
  have hM := (norm_nonneg z).trans hz
  have hr0 (a : ℝ) := Real.rpow_nonneg hr.le a
  have hle {a : ℝ} (ha : min 1 (2 * s) ≤ a) : r ^ a ≤ r ^ min 1 (2 * s) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 ha
  have h1 : r ≤ r ^ min 1 (2 * s) := by simpa using hle (min_le_left 1 (2 * s))
  have h2 := hle (min_le_right 1 (2 * s))
  have h3 : r ^ (1 + 2 * s) ≤ r ^ min 1 (2 * s) := hle ((min_le_left _ _).trans (by linarith))
  obtain ⟨y1, y2, y3⟩ := norm_phase_le_iff.1 (le_refl ‖y‖)
  have e : scaleMap s z r y - z =
      (r ^ (2 * s) * y.1, r ^ (1 + 2 * s) • y.2.1 + (r ^ (2 * s) * y.1) • z.2.2, r • y.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [scaleMap, kmul, add_assoc]
  rw [mem_ball, dist_eq_norm, e]
  refine (norm_shear_le (m := r ^ min 1 (2 * s) * ‖y‖) hz ?_ ?_ ?_ ?_).trans_lt
    (by rw [← mul_assoc, mul_comm (1 + M)]; gcongr; simpa using hy) <;>
    simp only [abs_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr0 _), abs_of_pos hr] <;>
    gcongr

/-- For `r ≤ 1` and `‖z‖ ≤ M`, the images of balls contain balls of radius `c r^{1+2s}`. -/
theorem preimage_scaleMap_ball_subset (hs : 0 < s) {z : Phase d} {M r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hz : ‖z‖ ≤ M) (ρ : ℝ) :
    scaleMap s z r ⁻¹' ball z (r ^ (1 + 2 * s) * (ρ / (1 + M))) ⊆ ball 0 ρ := fun y hy ↦ by
  have hM := (norm_nonneg z).trans hz
  have hr0 (a : ℝ) := Real.rpow_pos_of_pos hr a
  rw [mem_preimage, mem_ball, dist_eq_norm, ← mul_div_assoc, lt_div_iff₀' (by positivity)] at hy
  set q := scaleMap s z r y - z with hq
  obtain ⟨h1, h2, h3⟩ := norm_phase_le_iff.1 (le_refl ‖q‖)
  have e : r ^ (1 + 2 * s) • y = (r * q.1, q.2.1 + (-q.1) • z.2.2, r ^ (2 * s) • q.2.2) := by
    rw [hq, Real.rpow_add hr, Real.rpow_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [scaleMap, kmul, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_add hr, Real.rpow_one]
    exacts [by ring, by module, by module]
  have hr2 : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  have h := norm_shear_le (a := r * q.1) (t := -q.1) (c := r ^ (2 * s) • q.2.2) hz (by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans h1) ((abs_neg _).trans_le h1) h2 (by
    rw [norm_smul, Real.norm_of_nonneg (hr0 _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr2).trans h3)
  rw [← e, norm_smul, Real.norm_of_nonneg (hr0 _).le] at h
  exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left (h.trans_lt hy) (hr0 _).le)

end EllipticRegularity.Kinetic.Nonlocal

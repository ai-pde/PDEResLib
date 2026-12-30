import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# The maximal inequality for kinetic cylinders

Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
Lemma 4.10.4. On `ℝ × ℝᵈ × ℝᵈ` with the kinetic cylinders of `EllipticRegularity.kinetic d`,

  `Q_r(z₀) = {(t, x, v) : t₀ − r² < t ≤ t₀, |x − x₀ − (t − t₀) v₀| < r³, |v − v₀| < r}`,

the (uncentred) **kinetic maximal function** of `g` is
`M g (z) = sup {⨍_Q |g| : Q = Q_r(z₀) a kinetic cylinder containing z}` (`maximalFunction`).

* `mul_volume_lt_maximalFunction_le` — **the maximal inequality**:
  `κ · |{M g > κ}| ≤ 5^{4d+2} ∫ |g|` for every `κ ∈ [0, ∞]`;
* `volume_lt_maximalFunction_le` — the same in the book's form `|{M g > κ}| ≤ (C/κ) ‖g‖_{L¹}`.

The constant is `5^𝒬` with `𝒬 = 4d + 2` the homogeneous dimension: the book's `2 · 5^{1+2d}`
undercounts the measure of the enlarged cylinder.

## Proof

* `CylinderGeometry.measure_cyl` — in any cylinder geometry, `μ(Q_r(z)) = r^𝒬 μ(Q_1(o))`.
* `cyl_subset_cyl_enlarge` — **overlapping cylinders** (Lemma 4.10.2): if `Q_{r₁}(z₁)` meets
  `Q_{r₂}(z₂)` and `r₂ ≤ 2 r₁`, then `Q_{r₂}(z₂) ⊆ Q_{5r₁}(ẑ₁)` with the Galilean-shifted centre
  `ẑ₁ = z₁ ∘ (4r₁², 0, 0) = (t₁ + 4r₁², x₁ + 4r₁² v₁, v₁)`. (The book's centre
  `(t₁ + 12r₁², x₁, v₁)` is only correct for `v₁ = 0`, the case it reduces to by translation.)
* The cylinders `Q` with `κ |Q| < ∫_Q |g|` cover `{M g > κ}` and have bounded radii, so Mathlib's
  Vitali lemma `Vitali.exists_disjoint_subfamily_covering_enlargement` (with `τ = 2`) extracts a
  disjoint subfamily whose enlargements still cover. Disjoint sets of positive measure are
  countably many, and summing `κ |Q| ≤ ∫_Q |g|` over the disjoint family gives the bound.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- In any cylinder geometry, `μ(Q_r(z)) = r^𝒬 μ(Q_1(o))` for `r > 0`. -/
theorem CylinderGeometry.measure_cyl {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (G : CylinderGeometry X μ) (z : X) {r : ℝ} (hr : 0 < r) :
    μ (G.cyl z r) = ENNReal.ofReal (r ^ G.dim) * μ (G.cyl G.origin 1) := by
  have h1 := G.map_cyl z r 1 hr one_pos
  rw [mul_one] at h1
  have h2 : μ.map (G.map z r) (G.cyl z r) = μ (G.cyl G.origin 1) := by
    rw [(G.measurableEmbedding_map z r hr).map_apply, ← h1,
      (G.measurableEmbedding_map z r hr).injective.preimage_image]
  rw [G.map_measure z r hr, smul_apply, smul_eq_mul] at h2
  rw [← h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

namespace Kinetic

variable {d : ℕ}

/-- Phase space `ℝ × ℝᵈ × ℝᵈ` (time, position, velocity). -/
abbrev Phase (d : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- The kinetic cylinder `Q_r(z)` (of the geometry `EllipticRegularity.kinetic d`). -/
abbrev cyl (z : Phase d) (r : ℝ) : Set (Phase d) :=
  (kinetic d).cyl z r

/-- Membership in a kinetic cylinder imposes a backward time interval of length `r ^ 2`, a
transported spatial ball of radius `r ^ 3`, and a velocity ball of radius `r`. -/
theorem mem_cyl {z q : Phase d} {r : ℝ} :
    q ∈ cyl z r ↔ z.1 - r ^ 2 < q.1 ∧ q.1 ≤ z.1 ∧ ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧
      ‖q.2.2 - z.2.2‖ < r :=
  Iff.rfl

/-- Kinetic cylinders are measurable. -/
theorem measurableSet_cyl (z : Phase d) (r : ℝ) : MeasurableSet (cyl z r) :=
  (kinetic d).measurableSet_cyl z r

/-- The centre `z₀` lies in `Q_r(z₀)` for `r > 0` (at its top). -/
theorem self_mem_cyl (z : Phase d) {r : ℝ} (hr : 0 < r) : z ∈ cyl z r :=
  mem_cyl.2 ⟨by nlinarith, le_rfl, by simpa using pow_pos hr 3, by simpa using hr⟩

/-- `|Q_r(z)| = r^{4d+2} |Q_1|`. -/
theorem volume_cyl (z : Phase d) {r : ℝ} (hr : 0 < r) :
    volume (cyl z r) = ENNReal.ofReal (r ^ (4 * (d : ℝ) + 2)) * volume (cyl (0 : Phase d) 1) :=
  (kinetic d).measure_cyl z hr

/-- A kinetic cylinder of positive radius has positive volume. -/
theorem volume_cyl_pos (z : Phase d) {r : ℝ} (hr : 0 < r) : 0 < volume (cyl z r) := by
  rw [volume_cyl z hr]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (kinetic d).measure_cyl_pos.ne'

/-- A kinetic cylinder of positive radius has finite volume. -/
theorem volume_cyl_lt_top (z : Phase d) {r : ℝ} (hr : 0 < r) : volume (cyl z r) < ⊤ := by
  rw [volume_cyl z hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (kinetic d).measure_cyl_lt_top

/-- The centre `ẑ = z ∘ (4r², 0, 0) = (t + 4r², x + 4r² v, v)` of the enlarged cylinder
`Q_{5r}(ẑ)` of `Q_r(z)`. -/
def enlarge (z : Phase d) (r : ℝ) : Phase d :=
  (z.1 + 4 * r ^ 2, z.2.1 + (4 * r ^ 2) • z.2.2, z.2.2)

/-- `|Q_{5r}(ẑ)| = 5^{4d+2} |Q_r(z)|`. -/
theorem volume_cyl_enlarge (z : Phase d) {r : ℝ} (hr : 0 < r) :
    volume (cyl (enlarge z r) (5 * r)) = 5 ^ (4 * d + 2) * volume (cyl z r) := by
  rw [volume_cyl _ (by positivity), volume_cyl z hr, ← mul_assoc,
    Real.mul_rpow (by norm_num) hr.le, ENNReal.ofReal_mul (by positivity)]
  congr 2
  have : (4 * (d : ℝ) + 2) = ((4 * d + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **Overlapping kinetic cylinders** (Lemma 4.10.2): if `Q_{r₁}(z₁) ∩ Q_{r₂}(z₂) ≠ ∅` and
`r₂ ≤ 2 r₁`, then `Q_{r₂}(z₂) ⊆ Q_{5r₁}(ẑ₁)`. -/
theorem cyl_subset_cyl_enlarge {z₁ z₂ : Phase d} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hne : (cyl z₁ r₁ ∩ cyl z₂ r₂).Nonempty) (h12 : r₂ ≤ 2 * r₁) :
    cyl z₂ r₂ ⊆ cyl (enlarge z₁ r₁) (5 * r₁) := by
  obtain ⟨w, hw₁, hw₂⟩ := hne
  obtain ⟨a1, a2, a3, a4⟩ := mem_cyl.1 hw₁
  obtain ⟨b1, b2, b3, b4⟩ := mem_cyl.1 hw₂
  have hr₂ : 0 < r₂ := (norm_nonneg _).trans_lt b4
  have hsq : r₂ ^ 2 ≤ 4 * r₁ ^ 2 := by nlinarith
  have hcube : r₂ ^ 3 ≤ 8 * r₁ ^ 3 := by
    have := pow_le_pow_left₀ hr₂.le h12 3
    nlinarith
  intro q hq
  obtain ⟨c1, c2, c3, c4⟩ := mem_cyl.1 hq
  -- velocities
  have hv21 : ‖z₂.2.2 - z₁.2.2‖ < r₂ + r₁ := by
    calc ‖z₂.2.2 - z₁.2.2‖ = ‖-(w.2.2 - z₂.2.2) + (w.2.2 - z₁.2.2)‖ := by congr 1; abel
      _ ≤ ‖w.2.2 - z₂.2.2‖ + ‖w.2.2 - z₁.2.2‖ := (norm_add_le _ _).trans (by rw [norm_neg])
      _ < r₂ + r₁ := add_lt_add b4 a4
  -- times
  have hts : |q.1 - w.1| ≤ 4 * r₁ ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  -- positions: the decomposition along the intersection point
  have hdecomp : q.2.1 - (enlarge z₁ r₁).2.1 - (q.1 - (enlarge z₁ r₁).1) • (enlarge z₁ r₁).2.2 =
      (q.2.1 - z₂.2.1 - (q.1 - z₂.1) • z₂.2.2) - (w.2.1 - z₂.2.1 - (w.1 - z₂.1) • z₂.2.2) +
        (w.2.1 - z₁.2.1 - (w.1 - z₁.1) • z₁.2.2) + (q.1 - w.1) • (z₂.2.2 - z₁.2.2) := by
    simp only [enlarge]
    module
  have hlast : ‖(q.1 - w.1) • (z₂.2.2 - z₁.2.2)‖ ≤ 4 * r₁ ^ 2 * (3 * r₁) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hts (by linarith) (norm_nonneg _) (by positivity)
  refine mem_cyl.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [enlarge]; nlinarith
  · simp only [enlarge]; linarith
  · rw [hdecomp]
    calc _ ≤ ‖q.2.1 - z₂.2.1 - (q.1 - z₂.1) • z₂.2.2‖ + ‖w.2.1 - z₂.2.1 - (w.1 - z₂.1) • z₂.2.2‖ +
          ‖w.2.1 - z₁.2.1 - (w.1 - z₁.1) • z₁.2.2‖ + ‖(q.1 - w.1) • (z₂.2.2 - z₁.2.2)‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ < r₂ ^ 3 + r₂ ^ 3 + r₁ ^ 3 + 4 * r₁ ^ 2 * (3 * r₁) := by
          have := add_lt_add (add_lt_add c3 b3) a3
          linarith
      _ ≤ (5 * r₁) ^ 3 := by nlinarith [pow_pos hr₁ 3]
  · simp only [enlarge]
    calc ‖q.2.2 - z₁.2.2‖ = ‖(q.2.2 - z₂.2.2) + (z₂.2.2 - z₁.2.2)‖ := by congr 1; abel
      _ ≤ ‖q.2.2 - z₂.2.2‖ + ‖z₂.2.2 - z₁.2.2‖ := norm_add_le _ _
      _ < 5 * r₁ := by linarith

/-- The **kinetic maximal function** `M g (z) = sup_{Q ∋ z} ⨍_Q |g|`, the supremum over all
kinetic cylinders `Q = Q_r(z₀)` containing `z`. -/
def maximalFunction (g : Phase d → ℝ) (z : Phase d) : ℝ≥0∞ :=
  ⨆ (z₀ : Phase d) (r : ℝ) (_ : 0 < r) (_ : z ∈ cyl z₀ r),
    (∫⁻ y in cyl z₀ r, ‖g y‖ₑ) / volume (cyl z₀ r)

/-- A point where `M g > κ` lies in a cylinder `Q` with `κ |Q| < ∫_Q |g|`. -/
theorem exists_cyl_of_lt_maximalFunction {g : Phase d → ℝ} {κ : ℝ≥0∞} {z : Phase d}
    (h : κ < maximalFunction g z) :
    ∃ z₀ r, 0 < r ∧ z ∈ cyl z₀ r ∧ κ * volume (cyl z₀ r) < ∫⁻ y in cyl z₀ r, ‖g y‖ₑ := by
  simp only [maximalFunction, lt_iSup_iff] at h
  obtain ⟨z₀, r, hr, hz, h⟩ := h
  refine ⟨z₀, r, hr, hz, ?_⟩
  rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (volume_cyl_pos z₀ hr).ne')
    (Or.inl (volume_cyl_lt_top z₀ hr).ne)] at h

/-- Cylinders with `κ |Q_r| < ∫ |g| < ∞` have bounded radii. -/
theorem exists_radius_bound {g : Phase d → ℝ} {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hg : ∫⁻ y, ‖g y‖ₑ ≠ ⊤) :
    ∃ R : ℝ, ∀ z₀ r, 0 < r → κ * volume (cyl z₀ r) < ∫⁻ y in cyl z₀ r, ‖g y‖ₑ → r ≤ R := by
  set c := volume (cyl (0 : Phase d) 1)
  have hc0 : c ≠ 0 := (kinetic d).measure_cyl_pos.ne'
  have hcκ : κ * c ≠ 0 := mul_ne_zero hκ hc0
  refine ⟨max 1 ((∫⁻ y, ‖g y‖ₑ) / (κ * c)).toReal, fun z₀ r hr h ↦ ?_⟩
  have h1 : ENNReal.ofReal (r ^ (4 * (d : ℝ) + 2)) * (κ * c) < ∫⁻ y, ‖g y‖ₑ := by
    calc _ = κ * volume (cyl z₀ r) := by rw [volume_cyl z₀ hr]; ring
      _ < _ := h.trans_le (setLIntegral_le_lintegral _ _)
  have h2 : ENNReal.ofReal (r ^ (4 * (d : ℝ) + 2)) < (∫⁻ y, ‖g y‖ₑ) / (κ * c) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hcκ) (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  have h3 : r ^ (4 * (d : ℝ) + 2) ≤ ((∫⁻ y, ‖g y‖ₑ) / (κ * c)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.div_ne_top hg hcκ) h2.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  rcases le_or_gt r 1 with hr1 | hr1
  · exact hr1.trans (le_max_left _ _)
  · refine le_trans ?_ (h3.trans (le_max_right _ _))
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (4 * (d : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le hr1.le
            (by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])

/-- **The kinetic maximal inequality** (Imbert, Lemma 4.10.4):
`κ |{M g > κ}| ≤ 5^{4d+2} ∫ |g|` for every `κ`. -/
theorem mul_volume_lt_maximalFunction_le (g : Phase d → ℝ) (κ : ℝ≥0∞) :
    κ * volume {z | κ < maximalFunction g z} ≤ 5 ^ (4 * d + 2) * ∫⁻ z, ‖g z‖ₑ := by
  -- trivial cases
  rcases eq_or_ne κ 0 with rfl | hκ0
  · simp
  rcases eq_or_ne κ ⊤ with rfl | hκt
  · simp
  rcases eq_or_ne (∫⁻ z, ‖g z‖ₑ) ⊤ with hg | hg
  · rw [hg, ENNReal.mul_top (by positivity)]
    exact le_top
  -- the good cylinders, indexed by (centre, radius)
  set t : Set (Phase d × ℝ) :=
    {a | 0 < a.2 ∧ κ * volume (cyl a.1 a.2) < ∫⁻ y in cyl a.1 a.2, ‖g y‖ₑ} with ht
  obtain ⟨R, hR⟩ := exists_radius_bound hκ0 hg
  obtain ⟨u, hut, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a : Phase d × ℝ ↦ cyl a.1 a.2) t (fun a ↦ a.2) 2 one_lt_two
    (fun a ha ↦ ha.1.le) R (fun a ha ↦ hR a.1 a.2 ha.1 ha.2)
    (fun a ha ↦ ⟨a.1, self_mem_cyl a.1 ha.1⟩)
  -- the enlarged chosen cylinders cover the superlevel set
  have hsub : {z | κ < maximalFunction g z} ⊆ ⋃ b ∈ u, cyl (enlarge b.1 b.2) (5 * b.2) := by
    intro z hz
    obtain ⟨z₀, r, hr, hzQ, hQ⟩ := exists_cyl_of_lt_maximalFunction hz
    obtain ⟨b, hbu, hne, hle⟩ := hcover (z₀, r) ⟨hr, hQ⟩
    exact mem_biUnion hbu <| cyl_subset_cyl_enlarge (hut hbu).1 (by rwa [inter_comm]) hle hzQ
  -- the chosen cylinders are countably many
  have hcount : u.Countable := by
    have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume)
      (As := fun i : u ↦ cyl i.val.1 i.val.2) (fun i ↦ measurableSet_cyl _ _)
      (fun i j hij ↦ hdisj i.property j.property (Subtype.coe_injective.ne hij))
    have huniv : {i : u | 0 < volume (cyl i.val.1 i.val.2)} = univ :=
      eq_univ_of_forall fun i ↦ volume_cyl_pos _ (hut i.property).1
    rw [huniv, countable_univ_iff] at h
    exact countable_coe_iff.1 h
  calc κ * volume {z | κ < maximalFunction g z}
      ≤ κ * ∑' b : u, volume (cyl (enlarge b.val.1 b.val.2) (5 * b.val.2)) :=
        by gcongr; exact (measure_mono hsub).trans (measure_biUnion_le _ hcount _)
    _ = 5 ^ (4 * d + 2) * ∑' b : u, κ * volume (cyl b.val.1 b.val.2) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1
        funext b
        rw [volume_cyl_enlarge _ (hut b.property).1]
        ring
    _ ≤ 5 ^ (4 * d + 2) * ∑' b : u, ∫⁻ y in cyl b.val.1 b.val.2, ‖g y‖ₑ :=
        by gcongr with b; exact (hut b.property).2.le
    _ = 5 ^ (4 * d + 2) * ∫⁻ y in ⋃ b ∈ u, cyl b.1 b.2, ‖g y‖ₑ := by
        rw [lintegral_biUnion₀ hcount (fun b _ ↦ (measurableSet_cyl _ _).nullMeasurableSet)
          (fun i hi j hj hij ↦ (hdisj hi hj hij).aedisjoint)]
    _ ≤ 5 ^ (4 * d + 2) * ∫⁻ z, ‖g z‖ₑ :=
        by gcongr; exact Measure.restrict_le_self

/-- The maximal inequality in the book's form: `|{M g > κ}| ≤ (5^{4d+2}/κ) ‖g‖_{L¹}` for
`κ ≠ 0`. -/
theorem volume_lt_maximalFunction_le (g : Phase d → ℝ) {κ : ℝ≥0∞} (hκ : κ ≠ 0) :
    volume {z | κ < maximalFunction g z} ≤ 5 ^ (4 * d + 2) / κ * ∫⁻ z, ‖g z‖ₑ := by
  rcases eq_or_ne κ ⊤ with rfl | hκt
  · simp
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hκ) (Or.inl hκt), mul_comm]
  exact mul_volume_lt_maximalFunction_le g κ

end Kinetic

end EllipticRegularity

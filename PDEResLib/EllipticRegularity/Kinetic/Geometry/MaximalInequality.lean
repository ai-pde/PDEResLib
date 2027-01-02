import PDEResLib.EllipticRegularity.Foundations.Geometry.AverageMeasure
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

* `volume_cyl` — the scaling `|Q_r(z)| = r^{4d+2} |Q_1|`, from `CylinderGeometry.measure_cyl`.
* `cyl_subset_cyl_enlarge` — **overlapping cylinders** (Lemma 4.10.2): if `Q_{r₁}(z₁)` meets
  `Q_{r₂}(z₂)` and `r₂ ≤ 2 r₁`, then `Q_{r₂}(z₂) ⊆ Q_{5r₁}(ẑ₁)` with the Galilean-shifted centre
  `ẑ₁ = z₁ ∘ (4r₁², 0, 0) = (t₁ + 4r₁², x₁ + 4r₁² v₁, v₁)`. (The book's centre
  `(t₁ + 12r₁², x₁, v₁)` is only correct for `v₁ = 0`, the case it reduces to by translation.)
* `exists_disjoint_cyl_covering` — Vitali's covering lemma for kinetic cylinders.
* The cylinders `Q` with `κ |Q| < ∫_Q |g|` cover `{M g > κ}` and have bounded radii, so Mathlib's
  Vitali lemma `Vitali.exists_disjoint_subfamily_covering_enlargement` (with `τ = 2`) extracts a
  disjoint subfamily whose enlargements still cover. Disjoint sets of positive measure are
  countably many, and summing `κ |Q| ≤ ∫_Q |g|` over the disjoint family gives the bound.

## References

* C. Imbert, *De Giorgi's regularity theory for elliptic, parabolic and kinetic equations*,
  arXiv:2601.15238, Lemma 4.10.4.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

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
  rintro q ⟨c1, c2, c3, c4⟩
  obtain ⟨w, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hne
  have hr₂ : 0 < r₂ := (norm_nonneg _).trans_lt b4
  have hsq : r₂ ^ 2 ≤ 4 * r₁ ^ 2 := by nlinarith
  have hcube : r₂ ^ 3 ≤ 8 * r₁ ^ 3 := by linarith [pow_le_pow_left₀ hr₂.le h12 3, mul_pow 2 r₁ 3]
  have hv21 : ‖z₂.2.2 - z₁.2.2‖ < r₂ + r₁ :=
    (norm_sub_le_norm_sub_add_norm_sub _ w.2.2 _).trans_lt
      (add_lt_add (by rwa [norm_sub_rev]) a4)
  have hlast : ‖(q.1 - w.1) • (z₂.2.2 - z₁.2.2)‖ ≤ 4 * r₁ ^ 2 * (3 * r₁) :=
    (norm_smul _ _).trans_le (mul_le_mul (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      (by linarith) (norm_nonneg _) (by positivity))
  refine mem_cyl.2 ⟨by simp only [enlarge]; nlinarith, by simp only [enlarge]; linarith, ?_,
    (norm_sub_le_norm_sub_add_norm_sub _ z₂.2.2 _).trans_lt (by simp only [enlarge]; linarith)⟩
  -- the decomposition along the intersection point
  rw [show q.2.1 - (enlarge z₁ r₁).2.1 - (q.1 - (enlarge z₁ r₁).1) • (enlarge z₁ r₁).2.2 =
      (q.2.1 - z₂.2.1 - (q.1 - z₂.1) • z₂.2.2) - (w.2.1 - z₂.2.1 - (w.1 - z₂.1) • z₂.2.2) +
        (w.2.1 - z₁.2.1 - (w.1 - z₁.1) • z₁.2.2) + (q.1 - w.1) • (z₂.2.2 - z₁.2.2) by
    simp only [enlarge]; module]
  refine norm_add₃_le.trans_lt ?_
  linarith [norm_sub_le (q.2.1 - z₂.2.1 - (q.1 - z₂.1) • z₂.2.2)
    (w.2.1 - z₂.2.1 - (w.1 - z₂.1) • z₂.2.2), mul_pow 5 r₁ 3, pow_pos hr₁ 3]

/-- **Vitali's covering lemma for kinetic cylinders**: from a family of cylinders with bounded radii
one can choose countably many disjoint ones whose enlargements contain all cylinders. -/
theorem exists_disjoint_cyl_covering {ι : Type*} (c : ι → Phase d) (r : ι → ℝ) {t : Set ι} {ϱ : ℝ}
    (h0 : ∀ a ∈ t, 0 < r a) (hϱ : ∀ a ∈ t, r a ≤ ϱ) :
    ∃ u ⊆ t, u.Countable ∧ (u.PairwiseDisjoint fun a ↦ cyl (c a) (r a)) ∧
      ∀ a ∈ t, ∃ b ∈ u, cyl (c a) (r a) ⊆ cyl (enlarge (c b) (r b)) (5 * r b) := by
  obtain ⟨u, hut, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a ↦ cyl (c a) (r a)) t r 2 one_lt_two (fun a ha ↦ (h0 a ha).le) ϱ hϱ
    (fun a ha ↦ ⟨c a, self_mem_cyl _ (h0 a ha)⟩)
  refine ⟨u, hut, ?_, hdisj, fun a ha ↦ ?_⟩
  · exact countable_coe_iff.1 <| countable_univ_iff.1 <|
      (Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume)
        (As := fun i : u ↦ cyl (c i) (r i)) (fun i ↦ measurableSet_cyl _ _)
        fun i j hij ↦ hdisj i.2 j.2 (Subtype.coe_injective.ne hij)).mono
          fun i _ ↦ volume_cyl_pos _ (h0 _ (hut i.2))
  · obtain ⟨b, hbu, hne, hle⟩ := hcover a ha
    exact ⟨b, hbu, cyl_subset_cyl_enlarge (h0 b (hut hbu)) (by rwa [inter_comm]) hle⟩

/-- **Covering estimate from a disjoint family**: if the sets `B a` cover `E`, the sets `A a` are
disjoint subsets of `F` and `μ (B a) ≤ c ν (A a)`, then `μ E ≤ c ν F`. -/
theorem measure_le_mul_of_pairwiseDisjoint {X ι : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {u : Set ι} (hu : u.Countable) {A B : ι → Set X} {E F : Set X} {c : ℝ≥0∞}
    (hA : ∀ a ∈ u, MeasurableSet (A a)) (hd : u.PairwiseDisjoint A)
    (hE : ∀ᵐ x ∂μ, x ∈ E → ∃ a ∈ u, x ∈ B a) (hF : ∀ a ∈ u, A a ≤ᵐ[ν] F)
    (h : ∀ a ∈ u, μ (B a) ≤ c * ν (A a)) : μ E ≤ c * ν F := by
  calc μ E ≤ ∑' a : u, μ (B a) := 
        (measure_mono_ae (hE.mono fun x h hx ↦ mem_iUnion₂.2 (by simpa using h hx))).trans
          (measure_biUnion_le _ hu _)
    _ ≤ ∑' a : u, c * ν (A a) := tsum_le_tsum fun a ↦ h a a.2
    _ = c * ν (⋃ a ∈ u, A a) := by rw [ENNReal.tsum_mul_left, measure_biUnion hu hd hA]
    _ ≤ c * ν F := by
        gcongr 1
        refine measure_mono_ae (((ae_ball_iff hu).2 hF).mono fun x h hx ↦ ?_)
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
        exact h a ha hxa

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

/-- Cylinders with `κ |Q_r| ≤ m < ∞` have bounded radii. -/
theorem exists_radius_bound_of_volume_le {κ m : ℝ≥0∞} (hκ : κ ≠ 0) (hm : m ≠ ⊤) :
    ∃ R : ℝ, ∀ (z₀ : Phase d) r, 0 < r → κ * volume (cyl z₀ r) ≤ m → r ≤ R := by
  set c := volume (cyl (0 : Phase d) 1)
  have hcκ : κ * c ≠ 0 := mul_ne_zero hκ (kinetic d).measure_cyl_pos.ne'
  refine ⟨max 1 (m / (κ * c)).toReal, fun z₀ r hr h ↦ ?_⟩
  rcases le_total r 1 with hr1 | hr1
  · exact hr1.trans (le_max_left _ _)
  refine le_max_of_le_right ((ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hm hcκ)).1
    ((ENNReal.le_div_iff_mul_le (.inl hcκ) (.inr hm)).2 ?_))
  calc ENNReal.ofReal r * (κ * c) ≤ ENNReal.ofReal (r ^ (4 * (d : ℝ) + 2)) * (κ * c) := by
        gcongr
        exact Real.self_le_rpow_of_one_le hr1 (by linarith [d.cast_nonneg (α := ℝ)])
    _ = κ * volume (cyl z₀ r) := by rw [volume_cyl z₀ hr, mul_left_comm]
    _ ≤ _ := h

/-- Cylinders with `κ |Q_r| < ∫ |g| < ∞` have bounded radii. -/
theorem exists_radius_bound {g : Phase d → ℝ} {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hg : ∫⁻ y, ‖g y‖ₑ ≠ ⊤) :
    ∃ R : ℝ, ∀ z₀ r, 0 < r → κ * volume (cyl z₀ r) < ∫⁻ y in cyl z₀ r, ‖g y‖ₑ → r ≤ R :=
  (exists_radius_bound_of_volume_le hκ hg).imp fun _ hR z₀ r hr h ↦
    hR z₀ r hr (h.le.trans (setLIntegral_le_lintegral _ _))

/-- **The kinetic maximal inequality** (Imbert, Lemma 4.10.4):
`κ |{M g > κ}| ≤ 5^{4d+2} ∫ |g|` for every `κ`. -/
theorem mul_volume_lt_maximalFunction_le (g : Phase d → ℝ) (κ : ℝ≥0∞) :
    κ * volume {z | κ < maximalFunction g z} ≤ 5 ^ (4 * d + 2) * ∫⁻ z, ‖g z‖ₑ := by
  -- trivial cases
  rcases eq_or_ne κ 0 with rfl | hκ0
  · simp
  rcases eq_or_ne (∫⁻ z, ‖g z‖ₑ) ⊤ with hg | hg
  · rw [hg, ENNReal.mul_top (by positivity)]
    exact le_top
  -- the good cylinders, indexed by (centre, radius)
  set t : Set (Phase d × ℝ) :=
    {a | 0 < a.2 ∧ κ * volume (cyl a.1 a.2) < ∫⁻ y in cyl a.1 a.2, ‖g y‖ₑ}
  obtain ⟨R, hR⟩ := exists_radius_bound hκ0 hg
  obtain ⟨u, hut, hcount, hdisj, hcover⟩ := exists_disjoint_cyl_covering (fun a ↦ a.1) (fun a ↦ a.2)
    (t := t) (fun a ha ↦ ha.1) fun a ha ↦ hR a.1 a.2 ha.1 ha.2
  -- the enlarged chosen cylinders cover the superlevel set
  have hsub : {z | κ < maximalFunction g z} ⊆ ⋃ b ∈ u, cyl (enlarge b.1 b.2) (5 * b.2) := by
    intro z hz
    obtain ⟨z₀, r, hr, hzQ, hQ⟩ := exists_cyl_of_lt_maximalFunction hz
    obtain ⟨b, hbu, hb⟩ := hcover (z₀, r) ⟨hr, hQ⟩
    exact mem_biUnion hbu (hb hzQ)
  calc κ * volume {z | κ < maximalFunction g z}
      ≤ κ * ∑' b : u, volume (cyl (enlarge b.1.1 b.1.2) (5 * b.1.2)) := by
        gcongr; exact (measure_mono hsub).trans (measure_biUnion_le _ hcount _)
    _ = 5 ^ (4 * d + 2) * ∑' b : u, κ * volume (cyl b.1.1 b.1.2) := by
        simp_rw [fun b : u ↦ volume_cyl_enlarge b.1.1 (hut b.2).1, ENNReal.tsum_mul_left,
          mul_left_comm κ]
    _ ≤ 5 ^ (4 * d + 2) * ∑' b : u, ∫⁻ y in cyl b.1.1 b.1.2, ‖g y‖ₑ := by
        gcongr with b; exact (hut b.2).2.le
    _ ≤ 5 ^ (4 * d + 2) * ∫⁻ z, ‖g z‖ₑ := by
        gcongr
        exact (lintegral_biUnion hcount (fun _ _ ↦ measurableSet_cyl _ _) hdisj _).symm.trans_le
          (setLIntegral_le_lintegral _ _)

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

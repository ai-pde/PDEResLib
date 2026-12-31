import PDEResLib.EllipticRegularity.Elliptic.SobolevRegularity.GradientIntegrability
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.ParabolicSpace

/-!
# The space-time up to a final time as a doubling space

The set `{t ≤ t₀}` of the space-time with the parabolic distance and with the Lebesgue measure is a
doubling metric measure space. The ball of radius `r` around a point `(t₀, x)` at the final time is
the backward cylinder `Q_r(t₀, x)`, and every ball of radius `r` is comparable with a backward
cylinder. The arguments with coverings by balls therefore give estimates on backward cylinders up to
the final time.

## Main definitions

* `PastSpace E t₀`: the space-time up to the time `t₀` with the parabolic distance.
* `pastMeasure t₀`: the Lebesgue measure on it.
* `pastBall t₀ z r`: the closed ball as a subset of `ℝ × E`.
* `pastVertex t₀ z r`: the vertex of a backward cylinder of a comparable size.

## Main results

* `isDoublingWith_pastMeasure`: the measure is doubling.
* `map_restrict_pastMeasure`: integrals over subsets as integrals over subsets of `ℝ × E`.
* `pastBall_subset_cylinder`, `cylinder_subset_pastBall`: the comparison with backward cylinders.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E]

/-- The measurable sets of the space-time with the parabolic distance. -/
instance [MeasurableSpace E] : MeasurableSpace (ParabolicSpace E) :=
  inferInstanceAs (MeasurableSpace (ℝ × E))

/-- The measurable sets are the Borel sets. -/
instance [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    @BorelSpace (ParabolicSpace E) UniformSpace.toTopologicalSpace _ :=
  inferInstanceAs (BorelSpace (ℝ × E))

/-- The space-time is second countable. -/
instance [SecondCountableTopology E] :
    @SecondCountableTopology (ParabolicSpace E) UniformSpace.toTopologicalSpace :=
  inferInstanceAs (SecondCountableTopology (ℝ × E))

/-- The **space-time up to the time `t₀`** with the parabolic distance. -/
abbrev PastSpace (E : Type*) (t₀ : ℝ) : Type _ := {y : ParabolicSpace E // (y : ℝ × E).1 ≤ t₀}

/-- The points of the space-time up to the time `t₀` as points of `ℝ × E`. -/
def pastVal (t₀ : ℝ) (y : PastSpace E t₀) : ℝ × E := y.1

omit [NormedAddCommGroup E] in
/-- The points of the past are before the final time. -/
theorem pastVal_fst_le {t₀ : ℝ} (y : PastSpace E t₀) : (pastVal t₀ y).1 ≤ t₀ := y.2

omit [NormedAddCommGroup E] in
/-- The inclusion is a measurable embedding. -/
theorem measurableEmbedding_pastVal [MeasurableSpace E] (t₀ : ℝ) :
    MeasurableEmbedding (pastVal (E := E) t₀) :=
  MeasurableEmbedding.subtypeVal (measurableSet_le measurable_fst measurable_const :
    MeasurableSet {y : ℝ × E | y.1 ≤ t₀})

/-- The closed ball of radius `r` around `z` in the past of `t₀`, as a subset of `ℝ × E`. -/
def pastBall (t₀ : ℝ) (z : ℝ × E) (r : ℝ) : Set (ℝ × E) :=
  Icc (z.1 - r ^ 2) (min (z.1 + r ^ 2) t₀) ×ˢ closedBall z.2 r

/-- The closed balls of the past. -/
theorem image_pastVal_closedBall {t₀ r : ℝ} (z : PastSpace E t₀) (hr : 0 ≤ r) :
    pastVal t₀ '' closedBall z r = pastBall t₀ (pastVal t₀ z) r := by
  have key : ∀ y : PastSpace E t₀,
      y ∈ closedBall z r ↔ pastVal t₀ y ∈ pastBall t₀ (pastVal t₀ z) r := fun y ↦ by
    change parabolicDist (pastVal t₀ y) (pastVal t₀ z) ≤ r ↔ _
    rw [parabolicDist, max_le_iff, Real.sqrt_le_left hr, abs_le, pastBall, mem_prod, mem_Icc,
      le_min_iff, mem_closedBall]
    refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2],
      pastVal_fst_le y⟩, fun h ↦ ⟨by linarith [h.1], by linarith [h.2.1]⟩⟩
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (key y).1 hy
  · intro hw
    exact ⟨⟨w, hw.1.2.trans (min_le_right _ _)⟩, (key _).2 hw, rfl⟩

/-- Backward cylinders are contained in the open balls around their vertices. -/
theorem cylinder_subset_image_ball (z : ℝ × E) {r : ℝ} (hr : 0 < r) :
    cylinder z r ⊆ pastVal z.1 '' ball (⟨z, le_rfl⟩ : PastSpace E z.1) r := by
  rintro y ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨y, h2⟩, ?_, rfl⟩
  change parabolicDist y z < r
  rw [parabolicDist, max_lt_iff, Real.sqrt_lt' hr, abs_lt]
  exact ⟨⟨by linarith, by nlinarith⟩, h3⟩

/-- The vertex `(min (t + r²) t₀, x)` of the backward cylinders which are comparable with the ball
of radius `r` around `z = (t, x)`. -/
def pastVertex (t₀ : ℝ) (z : ℝ × E) (r : ℝ) : ℝ × E := (min (z.1 + r ^ 2) t₀, z.2)

omit [NormedAddCommGroup E] in
/-- The time of the vertex is between the time of the center and the final time. -/
theorem pastVertex_fst_mem {t₀ : ℝ} {z : ℝ × E} (hz : z.1 ≤ t₀) (r : ℝ) :
    (pastVertex t₀ z r).1 ∈ Icc z.1 (min (z.1 + r ^ 2) t₀) :=
  ⟨le_min (by nlinarith [sq_nonneg r]) hz, le_rfl⟩

/-- A ball is contained in a backward cylinder of a comparable size. -/
theorem pastBall_subset_cylinder {t₀ : ℝ} (z : ℝ × E) {r ρ : ℝ} (hr : 0 < r)
    (hρ : 3 / 2 * r ≤ ρ) : pastBall t₀ z r ⊆ cylinder (pastVertex t₀ z r) ρ := by
  rintro y ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, h2⟩, closedBall_subset_ball (by linarith) h3⟩
  have h4 : (pastVertex t₀ z r).1 ≤ z.1 + r ^ 2 := min_le_left _ _
  nlinarith

/-- A ball contains backward cylinders of the same size. -/
theorem cylinder_subset_pastBall {t₀ : ℝ} {z : ℝ × E} (hz : z.1 ≤ t₀) {r ρ : ℝ} (hr : 0 ≤ r)
    (hrρ : r ≤ ρ) : cylinder (pastVertex t₀ z r) ρ ⊆ pastBall t₀ z ρ := by
  rintro y ⟨⟨h1, h2⟩, h3⟩
  have h4 := pastVertex_fst_mem hz r
  exact ⟨⟨by linarith [h4.1], h2.trans (min_le_min_right _ (by gcongr))⟩, ball_subset_closedBall h3⟩


variable {d : ℕ+}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The Lebesgue measure on the space-time up to the time `t₀`. -/
def pastMeasure (d : ℕ+) (t₀ : ℝ) : Measure (PastSpace (𝔼 d) t₀) :=
  (volume : Measure (ℝ × 𝔼 d)).comap (pastVal t₀)

/-- The measure on a subset of the past is the Lebesgue measure on its image. -/
theorem map_restrict_pastMeasure (t₀ : ℝ) (s : Set (PastSpace (𝔼 d) t₀)) :
    ((pastMeasure d t₀).restrict s).map (pastVal t₀) = volume.restrict (pastVal t₀ '' s) := by
  have h := measurableEmbedding_pastVal (E := 𝔼 d) t₀
  have h1 := h.restrict_map (pastMeasure d t₀) (pastVal t₀ '' s)
  rw [h.injective.preimage_image, pastMeasure, h.map_comap,
    Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h1
  exact h1.symm

/-- The measure of a subset of the past. -/
theorem pastMeasure_apply (t₀ : ℝ) (s : Set (PastSpace (𝔼 d) t₀)) :
    pastMeasure d t₀ s = volume (pastVal t₀ '' s) :=
  (measurableEmbedding_pastVal t₀).comap_apply _ _

/-- Integrals over a subset of the past. -/
theorem setLIntegral_pastMeasure (t₀ : ℝ) (s : Set (PastSpace (𝔼 d) t₀)) (f : ℝ × (𝔼 d) → ℝ≥0∞) :
    ∫⁻ y in s, f (pastVal t₀ y) ∂pastMeasure d t₀ = ∫⁻ y in pastVal t₀ '' s, f y := by
  rw [← map_restrict_pastMeasure, (measurableEmbedding_pastVal t₀).lintegral_map]

/-- Properties of almost all points of a subset of the past. -/
theorem ae_restrict_pastMeasure_iff {t₀ : ℝ} {s : Set (PastSpace (𝔼 d) t₀)}
    {p : ℝ × (𝔼 d) → Prop} : (∀ᵐ y ∂(pastMeasure d t₀).restrict s, p (pastVal t₀ y)) ↔
      ∀ᵐ y ∂volume.restrict (pastVal t₀ '' s), p y := by
  rw [← map_restrict_pastMeasure, (measurableEmbedding_pastVal t₀).ae_map_iff]

/-- Measurability on a subset of the past. -/
theorem aemeasurable_pastMeasure_iff {t₀ : ℝ} {s : Set (PastSpace (𝔼 d) t₀)}
    {f : ℝ × (𝔼 d) → ℝ≥0∞} :
    AEMeasurable (fun y ↦ f (pastVal t₀ y)) ((pastMeasure d t₀).restrict s) ↔
      AEMeasurable f (volume.restrict (pastVal t₀ '' s)) := by
  rw [← map_restrict_pastMeasure, (measurableEmbedding_pastVal t₀).aemeasurable_map_iff]
  rfl

/-- Norms on a subset of the past. -/
theorem eLpNorm_restrict_pastMeasure {G : Type*} [NormedAddCommGroup G] {t₀ : ℝ}
    (s : Set (PastSpace (𝔼 d) t₀)) (q : ℝ≥0∞) {g : ℝ × (𝔼 d) → G} :
    eLpNorm (fun y ↦ g (pastVal t₀ y)) q ((pastMeasure d t₀).restrict s) =
      eLpNorm g q (volume.restrict (pastVal t₀ '' s)) := by
  rw [← map_restrict_pastMeasure]
  exact ((measurableEmbedding_pastVal t₀).eLpNorm_map_measure).symm

/-- The Lebesgue measure of a ball of the past. -/
theorem volume_pastBall (t₀ : ℝ) (z : ℝ × 𝔼 d) (r : ℝ) :
    volume (pastBall t₀ z r) =
      ENNReal.ofReal (min (z.1 + r ^ 2) t₀ - (z.1 - r ^ 2)) * volume (closedBall z.2 r) := by
  rw [pastBall, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]

/-- The Lebesgue measure of a ball of the past is comparable with `r² |B_r|`. -/
theorem volume_pastBall_mem {t₀ : ℝ} {z : ℝ × 𝔼 d} (hz : z.1 ≤ t₀) (r : ℝ) :
    ENNReal.ofReal (r ^ 2) * volume (closedBall z.2 r) ≤ volume (pastBall t₀ z r) ∧
      volume (pastBall t₀ z r) ≤ 2 * (ENNReal.ofReal (r ^ 2) * volume (closedBall z.2 r)) := by
  have h1 := pastVertex_fst_mem hz r
  have h2 : (pastVertex t₀ z r).1 ≤ z.1 + r ^ 2 := min_le_left _ _
  have h3 : ENNReal.ofReal (2 * r ^ 2) = 2 * ENNReal.ofReal (r ^ 2) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [volume_pastBall, ← mul_assoc, ← h3]
  change _ ≤ ENNReal.ofReal ((pastVertex t₀ z r).1 - _) * _ ∧
    ENNReal.ofReal ((pastVertex t₀ z r).1 - _) * _ ≤ _
  constructor <;> gcongr <;> linarith [h1.1]

/-- **The past is a doubling space.** -/
theorem isDoublingWith_pastMeasure (d : ℕ+) (t₀ : ℝ) :
    IsDoublingWith (pastMeasure d t₀) (2 ^ ((d : ℕ) + 3)) where
  pos z r hr := by
    rw [pastMeasure_apply, image_pastVal_closedBall z hr.le]
    refine ((ENNReal.mul_pos ?_ ?_).trans_le (volume_pastBall_mem (pastVal_fst_le z) r).1).ne'
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    · exact (measure_closedBall_pos volume _ hr).ne'
  ne_top z r := by
    rcases lt_or_ge r 0 with hr | hr
    · rw [closedBall_eq_empty.2 hr, measure_empty]
      exact ENNReal.zero_ne_top
    rw [pastMeasure_apply, image_pastVal_closedBall z hr, volume_pastBall]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  two_mul_le z r hr := by
    rw [pastMeasure_apply, pastMeasure_apply, image_pastVal_closedBall z hr.le,
      image_pastVal_closedBall z (by positivity)]
    have hz := pastVal_fst_le z
    refine (volume_pastBall_mem hz (2 * r)).2.trans
      ((le_of_eq ?_).trans (mul_le_mul' le_rfl (volume_pastBall_mem hz r).1))
    rw [Measure.addHaar_closedBall_mul volume _ zero_le_two hr.le,
      Measure.addHaar_closedBall_center volume (pastVal t₀ z).2 r, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    push_cast
    ring

/-- The balls around a point at the final time are backward cylinders, up to a null set. -/
theorem restrict_pastBall_self (z : ℝ × 𝔼 d) (r : ℝ) :
    volume.restrict (pastBall z.1 z r) = volume.restrict (cylinder z r) := by
  rw [pastBall, cylinder, min_eq_right (by nlinarith [sq_nonneg r]), Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict, volume_restrict_closedBall_eq,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm]

/-- If a ball of the past is contained in a ball around a point at the final time, then the
comparable backward cylinder satisfies the corresponding inequalities. -/
theorem bounds_of_pastBall_subset {z Z : ℝ × 𝔼 d} (hz : z.1 ≤ Z.1) {r R : ℝ} (hr : 0 < r)
    (h : pastBall Z.1 z r ⊆ pastBall Z.1 Z R) (ρ : ℝ) :
    Z.1 - R ^ 2 ≤ (pastVertex Z.1 z ρ).1 - r ^ 2 ∧ (pastVertex Z.1 z ρ).1 ≤ Z.1 ∧
      ball z.2 r ⊆ ball Z.2 R ∧ r ≤ R := by
  have hv := pastVertex_fst_mem hz ρ
  have h0 : ∀ y ∈ closedBall z.2 r, ((z.1 - r ^ 2, y) : ℝ × 𝔼 d) ∈ pastBall Z.1 Z R := fun y hy ↦
    h ⟨⟨le_rfl, le_min (by nlinarith) (by nlinarith)⟩, hy⟩
  have h1 := (h0 z.2 (mem_closedBall_self hr.le)).1.1
  have h2 : closedBall z.2 r ⊆ closedBall Z.2 R := fun y hy ↦ (h0 y hy).2
  have hrR : r ≤ R := radius_le_of_closedBall_subset hr h2
  refine ⟨by linarith [hv.1], hv.2.trans (min_le_right _ _), ?_, hrR⟩
  have h3 := interior_mono h2
  rwa [interior_closedBall _ hr.ne', interior_closedBall _ (hr.trans_le hrR).ne'] at h3

end EllipticRegularity.Parabolic

import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The normalized measure on a cylinder

On a cylinder geometry, `G.avgMeasure z r` is the measure `μ` restricted to `Q_r(z)` and divided by
`μ(Q_r(z))`. Then `eLpNorm f s (G.avgMeasure z r)` is the average `(⨍_{Q_r(z)} |f|^s)^{1/s}`, and
for `s = ∞` it is the essential supremum over the cylinder.

## Main definitions

* `CylinderGeometry.avgMeasure`: the normalized measure on `Q_r(z)`.

## Main results

* `CylinderGeometry.measurePreserving_map`: the scaling map `T_{z,r}` carries the normalized measure
  of `Q_ρ(o)` to that of `Q_{rρ}(z)`, so averages are scale invariant.
* `CylinderGeometry.eLpNorm_avgMeasure_le_of_subset`: an average over `Q_ρ(z')` is at most
  `(r/ρ)^𝒬` times the average over a larger cylinder `Q_r(z)` which contains it.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace CylinderGeometry

variable (G : CylinderGeometry X μ)

/-- The **normalized measure** on the cylinder `Q_r(z)`. -/
def avgMeasure (z : X) (r : ℝ) : Measure X := (μ (G.cyl z r))⁻¹ • μ.restrict (G.cyl z r)

variable {G}

/-- The preimage of `Q_{rρ}(z)` under the scaling map `T_{z,r}` is `Q_ρ(o)`. -/
theorem preimage_map_cyl (z : X) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    G.map z r ⁻¹' G.cyl z (r * ρ) = G.cyl G.origin ρ := by
  rw [← G.map_cyl z r ρ hr hρ, (G.measurableEmbedding_map z r hr).injective.preimage_image]

/-- The measure of a cylinder under scaling. -/
theorem measure_cyl_origin (z : X) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    μ (G.cyl G.origin ρ) = ENNReal.ofReal (r ^ (-G.dim)) * μ (G.cyl z (r * ρ)) := by
  rw [← preimage_map_cyl z hr hρ, ← (G.measurableEmbedding_map z r hr).map_apply,
    G.map_measure z r hr, smul_apply, smul_eq_mul]

/-- `μ(Q_r(z)) = r^𝒬 μ(Q_1(o))`. -/
theorem measure_cyl (z : X) {r : ℝ} (hr : 0 < r) :
    μ (G.cyl z r) = ENNReal.ofReal (r ^ G.dim) * μ (G.cyl G.origin 1) := by
  rw [measure_cyl_origin z hr one_pos, mul_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Two cylinders with radii `r` and `R`: `μ(Q_R(z)) = (R/r)^𝒬 μ(Q_r(z'))`. -/
theorem measure_cyl_eq_mul (z z' : X) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    μ (G.cyl z R) = ENNReal.ofReal ((R / r) ^ G.dim) * μ (G.cyl z' r) := by
  rw [measure_cyl z hR, measure_cyl z' hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) hr.le, div_mul_cancel₀ _ hr.ne']

/-- Every cylinder of positive radius has positive measure. -/
theorem measure_cyl_ne_zero (z : X) {r : ℝ} (hr : 0 < r) : μ (G.cyl z r) ≠ 0 := by
  rw [measure_cyl z hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne' G.measure_cyl_pos.ne'

/-- Every cylinder of positive radius has finite measure. -/
theorem measure_cyl_ne_top (z : X) {r : ℝ} (hr : 0 < r) : μ (G.cyl z r) ≠ ∞ := by
  rw [measure_cyl z hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.measure_cyl_lt_top.ne

/-- The normalized measure has total mass one. -/
theorem isProbabilityMeasure_avgMeasure (z : X) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (G.avgMeasure z r) :=
  ⟨by rw [avgMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (measure_cyl_ne_zero z hr) (measure_cyl_ne_top z hr)]⟩

/-- The normalized measure and the restricted measure have the same null sets. -/
theorem ae_avgMeasure_iff (z : X) {r : ℝ} (hr : 0 < r) {q : X → Prop} :
    (∀ᵐ x ∂G.avgMeasure z r, q x) ↔ ∀ᵐ x ∂μ.restrict (G.cyl z r), q x := by
  rw [avgMeasure, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.2 (measure_cyl_ne_top z hr))]

/-- **Scale invariance:** `T_{z,r}` carries the normalized measure of `Q_ρ(o)` to that of
`Q_{rρ}(z)`. -/
theorem measurePreserving_map (z : X) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    MeasurePreserving (G.map z r) (G.avgMeasure G.origin ρ) (G.avgMeasure z (r * ρ)) := by
  have hT := G.measurableEmbedding_map z r hr
  refine ⟨hT.measurable, ?_⟩
  have hc : ENNReal.ofReal (r ^ (-G.dim)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
  rw [avgMeasure, avgMeasure, Measure.map_smul, ← preimage_map_cyl z hr hρ, ← hT.restrict_map,
    G.map_measure z r hr, Measure.restrict_smul, smul_smul, preimage_map_cyl z hr hρ,
    measure_cyl_origin z hr hρ, ENNReal.mul_inv (.inl hc) (.inl ENNReal.ofReal_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]
  exact hT.measurable.aemeasurable

/-- Averages are scale invariant. -/
theorem eLpNorm_comp_map {F : Type*} [NormedAddCommGroup F] (s : ℝ≥0∞) (z : X) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (f : X → F) :
    eLpNorm (f ∘ G.map z r) s (G.avgMeasure G.origin ρ) =
      eLpNorm f s (G.avgMeasure z (r * ρ)) := by
  rw [← (measurePreserving_map z hr hρ).map_eq,
    (G.measurableEmbedding_map z r hr).eLpNorm_map_measure]

/-- Two cylinders with radii `r` and `R`: `μ(Q_r(z'))⁻¹ = (R/r)^𝒬 μ(Q_R(z))⁻¹`. -/
theorem inv_measure_cyl_eq_mul (z z' : X) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (μ (G.cyl z' r))⁻¹ = ENNReal.ofReal ((R / r) ^ G.dim) * (μ (G.cyl z R))⁻¹ := by
  have h : ENNReal.ofReal ((R / r) ^ G.dim) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [measure_cyl_eq_mul z z' hr hR, ENNReal.mul_inv (Or.inl h) (Or.inl ENNReal.ofReal_ne_top),
    ← mul_assoc, ENNReal.mul_inv_cancel h ENNReal.ofReal_ne_top, one_mul]

/-- If `Q_ρ(z') ⊆ Q_r(z)`, then the normalized measure of `Q_ρ(z')` is at most `(r/ρ)^𝒬` times that
of `Q_r(z)`. -/
theorem avgMeasure_le_of_subset {z z' : X} {r ρ : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (h : G.cyl z' ρ ⊆ G.cyl z r) :
    G.avgMeasure z' ρ ≤ ENNReal.ofReal ((r / ρ) ^ G.dim) • G.avgMeasure z r := by
  rw [avgMeasure, avgMeasure, smul_smul, ← inv_measure_cyl_eq_mul z z' hρ hr]
  gcongr

omit [MeasurableSpace X] in
/-- Multiplying the measure by `K ≥ 1` multiplies the norm in `L^s`, `s ≥ 1`, by at most `K`. -/
theorem eLpNorm_smul_measure_le_mul {F : Type*} [NormedAddCommGroup F] {s : ℝ≥0∞} (hs : 1 ≤ s)
    {K : ℝ≥0∞} (hK : 1 ≤ K) {_ : MeasurableSpace X} (f : X → F) (ν : Measure X) :
    eLpNorm f s (K • ν) ≤ K * eLpNorm f s ν := by
  rw [eLpNorm_smul_measure_of_ne_zero (zero_lt_one.trans_le hK).ne', smul_eq_mul]
  gcongr
  calc K ^ (1 / s).toReal ≤ K ^ (1 : ℝ) := by
        refine ENNReal.rpow_le_rpow_of_exponent_le hK ?_
        rw [one_div]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.2 hs)
    _ = _ := ENNReal.rpow_one _

/-- The version of `eLpNorm_avgMeasure_le_of_subset` for averages over the intersection with a
set. -/
theorem eLpNorm_restrict_avgMeasure_le_of_subset {F : Type*} [NormedAddCommGroup F] {s : ℝ≥0∞}
    (hs : 1 ≤ s) {z z' : X} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (h : G.cyl z' ρ ⊆ G.cyl z r)
    (Ω : Set X) (f : X → F) :
    eLpNorm f s ((G.avgMeasure z' ρ).restrict Ω) ≤
      ENNReal.ofReal ((r / ρ) ^ G.dim) * eLpNorm f s ((G.avgMeasure z r).restrict Ω) := by
  have h1 : 1 ≤ ENNReal.ofReal ((r / ρ) ^ G.dim) := by
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow ((one_le_div hρ).2 hρr) G.dim_nonneg
  refine (eLpNorm_mono_measure f ((Measure.restrict_mono Subset.rfl
    (avgMeasure_le_of_subset hρ (hρ.trans_le hρr) h)).trans_eq (Measure.restrict_smul _ _ _))).trans
    (eLpNorm_smul_measure_le_mul hs h1 f _)

/-- If `Q_ρ(z') ⊆ Q_r(z)` and `ρ ≤ r`, then an average over `Q_ρ(z')` is at most `(r/ρ)^𝒬` times the
average over `Q_r(z)`, for every exponent `s ≥ 1`. -/
theorem eLpNorm_avgMeasure_le_of_subset {F : Type*} [NormedAddCommGroup F] {s : ℝ≥0∞} (hs : 1 ≤ s)
    {z z' : X} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (h : G.cyl z' ρ ⊆ G.cyl z r) (f : X → F) :
    eLpNorm f s (G.avgMeasure z' ρ) ≤
      ENNReal.ofReal ((r / ρ) ^ G.dim) * eLpNorm f s (G.avgMeasure z r) := by
  simpa using eLpNorm_restrict_avgMeasure_le_of_subset hs hρ hρr h univ f

/-- An average over a smaller concentric cylinder is at most `(r/ρ)^𝒬` times the average over the
larger one, for every exponent `s ≥ 1`. -/
theorem eLpNorm_avgMeasure_le {F : Type*} [NormedAddCommGroup F] {s : ℝ≥0∞} (hs : 1 ≤ s) (z : X)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (f : X → F) :
    eLpNorm f s (G.avgMeasure z ρ) ≤
      ENNReal.ofReal ((r / ρ) ^ G.dim) * eLpNorm f s (G.avgMeasure z r) :=
  eLpNorm_avgMeasure_le_of_subset hs hρ hρr (G.cyl_mono z hρr) f

end CylinderGeometry

end EllipticRegularity

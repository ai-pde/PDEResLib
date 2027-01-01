import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
import PDEResLib.EllipticRegularity.Elliptic.Schauder.PointwiseQuadratic
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# From affine approximation to `C^{1,α}`

Suppose that at every point `z` of a set `S` the function `u` is approximated on the balls `B_r(z)`,
`r ≤ ρ`, by the affine function `c(z) + ℓ(z)(y − z)` with an averaged error `M (r/ρ)^{1+α}`. Then
`c` is a representative of `u` on `S`, its derivative is `ℓ`, and `ℓ` is Hölder continuous with
exponent `α`.

The averages may be taken over `B_r(z) ∩ Ω` for a domain `Ω` which contains, for every `z ∈ S` and
`r ≤ ρ`, a ball of radius `η r` inside `B_r(z)`.

## Main definitions

* `HasInteriorBalls η ρ Ω S`: the condition on the domain.
* `IsAffineApproxWithin`, `IsAffineApprox`: the approximation by affine functions.

## Main results

* `exists_affine_compare_within`, `exists_contDiffOn_of_affine_approx_within`,
  `ae_eq_of_affine_approx_within`: the versions of the following results for a domain.
* `exists_affine_compare`: the comparison of the affine functions at two points of `S`.
* `hasFDerivAt_of_affine_compare`: `ℓ(z)` is the derivative of `c` at the interior points of `S`.
* `exists_contDiffOn_of_affine_approx`: `c` is of class `C^1`, with bounds of its derivative.
* `exists_representative_of_affine_approx_within`: the two previous results at a scale `R`.
* `ae_eq_of_affine_approx`: `u = c` almost everywhere on `S`.

## References

* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa, 1964.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- `HasInteriorBalls η ρ Ω S`: for every `z ∈ S` and `r ≤ ρ` the set `B_r(z) ∩ Ω` contains a ball
of radius `η r`. -/
def HasInteriorBalls {X : Type*} [PseudoMetricSpace X] (η ρ : ℝ) (Ω S : Set X) : Prop :=
  ∀ z ∈ S, ∀ r, 0 < r → r ≤ ρ → ∃ m, ball m (η * r) ⊆ ball z r ∩ Ω

/-- `IsAffineApproxWithin s α ρ M Ω S u c ℓ`: at every `z ∈ S` and every scale `r ≤ ρ`, the
`s`-average of `u − c(z) − ℓ(z)(y − z)` over `B_r(z) ∩ Ω` is at most `M (r/ρ)^{1+α}`. -/
def IsAffineApproxWithin (s : ℝ≥0∞) (α ρ M : ℝ) (Ω S : Set (EuclideanSpace ℝ (Fin d)))
    (u c : EuclideanSpace ℝ (Fin d) → ℝ)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : Prop :=
  ∀ z ∈ S, ∀ r, 0 < r → r ≤ ρ →
    eLpNorm (fun y ↦ u y - (c z + l z (y - z))) s
      (((euclidean d).avgMeasure z r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (1 + α))

/-- `IsAffineApprox s α ρ M S u c ℓ`: at every `z ∈ S` and every scale `r ≤ ρ`, the `s`-average of
`u − c(z) − ℓ(z)(y − z)` over `B_r(z)` is at most `M (r/ρ)^{1+α}`. -/
def IsAffineApprox (s : ℝ≥0∞) (α ρ M : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (u c : EuclideanSpace ℝ (Fin d) → ℝ)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : Prop :=
  ∀ z ∈ S, ∀ r, 0 < r → r ≤ ρ →
    eLpNorm (fun y ↦ u y - (c z + l z (y - z))) s
      ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (M * (r / ρ) ^ (1 + α))

/-- The approximation on full balls gives the approximation on a domain. -/
theorem IsAffineApprox.within {s : ℝ≥0∞} {α ρ M : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {u c : EuclideanSpace ℝ (Fin d) → ℝ}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h : IsAffineApprox s α ρ M S u c l) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsAffineApproxWithin s α ρ M Ω S u c l := fun z hz r hr hrρ ↦
  (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h z hz r hr hrρ)

/-- The whole space satisfies the condition on the domain. -/
theorem hasInteriorBalls_univ {X : Type*} [PseudoMetricSpace X] (ρ : ℝ) (S : Set X) :
    HasInteriorBalls 1 ρ univ S := fun z _ r _ _ ↦ ⟨z, by rw [one_mul, inter_univ]⟩

/-- The average over `B_r(z)` of an element of an approximation space is bounded by its average over
`B_r(z) ∩ Ω`, if this set contains a ball of radius `η r`. -/
theorem ApproximationSpace.exists_eLpNorm_le_within {s : ℝ≥0∞} (hs : 1 ≤ s) {k : ℝ}
    (P : ApproximationSpace (euclidean d) s k) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (z m : EuclideanSpace ℝ (Fin d))
      (r : ℝ), 0 < r → ball m (η * r) ⊆ ball z r ∩ Ω → ∀ p ∈ P.carrier,
      eLpNorm p s ((euclidean d).avgMeasure z r) ≤
        ENNReal.ofReal K * eLpNorm p s (((euclidean d).avgMeasure z r).restrict Ω) := by
  obtain ⟨C, hC, hgrow⟩ := P.exists_growth_center
  refine ⟨2 ^ (d : ℝ) * (C * (2 / η) ^ k * (1 / η) ^ (d : ℝ)), by positivity,
    fun Ω z m r hr hm p hp ↦ ?_⟩
  have hηr : 0 < η * r := by positivity
  have hηr1 : η * r ≤ r := mul_le_of_le_one_left hr.le hη1
  have hmz : dist z m < r := mem_ball'.1 (hm (mem_ball_self hηr)).1
  have h1 := CylinderGeometry.eLpNorm_avgMeasure_le_of_subset (G := euclidean d) hs hr
    (by linarith : r ≤ 2 * r) (ball_subset_ball' (by linarith) : ball z r ⊆ ball m (2 * r)) p
  have h2 := hgrow p hp m (η * r) (2 * r) hηr (by linarith)
  have h3 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d) hs hηr
    hηr1 (hm.trans inter_subset_left) Ω p
  rw [CylinderGeometry.restrict_avgMeasure_of_subset (G := euclidean d)
    (hm.trans inter_subset_right), ← div_div, div_right_comm, div_self hr.ne'] at h3
  rw [mul_div_mul_right _ _ hr.ne'] at h2
  rw [mul_div_cancel_right₀ _ hr.ne'] at h1
  refine (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rfl

/-- **The coefficients of an affine function** are bounded by its average over `B_r(z) ∩ Ω`. -/
theorem exists_affine_coeff_le_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω S : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ), HasInteriorBalls η ρ Ω S →
      ∀ z ∈ S, ∀ (r c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r → r ≤ ρ →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y ↦ c + l (y - z)) s (((euclidean d).avgMeasure z r).restrict Ω) := by
  obtain ⟨K, hK0, hK⟩ := exists_affine_coeff_le d hs
  obtain ⟨K', hK'0, hK'⟩ := (affineSpace d hs).exists_eLpNorm_le_within hs hη hη1
  refine ⟨K * K', by positivity, fun Ω S ρ hΩ z hz r c l hr hrρ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hΩ z hz r hr hrρ
  rw [ENNReal.ofReal_mul hK0.le, mul_assoc]
  exact (hK z r c l hr).trans
    (mul_le_mul_right (hK' Ω z m r hr hm _ (affine_mem_affineSpace hs c l z)) _)

/-- **Comparison at two points** for averages over a domain. For `z, w ∈ S` with `|z − w| ≤ ρ/2`,
the affine functions at `z` and `w` differ at `w` by at most `C M (|z − w|/ρ)^{1+α}`, and their
slopes by at most `C M ρ⁻¹ (|z − w|/ρ)^α`. -/
theorem exists_affine_compare_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (EuclideanSpace ℝ (Fin d))) (ρ M : ℝ)
      (u c : EuclideanSpace ℝ (Fin d) → ℝ)
      (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M →
      HasInteriorBalls η ρ Ω S → IsAffineApproxWithin s α ρ M Ω S u c l →
      ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ ρ / 2 →
        |c z + l z (w - z) - c w| ≤ C * M * (dist z w / ρ) ^ (1 + α) ∧
        ρ * ‖l z - l w‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨K, hK0, hK⟩ := exists_affine_coeff_le_within d hs hη hη1
  refine ⟨K * (1 + 2 ^ (d : ℝ) * 2 ^ (1 + α)), by positivity,
    fun Ω S ρ M u c l hρ hM hΩ h z hz w hw hzw ↦ ?_⟩
  rcases eq_or_ne z w with rfl | hne
  · simp only [sub_self, map_zero, add_zero, abs_zero, norm_zero, mul_zero]
    constructor <;> positivity
  set r := dist z w with hr
  have hr0 : 0 < r := dist_pos.2 hne
  have hsub : ball w r ⊆ ball z (2 * r) := ball_subset_ball' (by
    rw [dist_comm w z, ← hr]
    linarith)
  have h1 : (fun y ↦ c z + l z (w - z) - c w + (l z - l w) (y - w)) =
      (fun y ↦ c z + l z (y - z)) - fun y ↦ c w + l w (y - w) := by
    ext y
    simp only [Pi.sub_apply, sub_apply, map_sub]
    ring
  have h2 := CylinderGeometry.le_of_two_approximations (G := euclidean d) hs hr0 hρ hsub hK0.le hM
    (h z hz (2 * r) (by positivity) (by linarith)) (h w hw r hr0 (by linarith))
    (h1 ▸ hK Ω S ρ hΩ w hw r (c z + l z (w - z) - c w) (l z - l w) hr0 (by linarith))
  exact ⟨(le_max_left _ _).trans h2,
    mul_le_rpow_of_mul_le_rpow hr0 hρ ((le_max_right _ _).trans h2)⟩

/-- **Comparison at two points.** For `z, w ∈ S` with `|z − w| ≤ ρ/2`, the affine functions at `z`
and `w` differ at `w` by at most `C M (|z − w|/ρ)^{1+α}`, and their slopes by at most
`C M ρ⁻¹ (|z − w|/ρ)^α`. -/
theorem exists_affine_compare (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (ρ M : ℝ)
      (u c : EuclideanSpace ℝ (Fin d) → ℝ)
      (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M →
      IsAffineApprox s α ρ M S u c l → ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ ρ / 2 →
        |c z + l z (w - z) - c w| ≤ C * M * (dist z w / ρ) ^ (1 + α) ∧
        ρ * ‖l z - l w‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨C, hC, h⟩ := exists_affine_compare_within d hs α one_pos le_rfl
  exact ⟨C, hC, fun S ρ M u c l hρ hM hl ↦
    h univ S ρ M u c l hρ hM (hasInteriorBalls_univ ρ S) (hl.within univ)⟩

/-- If the affine functions at two points compare as in `exists_affine_compare`, then `ℓ(z)` is the
derivative of `c` at `z`, for every `z` in the interior of `S`. -/
theorem hasFDerivAt_of_affine_compare {S : Set (EuclideanSpace ℝ (Fin d))} {α ρ K : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin d)} (hz : S ∈ 𝓝 z)
    (h : ∀ w ∈ S, dist z w ≤ ρ / 2 → |c z + l (w - z) - c w| ≤ K * (dist z w / ρ) ^ (1 + α)) :
    HasFDerivAt c l z := by
  refine hasFDerivAt_of_norm_sub_le_rpow (K := K * (1 / ρ) ^ (1 + α)) hα ?_
  filter_upwards [hz, ball_mem_nhds z (half_pos hρ)] with w hw hwz
  rw [mem_ball, dist_comm] at hwz
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg _), one_div_mul_eq_div,
    ← dist_eq_norm w, dist_comm w, Real.norm_eq_abs, abs_sub_comm, sub_sub_eq_add_sub,
    add_comm _ (c z)]
  exact h w hw hwz.le

/-- A Hölder condition at one point with a real exponent gives continuity at this point. -/
theorem continuousWithinAt_of_norm_sub_le {X G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup G]
    {g : X → G} {S : Set X} {x : X} {K α : ℝ} (hα : 0 < α)
    (h : ∀ y ∈ S, ‖g y - g x‖ ≤ K * dist y x ^ α) : ContinuousWithinAt g S x := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_of_mem self_mem_nhdsWithin h) ?_)
  have h1 : Continuous fun y ↦ K * dist y x ^ α :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ ↦ .inr hα.le)
  simpa [hα.ne'] using (h1.tendsto x).mono_left (nhdsWithin_le_nhds (s := S))

/-- A Hölder bound with a real exponent gives continuity. -/
theorem continuousOn_of_norm_sub_le {X G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup G]
    {g : X → G} {S : Set X} {K α : ℝ} (hα : 0 < α)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ K * dist x y ^ α) : ContinuousOn g S := fun x hx ↦
  continuousWithinAt_of_norm_sub_le hα fun y hy ↦ h y hy x hx

/-- A function with the increments of a Hölder continuous function, at the scale `R`, is
continuous. -/
theorem continuousOn_of_norm_sub_le_div {X G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup G]
    {g : X → G} {S : Set X} {K R α : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ K * (dist x y / R) ^ α) : ContinuousOn g S :=
  continuousOn_of_norm_sub_le (K := K / R ^ α) hα fun x hx y hy ↦ (h x hx y hy).trans_eq (by
    rw [Real.div_rpow dist_nonneg hR]
    ring)

/-- **`C^{1,α}` bounds from affine approximation** in a domain. If `u` is approximated by affine
functions `c(z) + ℓ(z)(y − z)` on `B_r(z) ∩ Ω` at every point `z` of an open set `S`, and its
averages over `B_ρ(z) ∩ Ω` are at most `X`, then `c` is of class `C^1` in `S` with the differential
`ℓ`, and `ρ |ℓ|` and the Hölder seminorm of `ℓ` are bounded by `C (X + M)`. -/
theorem exists_contDiffOn_of_affine_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (EuclideanSpace ℝ (Fin d))) (ρ M X : ℝ)
      (u c : EuclideanSpace ℝ (Fin d) → ℝ)
      (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), IsOpen S → 0 < ρ →
      0 ≤ M → 0 ≤ X → HasInteriorBalls η ρ Ω S → IsAffineApproxWithin s α ρ M Ω S u c l →
      (∀ z ∈ S, eLpNorm u s (((euclidean d).avgMeasure z ρ).restrict Ω) ≤ ENNReal.ofReal X) →
      ContDiffOn ℝ 1 c S ∧ (∀ z ∈ S, fderiv ℝ c z = l z) ∧
        (∀ z ∈ S, ρ * ‖l z‖ ≤ C * (X + M)) ∧
        ∀ x ∈ S, ∀ y ∈ S, ρ * ‖l x - l y‖ ≤ C * (X + M) * (dist x y / ρ) ^ α := by
  obtain ⟨C₁, hC₁, hcompare⟩ := exists_affine_compare_within d hs α hη hη1
  obtain ⟨K, hK, hcoeff⟩ := exists_affine_coeff_le_within d hs hη hη1
  refine ⟨K + (C₁ + 2 * K * 2 ^ α), by positivity, fun Ω S ρ M X u c l hS hρ hM hX hΩ h hu ↦ ?_⟩
  have hcmp := hcompare Ω S ρ M u c l hρ hM hΩ h
  have hderiv : ∀ z ∈ S, HasFDerivAt c (l z) z := fun z hz ↦
    hasFDerivAt_of_affine_compare hα hρ (hS.mem_nhds hz) fun w hw hzw ↦ (hcmp z hz w hw hzw).1
  have hb1 : ∀ z ∈ S, ρ * ‖l z‖ ≤ K * (X + M) := fun z hz ↦ by
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    exact (le_max_right |c z| _).trans (le_mul_add_of_eLpNorm_sub_le hs hK.le hX hM
      (hcoeff Ω S ρ hΩ z hz ρ (c z) (l z) hρ le_rfl) (hu z hz) h3)
  have hb2 : ∀ x ∈ S, ∀ y ∈ S, ρ * ‖l x - l y‖ ≤
      (C₁ + 2 * K * 2 ^ α) * (X + M) * (dist x y / ρ) ^ α := fun x hx y hy ↦ by
    refine (le_mul_rpow_of_near hα.le hρ one_half_pos (by positivity : 0 ≤ C₁ * (X + M))
      (by positivity : 0 ≤ K * (X + M)) dist_nonneg ?_ fun (h1 : dist x y ≤ 1 / 2 * ρ) ↦
        (hcmp x hx y hy (by linarith)).2.trans (by gcongr; exact le_add_of_nonneg_left hX)).trans_eq
          (by rw [one_div_one_div]; ring)
    linarith [mul_le_mul_of_nonneg_left (norm_sub_le (l x) (l y)) hρ.le, hb1 x hx, hb1 y hy]

  have hlc : ContinuousOn l S := by
    refine continuousOn_of_norm_sub_le_div
      (K := (C₁ + 2 * K * 2 ^ α) * (X + M) / ρ) hα hρ.le fun x hx y hy ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hρ]
    exact hb2 x hx y hy
  refine ⟨contDiffOn_one_of_hasFDerivAt hS hderiv hlc, fun z hz ↦ (hderiv z hz).fderiv,
    fun z hz ↦ (hb1 z hz).trans ?_, fun x hx y hy ↦ (hb2 x hx y hy).trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le)
      (by positivity)) (by positivity)

/-- **`C^{1,α}` bounds from affine approximation.** If `u` is approximated by affine functions
`c(z) + ℓ(z)(y − z)` at every point `z` of an open set `S`, and its averages over the balls `B_ρ(z)`
are at most `X`, then `c` is of class `C^1` in `S` with the differential `ℓ`, and `ρ |ℓ|` and the
Hölder seminorm of `ℓ` are bounded by `C (X + M)`. -/
theorem exists_contDiffOn_of_affine_approx (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (ρ M X : ℝ)
      (u c : EuclideanSpace ℝ (Fin d) → ℝ)
      (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), IsOpen S → 0 < ρ →
      0 ≤ M → 0 ≤ X → IsAffineApprox s α ρ M S u c l →
      (∀ z ∈ S, eLpNorm u s ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal X) →
      ContDiffOn ℝ 1 c S ∧ (∀ z ∈ S, fderiv ℝ c z = l z) ∧
        (∀ z ∈ S, ρ * ‖l z‖ ≤ C * (X + M)) ∧
        ∀ x ∈ S, ∀ y ∈ S, ρ * ‖l x - l y‖ ≤ C * (X + M) * (dist x y / ρ) ^ α := by
  obtain ⟨C, hC, h⟩ := exists_contDiffOn_of_affine_approx_within d hs hα one_pos le_rfl
  exact ⟨C, hC, fun S ρ M X u c l hS hρ hM hX hl hu ↦
    h univ S ρ M X u c l hS hρ hM hX (hasInteriorBalls_univ ρ S) (hl.within univ) fun z hz ↦ by
      rw [Measure.restrict_univ]
      exact hu z hz⟩

/-- **Lebesgue points** in terms of the averages over balls. -/
theorem ae_tendsto_eLpNorm_sub_avgMeasure {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn u U) :
    ∀ᵐ x, x ∈ U → Tendsto (fun r ↦ eLpNorm (fun y ↦ u y - u x) 1 ((euclidean d).avgMeasure x r))
      (𝓝[>] 0) (𝓝 0) := by
  have hf : LocallyIntegrable (U.indicator u) volume :=
    ((integrable_indicator_iff hU.measurableSet).2 hu).locallyIntegrable
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_lintegral_eNorm_sub_div hf]
    with x hx hxU
  refine (hx.comp (Besicovitch.tendsto_filterAt volume x)).congr' ?_
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hxU
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have h1 : closedBall x r =ᵐ[volume] ball x r := by
    rw [← ball_union_sphere]
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.2 (Measure.addHaar_sphere_of_ne_zero volume x hr.1.ne'))
  have h2 : AEStronglyMeasurable (fun y ↦ u y - u x)
      ((volume (ball x r))⁻¹ • volume.restrict (ball x r)) :=
    ((hu.mono_set ((ball_subset_ball hr.2.le).trans hδU)).aestronglyMeasurable.sub
      aestronglyMeasurable_const).smul_measure _
  change (∫⁻ y in closedBall x r, ‖U.indicator u y - U.indicator u x‖ₑ) /
    volume (closedBall x r) = eLpNorm _ 1 ((volume (ball x r))⁻¹ • volume.restrict (ball x r))
  rw [setLIntegral_congr h1, measure_congr h1, eLpNorm_one_eq_lintegral_eNorm h2,
    lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul]
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  simp only [indicator_of_mem hxU, indicator_of_mem (hδU (ball_subset_ball hr.2.le hy))]

/-- **The representative.** Under affine approximation in an open set `U` at every point of `S ⊆ U`,
`u = c` almost everywhere on `S`. -/
theorem ae_eq_of_affine_approx_within {s : ℝ≥0∞} (hs : 1 ≤ s) {α ρ M : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {S U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hSU : S ⊆ U)
    {u c : EuclideanSpace ℝ (Fin d) → ℝ}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IntegrableOn u U) (h : IsAffineApproxWithin s α ρ M U S u c l) :
    ∀ᵐ x, x ∈ S → u x = c x := by
  filter_upwards [ae_tendsto_eLpNorm_sub_avgMeasure hU hu] with x hx hxS
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal |u x - c x| ≤
      eLpNorm (fun y ↦ u y - u x) 1 ((euclidean d).avgMeasure x r) +
        (ENNReal.ofReal (M * (r / ρ) ^ (1 + α)) + ENNReal.ofReal (‖l x‖ * r)) := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x (hSU hxS)
    filter_upwards [Ioc_mem_nhdsGT hρ, Ioo_mem_nhdsGT hδ] with r hr hrδ
    have h10 := h x hxS r hr.1 hr.2
    rw [CylinderGeometry.restrict_avgMeasure_of_subset (G := euclidean d)
      ((ball_subset_ball hrδ.2.le).trans hδU)] at h10
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) x hr.1
    have h4 : (fun _ ↦ u x - c x) = (fun y ↦ -(u y - u x)) +
        ((fun y ↦ u y - (c x + l x (y - x))) + fun y ↦ l x (y - x)) := by
      ext y
      simp only [Pi.add_apply]
      ring
    have h5 : ENNReal.ofReal |u x - c x| =
        eLpNorm (fun _ ↦ u x - c x) 1 ((euclidean d).avgMeasure x r) := by
      rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
    rw [h5, h4]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_neg (fun y ↦ u y - u x) _ _).le
      ((eLpNorm_add_le le_rfl).trans (add_le_add
        ((eLpNorm_le_eLpNorm_of_exponent_le hs).trans h10) ?_)))
    exact CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := euclidean d) hr.1
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem
        measurableSet_ball fun y hy ↦ (l x).le_opNorm_of_le (mem_ball_iff_norm.1 hy).le)
  have h7 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h8 := ge_of_tendsto ((hx (hSU hxS)).add ((tendsto_ofReal_mul_rpow h7 M ρ
    (by positivity : 0 < 1 + α)).add (ENNReal.tendsto_ofReal (h7.const_mul ‖l x‖)))) h3
  simpa [sub_eq_zero] using h8

/-- **The representative.** Under affine approximation on balls at every point of `S`,
`u = c` almost everywhere on `S`. -/
theorem ae_eq_of_affine_approx {s : ℝ≥0∞} (hs : 1 ≤ s) {α ρ M : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {S U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hSU : S ⊆ U)
    {u c : EuclideanSpace ℝ (Fin d) → ℝ}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IntegrableOn u U) (h : IsAffineApprox s α ρ M S u c l) :
    ∀ᵐ x, x ∈ S → u x = c x :=
  ae_eq_of_affine_approx_within hs hα hρ hU hSU hu (h.within U)

/-- **The representative of class `C^{1,α}` from affine approximation** in a domain, at the scale
`R`. If `u` is approximated by affine functions on `B_r(z) ∩ Ω`, for `r ≤ σ R` and every point `z`
of an open set `S`, then `u` is equal almost everywhere on `S` to a function of class `C^1`, with
bounds by the size `X` of the averages of `u` and the size `M` of the approximation. -/
theorem exists_representative_of_affine_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S U : Set (EuclideanSpace ℝ (Fin d))) (σ R M X : ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ), IsOpen S → IsOpen U → S ⊆ U → U ⊆ Ω →
      IntegrableOn u U → 0 < σ → 0 < R → 0 ≤ M → 0 ≤ X → HasInteriorBalls η (σ * R) Ω S →
      (∀ z ∈ S, ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (fun y ↦ u y - (c + l (y - z))) s (((euclidean d).avgMeasure z r).restrict Ω) ≤
          ENNReal.ofReal (M * (r / (σ * R)) ^ (1 + α))) →
      (∀ z ∈ S, eLpNorm u s (((euclidean d).avgMeasure z (σ * R)).restrict Ω) ≤
        ENNReal.ofReal X) →
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, u =ᵐ[volume.restrict S] v ∧ ContDiffOn ℝ 1 v S ∧
        (∀ x ∈ S, R * ‖fderiv ℝ v x‖ ≤ 1 / σ * (1 + (1 / σ) ^ α) * (C * (X + M))) ∧
        ∀ x ∈ S, ∀ y ∈ S, R * ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤
          1 / σ * (1 + (1 / σ) ^ α) * (C * (X + M)) * (dist x y / R) ^ α := by
  obtain ⟨C, hC, hrep⟩ := exists_contDiffOn_of_affine_approx_within d hs hα hη hη1
  refine ⟨C, hC, fun Ω S U σ R M X u hS hU hSU hUΩ hu hσ hR hM hX hΩ happ huX ↦ ?_⟩
  have hρ : 0 < σ * R := by positivity
  choose! v l hvl using happ
  have h1 : IsAffineApproxWithin s α (σ * R) M Ω S u v l := hvl
  have h2 : IsAffineApproxWithin s α (σ * R) M U S u v l := fun z hz r hr hrρ ↦
    (eLpNorm_mono_measure _ (Measure.restrict_mono hUΩ le_rfl)).trans (hvl z hz r hr hrρ)
  obtain ⟨hc1, hfd, hb1, hb2⟩ := hrep Ω S (σ * R) M X u v l hS hρ hM hX hΩ h1 huX
  have hR' : ∀ t : ℝ, R * t = 1 / σ * (σ * R * t) := fun t ↦ by field_simp
  refine ⟨v, (ae_restrict_iff' hS.measurableSet).2 (ae_eq_of_affine_approx_within hs hα hρ hU hSU hu
    h2), hc1, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hfd x hx, hR']
    calc 1 / σ * (σ * R * ‖l x‖) ≤ 1 / σ * (C * (X + M)) :=
          mul_le_mul_of_nonneg_left (hb1 x hx) (by positivity)
      _ = 1 / σ * 1 * (C * (X + M)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · rw [hfd x hx, hfd y hy, hR']
    have h3 : (dist x y / (σ * R)) ^ α = (1 / σ) ^ α * (dist x y / R) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, one_mul]
    calc 1 / σ * (σ * R * ‖l x - l y‖) ≤
          1 / σ * (C * (X + M) * ((1 / σ) ^ α * (dist x y / R) ^ α)) :=
          mul_le_mul_of_nonneg_left (h3 ▸ hb2 x hx y hy) (by positivity)
      _ = 1 / σ * (1 / σ) ^ α * (C * (X + M)) * (dist x y / R) ^ α := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left zero_le_one

end EllipticRegularity

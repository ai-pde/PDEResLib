import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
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

/-- **The coefficients of an affine function** are bounded by its average over `B_r(z) ∩ Ω`. -/
theorem exists_affine_coeff_le_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω S : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ), HasInteriorBalls η ρ Ω S →
      ∀ z ∈ S, ∀ (r c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r → r ≤ ρ →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y ↦ c + l (y - z)) s (((euclidean d).avgMeasure z r).restrict Ω) := by
  obtain ⟨K, hK0, hK⟩ := exists_affine_coeff_le d hs
  refine ⟨2 / η * (K * (1 / η) ^ (d : ℝ)), by positivity, fun Ω S ρ hΩ z hz r c l hr hrρ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hΩ z hz r hr hrρ
  have hr' : 0 < η * r := by positivity
  have hmz : ‖m - z‖ ≤ r := (mem_ball_iff_norm.1 (hm (mem_ball_self hr')).1).le
  set f := fun y ↦ c + l (y - z) with hf
  have h1 := hK m (η * r) (c + l (m - z)) l hr'
  have h2 : (fun y ↦ c + l (m - z) + l (y - m)) = f := by
    ext y
    rw [hf, add_assoc, ← map_add]
    congr 2
    abel
  have h3 : (((euclidean d).avgMeasure m (η * r)).restrict Ω) =
      (euclidean d).avgMeasure m (η * r) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [CylinderGeometry.ae_avgMeasure_iff _ hr']
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (hm hx).2
  have h4 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d) hs hr'
    (mul_le_of_le_one_left hr.le hη1) (hm.trans inter_subset_left) Ω f
  have h5 : r / (η * r) = 1 / η := by field_simp
  rw [h3, h5] at h4
  rw [h2] at h1
  have h6 : max |c| (r * ‖l‖) ≤ 2 / η * max |c + l (m - z)| (η * r * ‖l‖) := by
    set N := max |c + l (m - z)| (η * r * ‖l‖) with hN
    have a1 : |c + l (m - z)| ≤ N := le_max_left _ _
    have a2 : η * r * ‖l‖ ≤ N := le_max_right _ _
    have a3 : r * ‖l‖ ≤ N / η := by
      rw [le_div_iff₀ hη]
      linarith
    have a4 : |l (m - z)| ≤ r * ‖l‖ := by
      refine (l.le_opNorm _).trans ?_
      rw [mul_comm]
      gcongr
    have hN0 : 0 ≤ N := (abs_nonneg _).trans a1
    have a5 : N ≤ N / η := le_div_self hN0 hη hη1
    have a6 : |c| ≤ |c + l (m - z)| + |l (m - z)| := by
      simpa using abs_sub (c + l (m - z)) (l (m - z))
    have a7 : 2 / η * N = N / η + N / η := by ring
    rw [a7]
    exact max_le (by linarith) (by linarith)
  calc ENNReal.ofReal (max |c| (r * ‖l‖)) ≤
        ENNReal.ofReal (2 / η) * ENNReal.ofReal (max |c + l (m - z)| (η * r * ‖l‖)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h6
    _ ≤ ENNReal.ofReal (2 / η) * (ENNReal.ofReal K * (ENNReal.ofReal ((1 / η) ^ (d : ℝ)) *
          eLpNorm f s (((euclidean d).avgMeasure z r).restrict Ω))) := by
        gcongr
        exact h1.trans (by gcongr; exact h4)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0.le]
        ring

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
  have h1 := h w hw r hr0 (by linarith)
  have h2 : eLpNorm (fun y ↦ u y - (c z + l z (y - z))) s
      (((euclidean d).avgMeasure w r).restrict Ω) ≤
        ENNReal.ofReal (2 ^ (d : ℝ) * (M * (2 * r / ρ) ^ (1 + α))) := by
    have h3 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset
      (G := euclidean d) hs hr0 (by linarith : r ≤ 2 * r) hsub Ω
      (fun y ↦ u y - (c z + l z (y - z)))
    rw [mul_div_cancel_right₀ _ hr0.ne'] at h3
    refine h3.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (h z hz (2 * r) (by positivity) (by linarith)) _
  have h4 : (fun y ↦ c z + l z (w - z) - c w + (l z - l w) (y - w)) =
      (fun y ↦ u y - (c w + l w (y - w))) - fun y ↦ u y - (c z + l z (y - z)) := by
    ext y
    have h5 : l z (y - z) = l z (w - z) + l z (y - w) := by rw [← map_add]; congr 1; abel
    simp only [Pi.sub_apply, sub_apply, h5]
    ring
  have h5 := hK Ω S ρ hΩ w hw r (c z + l z (w - z) - c w) (l z - l w) hr0 (by linarith)
  rw [h4] at h5
  have h6 : max |c z + l z (w - z) - c w| (r * ‖l z - l w‖) ≤
      K * (1 + 2 ^ (d : ℝ) * 2 ^ (1 + α)) * M * (r / ρ) ^ (1 + α) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine h5.trans ((mul_le_mul_right ((eLpNorm_sub_le hs).trans (add_le_add h1 h2)) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK0.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
    ring
  refine ⟨(le_max_left _ _).trans h6, ?_⟩
  have h7 := (le_max_right _ _).trans h6
  rw [Real.rpow_add (div_pos hr0 hρ), Real.rpow_one] at h7
  refine le_of_mul_le_mul_left ?_ (div_pos hr0 hρ)
  calc r / ρ * (ρ * ‖l z - l w‖) = r * ‖l z - l w‖ := by field_simp
    _ ≤ _ := h7
    _ = _ := by ring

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
  rw [hasFDerivAt_iff_isLittleO]
  have h1 : (fun w ↦ c w - c z - l (w - z)) =O[𝓝 z] fun w ↦ (dist z w / ρ) ^ (1 + α) := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hz, ball_mem_nhds z (half_pos hρ)] with w hw hwz
    rw [mem_ball, dist_comm] at hwz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (dist z w / ρ) ^ (1 + α)), Real.norm_eq_abs,
      abs_sub_comm]
    convert h w hw hwz.le using 2
    ring
  refine h1.trans_isLittleO ?_
  have h2 : Tendsto (fun w ↦ ρ⁻¹ * (dist z w / ρ) ^ α) (𝓝 z) (𝓝 0) := by
    have h3 : Continuous fun w ↦ ρ⁻¹ * (dist z w / ρ) ^ α :=
      continuous_const.mul (((continuous_const.dist continuous_id).div_const ρ).rpow_const
        fun _ ↦ .inr hα.le)
    simpa [hα.ne'] using h3.tendsto z
  have h3 := ((Asymptotics.isLittleO_one_iff ℝ).2 h2).mul_isBigO
    (Asymptotics.isBigO_refl (fun w ↦ dist z w) (𝓝 z))
  refine (h3.congr (fun w ↦ ?_) fun w ↦ one_mul _).trans_isBigO ?_
  · rcases (dist_nonneg (x := z) (y := w)).eq_or_lt with h0 | h0
    · rw [← h0, zero_div, Real.zero_rpow (by positivity : 1 + α ≠ 0), mul_zero]
    · rw [Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
  · exact Asymptotics.IsBigO.of_bound 1 (.of_forall fun w ↦ by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm])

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
  refine ⟨K + C₁ + 2 * K * 2 ^ α, by positivity, fun Ω S ρ M X u c l hS hρ hM hX hΩ h hu ↦ ?_⟩
  have hcmp := hcompare Ω S ρ M u c l hρ hM hΩ h
  have hderiv : ∀ z ∈ S, HasFDerivAt c (l z) z := fun z hz ↦
    hasFDerivAt_of_affine_compare hα hρ (hS.mem_nhds hz) fun w hw hzw ↦ (hcmp z hz w hw hzw).1
  have hb1 : ∀ z ∈ S, ρ * ‖l z‖ ≤ K * (X + M) := fun z hz ↦ by
    have h1 := hcoeff Ω S ρ hΩ z hz ρ (c z) (l z) hρ le_rfl
    have h2 : (fun y ↦ c z + l z (y - z)) = u - fun y ↦ u y - (c z + l z (y - z)) := by
      ext y
      simp
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    rw [h2] at h1
    refine (le_max_right |c z| _).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine h1.trans ((mul_le_mul_right ((eLpNorm_sub_le hs).trans
      (add_le_add (hu z hz) h3)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_add hX hM, ← ENNReal.ofReal_mul hK.le]
  have hb2 : ∀ x ∈ S, ∀ y ∈ S, ρ * ‖l x - l y‖ ≤
      (C₁ + 2 * K * 2 ^ α) * (X + M) * (dist x y / ρ) ^ α := fun x hx y hy ↦ by
    set δ := (dist x y / ρ) ^ α with hδ
    have hδ0 : 0 ≤ δ := by positivity
    rcases le_or_gt (dist x y) (ρ / 2) with h | h
    · calc ρ * ‖l x - l y‖ ≤ C₁ * M * δ := (hcmp x hx y hy h).2
        _ ≤ _ := by
            gcongr
            · exact le_add_of_nonneg_right (by positivity)
            · exact le_add_of_nonneg_left hX
    · have h1 : 1 ≤ 2 ^ α * δ := by
        rw [hδ, ← Real.mul_rpow zero_le_two (by positivity)]
        refine Real.one_le_rpow ?_ hα.le
        rw [← mul_div_assoc, one_le_div hρ]
        linarith
      calc ρ * ‖l x - l y‖ ≤ ρ * (‖l x‖ + ‖l y‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ 2 * K * (X + M) * 1 := by
            rw [mul_add]
            linarith [hb1 x hx, hb1 y hy]
        _ ≤ 2 * K * (X + M) * (2 ^ α * δ) := by gcongr
        _ = 2 * K * 2 ^ α * (X + M) * δ := by ring
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left hC₁.le
  have hfd : ∀ z ∈ S, fderiv ℝ c z = l z := fun z hz ↦ (hderiv z hz).fderiv
  refine ⟨?_, hfd, fun z hz ↦ (hb1 z hz).trans ?_, fun x hx y hy ↦ (hb2 x hx y hy).trans ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hS).2
      ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (f := l) ?_ hfd
    refine continuousOn_of_norm_sub_le
      (K := (C₁ + 2 * K * 2 ^ α) * (X + M) * (1 / ρ) ^ α / ρ) hα fun x hx y hy ↦ ?_
    have h1 := hb2 x hx y hy
    have h2 : (dist x y / ρ) ^ α = (1 / ρ) ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg, one_div_mul_eq_div]
    rw [h2] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
    linarith
  · gcongr
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · gcongr
    linarith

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

/-- **The representative.** Under affine approximation in an open set `U` at every point of `S ⊆ U`,
`u = c` almost everywhere on `S`. -/
theorem ae_eq_of_affine_approx_within {s : ℝ≥0∞} (hs : 1 ≤ s) {α ρ M : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {S U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hSU : S ⊆ U)
    {u c : EuclideanSpace ℝ (Fin d) → ℝ}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : IntegrableOn u U) (h : IsAffineApproxWithin s α ρ M U S u c l) :
    ∀ᵐ x, x ∈ S → u x = c x := by
  have hf : LocallyIntegrable (U.indicator u) volume :=
    ((integrable_indicator_iff hU.measurableSet).2 hu).locallyIntegrable
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_lintegral_eNorm_sub_div hf]
    with x hx hxS
  have hx1 := hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hx2 : Tendsto (fun r ↦ eLpNorm (fun y ↦ u y - u x) 1 ((euclidean d).avgMeasure x r))
      (𝓝[>] 0) (𝓝 0) := by
    refine hx1.congr' ?_
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x (hSU hxS)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have h1 : closedBall x r =ᵐ[volume] ball x r := by
      refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
      rw [Measure.addHaar_closedBall volume x hr.1.le, Measure.addHaar_ball_of_pos volume x hr.1]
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
    simp only [indicator_of_mem (hSU hxS), indicator_of_mem (hδU (ball_subset_ball hr.2.le hy))]
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal |u x - c x| ≤
      eLpNorm (fun y ↦ u y - u x) 1 ((euclidean d).avgMeasure x r) +
        (ENNReal.ofReal (M * (r / ρ) ^ (1 + α)) + ENNReal.ofReal (‖l x‖ * r)) := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x (hSU hxS)
    filter_upwards [Ioc_mem_nhdsGT hρ, Ioo_mem_nhdsGT hδ] with r hr hrδ
    have hrU : ((euclidean d).avgMeasure x r).restrict U = (euclidean d).avgMeasure x r := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [CylinderGeometry.ae_avgMeasure_iff _ hr.1]
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hδU (ball_subset_ball hrδ.2.le hy)
    have h10 := h x hxS r hr.1 hr.2
    rw [hrU] at h10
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
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ((eLpNorm_add_le le_rfl).trans
      (add_le_add ?_ ?_)))
    · exact (eLpNorm_neg (fun y ↦ u y - u x) _ _).le
    · exact (eLpNorm_le_eLpNorm_of_exponent_le hs).trans h10
    · have h6 : ∀ᵐ y ∂(euclidean d).avgMeasure x r, ‖l x (y - x)‖ ≤ ‖l x‖ * r := by
        rw [CylinderGeometry.ae_avgMeasure_iff _ hr.1]
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        refine ((l x).le_opNorm _).trans ?_
        gcongr
        exact (mem_ball_iff_norm.1 hy).le
      simpa using eLpNorm_le_of_ae_bound (p := 1) (Continuous.aestronglyMeasurable (by fun_prop)) h6
  have h6 : Tendsto (fun r : ℝ ↦ eLpNorm (fun y ↦ u y - u x) 1 ((euclidean d).avgMeasure x r) +
      (ENNReal.ofReal (M * (r / ρ) ^ (1 + α)) + ENNReal.ofReal (‖l x‖ * r))) (𝓝[>] 0) (𝓝 0) := by
    have h7 : Continuous fun r : ℝ ↦
        ENNReal.ofReal (M * (r / ρ) ^ (1 + α)) + ENNReal.ofReal (‖l x‖ * r) := by
      refine (ENNReal.continuous_ofReal.comp (continuous_const.mul ?_)).add
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
      exact (continuous_id.div_const ρ).rpow_const fun _ ↦ .inr (by positivity)
    have h8 := (h7.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow (by positivity : 1 + α ≠ 0)] using hx2.add h8
  have h9 := ge_of_tendsto h6 h3
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h9
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h9)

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

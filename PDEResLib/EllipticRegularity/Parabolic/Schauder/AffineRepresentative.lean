import PDEResLib.EllipticRegularity.Elliptic.Schauder.Representative
import PDEResLib.EllipticRegularity.Foundations.Geometry.ShrinkingAverages
import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.Regularity.Holder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Interpolation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Polynomials

/-!
# From affine approximation to `C^{1+α,(1+α)/2}`

Suppose that at every point `z = (t₀, x₀)` of a set `S` the function `u` is approximated on the
backward cylinders `Q_r(z)`, `r ≤ ρ`, by the function `c(z) + ℓ(z)(x − x₀)`, which is constant in
time, with an averaged error `M (r/ρ)^{1+α}`. Then `c` is a representative of `u` on `S`, its
spatial derivative is `ℓ`, the map `ℓ` is Hölder continuous with exponent `α` for the parabolic
distance, and `c` is Hölder continuous in time with exponent `(1+α)/2`.

The cylinders at two points are comparable only if the later point is the center of the larger one.
The estimate at the other point follows from the estimate of the slopes.

## Main results

* `exists_space_affine_compare`: the comparison of the affine functions at two points of `S`.
* `exists_firstOrder_bounds_of_space_affine_approx`: the bounds of `ℓ` and of the first-order
  remainder.
* `hasFDerivAt_slice_of_compare`: `ℓ(z)` is the spatial derivative of `c`.
* `ae_eq_of_space_affine_approx`: `u = c` almost everywhere on open subsets of `S`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- `IsSpaceAffineApprox s α ρ M S u c ℓ`: at every `z = (t₀, x₀) ∈ S` and every scale `r ≤ ρ`, the
`s`-average of `u − c(z) − ℓ(z)(x − x₀)` over `Q_r(z)` is at most `M (r/ρ)^{1+α}`. -/
def IsSpaceAffineApprox (s : ℝ≥0∞) (α ρ M : ℝ) (S : Set (ℝ × 𝔼 d)) (u c : ℝ × (𝔼 d) → ℝ)
    (l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ) : Prop :=
  ∀ z ∈ S, ∀ r, 0 < r → r ≤ ρ →
    eLpNorm (fun y ↦ u y - (c z + l z (y.2 - z.2))) s ((parabolic d).avgMeasure z r) ≤
      ENNReal.ofReal (M * (r / ρ) ^ (1 + α))

/-- The comparison at two points, the first of which is the later one. -/
private theorem exists_compare_of_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℝ × 𝔼 d)) (ρ M : ℝ) (u c : ℝ × (𝔼 d) → ℝ)
      (l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → IsSpaceAffineApprox s α ρ M S u c l →
      ∀ z ∈ S, ∀ w ∈ S, w.1 ≤ z.1 → parabolicDist z w ≤ ρ / 2 →
        |c z + l z (w.2 - z.2) - c w| ≤ C * M * (parabolicDist z w / ρ) ^ (1 + α) ∧
        ρ * ‖l z - l w‖ ≤ C * M * (parabolicDist z w / ρ) ^ α := by
  obtain ⟨K, hK0, hK⟩ := exists_parabolic_affine_coeff_le d hs
  refine ⟨K * (1 + 2 ^ ((d : ℝ) + 2) * 2 ^ (1 + α)), by positivity,
    fun S ρ M u c l hρ hM h z hz w hw hwz hzw ↦ ?_⟩
  rcases eq_or_ne (parabolicDist z w) 0 with h0 | hne
  · obtain rfl := eq_of_parabolicDist_eq_zero h0
    simp only [sub_self, map_zero, add_zero, abs_zero, norm_zero, mul_zero]
    have := parabolicDist_nonneg z z
    constructor <;> positivity
  set r := parabolicDist z w with hr
  have hr0 : 0 < r := (parabolicDist_nonneg z w).lt_of_ne' hne
  have ht : |z.1 - w.1| ≤ r ^ 2 := abs_sub_le_sq_parabolicDist z w
  have hx : dist z.2 w.2 ≤ r := le_max_right _ _
  have hsub : (parabolic d).cyl w r ⊆ (parabolic d).cyl z (2 * r) := by
    refine prod_mono (Ioc_subset_Ioc ?_ hwz) (ball_subset_ball' ?_)
    · nlinarith [(abs_le.1 ht).2]
    · rw [dist_comm]
      linarith
  have h1 := h w hw r hr0 (by linarith)
  have h2 : eLpNorm (fun y ↦ u y - (c z + l z (y.2 - z.2))) s ((parabolic d).avgMeasure w r) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) + 2) * (M * (2 * r / ρ) ^ (1 + α))) := by
    have h3 := CylinderGeometry.eLpNorm_avgMeasure_le_of_subset
      (G := parabolic d) hs hr0 (by linarith : r ≤ 2 * r) hsub
      (fun y ↦ u y - (c z + l z (y.2 - z.2)))
    rw [mul_div_cancel_right₀ _ hr0.ne'] at h3
    refine h3.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (h z hz (2 * r) (by positivity) (by linarith)) _
  have h4 : (fun y : ℝ × 𝔼 d ↦ c z + l z (w.2 - z.2) - c w + (l z - l w) (y.2 - w.2)) =
      (fun y ↦ u y - (c w + l w (y.2 - w.2))) - fun y ↦ u y - (c z + l z (y.2 - z.2)) := by
    ext y
    have h5 : l z (y.2 - z.2) = l z (w.2 - z.2) + l z (y.2 - w.2) := by
      rw [← map_add]
      congr 1
      abel
    simp only [Pi.sub_apply, sub_apply, h5]
    ring
  have h5 := hK w r (c z + l z (w.2 - z.2) - c w) (l z - l w) hr0
  rw [h4] at h5
  have h6 : max |c z + l z (w.2 - z.2) - c w| (r * ‖l z - l w‖) ≤
      K * (1 + 2 ^ ((d : ℝ) + 2) * 2 ^ (1 + α)) * M * (r / ρ) ^ (1 + α) := by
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

/-- **Comparison at two points.** For `z, w ∈ S` at the parabolic distance `δ ≤ ρ/2`, the affine
functions at `z` and `w` differ at `w` by at most `C M (δ/ρ)^{1+α}`, and their slopes by at most
`C M ρ⁻¹ (δ/ρ)^α`. -/
theorem exists_space_affine_compare (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℝ × 𝔼 d)) (ρ M : ℝ) (u c : ℝ × (𝔼 d) → ℝ)
      (l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → IsSpaceAffineApprox s α ρ M S u c l →
      ∀ z ∈ S, ∀ w ∈ S, parabolicDist z w ≤ ρ / 2 →
        |c z + l z (w.2 - z.2) - c w| ≤ C * M * (parabolicDist z w / ρ) ^ (1 + α) ∧
        ρ * ‖l z - l w‖ ≤ C * M * (parabolicDist z w / ρ) ^ α := by
  obtain ⟨C, hC, H⟩ := exists_compare_of_le d hs α
  refine ⟨2 * C, by positivity, fun S ρ M u c l hρ hM h z hz w hw hzw ↦ ?_⟩
  have hδ := parabolicDist_nonneg z w
  set δ := parabolicDist z w with hδd
  have hq : 0 ≤ δ / ρ := by positivity
  have hP : 0 ≤ C * M * (δ / ρ) ^ α := by positivity
  have hP1 : 0 ≤ C * M * (δ / ρ) ^ (1 + α) := by positivity
  rcases le_total w.1 z.1 with hwz | hwz
  · obtain ⟨h1, h2⟩ := H S ρ M u c l hρ hM h z hz w hw hwz hzw
    exact ⟨h1.trans (by linarith), h2.trans (by linarith)⟩
  · obtain ⟨h1, h2⟩ := H S ρ M u c l hρ hM h w hw z hz hwz (by rwa [parabolicDist_comm])
    rw [parabolicDist_comm w z, ← hδd] at h1 h2
    rw [norm_sub_rev] at h2
    refine ⟨?_, h2.trans (by linarith)⟩
    have h3 : |(l z - l w) (w.2 - z.2)| ≤ C * M * (δ / ρ) ^ (1 + α) := by
      have h4 : ‖w.2 - z.2‖ ≤ δ := by
        rw [← dist_eq_norm, dist_comm]
        exact le_max_right _ _
      calc |(l z - l w) (w.2 - z.2)| ≤ ‖l z - l w‖ * δ := (l z - l w).le_opNorm_of_le h4
        _ = ρ * ‖l z - l w‖ * (δ / ρ) := by field_simp
        _ ≤ C * M * (δ / ρ) ^ α * (δ / ρ) := by gcongr
        _ = _ := by
            rw [Real.rpow_add_of_nonneg hq zero_le_one hα.le, Real.rpow_one]
            ring
    have h5 : c z + l z (w.2 - z.2) - c w =
        (l z - l w) (w.2 - z.2) - (c w + l w (z.2 - w.2) - c z) := by
      have h6 : l w (z.2 - w.2) = -l w (w.2 - z.2) := by rw [← map_neg, neg_sub]
      rw [h6, sub_apply]
      ring
    rw [h5]
    exact (abs_sub _ _).trans (by linarith)

/-- **First-order bounds from affine approximation.** If `u` is approximated at every point `z` of
`S` by `c(z) + ℓ(z)(x − x₀)`, and its averages over the cylinders `Q_ρ(z)` are at most `X`, then
`ρ |ℓ|`, the Hölder seminorm of `ℓ`, and the first-order remainder of `c` are bounded by
`C (X + M)`. -/
theorem exists_firstOrder_bounds_of_space_affine_approx (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (ℝ × 𝔼 d)) (ρ M X : ℝ) (u c : ℝ × (𝔼 d) → ℝ)
      (l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ), 0 < ρ → 0 ≤ M → 0 ≤ X →
      IsSpaceAffineApprox s α ρ M S u c l →
      (∀ z ∈ S, eLpNorm u s ((parabolic d).avgMeasure z ρ) ≤ ENNReal.ofReal X) →
      (∀ z ∈ S, ρ * ‖l z‖ ≤ C * (X + M)) ∧
      (∀ z ∈ S, ∀ w ∈ S,
        ρ * ‖l z - l w‖ ≤ C * (X + M) * (parabolicDist z w / ρ) ^ α) ∧
      ∀ z ∈ S, ∀ w ∈ S,
        |c w - c z - l z (w.2 - z.2)| ≤ C * (X + M) * (parabolicDist z w / ρ) ^ (1 + α) := by
  obtain ⟨C₁, hC₁, hcompare⟩ := exists_space_affine_compare d hs hα
  obtain ⟨K, hK, hcoeff⟩ := exists_parabolic_affine_coeff_le d hs
  refine ⟨K + C₁ + 4 * K * 2 ^ (1 + α), by positivity,
    fun S ρ M X u c l hρ hM hX h hu ↦ ?_⟩
  have hcmp := hcompare S ρ M u c l hρ hM h
  have h2α : (1 : ℝ) ≤ 2 ^ (1 + α) := Real.one_le_rpow one_le_two (by positivity)
  have hcl : ∀ z ∈ S, max |c z| (ρ * ‖l z‖) ≤ K * (X + M) := fun z hz ↦ by
    have h1 := hcoeff z ρ (c z) (l z) hρ
    have h2 : (fun y : ℝ × 𝔼 d ↦ c z + l z (y.2 - z.2)) =
        u - fun y ↦ u y - (c z + l z (y.2 - z.2)) := by
      ext y
      simp
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    rw [h2] at h1
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine h1.trans ((mul_le_mul_right ((eLpNorm_sub_le hs).trans
      (add_le_add (hu z hz) h3)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_add hX hM, ← ENNReal.ofReal_mul hK.le]
  have hXM : M ≤ X + M := le_add_of_nonneg_left hX
  have hK4 : 0 ≤ 4 * K * 2 ^ (1 + α) := by positivity
  refine ⟨fun z hz ↦ ((le_max_right |c z| _).trans (hcl z hz)).trans ?_, fun z hz w hw ↦ ?_,
    fun z hz w hw ↦ ?_⟩
  · gcongr
    linarith
  · have hδ := parabolicDist_nonneg z w
    set δ := parabolicDist z w with hδd
    rcases le_or_gt δ (ρ / 2) with hzw | hzw
    · refine (hcmp z hz w hw hzw).2.trans ?_
      gcongr
      linarith
    · have h1 : 1 ≤ 2 ^ (1 + α) * (δ / ρ) ^ α := by
        have h2 : 1 ≤ 2 ^ α * (δ / ρ) ^ α := by
          rw [← Real.mul_rpow zero_le_two (by positivity)]
          refine Real.one_le_rpow ?_ hα.le
          rw [← mul_div_assoc, one_le_div hρ]
          linarith
        refine h2.trans ?_
        gcongr
        · exact one_le_two
        · linarith
      calc ρ * ‖l z - l w‖ ≤ ρ * (‖l z‖ + ‖l w‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ 4 * K * (X + M) * 1 := by
            rw [mul_add]
            have h3 : 0 ≤ K * (X + M) := by positivity
            linarith [(le_max_right _ _).trans (hcl z hz), (le_max_right _ _).trans (hcl w hw)]
        _ ≤ 4 * K * (X + M) * (2 ^ (1 + α) * (δ / ρ) ^ α) := by gcongr
        _ = 4 * K * 2 ^ (1 + α) * (X + M) * (δ / ρ) ^ α := by ring
        _ ≤ _ := by
            gcongr
            linarith
  · have hδ := parabolicDist_nonneg z w
    have hx : ‖w.2 - z.2‖ ≤ parabolicDist z w := by
      rw [← dist_eq_norm, dist_comm]
      exact le_max_right _ _
    set δ := parabolicDist z w with hδd
    rcases le_or_gt δ (ρ / 2) with hzw | hzw
    · have h1 := (hcmp z hz w hw hzw).1
      rw [abs_sub_comm] at h1
      rw [sub_sub]
      refine h1.trans ?_
      gcongr
      linarith
    · have h0 : 1 ≤ 2 * (δ / ρ) := by
        rw [← mul_div_assoc, one_le_div hρ]
        linarith
      have h1 : 2 * (δ / ρ) ≤ 2 ^ (1 + α) * (δ / ρ) ^ (1 + α) := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        simpa using Real.rpow_le_rpow_of_exponent_le h0 (by linarith : 1 ≤ 1 + α)
      have h3 : 0 ≤ K * (X + M) := by positivity
      have h4 : |l z (w.2 - z.2)| ≤ K * (X + M) * (δ / ρ) := by
        calc |l z (w.2 - z.2)| ≤ ‖l z‖ * δ := (l z).le_opNorm_of_le hx
          _ = ρ * ‖l z‖ * (δ / ρ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hcl z hz)) (by positivity)
      have h5 : |c w - c z - l z (w.2 - z.2)| ≤ |c w| + |c z| + |l z (w.2 - z.2)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      calc |c w - c z - l z (w.2 - z.2)| ≤
            K * (X + M) + K * (X + M) + K * (X + M) * (δ / ρ) :=
            h5.trans (add_le_add_three ((le_max_left _ _).trans (hcl w hw))
              ((le_max_left _ _).trans (hcl z hz)) h4)
        _ ≤ 4 * (K * (X + M)) * (2 * (δ / ρ)) := by nlinarith
        _ ≤ 4 * (K * (X + M)) * (2 ^ (1 + α) * (δ / ρ) ^ (1 + α)) := by gcongr
        _ = 4 * K * 2 ^ (1 + α) * (X + M) * (δ / ρ) ^ (1 + α) := by ring
        _ ≤ _ := by
            gcongr
            linarith

/-- If the first-order remainder of `c` at `z` is of the order `1 + α` for the parabolic distance,
then `ℓ` is the spatial derivative of `c` at `z`, for every `z` in the interior of its slice. -/
theorem hasFDerivAt_slice_of_compare {S : Set (ℝ × 𝔼 d)} {α ρ K : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {c : ℝ × (𝔼 d) → ℝ} {l : (𝔼 d) →L[ℝ] ℝ} {z : ℝ × 𝔼 d} (hz : {x | (z.1, x) ∈ S} ∈ 𝓝 z.2)
    (h : ∀ w ∈ S, |c w - c z - l (w.2 - z.2)| ≤ K * (parabolicDist z w / ρ) ^ (1 + α)) :
    HasFDerivAt (fun x ↦ c (z.1, x)) l z.2 := by
  refine hasFDerivAt_of_affine_compare (K := K) hα hρ hz fun x hx _ ↦ ?_
  have h1 := h (z.1, x) hx
  have h2 : parabolicDist z (z.1, x) = dist z.2 x := by simp [parabolicDist]
  rw [h2] at h1
  rw [abs_sub_comm, ← sub_sub]
  exact h1

/-- A bound of the first-order remainder for the parabolic distance gives continuity. -/
theorem continuousOn_of_compare {S : Set (ℝ × 𝔼 d)} {α ρ K : ℝ} (hα : 0 < α)
    {c : ℝ × (𝔼 d) → ℝ} {l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ}
    (h : ∀ z ∈ S, ∀ w ∈ S,
      |c w - c z - l z (w.2 - z.2)| ≤ K * (parabolicDist z w / ρ) ^ (1 + α)) :
    ContinuousOn c S := fun z hz ↦ by
  have h1 : Continuous fun w : ℝ × 𝔼 d ↦ K * (parabolicDist z w / ρ) ^ (1 + α) := by
    refine continuous_const.mul (Continuous.rpow_const ?_ fun _ ↦ .inr (by positivity))
    unfold parabolicDist
    fun_prop
  have h2 : Tendsto (fun w ↦ c w - c z - l z (w.2 - z.2)) (𝓝[S] z) (𝓝 0) := by
    refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦
      h z hz w hw) ?_
    simpa [parabolicDist_self, (by positivity : 1 + α ≠ 0)] using
      (h1.tendsto z).mono_left (nhdsWithin_le_nhds (s := S))
  have h3 : Continuous fun w : ℝ × 𝔼 d ↦ c z + l z (w.2 - z.2) := by fun_prop
  have h4 := h2.add ((h3.tendsto z).mono_left (nhdsWithin_le_nhds (s := S)))
  have h5 : Tendsto c (𝓝[S] z) (𝓝 (0 + (c z + l z (z.2 - z.2)))) :=
    h4.congr fun w ↦ by ring
  rw [sub_self, map_zero, add_zero, zero_add] at h5
  exact h5

/-- **The representative.** Under affine approximation at every point of `S`, `u = c` almost
everywhere on the open subsets of `S`. -/
theorem ae_eq_of_space_affine_approx {s : ℝ≥0∞} (hs : 1 ≤ s) {α ρ M K : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (hK : 0 ≤ K) {S O : Set (ℝ × 𝔼 d)} (hO : IsOpen O) (hOS : O ⊆ S)
    {u c : ℝ × (𝔼 d) → ℝ} {l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ}
    (hu : ∀ z ∈ O, AEStronglyMeasurable u (volume.restrict ((parabolic d).cyl z ρ)))
    (huO : AEStronglyMeasurable u (volume.restrict O))
    (h : IsSpaceAffineApprox s α ρ M S u c l)
    (hc : ∀ z ∈ S, ∀ w ∈ S,
      |c w - c z - l z (w.2 - z.2)| ≤ K * (parabolicDist z w / ρ) ^ (1 + α)) :
    u =ᵐ[volume.restrict O] c := by
  have hcO : ContinuousOn c O := (continuousOn_of_compare hα hc).mono hOS
  have hm : AEStronglyMeasurable (fun y ↦ u y - c y) (volume.restrict O) :=
    huO.sub (hcO.aestronglyMeasurable hO.measurableSet)
  set g : ℝ × (𝔼 d) → ℝ≥0∞ := O.indicator fun y ↦ ‖hm.mk _ y‖ₑ with hg
  have hgm : Measurable g :=
    hm.stronglyMeasurable_mk.measurable.eNorm.indicator hO.measurableSet
  have hgu : ∀ᵐ y, y ∈ O → g y = ‖u y - c y‖ₑ := by
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hm.ae_eq_mk] with y hy hyO
    rw [hg, indicator_of_mem hyO, ← hy hyO]
  set r : ℕ → ℝ := fun n ↦ ρ / ((n : ℝ) + 1) with hr
  have hr0 : ∀ n, 0 < r n := fun n ↦ by positivity
  have hrρ : ∀ n, r n ≤ ρ := fun n ↦
    div_le_self hρ.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa [hr, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
  have hzero : ∀ᵐ y ∂volume.restrict O, g y = 0 := by
    refine ae_eq_zero_of_averages_tendsto_zero (δ := fun n ↦ r n ^ 2 + r n) hgm hO
      (fun n ↦ (parabolic d).measurableSet_cyl 0 (r n))
      (fun n ↦ CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) 0 (hr0 n)) ?_
      (fun n y hy ↦ ?_) fun z₀ R hR e he ↦ ?_
    · simpa using (hrt.pow 2).add hrt
    · obtain ⟨h1, h2⟩ : y.1 ∈ Ioc ((0 : ℝ) - r n ^ 2) 0 ∧ y.2 ∈ ball 0 (r n) := hy
      have h3 := (hr0 n).le
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
      have h4 := mem_ball_zero_iff.1 h2
      exact ⟨⟨by linarith [h1.1], by nlinarith [h1.2]⟩, by nlinarith⟩
    · have h1 : Tendsto (fun n ↦ ENNReal.ofReal (M * (r n / ρ) ^ (1 + α)) +
          ENNReal.ofReal (K * (r n / ρ) ^ (1 + α))) atTop (𝓝 0) := by
        have h2 : Continuous fun t : ℝ ↦ ENNReal.ofReal (M * (t / ρ) ^ (1 + α)) +
            ENNReal.ofReal (K * (t / ρ) ^ (1 + α)) := by
          have h3 : Continuous fun t : ℝ ↦ (t / ρ) ^ (1 + α) :=
            (continuous_id.div_const ρ).rpow_const fun _ ↦ .inr (by positivity)
          exact (ENNReal.continuous_ofReal.comp (continuous_const.mul h3)).add
            (ENNReal.continuous_ofReal.comp (continuous_const.mul h3))
        have h4 := (h2.tendsto 0).comp hrt
        simpa [Real.zero_rpow (by positivity : 1 + α ≠ 0), Function.comp_def] using h4
      filter_upwards [h1.eventually_lt_const (pos_iff_ne_zero.2 he)] with n hn z hz
      have hzO := hR hz
      have hrn := hr0 n
      set Q := (parabolic d).cyl z (r n) with hQ
      have hQ0 : volume Q ≠ 0 := CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) z hrn
      have hQt : volume Q ≠ ⊤ := CylinderGeometry.measure_cyl_ne_top (G := parabolic d) z hrn
      have hpre : (fun w ↦ z + w) ⁻¹' Q = (parabolic d).cyl 0 (r n) := by
        ext w
        change (z.1 + w.1 ∈ Ioc (z.1 - r n ^ 2) z.1 ∧ z.2 + w.2 ∈ ball z.2 (r n)) ↔
          (w.1 ∈ Ioc ((0 : ℝ) - r n ^ 2) 0 ∧ w.2 ∈ ball 0 (r n))
        rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff, mem_Ioc, mem_Ioc]
        constructor <;> rintro ⟨⟨h2, h3⟩, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h4⟩
      have hmp := measurePreserving_add_left (volume : Measure (ℝ × 𝔼 d)) z
      have hQm : MeasurableSet Q := (parabolic d).measurableSet_cyl _ _
      have hvol : volume ((parabolic d).cyl 0 (r n)) = volume Q := by
        rw [← hpre]
        exact hmp.measure_preimage hQm.nullMeasurableSet
      rw [hvol]
      have hint : ∫⁻ w in (parabolic d).cyl 0 (r n), g (z + w) = ∫⁻ y in Q, g y := by
        rw [← hpre]
        exact hmp.setLIntegral_comp_preimage hQm hgm
      rw [hint]
      have hav : ∫⁻ y in Q, ‖u y - (c z + l z (y.2 - z.2))‖ₑ ≤
          volume Q * ENNReal.ofReal (M * (r n / ρ) ^ (1 + α)) := by
        have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d) z hrn
        have h2 : AEStronglyMeasurable (fun y ↦ u y - (c z + l z (y.2 - z.2)))
            ((parabolic d).avgMeasure z (r n)) :=
          (((hu z hzO).mono_measure (Measure.restrict_mono ((parabolic d).cyl_mono z (hrρ n))
            le_rfl)).sub (Continuous.aestronglyMeasurable (by fun_prop))).smul_measure _
        have h3 := (eLpNorm_le_eLpNorm_of_exponent_le hs).trans (h z (hOS hzO) (r n) hrn (hrρ n))
        rw [eLpNorm_one_eq_lintegral_eNorm h2, CylinderGeometry.avgMeasure,
          lintegral_smul_measure, smul_eq_mul] at h3
        calc _ = volume Q * ((volume Q)⁻¹ * ∫⁻ y in Q, ‖u y - (c z + l z (y.2 - z.2))‖ₑ) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, one_mul]
          _ ≤ _ := mul_le_mul_right h3 _
      calc ∫⁻ y in Q, g y ≤ ∫⁻ y in Q, (‖u y - (c z + l z (y.2 - z.2))‖ₑ +
            ENNReal.ofReal (K * (r n / ρ) ^ (1 + α))) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae hgu, ae_restrict_mem hQm] with y hy hyQ
            by_cases hyO : y ∈ O
            · rw [hy hyO]
              have h2 := hc z (hOS hzO) y (hOS hyO)
              have h3 : parabolicDist z y ≤ r n := by
                rw [parabolicDist_comm]
                exact parabolicDist_le_of_mem_closedCylinder hrn.le
                  (cylinder_subset_closedCylinder z (r n) hyQ)
              have h4 := parabolicDist_nonneg z y
              have h5 : u y - c y = u y - (c z + l z (y.2 - z.2)) -
                  (c y - c z - l z (y.2 - z.2)) := by ring
              rw [h5]
              refine eNorm_sub_le.trans (add_le_add le_rfl ?_)
              rw [Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
              gcongr
            · rw [hg, indicator_of_notMem hyO]
              exact zero_le
        _ ≤ volume Q * ENNReal.ofReal (M * (r n / ρ) ^ (1 + α)) +
            volume Q * ENNReal.ofReal (K * (r n / ρ) ^ (1 + α)) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm _ (volume Q)]
            exact add_le_add hav le_rfl
        _ ≤ e * volume Q := by
            rw [← mul_add, mul_comm]
            exact mul_le_mul_left hn.le _
  filter_upwards [hzero, ae_restrict_of_ae hgu, ae_restrict_mem hO.measurableSet] with y h1 h2 hy
  rw [h2 hy, eNorm_eq_zero] at h1
  exact sub_eq_zero.1 h1

end EllipticRegularity.Parabolic

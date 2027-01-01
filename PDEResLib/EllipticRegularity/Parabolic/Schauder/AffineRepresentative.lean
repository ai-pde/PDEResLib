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
  have h1 : (fun y : ℝ × 𝔼 d ↦ c z + l z (w.2 - z.2) - c w + (l z - l w) (y.2 - w.2)) =
      (fun y ↦ c z + l z (y.2 - z.2)) - fun y ↦ c w + l w (y.2 - w.2) := by
    ext y
    simp only [Pi.sub_apply, sub_apply, map_sub]
    ring
  have h3 := hK w r (c z + l z (w.2 - z.2) - c w) (l z - l w) hr0
  rw [h1] at h3
  have h2 := CylinderGeometry.le_of_two_approximations (G := parabolic d) (Ω := univ) hs hr0 hρ hsub
    hK0.le hM (by rw [Measure.restrict_univ]; exact h z hz (2 * r) (by positivity) (by linarith))
    (by rw [Measure.restrict_univ]; exact h w hw r hr0 (by linarith))
    (by rwa [Measure.restrict_univ])
  exact ⟨(le_max_left _ _).trans h2,
    mul_le_rpow_of_mul_le_rpow hr0 hρ ((le_max_right _ _).trans h2)⟩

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
  have e1 : 0 < C₁ + 2 * K * 2 ^ α := by positivity
  have e2 : 0 < C₁ + 5 * K * 2 ^ (1 + α) := by positivity
  refine ⟨K + (C₁ + 2 * K * 2 ^ α) + (C₁ + 5 * K * 2 ^ (1 + α)), by positivity,
    fun S ρ M X u c l hρ hM hX h hu ↦ ?_⟩
  have hcmp := hcompare S ρ M u c l hρ hM h
  set N := X + M with hN
  have hN0 : 0 ≤ N := by positivity
  have hXM : M ≤ N := le_add_of_nonneg_left hX
  have hcl : ∀ z ∈ S, max |c z| (ρ * ‖l z‖) ≤ K * N := fun z hz ↦ by
    have h3 := h z hz ρ hρ le_rfl
    rw [div_self hρ.ne', Real.one_rpow, mul_one] at h3
    exact le_mul_add_of_eLpNorm_sub_le hs hK.le hX hM (hcoeff z ρ (c z) (l z) hρ) (hu z hz) h3
  have hl := fun z hz ↦ (le_max_right _ _).trans (hcl z hz)
  refine ⟨fun z hz ↦ (hl z hz).trans ?_, fun z hz w hw ↦ ?_, fun z hz w hw ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hN0
  · have hδ := parabolicDist_nonneg z w
    refine (le_mul_rpow_of_near hα.le hρ one_half_pos (by positivity : 0 ≤ C₁ * N)
      (by positivity : 0 ≤ K * N) hδ ?_ fun hzw ↦ (hcmp z hz w hw (by linarith)).2.trans
        (by gcongr)).trans ?_
    · linarith [mul_le_mul_of_nonneg_left (norm_sub_le (l z) (l w)) hρ.le, hl z hz, hl w hw]
    · rw [one_div_one_div, show C₁ * N + 2 * (K * N) * 2 ^ α = (C₁ + 2 * K * 2 ^ α) * N by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN0)
        (by positivity)
  · have hδ := parabolicDist_nonneg z w
    have hx : ‖w.2 - z.2‖ ≤ parabolicDist z w := by
      rw [← dist_eq_norm, dist_comm]
      exact le_max_right _ _
    set δ := parabolicDist z w with hδd
    suffices h1 : |c w - c z - l z (w.2 - z.2)| ≤
        (C₁ + 5 * K * 2 ^ (1 + α)) * N * (δ / ρ) ^ (1 + α) from
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN0)
        (by positivity))
    rcases le_or_gt δ (ρ / 2) with hzw | hzw
    · rw [sub_sub, abs_sub_comm]
      refine (hcmp z hz w hw hzw).1.trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · have h0 : 1 ≤ 2 * (δ / ρ) := by
        rw [← mul_div_assoc, one_le_div hρ]
        linarith
      have h1 : 2 * (δ / ρ) ≤ 2 ^ (1 + α) * (δ / ρ) ^ (1 + α) := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]
        simpa using Real.rpow_le_rpow_of_exponent_le h0 (by linarith : 1 ≤ 1 + α)
      have h4 : |l z (w.2 - z.2)| ≤ K * N * (δ / ρ) := by
        calc |l z (w.2 - z.2)| ≤ ‖l z‖ * δ := (l z).le_opNorm_of_le hx
          _ = ρ * ‖l z‖ * (δ / ρ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hl z hz) (by positivity)
      have h5 := (abs_sub _ _).trans (add_le_add (abs_sub (c w) (c z)) h4)
      have h6 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ K * N)
      have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5 * (K * N))
      have h8 : 0 ≤ C₁ * N * (δ / ρ) ^ (1 + α) := by positivity
      have h9 : 0 ≤ K * N * (δ / ρ) := by positivity
      linarith [(le_max_left _ _).trans (hcl w hw), (le_max_left _ _).trans (hcl z hz)]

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

/-- **Vanishing averages over cylinders.** Let `r_n → 0` and `ε_n → 0`. If the average of `g ≥ 0`
over `Q_{r_n}(z)` is at most `ε_n` for every point `z` of the open set `O`, then `g = 0` almost
everywhere on `O`. -/
theorem ae_eq_zero_of_lintegral_avgMeasure_le {g : ℝ × (𝔼 d) → ℝ≥0∞} (hg : Measurable g)
    {O : Set (ℝ × 𝔼 d)} (hO : IsOpen O) {r : ℕ → ℝ} (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, ∀ z ∈ O, ∫⁻ y, g y ∂(parabolic d).avgMeasure z (r n) ≤ ε n) :
    ∀ᵐ y ∂volume.restrict O, g y = 0 := by
  refine ae_eq_zero_of_averages_tendsto_zero (δ := fun n ↦ r n ^ 2 + r n) hg hO
    (fun n ↦ (parabolic d).measurableSet_cyl 0 (r n))
    (fun n ↦ CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) 0 (hr0 n))
    (by simpa using (hr.pow 2).add hr) (fun n y hy ↦ ?_) fun z₀ R hR e he ↦ ?_
  · obtain ⟨h1, h2⟩ : y.1 ∈ Ioc ((0 : ℝ) - r n ^ 2) 0 ∧ y.2 ∈ ball 0 (r n) := hy
    have h3 := (hr0 n).le
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    have h4 := mem_ball_zero_iff.1 h2
    exact ⟨⟨by linarith [h1.1], by nlinarith [h1.2]⟩, by nlinarith⟩
  · filter_upwards [hε.eventually_lt_const (pos_iff_ne_zero.2 he)] with n hn z hz
    set Q := (parabolic d).cyl z (r n) with hQ
    have hQ0 : volume Q ≠ 0 := CylinderGeometry.measure_cyl_ne_zero (G := parabolic d) z (hr0 n)
    have hQt : volume Q ≠ ⊤ := CylinderGeometry.measure_cyl_ne_top (G := parabolic d) z (hr0 n)
    have hpre : (fun w ↦ z + w) ⁻¹' Q = (parabolic d).cyl 0 (r n) := by
      ext w
      change (z.1 + w.1 ∈ Ioc (z.1 - r n ^ 2) z.1 ∧ z.2 + w.2 ∈ ball z.2 (r n)) ↔
        (w.1 ∈ Ioc ((0 : ℝ) - r n ^ 2) 0 ∧ w.2 ∈ ball 0 (r n))
      rw [mem_ball_iff_norm, add_sub_cancel_left, mem_ball_zero_iff, mem_Ioc, mem_Ioc]
      constructor <;> rintro ⟨⟨h2, h3⟩, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h4⟩
    have hmp := measurePreserving_add_left (volume : Measure (ℝ × 𝔼 d)) z
    have hQm : MeasurableSet Q := (parabolic d).measurableSet_cyl _ _
    have h1 := (h n z (hR hz)).trans hn.le
    rw [CylinderGeometry.avgMeasure, lintegral_smul_measure, smul_eq_mul,
      ENNReal.inv_mul_le_iff hQ0 hQt, mul_comm] at h1
    rwa [← hpre, hmp.setLIntegral_comp_preimage hQm hg, hmp.measure_preimage hQm.nullMeasurableSet]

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
  have hgu : ∀ᵐ y, y ∈ O → g y = ‖u y - c y‖ₑ := by
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hm.ae_eq_mk] with y hy hyO
    rw [hg, indicator_of_mem hyO, ← hy hyO]
  set r : ℕ → ℝ := fun n ↦ ρ / ((n : ℝ) + 1) with hr
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa [hr, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
  have hβ : 0 < 1 + α := by positivity
  have hε := (tendsto_ofReal_mul_rpow hrt M ρ hβ).add (tendsto_ofReal_mul_rpow hrt K ρ hβ)
  rw [add_zero] at hε
  have hzero : ∀ᵐ y ∂volume.restrict O, g y = 0 := by
    refine ae_eq_zero_of_lintegral_avgMeasure_le
      (hm.stronglyMeasurable_mk.measurable.eNorm.indicator hO.measurableSet) hO
      (fun n ↦ by positivity) hrt hε fun n z hzO ↦ ?_
    have hrn : 0 < r n := by positivity
    have hrρ : r n ≤ ρ := div_le_self hρ.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d) z hrn
    have h2 : AEStronglyMeasurable (fun y ↦ u y - (c z + l z (y.2 - z.2)))
        ((parabolic d).avgMeasure z (r n)) :=
      (((hu z hzO).mono_measure (Measure.restrict_mono ((parabolic d).cyl_mono z hrρ)
        le_rfl)).sub (Continuous.aestronglyMeasurable (by fun_prop))).smul_measure _
    have h3 := (eLpNorm_le_eLpNorm_of_exponent_le hs).trans (h z (hOS hzO) (r n) hrn hrρ)
    rw [eLpNorm_one_eq_lintegral_eNorm h2] at h3
    calc ∫⁻ y, g y ∂(parabolic d).avgMeasure z (r n) ≤
          ∫⁻ y, (‖u y - (c z + l z (y.2 - z.2))‖ₑ + ENNReal.ofReal (K * (r n / ρ) ^ (1 + α)))
            ∂(parabolic d).avgMeasure z (r n) := by
          refine lintegral_mono_ae ((CylinderGeometry.ae_avgMeasure_iff z hrn).2 ?_)
          filter_upwards [ae_restrict_of_ae hgu,
            ae_restrict_mem ((parabolic d).measurableSet_cyl z (r n))] with y hy hyQ
          by_cases hyO : y ∈ O
          · have h4 : parabolicDist z y ≤ r n := by
              rw [parabolicDist_comm]
              exact parabolicDist_le_of_mem_closedCylinder hrn.le
                (cylinder_subset_closedCylinder z (r n) hyQ)
            have h5 := parabolicDist_nonneg z y
            rw [hy hyO, show u y - c y = u y - (c z + l z (y.2 - z.2)) -
              (c y - c z - l z (y.2 - z.2)) by ring]
            refine eNorm_sub_le.trans (add_le_add le_rfl ?_)
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal ((hc z (hOS hzO) y (hOS hyO)).trans (by gcongr))
          · rw [hg, indicator_of_notMem hyO]
            exact zero_le
      _ ≤ _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add h3 le_rfl
  filter_upwards [hzero, ae_restrict_of_ae hgu, ae_restrict_mem hO.measurableSet] with y h1 h2 hy
  rw [h2 hy, eNorm_eq_zero] at h1
  exact sub_eq_zero.1 h1

end EllipticRegularity.Parabolic

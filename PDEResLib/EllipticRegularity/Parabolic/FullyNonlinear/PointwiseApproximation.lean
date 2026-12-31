import PDEResLib.EllipticRegularity.Elliptic.Schauder.PointwiseQuadratic
import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.FirstOrder
import PDEResLib.EllipticRegularity.Parabolic.Schauder.SecondOrder

/-!
# Parabolic Hölder classes from pointwise polynomial approximation

Let `u` be approximated at every point `z` of an open set, in a backward cylinder with the top
center `z`, by a polynomial of parabolic degree two with an error of the order `2 + α` in the
parabolic distance. Then `D²u` and `∂ₜu` exist, they are given by the coefficients of the
polynomials, and they are `α`-Hölder continuous for the parabolic distance.

## Main results

* `compare_of_parabolic_approx`: comparison of the polynomials at two points.
* `hasDerivAt_time_of_parabolic_approx`: the time derivative.
* `parabolicHolderBound_of_parabolic_approx`: the derivatives and their Hölder bounds.
-/

open Metric Filter Topology PDEResLib Set

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {α M ρ : ℝ} {S : Set (ℝ × 𝔼 d)} {u c a : ℝ × (𝔼 d) → ℝ}
  {l : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] ℝ} {B : ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}

/-- **Comparison of the approximating polynomials** at two points, of which `w` is the earlier one.
-/
theorem compare_of_parabolic_approx (hα : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (h : ∀ z ∈ S, ∀ y ∈ closedCylinder z ρ,
      |u y - parabPoly z (c z) (l z) (B z) (a z) y| ≤ M * parabolicDist y z ^ (2 + α))
    {z w : ℝ × 𝔼 d} (hz : z ∈ S) (hw : w ∈ S) (ht : w.1 ≤ z.1) (hzw : parabolicDist w z ≤ ρ / 2) :
    ‖B z - B w‖ ≤ 72 * M * parabolicDist w z ^ α ∧
      |a z - a w| ≤ 18 * M * parabolicDist w z ^ α := by
  set r := parabolicDist w z with hr
  have hr0 : 0 ≤ r := parabolicDist_nonneg w z
  rcases hr0.eq_or_lt with h0 | hr0
  · have h1 : w ∈ closedCylinder z 0 := mem_closedCylinder_of_parabolicDist_le ht h0.symm.le
    have h2 : w = z := by
      refine Prod.ext (le_antisymm ht ?_) (dist_le_zero.1 (mem_closedBall.1 h1.2))
      have := h1.1.1
      rwa [zero_pow two_ne_zero, sub_zero] at this
    have h3 : B z - B w = 0 := by
      rw [h2]
      ext
      simp
    rw [h3, h2, sub_self, abs_zero]
    exact ⟨ContinuousLinearMap.opNorm_zero.trans_le (by positivity), by positivity⟩
  have hzr := mem_closedCylinder_of_parabolicDist_le ht hr.symm.le
  have hsub : closedCylinder w r ⊆ closedCylinder z (2 * r) := fun y hy ↦ by
    refine ⟨⟨?_, hy.1.2.trans ht⟩, ?_⟩
    · nlinarith [hy.1.1, hzr.1.1]
    · have h1 := mem_closedBall.1 hy.2
      have h2 := mem_closedBall.1 hzr.2
      rw [mem_closedBall]
      linarith [dist_triangle y.2 w.2 z.2]
  have key : ∀ y ∈ closedCylinder w r,
      |parabPoly w (parabPoly z (c z) (l z) (B z) (a z) w - c w)
        (l z + B z (w.2 - z.2) - l w) (B z - B w) (a z - a w) y| ≤ 9 * M * r ^ (2 + α) :=
    fun y hy ↦ by
    have h2 := h z hz y (closedCylinder_subset_closedCylinder z (by positivity) (by linarith)
      (hsub hy))
    have h3 := h w hw y (closedCylinder_subset_closedCylinder w hr0.le (by linarith) hy)
    have h4 : M * parabolicDist y z ^ (2 + α) ≤ M * (8 * r ^ (2 + α)) := by
      have h1 := parabolicDist_le_of_mem_closedCylinder (by positivity) (hsub hy)
      have h0 := parabolicDist_nonneg y z
      gcongr
      calc parabolicDist y z ^ (2 + α) ≤ (2 * r) ^ (2 + α) := by gcongr
        _ = 2 ^ (2 + α) * r ^ (2 + α) := Real.mul_rpow zero_le_two hr0.le
        _ ≤ 2 ^ (3 : ℝ) * r ^ (2 + α) := by
          gcongr
          · exact one_le_two
          · linarith
        _ = _ := by norm_num
    have h5 : M * parabolicDist y w ^ (2 + α) ≤ M * r ^ (2 + α) := by
      have h1 := parabolicDist_le_of_mem_closedCylinder hr0.le hy
      have h0 := parabolicDist_nonneg y w
      gcongr
    rw [← parabPoly_sub, ← parabPoly_eq_parabPoly (hB z hz) w, Pi.sub_apply]
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  have h4 : r ^ (2 + α) = r ^ 2 * r ^ α := by rw [Real.rpow_add hr0, Real.rpow_two]
  have hslice : ∀ x : 𝔼 d, ‖x - w.2‖ ≤ r →
      |quadPoly w.2 (parabPoly z (c z) (l z) (B z) (a z) w - c w)
        (l z + B z (w.2 - z.2) - l w) (B z - B w) x| ≤ 9 * M * r ^ (2 + α) := fun x hx ↦ by
    have h1 := key (w.1, x) ⟨⟨by linarith [sq_nonneg r], le_rfl⟩, mem_closedBall_iff_norm.2 hx⟩
    simpa [parabPoly] using h1
  obtain ⟨h1, -, h2⟩ := coeff_le_of_abs_quadPoly_le (fun v v' ↦ by
    simp only [_root_.sub_apply, hB z hz v v', hB w hw v v']) hr0 hslice
  constructor
  · refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hr0 2)
    rw [h4]
    ring
  · have h3 := key (w.1 - r ^ 2, w.2)
      ⟨⟨le_rfl, by linarith [sq_nonneg r]⟩, mem_closedBall_self hr0.le⟩
    have h5 : |r ^ 2 * (a z - a w)| ≤ 2 * (9 * M * r ^ (2 + α)) := by
      generalize parabPoly z (c z) (l z) (B z) (a z) w - c w = C at h1 h3
      simp only [parabPoly, quadPoly, sub_self, map_zero, mul_zero, add_zero] at h3
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)] at h5
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) (pow_pos hr0 2)
    rw [h4]
    ring

/-- The constant coefficient is the value of the function. -/
theorem eq_of_parabolic_approx (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (h : ∀ z ∈ S, ∀ y ∈ closedCylinder z ρ,
      |u y - parabPoly z (c z) (l z) (B z) (a z) y| ≤ M * parabolicDist y z ^ (2 + α))
    {z : ℝ × 𝔼 d} (hz : z ∈ S) : c z = u z := by
  have h1 := h z hz z (mem_closedCylinder_self z hρ)
  rw [parabolicDist_self, Real.zero_rpow (by linarith), mul_zero, abs_nonpos_iff] at h1
  simp only [parabPoly, quadPoly, sub_self, map_zero, mul_zero, add_zero] at h1
  linarith

/-- **The time derivative from pointwise polynomial approximation.** -/
theorem hasDerivAt_time_of_parabolic_approx (hS : IsOpen S) (hα : 0 < α) (hα1 : α ≤ 1)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (h : ∀ z ∈ S, ∀ y ∈ closedCylinder z ρ,
      |u y - parabPoly z (c z) (l z) (B z) (a z) y| ≤ M * parabolicDist y z ^ (2 + α))
    {z : ℝ × 𝔼 d} (hz : z ∈ S) : HasDerivAt (fun s ↦ u (s, z.2)) (a z) z.1 := by
  have hdist : ∀ s t : ℝ, parabolicDist (s, z.2) (t, z.2) = √|s - t| := fun s t ↦ by
    simp [parabolicDist]
  -- the expansion at a point for an earlier time
  have hback : ∀ s t : ℝ, (t, z.2) ∈ S → s ≤ t → √|s - t| ≤ ρ →
      |u (s, z.2) - u (t, z.2) - a (t, z.2) * (s - t)| ≤ M * √|s - t| ^ (2 + α) :=
    fun s t ht hst hsρ ↦ by
    have h1 := h (t, z.2) ht (s, z.2)
      (mem_closedCylinder_of_parabolicDist_le hst ((hdist s t).trans_le hsρ))
    rw [hdist, eq_of_parabolic_approx hα.le hρ.le h ht] at h1
    simp only [parabPoly, quadPoly, sub_self, map_zero, mul_zero, add_zero] at h1
    rwa [sub_sub]
  have hnear : ∀ᶠ s in 𝓝 z.1, (s, z.2) ∈ S ∧ √|s - z.1| ≤ ρ / 2 := by
    refine Filter.Eventually.and ?_ ?_
    · have h1 : Continuous fun s : ℝ ↦ (s, z.2) := by fun_prop
      exact h1.continuousAt.eventually (hS.mem_nhds hz)
    · have h1 : Continuous fun s : ℝ ↦ √|s - z.1| := by fun_prop
      exact (h1.tendsto' z.1 0 (by simp)).eventually (Iic_mem_nhds (half_pos hρ))
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_norm_sub_le_rpow (K := 19 * M) (half_pos hα) ?_
  filter_upwards [hnear] with s ⟨hsS, hsρ⟩
  have h0 : √|s - z.1| ^ (2 + α) = ‖s - z.1‖ ^ (1 + α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
    congr 1
    ring
  have h1 : ContinuousLinearMap.toSpanSingleton ℝ (a z) (s - z.1) = a z * (s - z.1) := by
    simp [mul_comm]
  rw [← h0, h1, Real.norm_eq_abs]
  have hp : 0 ≤ M * √|s - z.1| ^ (2 + α) := by positivity
  rcases le_total s z.1 with hs | hs
  · have h2 := hback s z.1 hz hs (by linarith)
    exact h2.trans (by linarith)
  · have h2 := hback z.1 s hsS hs (by rw [abs_sub_comm]; linarith)
    rw [abs_sub_comm z.1 s] at h2
    have h3 := (compare_of_parabolic_approx hα.le hα1 hM hB h hsS hz hs
      (by rw [parabolicDist_comm, hdist]; exact hsρ)).2
    rw [parabolicDist_comm, hdist] at h3
    have h4 : |(a (s, z.2) - a z) * (s - z.1)| ≤ 18 * (M * √|s - z.1| ^ (2 + α)) := by
      have h5 : √|s - z.1| ^ (2 + α) = √|s - z.1| ^ α * |s - z.1| := by
        rw [add_comm, Real.rpow_add_of_nonneg (Real.sqrt_nonneg _) hα.le zero_le_two,
          Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
      rw [abs_mul, h5]
      calc |a (s, z.2) - a z| * |s - z.1| ≤ 18 * M * √|s - z.1| ^ α * |s - z.1| := by gcongr
        _ = _ := by ring
    have h6 : u (s, z.2) - u (z.1, z.2) - a z * (s - z.1) =
        -(u (z.1, z.2) - u (s, z.2) - a (s, z.2) * (z.1 - s)) +
          (a (s, z.2) - a z) * (s - z.1) := by ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith

/-- **Parabolic Hölder classes from pointwise polynomial approximation.** If the approximation of
`u` by polynomials of parabolic degree two has the error `M d(y, z)^{2+α}` at all points `z` of an
open set `S`, and the coefficients of the second order are bounded by `A`, then the derivatives
`D²u` and `∂ₜu` exist in `S`, they are given by the coefficients, and they are Hölder continuous. -/
theorem parabolicHolderBound_of_parabolic_approx {A : ℝ} (hS : IsOpen S) (hα : 0 < α)
    (hα1 : α ≤ 1) (hM : 0 ≤ M) (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : ∀ z ∈ S, ∀ v w, B z v w = B z w v)
    (hBA : ∀ z ∈ S, ‖B z‖ ≤ A) (haA : ∀ z ∈ S, |a z| ≤ A)
    (h : ∀ z ∈ S, ∀ y ∈ closedCylinder z ρ,
      |u y - parabPoly z (c z) (l z) (B z) (a z) y| ≤ M * parabolicDist y z ^ (2 + α)) :
    (∀ z ∈ S, ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2 ∧ spaceFDeriv (spaceFDeriv u) z = B z ∧
      HasDerivAt (fun s ↦ u (s, z.2)) (a z) z.1) ∧
      ParabolicHolderBound α (A + 72 * M + 2 * A * ((ρ / 2) ^ α)⁻¹)
        (spaceFDeriv (spaceFDeriv u)) S ∧
      ParabolicHolderBound α (A + 72 * M + 2 * A * ((ρ / 2) ^ α)⁻¹) (timeDeriv u) S := by
  have hspace : ∀ z ∈ S, ContDiffAt ℝ 2 (fun x ↦ u (z.1, x)) z.2 ∧
      spaceFDeriv (spaceFDeriv u) z = B z := fun z hz ↦ by
    have hSo : IsOpen {x : 𝔼 d | (z.1, x) ∈ S} := hS.preimage (by fun_prop)
    obtain ⟨h1, h2, -⟩ := contDiffOn_of_quadratic_approx (S := {x : 𝔼 d | (z.1, x) ∈ S})
      (u := fun x ↦ u (z.1, x)) (c := fun x ↦ c (z.1, x)) (l := fun x ↦ l (z.1, x))
      (B := fun x ↦ B (z.1, x)) hSo hα hα1 hM hρ hA (fun x hx ↦ hB _ hx) (fun x hx ↦ hBA _ hx)
      fun x hx y hy ↦ by
        have h3 : parabolicDist (z.1, y) (z.1, x) = ‖y - x‖ := by
          simp [parabolicDist, dist_eq_norm]
        have h4 := h (z.1, x) hx (z.1, y)
          (mem_closedCylinder_of_parabolicDist_le le_rfl (h3.trans_le hy))
        rw [h3] at h4
        simpa [parabPoly] using h4
    exact ⟨h1.contDiffAt (hSo.mem_nhds hz), h2 z.2 hz⟩
  have htime := fun z hz ↦ hasDerivAt_time_of_parabolic_approx hS hα hα1 hM hρ hB h (z := z) hz
  have hcomp : ∀ z ∈ S, ∀ w ∈ S, parabolicDist z w < ρ / 2 →
      ‖B z - B w‖ ≤ 72 * M * parabolicDist z w ^ α ∧
        |a z - a w| ≤ 72 * M * parabolicDist z w ^ α := fun z hz w hw hzw ↦ by
    have h0 : 0 ≤ M * parabolicDist z w ^ α :=
      mul_nonneg hM (Real.rpow_nonneg (parabolicDist_nonneg z w) α)
    rcases le_total w.1 z.1 with ht | ht
    · rw [parabolicDist_comm] at hzw h0 ⊢
      obtain ⟨h1, h2⟩ := compare_of_parabolic_approx hα.le hα1 hM hB h hz hw ht hzw.le
      exact ⟨h1, h2.trans (by linarith)⟩
    · obtain ⟨h1, h2⟩ := compare_of_parabolic_approx hα.le hα1 hM hB h hw hz ht hzw.le
      rw [norm_bilin_sub_rev, abs_sub_comm]
      exact ⟨h1, h2.trans (by linarith)⟩
  refine ⟨fun z hz ↦ ⟨(hspace z hz).1, (hspace z hz).2, htime z hz⟩, ?_, ?_⟩
  · refine parabolicHolderBound_of_local hα.le hA (by positivity) (half_pos hρ) (fun z hz ↦ ?_)
      fun z hz w hw hzw ↦ ?_
    · rw [(hspace z hz).2]
      exact hBA z hz
    · rw [(hspace z hz).2, (hspace w hw).2]
      exact (hcomp z hz w hw hzw).1
  · refine parabolicHolderBound_of_local hα.le hA (by positivity) (half_pos hρ) (fun z hz ↦ ?_)
      fun z hz w hw hzw ↦ ?_
    · rw [timeDeriv, (htime z hz).deriv]
      exact haA z hz
    · rw [timeDeriv, timeDeriv, (htime z hz).deriv, (htime w hw).deriv]
      exact (hcomp z hz w hw hzw).2

end EllipticRegularity.Parabolic

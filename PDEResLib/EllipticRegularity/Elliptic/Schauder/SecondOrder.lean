import PDEResLib.EllipticRegularity.Elliptic.Schauder.QuadraticDecay
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Representative

/-!
# The interior `C^{2,α}` estimate for equations in non-divergence form

Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` with Hölder continuous coefficients and data. Then
the second derivatives of `u` are Hölder continuous in the interior, with a bound by the maximum of
`|u|` and the Hölder norm of `f`.

The coefficients are frozen at each point `z`, and `u` is approximated by polynomials of degree two
near `z`. The approximating polynomial is the Taylor polynomial, and the comparison of the Taylor
polynomials at two points gives the Hölder bound. The error made by freezing contains `|D²u|`, which
is absorbed at the point where the weighted norm `dist(x, ∂B)² |D²u(x)|` is maximal. No a priori
Hölder bound of `D²u` is assumed.

## Main definitions

* `IsSchauderCoeff`: elliptic coefficients with Hölder bounds, normalized at a scale `R`.

## Main results

* `quadPoly_eq_taylor_of_approx`: an approximating polynomial of degree two of a `C²` function is
  its Taylor polynomial.
* `exists_hessian_sub_le_of_approx`: comparison of the second differentials at two points.
* `exists_quadratic_coeff_le_within`, `quadPoly_eq_taylor_of_approx_within`,
  `exists_hessian_sub_le_of_approx_within`: the versions for averages over a domain.
* `abs_hessianTrace_frozen_sub_le`, `frozen_data_le`: the error of freezing the coefficients.
* `exists_local_hessian_estimate`: the estimate at one point, by the bounds of the derivatives.
* `exists_hessian_bound`: the interior bound of the second derivatives.
* `exists_hessian_holder_of_approx_within`: the Hölder bound of the second derivatives from the
  approximation at every point of a domain.
* `exists_hessian_holder_estimate`: the **interior `C^{2,α}` estimate**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 6.
-/

open MeasureTheory TopologicalSpace Set Metric Module Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### Taylor polynomials -/

/-- **Uniqueness of the approximating polynomial.** If the averages of `|u − p|` over `B_r(z)` are
`O(r^{2+α})` for a polynomial `p` of degree two and `u` is `C²`, then `p` is the Taylor polynomial
of `u` at `z`. -/
theorem quadPoly_eq_taylor_of_approx {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) {U : Set (𝔼 d)}
    (hU : IsOpen U) {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U) {z : 𝔼 d} (hz : z ∈ U) {ρ M c : ℝ}
    {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s ((euclidean d).avgMeasure z r) ≤
      ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) :
    c = u z ∧ l = fderiv ℝ u z ∧ B = fderiv ℝ (fderiv ℝ u) z := by
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le d hs
  set B₁ := fderiv ℝ (fderiv ℝ u) z with hB₁
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
  have hB₁s : ∀ v v', B₁ v v' = B₁ v' v := fun v v' ↦ (hu2.isSymmSndFDerivAt (by simp)) v v'
  set m := max |c - u z| (max ‖l - fderiv ℝ u z‖ ‖B - B₁‖) with hm
  -- the bound of the coefficients of the difference on small balls
  have hsmall : ∀ η, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), m ≤ K * (M * (r ^ α / ρ ^ (2 + α)) + η) := by
    intro η hη
    obtain ⟨r₁, hr₁, hη₁⟩ := exists_norm_fderiv_fderiv_sub_le hu2 hη
    obtain ⟨r₂, hr₂, hη₂⟩ := Metric.isOpen_iff.1 hU z hz
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hr₁ hρ) (lt_min one_pos hr₂))] with r hr
    have hr0 : 0 < r := hr.1
    have hrr₁ : r < r₁ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hrρ : r < ρ := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hr1 : r ≤ 1 := (hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hrr₂ : r < r₂ := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsub : closedBall z r ⊆ U := (closedBall_subset_ball hrr₂).trans hη₂
    have hT : eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) B₁) s ((euclidean d).avgMeasure z r) ≤
        ENNReal.ofReal (η * r ^ 2) := by
      have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hr0
      have hmeas : AEStronglyMeasurable (u - quadPoly z (u z) (fderiv ℝ u z) B₁)
          ((euclidean d).avgMeasure z r) :=
        (((hu.continuousOn.mono (ball_subset_closedBall.trans hsub)).sub
          continuous_quadPoly.continuousOn).aestronglyMeasurable
            measurableSet_ball).smul_measure _
      refine (eLpNorm_le_of_ae_bound (C := η * r ^ 2) hmeas ?_).trans_eq (by simp)
      rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hr0]
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact norm_sub_taylor_two_le hU hu hsub (fun w hw ↦
        hη₁ w ((mem_closedBall_iff_norm.1 hw).trans_lt hrr₁)) (ball_subset_closedBall hy)
    have h1 := hcoeff z r (c - u z) (l - fderiv ℝ u z) (B - B₁) hr0 fun v v' ↦ by
      simp only [sub_apply, hB v v', hB₁s v v']
    have h2 : quadPoly z (c - u z) (l - fderiv ℝ u z) (B - B₁) =
        (u - quadPoly z (u z) (fderiv ℝ u z) B₁) - (u - quadPoly z c l B) := by
      rw [← quadPoly_sub, sub_sub_sub_cancel_left]
    have h3 : M * (r / ρ) ^ (2 + α) = r ^ 2 * (M * (r ^ α / ρ ^ (2 + α))) := by
      rw [Real.div_rpow hr0.le hρ.le, Real.rpow_add hr0, Real.rpow_two]
      ring
    rw [h2] at h1
    have h4 := h1.trans (mul_le_mul_right ((eLpNorm_sub_le hs).trans
      (add_le_add hT (h r hr0 hrρ.le))) _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity), h3] at h4
    refine le_of_mul_le_mul_left (a := r ^ 2) ?_ (by positivity)
    calc r ^ 2 * m ≤ max |c - u z| (max (r * ‖l - fderiv ℝ u z‖) (r ^ 2 * ‖B - B₁‖)) := by
          have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
          have hr3 : r ^ 2 ≤ r := by
            rw [pow_two]
            exact mul_le_of_le_one_left hr0.le hr1
          rw [hm, mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
          exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) hr2)
            (max_le_max (mul_le_mul_of_nonneg_right hr3 (norm_nonneg _)) le_rfl)
      _ ≤ _ := h4
      _ = _ := by ring
  have hlim : ∀ η, 0 < η → m ≤ K * η := fun η hη ↦ by
    have h1 : Tendsto (fun r : ℝ ↦ K * (M * (r ^ α / ρ ^ (2 + α)) + η)) (𝓝[>] 0)
        (𝓝 (K * (M * (0 ^ α / ρ ^ (2 + α)) + η))) := by
      have h2 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 (0 ^ α)) :=
        ((Real.continuous_rpow_const hα.le).tendsto 0).mono_left nhdsWithin_le_nhds
      exact (((h2.div_const _).const_mul M).add_const η).const_mul K
    have h3 := ge_of_tendsto h1 (hsmall η hη)
    rwa [Real.zero_rpow hα.ne', zero_div, mul_zero, zero_add] at h3
  have hm0 : m ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
    have h1 := hlim (ε / K) (by positivity)
    rwa [mul_div_cancel₀ _ hK.ne', ← zero_add ε] at h1
  have h1 : |c - u z| ≤ 0 := (le_max_left _ _).trans hm0
  have h2 : ‖l - fderiv ℝ u z‖ ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm0
  have h3 : ‖B - B₁‖ ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm0
  exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 h1), sub_eq_zero.1 (norm_le_zero_iff.1 h2),
    sub_eq_zero.1 (norm_le_zero_iff.1 h3)⟩

/-- The version of `quadPoly_eq_taylor_of_approx` for averages over the intersection with a domain
`Ω` which contains a neighborhood of `z`. -/
theorem quadPoly_eq_taylor_of_approx_within {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α)
    {U Ω : Set (𝔼 d)} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    {z : 𝔼 d} (hz : z ∈ U) {ρ M c : ℝ} {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hB : ∀ v v', B v v' = B v' v)
    (h : ∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s
      (((euclidean d).avgMeasure z r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) :
    c = u z ∧ l = fderiv ℝ u z ∧ B = fderiv ℝ (fderiv ℝ u) z := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU z hz
  have hm : 0 < min δ ρ := lt_min hδ hρ
  refine quadPoly_eq_taylor_of_approx hs hα hU hu hz hm (M := M * (min δ ρ / ρ) ^ (2 + α))
    (by positivity) hB fun r hr hrm ↦ ?_
  have h1 : ((euclidean d).avgMeasure z r).restrict Ω = (euclidean d).avgMeasure z r := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [CylinderGeometry.ae_avgMeasure_iff _ hr]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hUΩ (hδU (ball_subset_ball (hrm.trans (min_le_left _ _)) hx))
  have h2 := h r hr (hrm.trans (min_le_right _ _))
  rw [h1] at h2
  refine h2.trans_eq ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 3
  field_simp

/-- **The coefficients of a polynomial of degree two** are bounded by its average over
`B_r(z) ∩ Ω`. -/
theorem exists_quadratic_coeff_le_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω S : Set (𝔼 d)) (ρ : ℝ), HasInteriorBalls η ρ Ω S → ∀ z ∈ S,
      ∀ (r c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ) (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ), 0 < r → r ≤ ρ →
      (∀ v w, B v w = B w v) →
      ENNReal.ofReal (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) ≤ ENNReal.ofReal K *
        eLpNorm (quadPoly z c l B) s (((euclidean d).avgMeasure z r).restrict Ω) := by
  obtain ⟨K, hK0, hK⟩ := exists_quadratic_coeff_le d hs
  refine ⟨4 / η ^ 2 * (K * (1 / η) ^ (d : ℝ)), by positivity,
    fun Ω S ρ hΩ z hz r c l B hr hrρ hB ↦ ?_⟩
  obtain ⟨m, hm⟩ := hΩ z hz r hr hrρ
  have hr' : 0 < η * r := by positivity
  have hmz : ‖m - z‖ ≤ r := (mem_ball_iff_norm.1 (hm (mem_ball_self hr')).1).le
  set f := quadPoly z c l B with hf
  have h1 := hK m (η * r) (f m) (l + B (m - z)) B hr' hB
  rw [← quadPoly_eq_quadPoly hB m] at h1
  have h3 : (((euclidean d).avgMeasure m (η * r)).restrict Ω) =
      (euclidean d).avgMeasure m (η * r) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [CylinderGeometry.ae_avgMeasure_iff _ hr']
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (hm hx).2
  have h4 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d) hs hr'
    (mul_le_of_le_one_left hr.le hη1) (hm.trans inter_subset_left) Ω f
  have h5 : r / (η * r) = 1 / η := by field_simp
  rw [h3, h5] at h4
  set N := max |f m| (max (η * r * ‖l + B (m - z)‖) ((η * r) ^ 2 * ‖B‖)) with hN
  have h6 : max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖)) ≤ 4 / η ^ 2 * N := by
    have a1 : |f m| ≤ N := le_max_left _ _
    have a2 : η * r * ‖l + B (m - z)‖ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have a3 : (η * r) ^ 2 * ‖B‖ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have hN0 : 0 ≤ N := (abs_nonneg _).trans a1
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    have a4 : r ^ 2 * ‖B‖ ≤ N / η ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have a5 : r * ‖l + B (m - z)‖ ≤ N / η ^ 2 := by
      have : r * ‖l + B (m - z)‖ ≤ N / η := by
        rw [le_div_iff₀ hη]
        linarith
      refine this.trans ?_
      gcongr
      rw [pow_two]
      exact mul_le_of_le_one_left hη.le hη1
    have a6 : N ≤ N / η ^ 2 := le_div_self hN0 (by positivity) hη2
    have a7 : r * ‖l‖ ≤ 2 * (N / η ^ 2) := by
      have b1 : ‖l‖ ≤ ‖l + B (m - z)‖ + ‖B (m - z)‖ := by
        simpa using norm_sub_le (l + B (m - z)) (B (m - z))
      have b2 : ‖B (m - z)‖ ≤ ‖B‖ * r := (B.le_opNorm _).trans (by gcongr)
      calc r * ‖l‖ ≤ r * (‖l + B (m - z)‖ + ‖B‖ * r) := by gcongr; linarith
        _ = r * ‖l + B (m - z)‖ + r ^ 2 * ‖B‖ := by ring
        _ ≤ _ := by linarith
    have a8 : |c| ≤ 4 * (N / η ^ 2) := by
      have b1 := abs_quadPoly_le (z := z) (c := 0) (l := l) (B := B) hmz
      have b2 : c = f m - quadPoly z 0 l B m := by
        simp only [hf, quadPoly]
        ring
      have b3 := abs_sub (f m) (quadPoly z 0 l B m)
      rw [← b2] at b3
      rw [abs_zero, zero_add] at b1
      linarith
    have a9 : 4 / η ^ 2 * N = 4 * (N / η ^ 2) := by ring
    rw [a9]
    exact max_le a8 (max_le (by linarith) (by linarith))
  calc ENNReal.ofReal (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) ≤
        ENNReal.ofReal (4 / η ^ 2) * ENNReal.ofReal N := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h6
    _ ≤ ENNReal.ofReal (4 / η ^ 2) * (ENNReal.ofReal K * (ENNReal.ofReal ((1 / η) ^ (d : ℝ)) *
          eLpNorm f s (((euclidean d).avgMeasure z r).restrict Ω))) := by
        gcongr
        exact h1.trans (by gcongr; exact h4)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0.le]
        ring

/-- **Comparison of the second differentials** for averages over a domain. If polynomials of degree
two approximate `u` at two points `z` and `w` with the averaged error `M (r/ρ)^{2+α}`, then their
quadratic parts differ by at most `C M ρ^{-2} (|z − w|/ρ)^α`. -/
theorem exists_hessian_sub_le_of_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (𝔼 d)) (z w : 𝔼 d) (ρ M c c' : ℝ) (l l' : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : (𝔼 d) → ℝ), HasInteriorBalls η ρ Ω S → z ∈ S →
      w ∈ S → 0 < ρ → 0 ≤ M → (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s
        (((euclidean d).avgMeasure z r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly w c' l' B') s
        (((euclidean d).avgMeasure w r).restrict Ω) ≤ ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      0 < dist z w → dist z w ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le_within d hs hη hη1
  refine ⟨K * (2 ^ d * 2 ^ (2 + α) + 1), by positivity,
    fun Ω S z w ρ M c c' l l' B B' u hΩ hzS hwS hρ hM hB hB' hz hw hr hrρ ↦ ?_⟩
  set r := dist z w with hrd
  have h1 : eLpNorm (u - quadPoly z c l B) s (((euclidean d).avgMeasure w r).restrict Ω) ≤
      ENNReal.ofReal (2 ^ d * (M * (2 * r / ρ) ^ (2 + α))) := by
    have hsub : ball w r ⊆ ball z (2 * r) := ball_subset_ball' (by
      rw [dist_comm w z, ← hrd]
      linarith)
    have h2 := CylinderGeometry.eLpNorm_restrict_avgMeasure_le_of_subset (G := euclidean d) hs hr
      (by linarith : r ≤ 2 * r) hsub Ω (u - quadPoly z c l B)
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (hz _ (by positivity) (by linarith))
    change (2 * r / r) ^ (d : ℝ) = _
    rw [mul_div_cancel_right₀ _ hr.ne', Real.rpow_natCast]
  set c₁ := quadPoly z c l B w
  set l₁ := l + B (w - z)
  have h2 : quadPoly w (c₁ - c') (l₁ - l') (B - B') =
      (u - quadPoly w c' l' B') - (u - quadPoly z c l B) := by
    rw [← quadPoly_sub, sub_sub_sub_cancel_left, ← quadPoly_eq_quadPoly hB w]
  have h3 := hcoeff Ω S ρ hΩ w hwS r (c₁ - c') (l₁ - l') (B - B') hr (by linarith) fun v v' ↦ by
    simp only [sub_apply, hB v v', hB' v v']
  rw [h2] at h3
  have h4 := h3.trans (mul_le_mul_right ((eLpNorm_sub_le hs).trans
    (add_le_add (hw r hr (by linarith)) h1)) _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 : r ^ 2 * ‖B - B'‖ ≤ _ := ((le_max_right _ _).trans (le_max_right _ _)).trans h4
  have h6 : (2 * r / ρ) ^ (2 + α) = 2 ^ (2 + α) * (r / ρ) ^ (2 + α) := by
    rw [mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
  have h7 : (r / ρ) ^ (2 + α) = r ^ 2 / ρ ^ 2 * (r / ρ) ^ α := by
    rw [Real.rpow_add (by positivity), Real.rpow_two, div_pow]
  rw [h6, h7] at h5
  refine le_of_mul_le_mul_left (a := r ^ 2 / ρ ^ 2) ?_ (by positivity)
  calc r ^ 2 / ρ ^ 2 * (ρ ^ 2 * ‖B - B'‖) = r ^ 2 * ‖B - B'‖ := by field_simp
    _ ≤ _ := h5
    _ = _ := by ring

/-- **Comparison of the second differentials.** If polynomials of degree two approximate `u` at two
points `z` and `w` with the averaged error `M (r/ρ)^{2+α}`, then their quadratic parts differ by at
most `C M ρ^{-2} (|z − w|/ρ)^α`. -/
theorem exists_hessian_sub_le_of_approx (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z w : 𝔼 d) (ρ M c c' : ℝ) (l l' : (𝔼 d) →L[ℝ] ℝ)
      (B B' : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (u : (𝔼 d) → ℝ), 0 < ρ → 0 ≤ M →
      (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c l B) s ((euclidean d).avgMeasure z r) ≤
        ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      (∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly w c' l' B') s ((euclidean d).avgMeasure w r) ≤
        ENNReal.ofReal (M * (r / ρ) ^ (2 + α))) →
      0 < dist z w → dist z w ≤ ρ / 2 →
      ρ ^ 2 * ‖B - B'‖ ≤ C * M * (dist z w / ρ) ^ α := by
  obtain ⟨C, hC, h⟩ := exists_hessian_sub_le_of_approx_within d hs α one_pos le_rfl
  refine ⟨C, hC, fun z w ρ M c c' l l' B B' u hρ hM hB hB' hz hw ↦
    h univ univ z w ρ M c c' l l' B B' u (hasInteriorBalls_univ ρ univ) (mem_univ z) (mem_univ w) hρ
      hM hB hB' ?_ ?_⟩
  · simpa only [Measure.restrict_univ] using hz
  · simpa only [Measure.restrict_univ] using hw

/-! ### The coefficients -/

/-- **Coefficients of the Schauder theory** on a set `U`, normalized at the scale `R`: the matrix
`A` is elliptic, `R |b|` and `R² |c|` are bounded by `κ`, and `A`, `R b`, `R² c` are Hölder
continuous with `|A(x) − A(y)| ≤ κ (|x − y|/R)^α`, and similarly for `b` and `c`. -/
structure IsSchauderCoeff (U : Set (𝔼 d)) (α lam Lam κ R : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d)
    (b : (𝔼 d) → 𝔼 d) (c : (𝔼 d) → ℝ) : Prop where
  /-- The lower ellipticity bound. -/
  lower : ∀ x ∈ U, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ
  /-- The upper ellipticity bound. -/
  upper : ∀ x ∈ U, ‖A x‖ ≤ Lam
  /-- The bound of the drift. -/
  norm_drift_le : ∀ x ∈ U, R * ‖b x‖ ≤ κ
  /-- The bound of the zeroth-order coefficient. -/
  abs_potential_le : ∀ x ∈ U, R ^ 2 * |c x| ≤ κ
  /-- The Hölder bound of the matrix. -/
  matrix_sub_le : ∀ x ∈ U, ∀ y ∈ U, ‖A x - A y‖ ≤ κ * (‖x - y‖ / R) ^ α
  /-- The Hölder bound of the drift. -/
  drift_sub_le : ∀ x ∈ U, ∀ y ∈ U, R * ‖b x - b y‖ ≤ κ * (‖x - y‖ / R) ^ α
  /-- The Hölder bound of the zeroth-order coefficient. -/
  potential_sub_le : ∀ x ∈ U, ∀ y ∈ U, R ^ 2 * |c x - c y| ≤ κ * (‖x - y‖ / R) ^ α

/-- The normalized bounds improve on smaller sets and at smaller scales. -/
theorem IsSchauderCoeff.mono {U V : Set (𝔼 d)} {α lam Lam κ R D : ℝ}
    {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d} {c : (𝔼 d) → ℝ}
    (h : IsSchauderCoeff U α lam Lam κ R A b c) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hVU : V ⊆ U)
    (hD : 0 < D) (hDR : D ≤ R) : IsSchauderCoeff V α lam Lam κ D A b c := by
  have hR : 0 < R := hD.trans_le hDR
  have h1 : ∀ x y : 𝔼 d, κ * (‖x - y‖ / R) ^ α ≤ κ * (‖x - y‖ / D) ^ α := fun x y ↦ by gcongr
  refine ⟨fun x hx ↦ h.lower x (hVU hx), fun x hx ↦ h.upper x (hVU hx), fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx y hy ↦ (h.matrix_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact le_trans (by gcongr) (h.norm_drift_le x (hVU hx))
  · exact le_trans (by gcongr) (h.abs_potential_le x (hVU hx))
  · exact le_trans (by gcongr) ((h.drift_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))
  · exact le_trans (by gcongr) ((h.potential_sub_le x (hVU hx) y (hVU hy)).trans (h1 x y))

/-- **The error of freezing the coefficients.** With `R |∇u| ≤ P₁`, `R² |D²u| ≤ P₂` and `|u| ≤ S` on
a convex set, the function `tr(A(z) D²u)` differs from its value at `z` by a Hölder term. -/
theorem abs_hessianTrace_frozen_sub_le {U V : Set (𝔼 d)} (hU : IsOpen U) (hV : Convex ℝ V)
    (hVU : V ⊆ U) {α lam Lam κ R Φ S P₁ P₂ : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
    {c f u : (𝔼 d) → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ)
    (hco : IsSchauderCoeff V α lam Lam κ R A b c) (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ V, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
      c x * u x = f x)
    (hf : ∀ x ∈ V, ∀ y ∈ V, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α)
    (h0 : ∀ x ∈ V, |u x| ≤ S) (h1 : ∀ x ∈ V, R * ‖fderiv ℝ u x‖ ≤ P₁)
    (h2 : ∀ x ∈ V, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) {x z : 𝔼 d} (hx : x ∈ V) (hz : z ∈ V)
    (hxz : ‖x - z‖ ≤ R) :
    R ^ 2 * |hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) -
      hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| ≤
        (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) * (‖x - z‖ / R) ^ α := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖).trans (h2 z hz)
  set δ := ‖x - z‖ / R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hR).2 hxz
  have hδα : δ ≤ δ ^ α := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 hα hα1
  have hδR : ‖x - z‖ = δ * R := by
    rw [hδ]
    field_simp
  have hd : ∀ y ∈ V, DifferentiableAt ℝ u y := fun y hy ↦
    (hu.contDiffAt (hU.mem_nhds (hVU hy))).differentiableAt two_ne_zero
  have hd2 : ∀ y ∈ V, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    ((hu.contDiffAt (hU.mem_nhds (hVU hy))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  -- the oscillation of `u` and of its gradient
  have hosc0 : |u x - u z| ≤ P₁ * δ := by
    have h3 := hV.norm_image_sub_le_of_norm_fderiv_le hd (C := P₁ / R)
      (fun y hy ↦ (le_div_iff₀' hR).2 (h1 y hy)) hz hx
    rw [Real.norm_eq_abs, hδR] at h3
    refine h3.trans_eq ?_
    field_simp
  have hosc1 : R * ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ P₂ * δ := by
    have h3 := hV.norm_image_sub_le_of_norm_fderiv_le hd2 (C := P₂ / R ^ 2)
      (fun y hy ↦ (le_div_iff₀' (by positivity)).2 (h2 y hy)) hz hx
    rw [hδR] at h3
    calc R * ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ R * (P₂ / R ^ 2 * (δ * R)) := by gcongr
      _ = _ := by field_simp
  set Hx := fderiv ℝ (fderiv ℝ u) x
  have e0 : hessianTrace (A z) Hx - hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z) =
      (f x - f z) - (fderiv ℝ u x (b x - b z) + (fderiv ℝ u x - fderiv ℝ u z) (b z)) -
        (c x * (u x - u z) + (c x - c z) * u z) - hessianTrace (A x - A z) Hx := by
    rw [hessianTrace_sub_left, ← heq x hx, ← heq z hz, map_sub, sub_apply]
    ring
  have e1 := hf x hx z hz
  have e2 : R ^ 2 * |fderiv ℝ u x (b x - b z)| ≤ P₁ * (κ * δ ^ α) := by
    calc R ^ 2 * |fderiv ℝ u x (b x - b z)| ≤ R ^ 2 * (‖fderiv ℝ u x‖ * ‖b x - b z‖) := by
          gcongr
          exact (fderiv ℝ u x).le_opNorm _
      _ = R * ‖fderiv ℝ u x‖ * (R * ‖b x - b z‖) := by ring
      _ ≤ _ := mul_le_mul (h1 x hx) (hco.drift_sub_le x hx z hz) (by positivity) hP₁
  have e3 : R ^ 2 * |(fderiv ℝ u x - fderiv ℝ u z) (b z)| ≤ P₂ * δ ^ α * κ := by
    calc R ^ 2 * |(fderiv ℝ u x - fderiv ℝ u z) (b z)| ≤
          R ^ 2 * (‖fderiv ℝ u x - fderiv ℝ u z‖ * ‖b z‖) := by
          gcongr
          exact (fderiv ℝ u x - fderiv ℝ u z).le_opNorm _
      _ = R * ‖fderiv ℝ u x - fderiv ℝ u z‖ * (R * ‖b z‖) := by ring
      _ ≤ _ := mul_le_mul (hosc1.trans (by gcongr)) (hco.norm_drift_le z hz) (by positivity)
          (by positivity)
  have e4 : R ^ 2 * |c x * (u x - u z)| ≤ κ * (P₁ * δ ^ α) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hco.abs_potential_le x hx) (hosc0.trans (by gcongr)) (abs_nonneg _) hκ
  have e5 : R ^ 2 * |(c x - c z) * u z| ≤ κ * δ ^ α * S := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hco.potential_sub_le x hx z hz) (h0 z hz) (abs_nonneg _) (by positivity)
  have e6 : R ^ 2 * |hessianTrace (A x - A z) Hx| ≤ d * (κ * δ ^ α * P₂) := by
    calc R ^ 2 * |hessianTrace (A x - A z) Hx| ≤ R ^ 2 * (d * (‖A x - A z‖ * ‖Hx‖)) := by
          gcongr
          have h3 := abs_hessianTrace_le (A x - A z) Hx
          rwa [finrank_euclideanSpace_fin] at h3
      _ = d * (‖A x - A z‖ * (R ^ 2 * ‖Hx‖)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          exact mul_le_mul (hco.matrix_sub_le x hx z hz) (h2 x hx) (by positivity) (by positivity)
  rw [e0]
  have habs : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, |a₁ - (a₂ + a₃) - (a₄ + a₅) - a₆| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := fun a₁ a₂ a₃ a₄ a₅ a₆ ↦ by
    have t1 := abs_sub (a₁ - (a₂ + a₃) - (a₄ + a₅)) a₆
    have t2 := abs_sub (a₁ - (a₂ + a₃)) (a₄ + a₅)
    have t3 := abs_sub a₁ (a₂ + a₃)
    linarith [abs_add_le a₂ a₃, abs_add_le a₄ a₅]
  refine (mul_le_mul_of_nonneg_left (habs _ _ _ _ _ _) (by positivity)).trans ?_
  simp only [mul_add]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1 e2) e3) e4) e5) e6).trans_eq
    ?_
  ring

/-- **The data of the frozen equation** on a convex set `V` in `B̄_{σR}(z)`, `σ ≤ 1`: the function
`−tr(A(z) D²u)` is Hölder continuous at `z`, and the sum of the bound of `u`, of its value at `z`
and of its Hölder seminorm, normalized at the scale `σ R`, contains `P₂` only with the factor
`σ^{2+α}`. -/
theorem frozen_data_le {U V : Set (𝔼 d)} (hU : IsOpen U) (hV : Convex ℝ V) (hVU : V ⊆ U)
    {α lam Lam κ R Φ S P₁ P₂ σ : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
    {c f u : (𝔼 d) → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 < R) (hκ : 0 ≤ κ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hco : IsSchauderCoeff V α lam Lam κ R A b c) (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ V, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
      c x * u x = f x) (hf0 : ∀ x ∈ V, R ^ 2 * |f x| ≤ Φ)
    (hf : ∀ x ∈ V, ∀ y ∈ V, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α)
    (h0 : ∀ x ∈ V, |u x| ≤ S) (h1 : ∀ x ∈ V, R * ‖fderiv ℝ u x‖ ≤ P₁)
    (h2 : ∀ x ∈ V, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) {z : 𝔼 d} (hz : z ∈ V)
    (hVz : V ⊆ closedBall z (σ * R)) :
    (∀ x ∈ V, |-hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) -
      -hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| ≤ σ ^ α *
        (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) / R ^ 2 * (‖x - z‖ / (σ * R)) ^ α) ∧
    S + (σ * R) ^ 2 * |-hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) z)| +
      (σ * R) ^ 2 * (σ ^ α * (Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂) / R ^ 2) ≤
        S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) := by
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hz)
  set G := fun x ↦ hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) with hG
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂ with hM'
  -- the frozen equation
  have hosc : ∀ x ∈ V, |-G x - -G z| ≤ σ ^ α * M' / R ^ 2 * (‖x - z‖ / ρ) ^ α := by
    intro x hx
    have hxz : ‖x - z‖ ≤ ρ := mem_closedBall_iff_norm.1 (hVz hx)
    have h3 := abs_hessianTrace_frozen_sub_le hU hV hVU hα hα1 hR hκ hco hu heq hf h0 h1 h2
      hx hz (hxz.trans hρR)
    have h4 : ‖x - z‖ / R = σ * (‖x - z‖ / ρ) := by
      rw [hρ]
      field_simp
    rw [h4, Real.mul_rpow hσ.le (by positivity)] at h3
    rw [neg_sub_neg, abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    refine h3.trans_eq ?_
    ring
  have hGz : R ^ 2 * |-G z| ≤ Φ + κ * P₁ + κ * S := by
    have h3 : -G z = fderiv ℝ u z (b z) + c z * u z + -f z := by
      rw [← heq z hz]
      ring
    have h4 : R ^ 2 * |fderiv ℝ u z (b z)| ≤ P₁ * κ := by
      calc R ^ 2 * |fderiv ℝ u z (b z)| ≤ R ^ 2 * (‖fderiv ℝ u z‖ * ‖b z‖) := by
            gcongr
            exact (fderiv ℝ u z).le_opNorm _
        _ = R * ‖fderiv ℝ u z‖ * (R * ‖b z‖) := by ring
        _ ≤ _ := mul_le_mul (h1 z hz) (hco.norm_drift_le z hz) (by positivity) hP₁
    have h5 : R ^ 2 * |c z * u z| ≤ κ * S := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul (hco.abs_potential_le z hz) (h0 z hz) (abs_nonneg _) hκ
    rw [h3]
    refine (mul_le_mul_of_nonneg_left (abs_add_three _ _ _) (by positivity)).trans ?_
    rw [abs_neg, mul_add, mul_add]
    linarith [hf0 z hz]
  refine ⟨hosc, ?_⟩
  have h3 : ρ ^ 2 * |-G z| ≤ σ ^ 2 * (Φ + κ * P₁ + κ * S) := by
    calc ρ ^ 2 * |-G z| = σ ^ 2 * (R ^ 2 * |-G z|) := by rw [hρ]; ring
      _ ≤ _ := by gcongr
  have h4 : ρ ^ 2 * (σ ^ α * M' / R ^ 2) = σ ^ (2 + α) * M' := by
    rw [hρ, Real.rpow_add hσ, Real.rpow_two]
    field_simp
  have h5 : σ ^ (2 + α) ≤ σ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (by linarith)
  have h6 : σ ^ (2 + α) * (Φ + 2 * κ * P₁ + κ * S) ≤ σ ^ 2 * (Φ + 2 * κ * P₁ + κ * S) := by
    gcongr
  rw [h4, hM', mul_add _ _ ((d + 1) * κ * P₂)]
  linarith

/-! ### The estimates -/

/-- The trace of the second differential is continuous. -/
theorem continuousOn_hessianTrace (A₀ : (𝔼 d) →L[ℝ] 𝔼 d) {U : Set (𝔼 d)} (hU : IsOpen U)
    {u : (𝔼 d) → ℝ} (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun x ↦ hessianTrace A₀ (fderiv ℝ (fderiv ℝ u) x)) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) U := h1.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold hessianTrace
  exact continuousOn_finsetSum _ fun i _ ↦
    (h2.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **The estimate at one point.** Let `|u| ≤ S`, `R |∇u| ≤ P₁` and `R² |D²u| ≤ P₂` on the ball
`B_{σR}(z)`, `σ ≤ 1`. Then the Taylor polynomial of degree two at `z` approximates `u` on all
smaller balls with an averaged error of the order `2 + α`. The size `Q` contains `P₂` only with the
factor `σ^{2+α}`, so that this term can be absorbed for small `σ`. -/
theorem exists_local_hessian_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (𝔼 d)) (z : 𝔼 d) (R σ κ Φ S P₁ P₂ : ℝ)
      (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d) (c f u : (𝔼 d) → ℝ), IsOpen U →
      closedBall z (σ * R) ⊆ U → 0 < R → 0 < σ → σ ≤ 1 → 0 ≤ κ →
      IsSchauderCoeff (closedBall z (σ * R)) α lam Lam κ R A b c → ContDiffOn ℝ 2 u U →
      (∀ x ∈ closedBall z (σ * R), hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) +
        fderiv ℝ u x (b x) + c x * u x = f x) →
      (∀ x ∈ closedBall z (σ * R), R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ closedBall z (σ * R), ∀ y ∈ closedBall z (σ * R),
        R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ closedBall z (σ * R), |u x| ≤ S) →
      (∀ x ∈ closedBall z (σ * R), R * ‖fderiv ℝ u x‖ ≤ P₁) →
      (∀ x ∈ closedBall z (σ * R), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ P₂) →
      σ ^ 2 * (R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖) ≤ C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
        2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) ∧
      ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
          ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (C * (S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ +
            2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂)) * (r / (σ * R)) ^ (2 + α)) := by
  obtain ⟨C₁, hC₁, happ⟩ := exists_quadratic_approximation d hα hα1 hlam Lam
  obtain ⟨K, hK, hcoeff⟩ := exists_quadratic_coeff_le (d : ℕ) one_le_two
  refine ⟨C₁ + K * (1 + C₁), by positivity, fun U z R σ κ Φ S P₁ P₂ A b c f u hU hsub hR hσ hσ1 hκ
    hco hu heq hf0 hf h0 h1 h2 ↦ ?_⟩
  set ρ := σ * R with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R := mul_le_of_le_one_left hR.le hσ1
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ0.le
  have hzU : z ∈ U := hsub hz
  have hbU : ball z ρ ⊆ U := ball_subset_closedBall.trans hsub
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 z hz)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f z|).trans (hf0 z hz)
  have hP₁ : 0 ≤ P₁ := (by positivity : (0 : ℝ) ≤ R * ‖fderiv ℝ u z‖).trans (h1 z hz)
  have hP₂ : 0 ≤ P₂ :=
    (by positivity : (0 : ℝ) ≤ R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖).trans (h2 z hz)
  set Q := S + σ ^ 2 * (2 * Φ + 3 * κ * P₁ + 2 * κ * S) + σ ^ (2 + α) * ((d + 1) * κ * P₂) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hSQ : S ≤ Q := by
    rw [hQ, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  set G := fun x ↦ hessianTrace (A z) (fderiv ℝ (fderiv ℝ u) x) with hG
  obtain ⟨hosc, hN⟩ := frozen_data_le hU (convex_closedBall z ρ) hsub hα.le hα1.le hR hκ hσ hσ1 hco
    hu heq hf0 hf h0 h1 h2 hz Subset.rfl
  set M' := Φ + 2 * κ * P₁ + κ * S + (d + 1) * κ * P₂ with hM'
  have hsol : IsWeakSolution ⟨ball z ρ, isOpen_ball⟩ (fun _ ↦ A z) 0 (fun x ↦ -G x) 0 u :=
    isWeakSolution_of_contDiffOn (A z) (hu.mono hbU)
      (memWkp_of_contDiffOn_of_isCompact (Ω := ⟨U, hU⟩) (hu.of_le one_le_two)
        (isCompact_closedBall z ρ) ball_subset_closedBall hsub)
  have hGm : AEStronglyMeasurable (fun x ↦ -G x) (volume.restrict (ball z ρ)) :=
    ((continuousOn_hessianTrace (A z) hU hu).mono hbU).neg.aestronglyMeasurable measurableSet_ball
  have huX : eLpNorm u 2 ((euclidean d).avgMeasure z ρ) ≤ ENNReal.ofReal S := by
    have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d) z hρ0
    have hum : AEStronglyMeasurable u ((euclidean d).avgMeasure z ρ) :=
      ((hu.continuousOn.mono hbU).aestronglyMeasurable measurableSet_ball).smul_measure _
    refine (eLpNorm_le_of_ae_bound (C := S) hum ?_).trans_eq (by simp)
    rw [CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) z hρ0]
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact h0 y (ball_subset_closedBall hy)
  obtain ⟨c₀, l₀, B₀, hB₀, hp⟩ := happ z ρ (-G z) (σ ^ α * M' / R ^ 2) S (A z) (fun x ↦ -G x) u hρ0
    (by positivity) hS (hco.lower z hz) (hco.upper z hz) hsol hGm
    ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx ↦
      hosc x (ball_subset_closedBall hx))) huX
  have hp' : ∀ r, 0 < r → r ≤ ρ → eLpNorm (u - quadPoly z c₀ l₀ B₀) 2
      ((euclidean d).avgMeasure z r) ≤ ENNReal.ofReal (C₁ * Q * (r / ρ) ^ (2 + α)) :=
    fun r hr hrρ ↦ (hp r hr hrρ).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  obtain ⟨hc₀, hl₀, hBz⟩ := quadPoly_eq_taylor_of_approx one_le_two hα hU hu hzU hρ0
    (by positivity) hB₀ hp'
  constructor
  · have h3 := hcoeff z ρ c₀ l₀ B₀ hρ0 hB₀
    have h4 : quadPoly z c₀ l₀ B₀ = u - (u - quadPoly z c₀ l₀ B₀) := by rw [sub_sub_cancel]
    have h5 := hp' ρ hρ0 le_rfl
    rw [div_self hρ0.ne', Real.one_rpow, mul_one] at h5
    rw [h4] at h3
    have h6 := h3.trans (mul_le_mul_right ((eLpNorm_sub_le one_le_two).trans
      (add_le_add huX h5)) _)
    rw [← ENNReal.ofReal_add hS (by positivity), ← ENNReal.ofReal_mul hK.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    have h7 : ρ ^ 2 * ‖B₀‖ ≤ _ := ((le_max_right _ _).trans (le_max_right _ _)).trans h6
    rw [← hBz]
    calc σ ^ 2 * (R ^ 2 * ‖B₀‖) = ρ ^ 2 * ‖B₀‖ := by rw [hρ]; ring
      _ ≤ K * (S + C₁ * Q) := h7
      _ ≤ K * (Q + C₁ * Q) + C₁ * Q := by
          have : K * (S + C₁ * Q) ≤ K * (Q + C₁ * Q) := by gcongr
          exact this.trans (le_add_of_nonneg_right (by positivity))
      _ = _ := by ring
  · intro r hr hrρ
    rw [← hc₀, ← hl₀, ← hBz]
    refine (hp' r hr hrρ).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)

/-- For given `a` there is a small `σ` with `a σ^α ≤ 1/4`. -/
theorem exists_mul_rpow_le {α a : ℝ} (hα : 0 < α) (_ha : 0 ≤ a) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 4 ∧ a * σ ^ α ≤ 1 / 4 := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_mul_rpow_le_of_pos hα a (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨σ, h1, h2.le, h3⟩

/-- The second differential of a `C²` function, multiplied by the square of a continuous weight, has
a maximum on compact sets. -/
theorem exists_weighted_max {U K : Set (𝔼 d)} (hU : IsOpen U) {u w : (𝔼 d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hKU : K ⊆ U) (hK : K.Nonempty) (hKc : IsCompact K)
    (hw : Continuous w) : ∃ z ∈ K, ∀ x ∈ K,
      w x ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ w z ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ := by
  obtain ⟨z, hz, hmax⟩ := hKc.exists_isMaxOn hK
    ((hw.pow 2).continuousOn.mul ((continuousOn_norm_fderiv_fderiv hU hu).mono hKU))
  exact ⟨z, hz, fun x hx ↦ hmax hx⟩

/-- **Interior bound of the second derivatives.** With `N = sup |u| + Φ`, where `Φ` is the size of
`f`, the second derivatives satisfy `R² |D²u| ≤ C N` in `B_{5R/8}(x₀)`. The proof looks at the point
where `(3R/4 − |x − x₀|)² |D²u(x)|` is maximal. -/
theorem exists_hessian_bound (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), 0 < R → IsSchauderCoeff (ball x₀ R) α lam Lam κ R A b c →
      ContDiffOn ℝ 2 u (ball x₀ R) →
      (∀ x ∈ ball x₀ R, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
        c x * u x = f x) →
      (∀ x ∈ ball x₀ R, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R, |u x| ≤ S) →
      ∀ x ∈ closedBall x₀ (5 / 8 * R), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ) := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam
  set τ := 1 / (48 * (C₁ * κ + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 4 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ C₁ * κ := by positivity
    linarith
  have hτκ : 12 * C₁ * κ * τ ≤ 1 / 4 := by
    rw [hτ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨σ, hσ, hσ1, hσκ⟩ := exists_mul_rpow_le (a := 4 * C₁ * ((d + 1) * κ)) hα (by positivity)
  set C₂ := 2 * (C₁ * (1 / σ ^ 2 + 2 + 6 * κ / τ + 2 * κ)) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨64 * C₂, by positivity, fun x₀ R Φ S A b c f u hR hco hu heq hf0 hf h0 ↦ ?_⟩
  have hx₀ : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 x₀ hx₀)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f x₀|).trans (hf0 x₀ hx₀)
  -- the maximum of the weighted second differential
  set Kc := closedBall x₀ (3 / 4 * R) with hKc
  have hKR : Kc ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  set D : (𝔼 d) → ℝ := fun x ↦ 3 / 4 * R - ‖x - x₀‖ with hD
  have hDnn : ∀ x ∈ Kc, 0 ≤ D x := fun x hx ↦ sub_nonneg.2 (mem_closedBall_iff_norm.1 hx)
  obtain ⟨z, hzK, hzmax⟩ := exists_weighted_max isOpen_ball hu hKR
    ⟨x₀, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x₀ (3 / 4 * R))
    (w := D) (by fun_prop)
  set S₂ := D z ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hmax : ∀ x ∈ Kc, D x ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ S₂ := hzmax
  have hmain : S₂ ≤ C₂ * (S + Φ) := by
    rcases (hDnn z hzK).eq_or_lt with hDz | hDz
    · rw [hS₂, ← hDz]
      have : 0 ≤ C₂ * (S + Φ) := by positivity
      simpa using this
    set δ := D z with hδ
    have hδR : δ ≤ R := by
      have := norm_nonneg (z - x₀)
      change 3 / 4 * R - ‖z - x₀‖ ≤ R
      linarith
    -- the bounds of the derivatives near the maximum
    have hnear : ∀ y ∈ closedBall z (δ / 2), y ∈ Kc ∧ δ / 2 ≤ D y := fun y hy ↦ by
      have h1 := mem_closedBall_iff_norm.1 hy
      have h2 : ‖y - x₀‖ ≤ ‖y - z‖ + ‖z - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 : δ = 3 / 4 * R - ‖z - x₀‖ := rfl
      constructor
      · rw [hKc, mem_closedBall_iff_norm]
        linarith
      · change δ / 2 ≤ 3 / 4 * R - ‖y - x₀‖
        linarith
    have hH : ∀ y ∈ closedBall z (δ / 2), δ ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 4 * S₂ :=
      fun y hy ↦ by
        obtain ⟨h1, h2⟩ := hnear y hy
        have h3 : (δ / 2) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ S₂ :=
          le_trans (by gcongr) (hmax y h1)
        linarith
    have hd : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (fderiv ℝ u) y :=
      fun y hy ↦ by
        have h1 := hu.contDiffAt (isOpen_ball.mem_nhds hy)
        exact ⟨h1.differentiableAt two_ne_zero,
          (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
    have hG : ∀ y ∈ closedBall z (δ / 4),
        δ * ‖fderiv ℝ u y‖ ≤ 2 * S / τ + 4 * τ * S₂ := fun y hy ↦ by
      have h1 : closedBall y (τ * δ) ⊆ closedBall z (δ / 2) := closedBall_subset_closedBall' (by
        have h2 : τ * δ ≤ 1 / 4 * δ := by gcongr
        linarith [mem_closedBall.1 hy])
      have h2 : ∀ w ∈ closedBall y (τ * δ), w ∈ ball x₀ R := fun w hw ↦ hKR (hnear w (h1 hw)).1
      have h3 := norm_fderiv_le_of_norm_fderiv_fderiv_le (K := 4 * S₂ / δ ^ 2)
        (by positivity : 0 < τ * δ) (fun w hw ↦ (hd w (h2 w hw)).1) (fun w hw ↦ (hd w (h2 w hw)).2)
        (fun w hw ↦ h0 w (h2 w hw)) fun w hw ↦ (le_div_iff₀' (by positivity)).2 (hH w (h1 hw))
      calc δ * ‖fderiv ℝ u y‖ ≤ δ * (2 * S / (τ * δ) + 4 * S₂ / δ ^ 2 * (τ * δ)) := by gcongr
        _ = _ := by field_simp
    have hV : closedBall z (σ * δ) ⊆ closedBall z (δ / 4) := closedBall_subset_closedBall (by
      have : σ * δ ≤ 1 / 4 * δ := by gcongr
      linarith)
    have hV2 : closedBall z (σ * δ) ⊆ closedBall z (δ / 2) :=
      hV.trans (closedBall_subset_closedBall (by linarith))
    have hVR : closedBall z (σ * δ) ⊆ ball x₀ R := fun y hy ↦ hKR (hnear y (hV2 hy)).1
    have hest := (hloc (ball x₀ R) z δ σ κ Φ S (2 * S / τ + 4 * τ * S₂) (4 * S₂) A b c f u
      isOpen_ball hVR hDz hσ (hσ1.trans (by norm_num)) hκ (hco.mono hα.le hκ hVR hDz hδR) hu
      (fun x hx ↦ heq x (hVR hx))
      (fun x hx ↦ le_trans (by gcongr) (hf0 x (hVR hx)))
      (fun x hx y hy ↦ le_trans (by gcongr) ((hf x (hVR hx) y (hVR hy)).trans (by gcongr)))
      (fun x hx ↦ h0 x (hVR hx)) (fun x hx ↦ hG x (hV hx)) fun x hx ↦ hH x (hV2 hx)).1
    rw [← hS₂] at hest
    have h1 : σ ^ (2 + α) = σ ^ 2 * σ ^ α := by rw [Real.rpow_add hσ, Real.rpow_two]
    have h2 : S₂ ≤ C₁ * (S / σ ^ 2 + 2 * Φ + 6 * κ / τ * S + 2 * κ * S) +
        12 * C₁ * κ * τ * S₂ + 4 * C₁ * ((d + 1) * κ) * σ ^ α * S₂ := by
      refine le_of_mul_le_mul_left (hest.trans_eq ?_) (by positivity : 0 < σ ^ 2)
      rw [h1]
      field_simp
      ring
    have h3 : 12 * C₁ * κ * τ * S₂ ≤ 1 / 4 * S₂ := by gcongr
    have h4 : 4 * C₁ * ((d + 1) * κ) * σ ^ α * S₂ ≤ 1 / 4 * S₂ := by gcongr
    have h5 : C₁ * (S / σ ^ 2 + 2 * Φ + 6 * κ / τ * S + 2 * κ * S) ≤
        C₁ * (1 / σ ^ 2 + 2 + 6 * κ / τ + 2 * κ) * (S + Φ) := by
      rw [mul_assoc C₁ _ (S + Φ)]
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      have h6 : 0 ≤ 1 / σ ^ 2 * Φ + 2 * S + 6 * κ / τ * Φ + 2 * κ * Φ := by positivity
      calc S / σ ^ 2 + 2 * Φ + 6 * κ / τ * S + 2 * κ * S ≤ S / σ ^ 2 + 2 * Φ + 6 * κ / τ * S +
            2 * κ * S + (1 / σ ^ 2 * Φ + 2 * S + 6 * κ / τ * Φ + 2 * κ * Φ) :=
            le_add_of_nonneg_right h6
        _ = _ := by ring
    rw [hC₂]
    linarith
  intro x hx
  have hx' := mem_closedBall_iff_norm.1 hx
  have h1 : R / 8 ≤ D x := by
    change R / 8 ≤ 3 / 4 * R - ‖x - x₀‖
    linarith
  have h2 : (R / 8) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ S₂ :=
    le_trans (by gcongr) (hmax x (closedBall_subset_closedBall (by linarith) hx))
  linarith

/-- **The Hölder bound of the second differential from the approximation by Taylor polynomials** on
a set `S`, with averages over `B_r(z) ∩ Ω`. The approximation is assumed for the radii `r ≤ σ R`,
and `D²u` is bounded on `S`. -/
theorem exists_hessian_holder_of_approx_within (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) {α : ℝ}
    (hα : 0 < α) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set (𝔼 d)) (u : (𝔼 d) → ℝ) (σ R M P : ℝ), 0 < σ → 0 < R → 0 ≤ M →
      0 ≤ P → HasInteriorBalls η (σ * R) Ω S → (∀ z ∈ S, ContDiffAt ℝ 2 u z) →
      (∀ z ∈ S, ∀ r, 0 < r → r ≤ σ * R →
        eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) s
          (((euclidean d).avgMeasure z r).restrict Ω) ≤
            ENNReal.ofReal (M * (r / (σ * R)) ^ (2 + α))) →
      (∀ z ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ P) →
      ∀ x ∈ S, ∀ y ∈ S, R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        ((1 / σ) ^ 2 * (C * M) * (1 / σ) ^ α + 2 * P * (2 / σ) ^ α) * (‖x - y‖ / R) ^ α := by
  obtain ⟨C, hC, hcomp⟩ := exists_hessian_sub_le_of_approx_within d hs α hη hη1
  refine ⟨C, hC, fun Ω S u σ R M P hσ hR hM hP hΩ hu happ hbd x hx y hy ↦ ?_⟩
  have hsymm : ∀ z ∈ S, ∀ v v', fderiv ℝ (fderiv ℝ u) z v v' = fderiv ℝ (fderiv ℝ u) z v' v :=
    fun z hz v v' ↦ ((hu z hz).isSymmSndFDerivAt (by simp)) v v'
  rw [show 2 / σ = 1 / (σ / 2) by field_simp, ← dist_eq_norm x y]
  refine le_mul_rpow_of_near hα.le hR (half_pos hσ) (by positivity) hP dist_nonneg ?_ fun h ↦ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ (fderiv ℝ u) x)
      (fderiv ℝ (fderiv ℝ u) y)) (sq_nonneg R)).trans ?_
    linarith [hbd x hx, hbd y hy]
  rcases eq_or_ne x y with rfl | hxy
  · have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x‖ = 0 := by
      rw [sub_self]
      exact ContinuousLinearMap.opNorm_zero
    rw [h1, mul_zero]
    positivity
  have h1 := hcomp Ω S x y (σ * R) M _ _ _ _ _ _ u hΩ hx hy (by positivity) hM (hsymm x hx)
    (hsymm y hy) (happ x hx) (happ y hy) (dist_pos.2 hxy) (by linarith)
  have h2 : (dist x y / (σ * R)) ^ α = (1 / σ) ^ α * (dist x y / R) ^ α := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, one_mul]
  rw [h2] at h1
  calc _ = (1 / σ) ^ 2 *
        ((σ * R) ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖) := by field_simp
    _ ≤ (1 / σ) ^ 2 * (C * M * ((1 / σ) ^ α * (dist x y / R) ^ α)) := by gcongr
    _ = _ := by ring

/-- The size of the frozen data at the scale `τ R`, `τ ≤ 1`, when the derivatives are bounded by
`K (S + Φ)`. -/
theorem frozen_size_le {S Φ κ K τ α : ℝ} (hS : 0 ≤ S) (hΦ : 0 ≤ Φ) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 ≤ α) :
    S + τ ^ 2 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) +
      τ ^ (2 + α) * ((d + 1) * κ * (K * (S + Φ))) ≤
        (1 + (2 + 3 * κ * K + 2 * κ) + (d + 1) * κ * K) * (S + Φ) := by
  have h1 : τ ^ (2 + α) ≤ 1 := Real.rpow_le_one hτ hτ1 (by positivity)
  calc _ ≤ S + 1 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) +
        1 * ((d + 1) * κ * (K * (S + Φ))) := by
        gcongr
        exact pow_le_one₀ hτ hτ1
    _ ≤ S + 1 * (2 * Φ + 3 * κ * (K * (S + Φ)) + 2 * κ * S) + 1 * ((d + 1) * κ * (K * (S + Φ))) +
          (Φ + 2 * S + 2 * κ * Φ) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- **Interior `C^{2,α}` estimate.** Let `u ∈ C²` solve `tr(A D²u) + b·∇u + c u = f` in `B_R(x₀)`,
where the coefficients are elliptic and Hölder continuous with the exponent `α ∈ (0, 1)`. Suppose
that `|u| ≤ S`, `R² |f| ≤ Φ` and `R² |f(x) − f(y)| ≤ Φ (|x − y|/R)^α`. Then in `B_{R/2}(x₀)`

`R |∇u| ≤ C (S + Φ)`, `R² |D²u| ≤ C (S + Φ)`, `R² |D²u(x) − D²u(y)| ≤ C (S + Φ) (|x − y|/R)^α`.

The constant depends only on `d`, `α`, the ellipticity constants and the bound `κ` of the
coefficients. No Hölder bound of `D²u` is assumed. -/
theorem exists_hessian_holder_estimate (d : ℕ+) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlam : 0 < lam) (Lam : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : 𝔼 d) (R Φ S : ℝ) (A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d) (b : (𝔼 d) → 𝔼 d)
      (c f u : (𝔼 d) → ℝ), 0 < R → IsSchauderCoeff (ball x₀ R) α lam Lam κ R A b c →
      ContDiffOn ℝ 2 u (ball x₀ R) →
      (∀ x ∈ ball x₀ R, hessianTrace (A x) (fderiv ℝ (fderiv ℝ u) x) + fderiv ℝ u x (b x) +
        c x * u x = f x) →
      (∀ x ∈ ball x₀ R, R ^ 2 * |f x| ≤ Φ) →
      (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, R ^ 2 * |f x - f y| ≤ Φ * (‖x - y‖ / R) ^ α) →
      (∀ x ∈ ball x₀ R, |u x| ≤ S) →
      (∀ x ∈ ball x₀ (R / 2), R * ‖fderiv ℝ u x‖ ≤ C * (S + Φ)) ∧
      (∀ x ∈ ball x₀ (R / 2), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + Φ)) ∧
      ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (S + Φ) * (‖x - y‖ / R) ^ α := by
  obtain ⟨C₁, hC₁, hloc⟩ := exists_local_hessian_estimate d hα hα1 hlam Lam
  obtain ⟨C₂, hC₂, hbd⟩ := exists_hessian_bound d hα hα1 hlam Lam hκ
  obtain ⟨C₃, hC₃, hhold⟩ := exists_hessian_holder_of_approx_within (d : ℕ) one_le_two hα one_pos
    le_rfl
  set C₄ := 32 + C₂ with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set C₅ := 1 + (2 + 3 * κ * C₄ + 2 * κ) + (d + 1) * κ * C₄ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₄ + ((1 / (1 / 16)) ^ 2 * (C₃ * (C₁ * C₅)) * (1 / (1 / 16)) ^ α +
    2 * C₄ * (2 / (1 / 16)) ^ α), by positivity,
    fun x₀ R Φ S A b c f u hR hco hu heq hf0 hf h0 ↦ ?_⟩
  have hx₀ : x₀ ∈ ball x₀ R := mem_ball_self hR
  have hS : 0 ≤ S := (abs_nonneg _).trans (h0 x₀ hx₀)
  have hΦ : 0 ≤ Φ := (by positivity : (0 : ℝ) ≤ R ^ 2 * |f x₀|).trans (hf0 x₀ hx₀)
  set N := S + Φ with hN
  have hN0 : 0 ≤ N := by positivity
  have hH := hbd x₀ R Φ S A b c f u hR hco hu heq hf0 hf h0
  have hd : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ u y ∧ DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y hy ↦ by
      have h1 := hu.contDiffAt (isOpen_ball.mem_nhds hy)
      exact ⟨h1.differentiableAt two_ne_zero,
        (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have hH' : ∀ x ∈ closedBall x₀ (9 / 16 * R), R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₄ * N :=
    fun x hx ↦ (hH x (closedBall_subset_closedBall (by linarith) hx)).trans (by
      gcongr
      linarith)
  have hG : ∀ x ∈ closedBall x₀ (9 / 16 * R), R * ‖fderiv ℝ u x‖ ≤ C₄ * N := fun x hx ↦ by
    have h1 : closedBall x (R / 16) ⊆ closedBall x₀ (5 / 8 * R) := closedBall_subset_closedBall' (by
      linarith [mem_closedBall.1 hx])
    have h2 : ∀ w ∈ closedBall x (R / 16), w ∈ ball x₀ R := fun w hw ↦
      closedBall_subset_ball (by linarith) (h1 hw)
    have h3 := norm_fderiv_le_of_norm_fderiv_fderiv_le (K := C₂ * N / R ^ 2)
      (by positivity : 0 < R / 16) (fun w hw ↦ (hd w (h2 w hw)).1) (fun w hw ↦ (hd w (h2 w hw)).2)
      (fun w hw ↦ h0 w (h2 w hw)) fun w hw ↦ (le_div_iff₀' (by positivity)).2 (hH w (h1 hw))
    calc R * ‖fderiv ℝ u x‖ ≤ R * (2 * S / (R / 16) + C₂ * N / R ^ 2 * (R / 16)) := by gcongr
      _ = 32 * S + C₂ * N / 16 := by
          field_simp
          ring
      _ ≤ _ := by
          have h4 : 0 ≤ C₂ * N := by positivity
          rw [hC₄, add_mul]
          linarith
  have hhalf : ball x₀ (R / 2) ⊆ closedBall x₀ (9 / 16 * R) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  -- the approximation by the Taylor polynomials
  have happ : ∀ z ∈ ball x₀ (R / 2), ∀ r, 0 < r → r ≤ 1 / 16 * R →
      eLpNorm (u - quadPoly z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) 2
        ((euclidean d).avgMeasure z r) ≤
          ENNReal.ofReal (C₁ * C₅ * N * (r / (1 / 16 * R)) ^ (2 + α)) := fun z hz r hr hrρ ↦ by
    have hV : closedBall z (1 / 16 * R) ⊆ closedBall x₀ (9 / 16 * R) :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])
    have hVR : closedBall z (1 / 16 * R) ⊆ ball x₀ R :=
      hV.trans (closedBall_subset_ball (by linarith))
    refine ((hloc (ball x₀ R) z R (1 / 16) κ Φ S (C₄ * N) (C₄ * N) A b c f u isOpen_ball hVR hR
      (by norm_num) (by norm_num) hκ (hco.mono hα.le hκ hVR hR le_rfl) hu
      (fun x hx ↦ heq x (hVR hx)) (fun x hx ↦ hf0 x (hVR hx))
      (fun x hx y hy ↦ hf x (hVR hx) y (hVR hy)) (fun x hx ↦ h0 x (hVR hx))
      (fun x hx ↦ hG x (hV hx)) fun x hx ↦ hH' x (hV hx)).2 r hr hrρ).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc C₁ C₅]
    gcongr
    exact frozen_size_le hS hΦ hκ hC₄0.le (by norm_num) (by norm_num) hα.le
  have hle : C₄ * N ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by positivity : 0 ≤ (1 / (1 / 16)) ^ 2 * (C₃ * (C₁ * C₅)) * (1 / (1 / 16)) ^ α +
      2 * C₄ * (2 / (1 / 16)) ^ α)) hN0
  refine ⟨fun x hx ↦ (hG x (hhalf hx)).trans hle, fun x hx ↦ (hH' x (hhalf hx)).trans hle,
    fun x hx y hy ↦ ?_⟩
  refine (hhold univ (ball x₀ (R / 2)) u (1 / 16) R (C₁ * C₅ * N) (C₄ * N) (by norm_num) hR
    (by positivity) (by positivity) (hasInteriorBalls_univ _ _)
    (fun z hz ↦ hu.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz)))
    (by simpa only [Measure.restrict_univ] using happ) (fun z hz ↦ hH' z (hhalf hz)) x hx y
      hy).trans ?_
  gcongr
  have : 0 ≤ C₄ * N := by positivity
  linarith

end EllipticRegularity

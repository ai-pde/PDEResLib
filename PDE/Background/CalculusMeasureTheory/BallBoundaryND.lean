import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.GeneralizedDivergence
import PDE.Background.CalculusMeasureTheory.DivergenceTheorem.SmoothBoundary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Balls have C¹ boundary in every dimension

This module specializes the fully proven `n`-dimensional divergence theorem of
`GeneralizedDivergenceStandalone` (which works in `EN m = ℝ^{m+1}`, modelled as
`WithLp 2 (EM m × ℝ)`) to open balls `Metric.ball x₀ r`.

Main results (all for `x₀ : EN m`, `0 < r`):

* `BallND.hasC1Boundary_ball_EN` — `HasC1Boundary (Metric.ball x₀ r)`: every point `p`
  of the sphere admits a cylinder chart, obtained by a rigid motion `y ↦ p + L y`
  (`L` a reflection sending the vertical unit vector to `(p - x₀)/r`) together with the
  graph `z ↦ √(r² − ‖z‖²) − r`, smoothly cut off outside the base ball of radius `r/2`.
* `BallND.isOutwardNormal_ball_EN` — `x ↦ (1/r) • (x - x₀)` is an outward unit normal
  field for the ball.
* Ball versions of the divergence theorem and of Green's identities with the boundary
  integral written over `Metric.sphere x₀ r` against `μHE[m]`:
  `BallND.divergence_theorem_ball`, `BallND.divergence_theorem_ball_vector_field`,
  `BallND.integral_laplacian_ball_eq_flux`, `BallND.green_first_identity_ball`,
  `BallND.green_second_identity_ball`.
-/

namespace GeneralizedDivergenceStandalone

namespace BallND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {m : ℕ}

/-! ### The vertical unit vector -/

/-- The vertical unit vector `(0, 1)` of `EN m` has norm one. -/
lemma norm_vertUnit : ‖(WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) : EN m)‖ = 1 := by
  have h_sq : ‖(WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) : EN m)‖ ^ 2 = 1 := by
    rw [norm_toLp_sq, norm_zero]
    norm_num
  have h := congrArg Real.sqrt h_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h

/-! ### The smooth spherical-cap graph -/

/-- A globally smooth (`C^∞`) function on `EM m` agreeing with the (lowered) spherical cap
`z ↦ √(R² − ‖z‖²) − R` on the base ball of radius `R/2`. -/
lemma exists_smooth_sphere_cap_extension (R : ℝ) (hR : 0 < R) :
    ∃ g : EM m → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z : EM m, ‖z‖ < R / 2 → g z = Real.sqrt (R ^ 2 - ‖z‖ ^ 2) - R := by
  have hr1 : 0 < R / 2 := half_pos hR
  have hr2 : R / 2 < 3 * R / 4 := by linarith
  let B : ContDiffBump (0 : EM m) :=
    { rIn := R / 2, rOut := 3 * R / 4, rIn_pos := hr1, rIn_lt_rOut := hr2 }
  refine ⟨fun z => B z * (Real.sqrt (R ^ 2 - ‖z‖ ^ 2) - R), ?_, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hx : ‖z‖ < R
    · have hpos : R ^ 2 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
      exact B.contDiff.contDiffAt.mul
        (((contDiffAt_const (c := R ^ 2)).sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos
          |>.sub (contDiffAt_const (c := R)))
    · push Not at hx
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hε : 0 < ‖z‖ - 3 * R / 4 := by linarith
      filter_upwards [Metric.ball_mem_nhds z hε] with y hy
      have hy_norm : ‖y‖ ≥ 3 * R / 4 := by
        have h1 : ‖z - y‖ < ‖z‖ - 3 * R / 4 := by
          have := Metric.mem_ball.mp hy; rwa [dist_comm, dist_eq_norm] at this
        linarith [norm_sub_norm_le z y]
      have hBy : (B : EM m → ℝ) y = 0 := by
        rw [← Function.notMem_support, B.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
        exact hy_norm
      simp only [hBy, zero_mul]
  · have h1 : (B : EM m → ℝ) z = 1 :=
      B.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hz.le)
    simp only [h1, one_mul]

/-! ### A rigid motion sending the vertical direction to a prescribed unit vector -/

/-- A linear isometry of `EN m` sending the vertical unit vector `(0, 1)` to `(1/R) • v`
where `‖v‖ = R` (a reflection, `Submodule.reflection_sub`). -/
lemma exists_linearIsometryEquiv_vertUnit (R : ℝ) (hR : 0 < R) (v : EN m) (hv : ‖v‖ = R) :
    ∃ L : EN m ≃ₗᵢ[ℝ] EN m,
      L (WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) : EN m) = (1 / R) • v := by
  have he2 : ‖(1 / R) • v‖ = 1 := by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hR)]
    exact div_mul_cancel₀ 1 hR.ne'
  refine ⟨Submodule.reflection
    (Submodule.span ℝ {((WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) : EN m) - (1 / R) • v)}).orthogonal,
    ?_⟩
  exact Submodule.reflection_sub (norm_vertUnit.trans he2.symm)

/-- Norm computation for the moved point: if `L (0,1) = (1/R) • v` with `‖v‖ = R`, then
`‖v + L y‖² = ‖y'‖² + (yₙ + R)²`. -/
lemma norm_add_map_sq (R : ℝ) (hR : 0 < R) (v : EN m) (L : EN m ≃ₗᵢ[ℝ] EN m)
    (hL : L (WithLp.toLp 2 ((0 : EM m), (1 : ℝ)) : EN m) = (1 / R) • v) (y : EN m) :
    ‖v + L y‖ ^ 2 = ‖horiz y‖ ^ 2 + (vert y + R) ^ 2 := by
  have hv : v = L (WithLp.toLp 2 ((0 : EM m), R)) := by
    have h1 : (1 / R) • v = L (WithLp.toLp 2 ((0 : EM m), (1 : ℝ))) := hL.symm
    calc v = (1 : ℝ) • v := by rw [one_smul]
         _ = (R * (1 / R)) • v := by
             congr 1
             exact (mul_one_div_cancel hR.ne').symm
         _ = R • ((1 / R) • v) := by rw [mul_smul]
         _ = R • L (WithLp.toLp 2 ((0 : EM m), (1 : ℝ))) := by rw [h1]
         _ = L (R • WithLp.toLp 2 ((0 : EM m), (1 : ℝ))) := by rw [← map_smul]
         _ = L (WithLp.toLp 2 ((0 : EM m), R)) := by
           congr 1
           change WithLp.toLp 2 (R • (0 : EM m), R • (1 : ℝ)) = _
           rw [smul_zero, smul_eq_mul, mul_one]
  have hy : y = WithLp.toLp 2 (horiz y, vert y) := rfl
  have h_sum : (WithLp.toLp 2 ((0 : EM m), R) : EN m) + WithLp.toLp 2 (horiz y, vert y)
      = WithLp.toLp 2 (horiz y, vert y + R) := by
    change WithLp.toLp 2 (0 + horiz y, R + vert y) = _
    rw [zero_add, add_comm]
  calc ‖v + L y‖ ^ 2
    _ = ‖L (WithLp.toLp 2 ((0 : EM m), R)) + L y‖ ^ 2 := by rw [hv]
    _ = ‖L (WithLp.toLp 2 ((0 : EM m), R) + y)‖ ^ 2 := by rw [← map_add]
    _ = ‖(WithLp.toLp 2 ((0 : EM m), R) : EN m) + y‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map]
    _ = ‖(WithLp.toLp 2 ((0 : EM m), R) : EN m) + WithLp.toLp 2 (horiz y, vert y)‖ ^ 2 := by
        conv_lhs => rw [hy]
    _ = ‖(WithLp.toLp 2 (horiz y, vert y + R) : EN m)‖ ^ 2 := by rw [h_sum]
    _ = ‖horiz y‖ ^ 2 + (vert y + R) ^ 2 := by rw [norm_toLp_sq]

/-! ### The ball has C¹ (indeed smooth) boundary -/

/-- **Smooth cylinder charts of the ball**: every point `p` of the sphere `∂B_R(x₀)` lies in the
neighbourhood of a cylinder chart of the ball whose graph function is `C^∞` (a rigid motion sends
the vertical direction to the radial direction `p − x₀`, and the sphere is locally the graph of
the smooth cap `z ↦ √(R² − ‖z‖²) − R`). -/
theorem exists_smooth_cylinderChart_ball_EN (x₀ : EN m) {R : ℝ} (hR : 0 < R) {p : EN m}
    (hp : p ∈ frontier (Metric.ball x₀ R)) :
    ∃ c : CylinderChart (Metric.ball x₀ R), ContDiff ℝ ∞ c.g ∧ p ∈ c.U := by
  have hp_norm : ‖p - x₀‖ = R := by
    rw [frontier_ball x₀ hR.ne'] at hp
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp hp
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_vertUnit R hR (p - x₀) hp_norm
  let T : EN m ≃ᵃⁱ[ℝ] EN m :=
    { toFun := fun y => p + L y,
      invFun := fun y => L.symm (y - p),
      left_inv := fun y => by simp,
      right_inv := fun y => by simp,
      linear := L.toLinearEquiv,
      norm_map := L.norm_map,
      map_vadd' := fun q w => by simp [map_add]; abel }
  obtain ⟨g, hg_smooth, hg_eq⟩ := exists_smooth_sphere_cap_extension (m := m) R hR
  have hr_pos : 0 < R / 2 := half_pos hR
  have h_norm_T : ∀ y : EN m, ‖T y - x₀‖ ^ 2 = ‖horiz y‖ ^ 2 + (vert y + R) ^ 2 := by
    intro y
    have : T y - x₀ = (p - x₀) + L y := by
      show p + L y - x₀ = (p - x₀) + L y
      abel
    rw [this]
    exact norm_add_map_sq R hR (p - x₀) L hL y
  have hnn : ∀ y : EN m, ‖horiz y‖ < R / 2 → 0 ≤ R ^ 2 - ‖horiz y‖ ^ 2 := by
    intro y hy
    nlinarith [norm_nonneg (horiz y), half_lt_self hR]
  have sqrt_lb : ∀ y : EN m, ‖horiz y‖ < R / 2 →
      R / 2 < Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) := by
    intro y hy
    calc R / 2 = Real.sqrt ((R / 2) ^ 2) := (Real.sqrt_sq hr_pos.le).symm
      _ < Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg (horiz y)])
  let c : CylinderChart (Metric.ball x₀ R) :=
    { T := T
      g := g
      r := R / 2
      ht := R / 2
      hr := hr_pos
      hht := hr_pos
      hg := hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      mem_frontier := fun y hy h_graph => by
        have hy_norm : ‖horiz y‖ < R / 2 := hy.1
        have h_vert : vert y = Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R := by
          rw [h_graph, hg_eq (horiz y) hy_norm]
        have h_Ty_sq : ‖T y - x₀‖ ^ 2 = R ^ 2 := by
          rw [h_norm_T y, h_vert]
          have : Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R + R =
                 Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) := by ring
          rw [this, Real.sq_sqrt (hnn y hy_norm)]
          ring
        have h_Ty : ‖T y - x₀‖ = R := by
          have := congrArg Real.sqrt h_Ty_sq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at this
        rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm]
        exact h_Ty
      mem_inside := fun y hy h_inside => by
        have hy_norm : ‖horiz y‖ < R / 2 := hy.1
        have h_vert_lt : vert y < Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R := by
          calc vert y < g (horiz y) := h_inside
            _ = Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R := hg_eq (horiz y) hy_norm
        have h_Ty_sq_lt : ‖T y - x₀‖ ^ 2 < R ^ 2 := by
          rw [h_norm_T y]
          have h_upper : vert y + R < Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) := by linarith
          have h_lower : -(Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2)) < vert y + R := by
            have h1 := (abs_lt.mp hy.2).1
            rw [hg_eq _ hy_norm] at h1
            linarith [sqrt_lb y hy_norm]
          have h2 : (vert y + R) ^ 2 < (Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2)) ^ 2 :=
            sq_lt_sq' h_lower h_upper
          linarith [Real.sq_sqrt (hnn y hy_norm)]
        have h_Ty_lt : ‖T y - x₀‖ < R := by
          have := Real.sqrt_lt_sqrt (sq_nonneg _) h_Ty_sq_lt
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le] at this
        rw [Metric.mem_ball, dist_eq_norm]
        exact h_Ty_lt
      mem_outside := fun y hy h_outside => by
        have hy_norm : ‖horiz y‖ < R / 2 := hy.1
        have h_vert_gt : Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R < vert y := by
          calc Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) - R = g (horiz y) := (hg_eq (horiz y) hy_norm).symm
            _ < vert y := h_outside
        have h_Ty_sq_gt : R ^ 2 < ‖T y - x₀‖ ^ 2 := by
          rw [h_norm_T y]
          have h1 : Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) < vert y + R := by linarith
          have h_lower : -(vert y + R) < Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2) := by
            have h2 := (abs_lt.mp hy.2).1
            rw [hg_eq _ hy_norm] at h2
            linarith [sqrt_lb y hy_norm]
          have h2 : (Real.sqrt (R ^ 2 - ‖horiz y‖ ^ 2)) ^ 2 < (vert y + R) ^ 2 :=
            sq_lt_sq' h_lower h1
          linarith [Real.sq_sqrt (hnn y hy_norm)]
        have h_Ty_gt : R < ‖T y - x₀‖ := by
          have := Real.sqrt_lt_sqrt (sq_nonneg R) h_Ty_sq_gt
          rwa [Real.sqrt_sq hR.le, Real.sqrt_sq (norm_nonneg _)] at this
        intro h_in
        rw [Metric.mem_ball, dist_eq_norm] at h_in
        linarith }
  refine ⟨c, hg_smooth, 0, ⟨?_, ?_⟩, ?_⟩
  · show ‖horiz (0 : EN m)‖ < R / 2
    have : horiz (0 : EN m) = 0 := rfl
    rw [this, norm_zero]
    exact hr_pos
  · have hg0 : g 0 = 0 := by
      rw [hg_eq 0 (by rw [norm_zero]; exact hr_pos)]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                 zero_pow, sub_zero, Real.sqrt_sq hR.le, sub_self]
    show |vert (0 : EN m) - g (horiz 0)| < R / 2
    have hv : vert (0 : EN m) = 0 := rfl
    have hh : horiz (0 : EN m) = 0 := rfl
    rw [hv, hh, hg0, sub_self, abs_zero]
    exact hr_pos
  · show p + L 0 = p
    simp

/-- **Open balls have `C¹` boundary** in every dimension `m + 1` (in the sense of the divergence
theorem). -/
theorem hasC1Boundary_ball_EN (x₀ : EN m) {R : ℝ} (hR : 0 < R) :
    HasC1Boundary (Metric.ball x₀ R) := fun _ hp =>
  let ⟨c, _, hpc⟩ := exists_smooth_cylinderChart_ball_EN x₀ hR hp
  ⟨c, hpc⟩

/-- **Balls have `Cᵏ` boundary** for every `k : ℕ∞` (cylinder charts with `Cᵏ` graph function). -/
theorem hasCkBoundary_ball_EN (k : ℕ∞) (x₀ : EN m) {R : ℝ} (hR : 0 < R) :
    HasCkBoundary k (Metric.ball x₀ R) := fun _ hp =>
  let ⟨c, hc, hpc⟩ := exists_smooth_cylinderChart_ball_EN x₀ hR hp
  ⟨c, hc.of_le (WithTop.coe_le_coe.mpr le_top), hpc⟩

/-- **Balls have smooth boundary**: every boundary point has a cylinder chart with a `C^∞` graph
function (`HasSmoothBoundary`, the formalisation of "smooth domain" for balls). -/
theorem hasSmoothBoundary_ball_EN (x₀ : EN m) {R : ℝ} (hR : 0 < R) :
    HasSmoothBoundary (Metric.ball x₀ R) := fun _ hp =>
  let ⟨c, hc, hpc⟩ := exists_smooth_cylinderChart_ball_EN x₀ hR hp
  ⟨c, hc, hpc⟩

/-! ### The outward unit normal of the ball -/

/-- The forward normal ray leaves the closed ball. -/
lemma ball_normal_forward_ray_outside {x₀ : EN m} {r : ℝ} (hr : 0 < r) {x : EN m}
    (hx : ‖x - x₀‖ = r) :
    ∀ᶠ (t : ℝ) in 𝓝[>] 0, x + t • r⁻¹ • (x - x₀) ∉ closure (Metric.ball x₀ r) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [closure_ball x₀ (ne_of_gt hr)]
  intro h_in
  rw [Metric.mem_closedBall, dist_eq_norm] at h_in
  have h_add : x + t • r⁻¹ • (x - x₀) - x₀ = (1 + t * r⁻¹) • (x - x₀) := by
    calc x + t • r⁻¹ • (x - x₀) - x₀
      _ = (x - x₀) + (t * r⁻¹) • (x - x₀) := by rw [add_sub_right_comm, smul_smul]
      _ = (1 : ℝ) • (x - x₀) + (t * r⁻¹) • (x - x₀) := by rw [one_smul]
      _ = (1 + t * r⁻¹) • (x - x₀) := by rw [add_smul]
  rw [h_add, norm_smul, Real.norm_eq_abs, hx] at h_in
  have h_pos : 0 < 1 + t * r⁻¹ := by
    have h_t_pos : 0 < t * r⁻¹ := mul_pos ht (inv_pos.mpr hr)
    linarith
  rw [abs_of_pos h_pos] at h_in
  have h_lt : r < (1 + t * r⁻¹) * r := by
    rw [add_mul, one_mul]
    have h_t_pos : 0 < t * r⁻¹ * r := by
      calc 0 < t := ht
        _ = t * 1 := (mul_one t).symm
        _ = t * (r⁻¹ * r) := by rw [inv_mul_cancel₀ (ne_of_gt hr)]
        _ = t * r⁻¹ * r := by rw [← mul_assoc]
    linarith
  linarith

/-- The backward normal ray enters the open ball. -/
lemma ball_normal_backward_ray_inside {x₀ : EN m} {r : ℝ} (hr : 0 < r) {x : EN m}
    (hx : ‖x - x₀‖ = r) :
    ∀ᶠ (t : ℝ) in 𝓝[>] 0, x - t • r⁻¹ • (x - x₀) ∈ Metric.ball x₀ r := by
  have h_nhds : Set.Iio r ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h_nhds] with t ht htr
  rw [Metric.mem_ball, dist_eq_norm]
  have h_sub : x - t • r⁻¹ • (x - x₀) - x₀ = (1 - t * r⁻¹) • (x - x₀) := by
    calc x - t • r⁻¹ • (x - x₀) - x₀
      _ = (x - x₀) - (t * r⁻¹) • (x - x₀) := by rw [sub_right_comm, smul_smul]
      _ = (1 : ℝ) • (x - x₀) - (t * r⁻¹) • (x - x₀) := by rw [one_smul]
      _ = (1 - t * r⁻¹) • (x - x₀) := by rw [sub_smul]
  rw [h_sub, norm_smul, Real.norm_eq_abs, hx]
  have h_pos : 0 ≤ 1 - t * r⁻¹ := by
    have h_tr : t * r⁻¹ ≤ 1 := by
      calc t * r⁻¹ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_right htr.le (inv_pos.mpr hr).le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
    linarith
  rw [abs_of_nonneg h_pos]
  have h_lt : (1 - t * r⁻¹) * r < r := by
    rw [sub_mul, one_mul]
    have h_t_pos : 0 < t * r⁻¹ * r := by
      calc 0 < t := ht
        _ = t * 1 := (mul_one t).symm
        _ = t * (r⁻¹ * r) := by rw [inv_mul_cancel₀ (ne_of_gt hr)]
        _ = t * r⁻¹ * r := by rw [← mul_assoc]
    linarith
  exact h_lt

/-- The radial direction is orthogonal to the tangent cone of the sphere. -/
lemma ball_normal_tangent_cone_orthogonal {x₀ : EN m} {r : ℝ} (hr : 0 < r) {x : EN m}
    (hx : ‖x - x₀‖ = r) {y : EN m}
    (hy : y ∈ tangentConeAt ℝ (frontier (Metric.ball x₀ r)) x) :
    ⟪r⁻¹ • (x - x₀), y⟫ = 0 := by
  rw [inner_smul_left]
  have h_zero : ⟪x - x₀, y⟫ = 0 := by
    obtain ⟨α, l, hl, cs, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
    have h_sphere : ∀ᶠ (n : α) in l, ‖x + d n - x₀‖ = r := by
      filter_upwards [hds] with n hn
      rw [frontier_ball x₀ (ne_of_gt hr)] at hn
      rw [← dist_eq_norm]
      exact Metric.mem_sphere.mp hn
    have h_algebra : (fun n ↦ ⟪x - x₀, cs n • d n⟫) =ᶠ[l] (fun n ↦ -(cs n * ‖d n‖ ^ 2 / 2)) := by
      filter_upwards [h_sphere] with n hn
      have h_add : x - x₀ + d n = x + d n - x₀ := by abel
      have h_sq : ‖x - x₀ + d n‖ ^ 2 = r ^ 2 := by rw [h_add, hn]
      have h_expand := norm_add_sq_real (x - x₀) (d n)
      rw [h_sq, hx] at h_expand
      have h_inner : ⟪x - x₀, d n⟫ = -(‖d n‖ ^ 2 / 2) := by linarith
      rw [inner_smul_right, h_inner]
      ring
    have h_lim_left : Filter.Tendsto (fun n ↦ ⟪x - x₀, cs n • d n⟫) l (𝓝 ⟪x - x₀, y⟫) :=
      Filter.Tendsto.inner tendsto_const_nhds hcd
    have h_lim_right : Filter.Tendsto (fun n ↦ -(cs n * ‖d n‖ ^ 2 / 2)) l (𝓝 0) := by
      have h_eq : (fun n ↦ -(cs n * ‖d n‖ ^ 2 / 2))
          = (fun n ↦ ⟪cs n • d n, d n⟫ * (-1 / 2)) := by
        ext n
        rw [real_inner_comm (d n) (cs n • d n), inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [h_eq]
      have h_lim : Filter.Tendsto (fun n ↦ ⟪cs n • d n, d n⟫ * (-1 / 2)) l
          (𝓝 (⟪y, (0 : EN m)⟫ * (-1 / 2))) :=
        Filter.Tendsto.mul (Filter.Tendsto.inner hcd hd0) tendsto_const_nhds
      have h_zero : ⟪y, (0 : EN m)⟫ * (-1 / 2) = 0 := by
        rw [inner_zero_right, zero_mul]
      rw [h_zero] at h_lim
      exact h_lim
    have h_lim_right_eq : Filter.Tendsto (fun n ↦ ⟪x - x₀, cs n • d n⟫) l (𝓝 0) :=
      Filter.Tendsto.congr' h_algebra.symm h_lim_right
    exact tendsto_nhds_unique h_lim_left h_lim_right_eq
  rw [h_zero, mul_zero]

/-- **The outward unit normal of the ball** is `x ↦ (1/r) • (x - x₀)`. -/
theorem isOutwardNormal_ball_EN (x₀ : EN m) {r : ℝ} (hr : 0 < r) :
    IsOutwardNormal (Metric.ball x₀ r) (fun x => (1 / r) • (x - x₀)) := by
  intro x hx
  have hx_sph : ‖x - x₀‖ = r := by
    rw [frontier_ball x₀ hr.ne'] at hx
    rw [← dist_eq_norm]
    exact Metric.mem_sphere.mp hx
  have h1r : (1 / r : ℝ) = r⁻¹ := one_div r
  simp only [h1r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx_sph,
      inv_mul_cancel₀ hr.ne']
  · intro y hy
    exact ball_normal_tangent_cone_orthogonal hr hx_sph hy
  · exact ball_normal_forward_ray_outside hr hx_sph
  · exact ball_normal_backward_ray_inside hr hx_sph

/-! ### Ball versions of the divergence theorem and Green's identities -/

/-- **Divergence theorem on a ball, directional form**:
`∫_{B(x₀,r)} Du·w = ∫_{S(x₀,r)} u ⟪(x−x₀)/r, w⟫ dS`. -/
theorem divergence_theorem_ball (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ r ⊆ O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) (w : EN m) :
    ∫ x in Metric.ball x₀ r, fderiv ℝ u x w
      = ∫ x in Metric.sphere x₀ r, u x * ⟪(1 / r) • (x - x₀), w⟫ ∂μHE[m] := by
  have hΩO : closure (Metric.ball x₀ r) ⊆ O := by
    rw [closure_ball x₀ hr.ne']
    exact hO'
  have h := divergence_theorem hm Metric.isOpen_ball Metric.isBounded_ball
    (hasC1Boundary_ball_EN x₀ hr) hO hΩO hu (isOutwardNormal_ball_EN x₀ hr) w
  rw [frontier_ball x₀ hr.ne'] at h
  exact h

/-- **Divergence theorem on a ball, flux form**:
`∫_{B(x₀,r)} div F = ∫_{S(x₀,r)} ⟪F, (x−x₀)/r⟫ dS`. -/
theorem divergence_theorem_ball_vector_field (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ r ⊆ O)
    {F : EN m → EN m} (hF : ContDiffOn ℝ 1 F O) :
    ∫ x in Metric.ball x₀ r, div F x
      = ∫ x in Metric.sphere x₀ r, ⟪F x, (1 / r) • (x - x₀)⟫ ∂μHE[m] := by
  have hΩO : closure (Metric.ball x₀ r) ⊆ O := by
    rw [closure_ball x₀ hr.ne']
    exact hO'
  have h := divergence_theorem_vector_field hm Metric.isOpen_ball Metric.isBounded_ball
    (hasC1Boundary_ball_EN x₀ hr) hO hΩO hF (isOutwardNormal_ball_EN x₀ hr)
  rw [frontier_ball x₀ hr.ne'] at h
  exact h

/-- **Gauss' theorem for the Laplacian on a ball**:
`∫_{B(x₀,r)} Δu = ∫_{S(x₀,r)} ⟪∇u, (x−x₀)/r⟫ dS`. -/
theorem integral_laplacian_ball_eq_flux (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ r ⊆ O)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ∫ x in Metric.ball x₀ r, laplacian u x
      = ∫ x in Metric.sphere x₀ r, ⟪gradient u x, (1 / r) • (x - x₀)⟫ ∂μHE[m] := by
  have hΩO : closure (Metric.ball x₀ r) ⊆ O := by
    rw [closure_ball x₀ hr.ne']
    exact hO'
  have h := integral_laplacian_eq_flux hm Metric.isOpen_ball Metric.isBounded_ball
    (hasC1Boundary_ball_EN x₀ hr) hO hΩO hu (isOutwardNormal_ball_EN x₀ hr)
  rw [frontier_ball x₀ hr.ne'] at h
  exact h

/-- **Green's first identity on a ball**:
`∫_{B(x₀,r)} (u Δv + ⟪∇u, ∇v⟫) = ∫_{S(x₀,r)} u ⟪∇v, (x−x₀)/r⟫ dS`. -/
theorem green_first_identity_ball (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ r ⊆ O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 1 u O) (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in Metric.ball x₀ r, (u x * laplacian v x + ⟪gradient u x, gradient v x⟫)
      = ∫ x in Metric.sphere x₀ r, u x * ⟪gradient v x, (1 / r) • (x - x₀)⟫ ∂μHE[m] := by
  have hΩO : closure (Metric.ball x₀ r) ⊆ O := by
    rw [closure_ball x₀ hr.ne']
    exact hO'
  have h := green_first_identity hm Metric.isOpen_ball Metric.isBounded_ball
    (hasC1Boundary_ball_EN x₀ hr) hO hΩO hu hv (isOutwardNormal_ball_EN x₀ hr)
  rw [frontier_ball x₀ hr.ne'] at h
  exact h

/-- **Green's second identity on a ball**:
`∫_{B(x₀,r)} (u Δv − v Δu) = ∫_{S(x₀,r)} u ⟪∇v, ν⟫ dS − ∫_{S(x₀,r)} v ⟪∇u, ν⟫ dS`
with `ν x = (x−x₀)/r`. -/
theorem green_second_identity_ball (hm : 0 < m) (x₀ : EN m) {r : ℝ} (hr : 0 < r)
    {O : Set (EN m)} (hO : IsOpen O) (hO' : Metric.closedBall x₀ r ⊆ O)
    {u v : EN m → ℝ} (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O) :
    ∫ x in Metric.ball x₀ r, (u x * laplacian v x - v x * laplacian u x)
      = (∫ x in Metric.sphere x₀ r, u x * ⟪gradient v x, (1 / r) • (x - x₀)⟫ ∂μHE[m])
        - ∫ x in Metric.sphere x₀ r, v x * ⟪gradient u x, (1 / r) • (x - x₀)⟫ ∂μHE[m] := by
  have hΩO : closure (Metric.ball x₀ r) ⊆ O := by
    rw [closure_ball x₀ hr.ne']
    exact hO'
  have h := green_second_identity hm Metric.isOpen_ball Metric.isBounded_ball
    (hasC1Boundary_ball_EN x₀ hr) hO hΩO hu hv (isOutwardNormal_ball_EN x₀ hr)
  rw [frontier_ball x₀ hr.ne'] at h
  exact h

end BallND

end GeneralizedDivergenceStandalone

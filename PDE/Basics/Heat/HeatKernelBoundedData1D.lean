import PDE.Basics.Heat.HeatSolution
import PDE.Basics.Heat.HeatSolutionProperty

/-!
# The heat kernel acting on bounded data (one space dimension)

For bounded measurable `g` the convolution `u = K_α(·,t) ∗ g` (`heatConvolutionHK α g`) is smooth
for `t > 0`, solves `u_t = α u_xx`, and its gradient obeys `|u_x| ≤ ‖g‖_∞ / √(π α t)`. We also record
integration by parts against `C¹` data with bounded derivative (`∫ ∂ₓK g = ∫ K g'`) and strict
bounds for data with values in `(0, 1]`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Heat

variable {α t x B : ℝ} {g : ℝ → ℝ}

/-! ### Helper infrastructure for bounded-data proofs -/

section BoundedHelpers

/-- Gaussian decay bound on HKx from `heatKernel_mixed_deriv_bound`. -/
private lemma abs_HKx_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |HKx α z t| ≤ C * Real.exp (-z ^ 2 / (8 * α * t)) := by
  obtain ⟨C, hC0, hC⟩ := heatKernel_mixed_deriv_bound hα (half_pos ht) 1 0
  exact ⟨C, hC0, fun z ↦ by
    have h := hC z t (by linarith)
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h; exact h⟩

/-- Gaussian decay bound on HKt from `heatKernel_mixed_deriv_bound`. -/
private lemma abs_HKt_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z τ : ℝ, t / 2 < τ →
      |HKt α z τ| ≤ C * Real.exp (-z ^ 2 / (8 * α * τ)) := by
  obtain ⟨C, hC0, hC⟩ := heatKernel_mixed_deriv_bound hα (half_pos ht) 0 1
  exact ⟨C, hC0, fun z τ hτ ↦ by
    have h := hC z τ hτ
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h; exact h⟩

/-- Gaussian decay bound on HKxx from `heatKernel_mixed_deriv_bound`. -/
private lemma abs_HKxx_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |HKxx α z t| ≤ C * Real.exp (-z ^ 2 / (8 * α * t)) := by
  obtain ⟨C, hC0, hC⟩ := heatKernel_mixed_deriv_bound hα (half_pos ht) 2 0
  exact ⟨C, hC0, fun z ↦ by
    have h := hC z t (by linarith)
    simp only [iteratedDeriv_zero, iteratedDeriv_succ] at h; exact h⟩

/-- Shift bound: for `|a| ≤ 1`, the Gaussian at `z - a` is bounded by a wider Gaussian at `z`. -/
private lemma exp_shift_bound {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z a : ℝ) (ha : |a| ≤ 1) :
    Real.exp (-(z - a) ^ 2 / (8 * α * t)) ≤
      Real.exp (1 / (8 * α * t)) * Real.exp (-z ^ 2 / (16 * α * t)) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp_of_le
  have ha2 : a ^ 2 ≤ 1 := by
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) ha
    _ = 1 := one_pow 2
  rw [show 1 / (8 * α * t) + -z ^ 2 / (16 * α * t) = (2 - z ^ 2) / (16 * α * t)
      from by field_simp; ring,
    show -(z - a) ^ 2 / (8 * α * t) = -(z - a) ^ 2 * 2 / (16 * α * t) from by ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (z - 2 * a)]) (by positivity)

/-- Generalized shift bound for any positive denominator. -/
private lemma exp_shift_bound_gen {c : ℝ} (hc : 0 < c) (z a : ℝ) (ha : |a| ≤ 1) :
    Real.exp (-(z - a) ^ 2 / c) ≤
      Real.exp (1 / c) * Real.exp (-z ^ 2 / (2 * c)) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp_of_le
  have ha2 : a ^ 2 ≤ 1 := by
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) ha
    _ = 1 := one_pow 2
  rw [show 1 / c + -z ^ 2 / (2 * c) = (2 - z ^ 2) / (2 * c) from by field_simp; ring,
    show -(z - a) ^ 2 / c = -(z - a) ^ 2 * 2 / (2 * c) from by ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (z - 2 * a)]) (by positivity)

/-- Integrability of translated Gaussian `exp(-(x-y)² * c)` for `c > 0`. -/
private lemma integrable_gauss (hα : 0 < α) (ht : 0 < t) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-(x - y) ^ 2 * c)) := by
  have hα' : (0:ℝ) < 1 / (4 * c) := by positivity
  have h_eq : (fun y ↦ Real.exp (-(x - y) ^ 2 * c))
    = fun y ↦ Real.sqrt (Real.pi / c) * heatKernel (1/(4*c)) (x - y) 1 := by
    ext y; unfold heatKernel
    have h1 : 4 * Real.pi * (1 / (4 * c)) * 1 = Real.pi / c := by field_simp
    rw [h1, one_div, mul_comm (√(Real.pi / c))⁻¹, ← div_eq_mul_inv, mul_div_cancel₀]
    · congr 1; field_simp
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [h_eq]; exact (integrable_heatKernel_slice hα' one_pos x).const_mul _

/-- Integrability of `heatKernel * g` for bounded measurable `g`. -/
private lemma integrable_heatKernel_mul_bounded {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (x : ℝ) :
    Integrable (fun y ↦ heatKernel α (x - y) t * g y) := by
  refine (integrable_heatKernel_mul_of_Linfty g hα ht hg hB (x := x)).mono' ?_ ?_
  · exact ((cont_heatKernel (α := α) (x := x) (t := t)).aestronglyMeasurable).mul hg
  · filter_upwards with y
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos α t hα ht), le_refl]

/-- Integrability of `HKx * g` (or `HKt * g` or `HKxx * g`) for bounded measurable `g`,
    using the Gaussian decay bound. -/
private lemma integrable_kernel_deriv_mul_bounded {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous (fun y ↦ f (x - y)))
    {C : ℝ} (hC : 0 ≤ C) (hC_bound : ∀ z, |f z| ≤ C * Real.exp (-z ^ 2 / (8 * α * t)))
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y ↦ f (x - y) * g y) := by
  have h_bound_fn : Integrable (fun y ↦ B * C * Real.exp (-(x - y) ^ 2 / (8 * α * t))) := by
    rw [show (fun y ↦ B * C * Real.exp (-(x - y) ^ 2 / (8 * α * t)))
      = fun y ↦ (B * C) * Real.exp (-(x - y) ^ 2 * (1 / (8 * α * t))) from by
        ext y; congr 1; ring]
    exact (integrable_gauss hα ht x (by positivity : (0:ℝ) < 1 / (8 * α * t))).const_mul _
  exact h_bound_fn.mono' (hf_cont.aestronglyMeasurable.mul hg) (Eventually.of_forall fun y ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    exact le_trans (mul_le_mul (hC_bound _) (hB y) (abs_nonneg _) (by positivity))
      (le_of_eq (by ring)))

/-- Half-line integral `∫_{Ioi 0} z * exp(-b z²) = 1/(2b)` via complex Gaussian. -/
private lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ z in Set.Ioi (0:ℝ), z * Real.exp (-b * z ^ 2) = 1 / (2 * b) := by
  have hb_c : 0 < (↑b : ℂ).re := by rwa [Complex.ofReal_re]
  have hC := integral_mul_cexp_neg_mul_sq hb_c
  have hR : ∫ z in Set.Ioi (0:ℝ), (z : ℂ) * Complex.exp (-(↑b) * (z : ℂ) ^ 2) =
      ↑(∫ z in Set.Ioi (0:ℝ), z * Real.exp (-b * z ^ 2)) := by
    change ∫ z, _ ∂volume.restrict (Set.Ioi 0) = _
    rw [show (fun z : ℝ ↦ (z : ℂ) * Complex.exp (-(↑b) * (z : ℂ) ^ 2))
        = (fun z : ℝ ↦ (↑(z * Real.exp (-b * z ^ 2)) : ℂ)) from by
      ext z; push_cast; ring]
    exact integral_ofReal
  rw [hR] at hC
  exact_mod_cast hC.trans
    (show (2 * (↑b : ℂ))⁻¹ = ↑(1 / (2 * b)) from by push_cast; field_simp)

end BoundedHelpers

/-- `∂ₓ (K ∗ g) = (∂ₓK) ∗ g` for bounded measurable `g`, `t > 0`. -/
theorem hasDerivAt_x_heatConvolutionHK_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    HasDerivAt (fun x' ↦ heatConvolutionHK α g x' t) (∫ y, HKx α (x - y) t * g y) x := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ := abs_HKx_le_gaussian hα ht (α := α) (t := t)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  set D := B * C₁ * Real.exp (1 / (8 * α * t))
  set bound : ℝ → ℝ := fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t))
  have mem_nhds : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
  have hF_meas : ∀ᶠ x' in 𝓝 x,
      AEStronglyMeasurable (fun y ↦ heatKernel α (x' - y) t * g y) volume := by
    filter_upwards [mem_nhds] with x' _
    exact ((cont_heatKernel (α := α) (x := x') (t := t)).aestronglyMeasurable).mul hg
  have hF_int := integrable_heatKernel_mul_bounded hα ht hg hB x
  have hF'_meas : AEStronglyMeasurable (fun y ↦ HKx α (x - y) t * g y) volume :=
    (cont_HKx hα ht).aestronglyMeasurable.mul hg
  have h_bound : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      ‖HKx α (x' - y) t * g y‖ ≤ bound y := by
    filter_upwards with y; intro x' hx'
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    rw [Real.norm_eq_abs]
    calc |HKx α (x' - y) t * g y|
        ≤ |HKx α (x' - y) t| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
      _ ≤ (C₁ * Real.exp (-(x' - y) ^ 2 / (8 * α * t))) * B :=
          mul_le_mul_of_nonneg_right (hC₁ _) hB_nn
      _ ≤ (C₁ * (Real.exp (1 / (8 * α * t)) * Real.exp (-(x - y) ^ 2 / (16 * α * t)))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul_of_nonneg_left
            (by rw [show x' - y = (x - y) - (x - x') from by ring]
                exact exp_shift_bound hα ht _ _ (by rw [abs_sub_comm]; exact hx'.le))
            hC₁nn
      _ = bound y := by ring
  have hbound_int : Integrable bound := by
    show Integrable (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t)))
    rw [show (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t)))
      = fun y ↦ D * Real.exp (-(x - y) ^ 2 * (1 / (16 * α * t))) from by ext y; congr 1; ring]
    exact (integrable_gauss hα ht x (by positivity)).const_mul D
  have h_diff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasDerivAt (fun x'' ↦ heatKernel α (x'' - y) t * g y)
        (HKx α (x' - y) t * g y) x' := by
    filter_upwards [diff_HKx_mul (α := α) (t := t) (x := x) g ht hα] with y hy x' hx'
    exact hy x' hx'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ heatKernel α (x' - y) t * g y) (F' := fun x' y ↦ HKx α (x' - y) t * g y) mem_nhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- `∂ₜ (K ∗ g) = (∂ₜK) ∗ g` for bounded measurable `g`, `t > 0`. -/
theorem hasDerivAt_t_heatConvolutionHK_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    HasDerivAt (fun τ ↦ heatConvolutionHK α g x τ) (∫ y, HKt α (x - y) t * g y) t := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ := abs_HKt_le_gaussian hα ht (α := α) (t := t)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  set D := B * C₁
  set bound : ℝ → ℝ := fun y ↦ D * Real.exp (-(x - y) ^ 2 / (12 * α * t))
  have t2_pos : t / 2 > 0 := by linarith
  have mem_nhds : Metric.ball t (t/2) ∈ 𝓝 t := Metric.ball_mem_nhds t t2_pos
  have τ_pos : ∀ τ ∈ Metric.ball t (t/2), τ > 0 := by
    intro τ hτ; rw [Metric.mem_ball, Real.dist_eq] at hτ; linarith [abs_sub_lt_iff.mp hτ]
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun y ↦ heatKernel α (x - y) τ * g y) volume := by
    filter_upwards [mem_nhds] with τ _
    exact ((cont_heatKernel (α := α) (x := x) (t := τ)).aestronglyMeasurable).mul hg
  have hF_int := integrable_heatKernel_mul_bounded hα ht hg hB x
  have hF'_meas : AEStronglyMeasurable (fun y ↦ HKt α (x - y) t * g y) volume :=
    (cont_HKt hα ht).aestronglyMeasurable.mul hg
  have h_bound : ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t/2),
      ‖HKt α (x - y) τ * g y‖ ≤ bound y := by
    filter_upwards with y; intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hτl : t / 2 < τ := by linarith [abs_sub_lt_iff.mp hτ]
    have hτu : τ < 3 * t / 2 := by linarith [abs_sub_lt_iff.mp hτ]
    rw [Real.norm_eq_abs]
    calc |HKt α (x - y) τ * g y|
        ≤ |HKt α (x - y) τ| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
      _ ≤ (C₁ * Real.exp (-(x - y) ^ 2 / (8 * α * τ))) * B :=
          mul_le_mul_of_nonneg_right (hC₁ _ _ hτl) hB_nn
      _ ≤ (C₁ * Real.exp (-(x - y) ^ 2 / (12 * α * t))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          apply mul_le_mul_of_nonneg_left _ hC₁nn
          apply Real.exp_le_exp_of_le
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith)
      _ = bound y := by ring
  have hbound_int : Integrable bound := by
    show Integrable (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (12 * α * t)))
    rw [show (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (12 * α * t)))
      = fun y ↦ D * Real.exp (-(x - y) ^ 2 * (1 / (12 * α * t))) from by ext y; congr 1; ring]
    exact (integrable_gauss hα ht x (by positivity)).const_mul D
  have h_diff : ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t/2),
      HasDerivAt (fun τ' ↦ heatKernel α (x - y) τ' * g y)
        (HKt α (x - y) τ * g y) τ := by
    filter_upwards [diff_HKt_mul (α := α) (x := x) (t := t) g ht hα] with y hy τ hτ
    exact hy τ hτ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ heatKernel α (x - y) x' * g y) (F' := fun x' y ↦ HKt α (x - y) x' * g y) mem_nhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- `∂ₓ ((∂ₓK) ∗ g) = (∂ₓₓK) ∗ g` for bounded measurable `g`, `t > 0`. -/
theorem hasDerivAt_xx_heatConvolutionHK_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    HasDerivAt (fun x' ↦ ∫ y, HKx α (x' - y) t * g y) (∫ y, HKxx α (x - y) t * g y) x := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ := abs_HKxx_le_gaussian hα ht (α := α) (t := t)
  obtain ⟨Cx, hCxnn, hCx⟩ := abs_HKx_le_gaussian hα ht (α := α) (t := t)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  set D := B * C₁ * Real.exp (1 / (8 * α * t))
  set bound : ℝ → ℝ := fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t))
  have mem_nhds : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
  have hF_meas : ∀ᶠ x' in 𝓝 x,
      AEStronglyMeasurable (fun y ↦ HKx α (x' - y) t * g y) volume := by
    filter_upwards [mem_nhds] with x' _
    exact ((cont_HKx (α := α) (x := x') hα ht).aestronglyMeasurable).mul hg
  have hF_int : Integrable (fun y ↦ HKx α (x - y) t * g y) :=
    integrable_kernel_deriv_mul_bounded hα ht (cont_HKx hα ht) hCxnn hCx hg hB_nn hB
  have hF'_meas : AEStronglyMeasurable (fun y ↦ HKxx α (x - y) t * g y) volume :=
    (cont_HKxx hα ht).aestronglyMeasurable.mul hg
  have h_bound : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      ‖HKxx α (x' - y) t * g y‖ ≤ bound y := by
    filter_upwards with y; intro x' hx'
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    rw [Real.norm_eq_abs]
    calc |HKxx α (x' - y) t * g y|
        ≤ |HKxx α (x' - y) t| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
      _ ≤ (C₁ * Real.exp (-(x' - y) ^ 2 / (8 * α * t))) * B :=
          mul_le_mul_of_nonneg_right (hC₁ _) hB_nn
      _ ≤ (C₁ * (Real.exp (1 / (8 * α * t)) * Real.exp (-(x - y) ^ 2 / (16 * α * t)))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul_of_nonneg_left
            (by rw [show x' - y = (x - y) - (x - x') from by ring]
                exact exp_shift_bound hα ht _ _ (by rw [abs_sub_comm]; exact hx'.le))
            hC₁nn
      _ = bound y := by ring
  have hbound_int : Integrable bound := by
    show Integrable (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t)))
    rw [show (fun y ↦ D * Real.exp (-(x - y) ^ 2 / (16 * α * t)))
      = fun y ↦ D * Real.exp (-(x - y) ^ 2 * (1 / (16 * α * t))) from by ext y; congr 1; ring]
    exact (integrable_gauss hα ht x (by positivity)).const_mul D
  have h_diff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasDerivAt (fun x'' ↦ HKx α (x'' - y) t * g y)
        (HKxx α (x' - y) t * g y) x' := by
    filter_upwards [diff_HKxx_mul (α := α) (t := t) (x := x) g ht hα] with y hy x' hx'
    exact hy x' hx'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x' y ↦ HKx α (x' - y) t * g y) (F' := fun x' y ↦ HKxx α (x' - y) t * g y) mem_nhds hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- **Heat equation** `u_t = α u_xx` for `u = K ∗ g`, bounded measurable `g`, `t > 0`. -/
theorem heat_eq_heatConvolutionHK_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    deriv (fun τ ↦ heatConvolutionHK α g x τ) t
      = α * deriv (fun x' ↦ deriv (fun x'' ↦ heatConvolutionHK α g x'' t) x') x := by
  have swap_t := hasDerivAt_t_heatConvolutionHK_of_bounded hα ht hg hB (x := x)
  have swap_x : ∀ x', HasDerivAt (fun x'' ↦ heatConvolutionHK α g x'' t)
      (∫ y, HKx α (x' - y) t * g y) x' := fun x' ↦
    hasDerivAt_x_heatConvolutionHK_of_bounded hα ht hg hB
  have swap_xx := hasDerivAt_xx_heatConvolutionHK_of_bounded hα ht hg hB (x := x)
  have hut : deriv (fun τ ↦ heatConvolutionHK α g x τ) t = ∫ y, HKt α (x - y) t * g y :=
    swap_t.deriv
  have hDx : (fun x' ↦ deriv (fun z ↦ heatConvolutionHK α g z t) x')
      = (fun x' ↦ ∫ y, HKx α (x' - y) t * g y) := funext fun x' ↦ (swap_x x').deriv
  have huxx : deriv (fun x' ↦ deriv (fun z ↦ heatConvolutionHK α g z t) x') x
      = ∫ y, HKxx α (x - y) t * g y := by
    rw [show (fun x' ↦ deriv (fun z ↦ heatConvolutionHK α g z t) x')
        = (fun x' ↦ ∫ y, HKx α (x' - y) t * g y) from hDx]
    exact swap_xx.deriv
  have HK_solves : ∀ y, HKt α (x - y) t = α * HKxx α (x - y) t := fun y ↦
    heatKernel_solves_heat_eq (hα := hα) (ht := ht) (x := x - y)
  -- Integrability for const_mul
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  obtain ⟨Cxx, hCxxnn, hCxx⟩ := abs_HKxx_le_gaussian hα ht (α := α) (t := t)
  have hxx_int : Integrable (fun y ↦ HKxx α (x - y) t * g y) :=
    integrable_kernel_deriv_mul_bounded hα ht (cont_HKxx hα ht) hCxxnn hCxx hg hB_nn hB
  calc deriv (fun τ ↦ heatConvolutionHK α g x τ) t
      = ∫ y, HKt α (x - y) t * g y := hut
    _ = ∫ y, α * (HKxx α (x - y) t * g y) := by
        congr 1; ext y; rw [HK_solves y]; ring
    _ = α * ∫ y, HKxx α (x - y) t * g y := integral_const_mul α _
    _ = α * deriv (fun x' ↦ deriv (fun z ↦ heatConvolutionHK α g z t) x') x := by
        rw [huxx]

/-- `K ∗ g` is `C²` in `x` for `t > 0`. -/
theorem contDiffAt_x_heatConvolutionHK_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    ContDiffAt ℝ 2 (fun x' ↦ heatConvolutionHK α g x' t) x := by
  apply ContDiff.contDiffAt
  rw [show (2 : ℕ∞ω) = ↑(1 : ℕ) + 1 from by norm_cast, contDiff_succ_iff_deriv]
  have hderiv : deriv (fun x' ↦ heatConvolutionHK α g x' t)
      = fun x' ↦ ∫ y, HKx α (x' - y) t * g y :=
    funext fun x' ↦ (hasDerivAt_x_heatConvolutionHK_of_bounded hα ht hg hB).deriv
  refine ⟨fun x' ↦ (hasDerivAt_x_heatConvolutionHK_of_bounded hα ht hg hB).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [hderiv]
  rw [show ((1 : ℕ) : ℕ∞ω) = ↑(0 : ℕ) + 1 from by norm_cast, contDiff_succ_iff_deriv]
  have hderiv2 : deriv (fun x' ↦ ∫ y, HKx α (x' - y) t * g y)
      = fun x' ↦ ∫ y, HKxx α (x' - y) t * g y :=
    funext fun x' ↦ (hasDerivAt_xx_heatConvolutionHK_of_bounded hα ht hg hB).deriv
  refine ⟨fun x' ↦ (hasDerivAt_xx_heatConvolutionHK_of_bounded hα ht hg hB).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [hderiv2, show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero]
  -- Continuous (fun x' ↦ ∫ y, HKxx(x'-y, t) * g y)
  obtain ⟨Cxx, hCxxnn, hCxx⟩ := abs_HKxx_le_gaussian hα ht (α := α) (t := t)
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  rw [continuous_iff_continuousAt]; intro x₀
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y ↦ B * Cxx * Real.exp (1 / (8 * α * t)) * Real.exp (-(x₀ - y) ^ 2 / (16 * α * t)))
    (Eventually.of_forall fun x' ↦
      ((cont_HKxx (α := α) (x := x') hα ht).aestronglyMeasurable).mul hg)
    ?_ ?_ ?_
  · -- Domination
    filter_upwards [Metric.ball_mem_nhds x₀ (show (0:ℝ) < 1 from by norm_num)] with x' hx'
    filter_upwards with y
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    rw [Real.norm_eq_abs, abs_mul]
    calc |HKxx α (x' - y) t| * |g y|
        ≤ (Cxx * Real.exp (-(x' - y) ^ 2 / (8 * α * t))) * B :=
          mul_le_mul (hCxx _) (hB y) (abs_nonneg _) (by positivity)
      _ ≤ (Cxx * (Real.exp (1 / (8 * α * t)) * Real.exp (-(x₀ - y) ^ 2 / (16 * α * t)))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul_of_nonneg_left
            (by rw [show x' - y = (x₀ - y) - (x₀ - x') from by ring]
                exact exp_shift_bound hα ht _ _ (by rw [abs_sub_comm]; exact hx'.le))
            hCxxnn
      _ = B * Cxx * Real.exp (1 / (8 * α * t)) * Real.exp (-(x₀ - y) ^ 2 / (16 * α * t)) := by ring
  · -- Integrability of bound
    rw [show (fun y ↦ B * Cxx * Real.exp (1 / (8 * α * t)) * Real.exp (-(x₀ - y) ^ 2 / (16 * α * t)))
      = fun y ↦ (B * Cxx * Real.exp (1 / (8 * α * t))) * Real.exp (-(x₀ - y) ^ 2 * (1 / (16 * α * t)))
      from by ext y; congr 1; ring]
    exact (integrable_gauss hα ht x₀ (by positivity)).const_mul _
  · -- Pointwise convergence
    filter_upwards with y
    show ContinuousAt (fun x₁ ↦ HKxx α (x₁ - y) t * g y) x₀
    have h1 : ContinuousAt (fun x₁ ↦ HKxx α (x₁ - y) t) x₀ := by
      simp_rw [HKxx_eq_derivative ht hα]
      fun_prop
    exact h1.mul continuousAt_const

/-- `K ∗ g` is jointly continuous on `ℝ × (0,∞)`. -/
theorem continuousOn_heatConvolutionHK_of_bounded (hα : 0 < α)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatConvolutionHK α g p.1 p.2) (univ ×ˢ Ioi 0) := by
  intro ⟨x₀, t₀⟩ ⟨_, ht₀⟩
  simp only [mem_Ioi, true_and] at ht₀
  apply ContinuousAt.continuousWithinAt
  show ContinuousAt (fun p : ℝ × ℝ ↦ heatConvolutionHK α g p.1 p.2) (x₀, t₀)
  -- Gaussian bound: ∀ z τ, τ > t₀/4 → heatKernel α z τ ≤ C₀ * exp(-z²/(8ατ))
  obtain ⟨C₀, hC₀nn, hC₀⟩ := heatKernel_mixed_deriv_bound hα (show 0 < t₀/4 by linarith) 0 0
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  unfold heatConvolutionHK
  set δ := min 1 (t₀ / 4) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  -- Dominating function: D * exp(-(x₀-y)²/(20αt₀))
  set D := B * C₀ * Real.exp (1 / (10 * α * t₀))
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y ↦ D * Real.exp (-(x₀ - y) ^ 2 / (20 * α * t₀)))
    (Eventually.of_forall fun p ↦
      ((cont_heatKernel (α := α) (x := p.1) (t := p.2)).aestronglyMeasurable).mul hg)
    ?_ ?_ ?_
  · -- Domination
    filter_upwards [Metric.ball_mem_nhds (x₀, t₀) hδ_pos] with ⟨x', t'⟩ hp
    filter_upwards with y
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Real.dist_eq] at hp1 hp2
    have hx' : |x' - x₀| < δ := hp1
    have ht' : |t' - t₀| < δ := hp2
    have hδ_le : δ ≤ t₀ / 4 := min_le_right 1 (t₀ / 4)
    have ht'_abs := abs_sub_lt_iff.mp ht'
    have ht'_lower : t₀ / 4 < t' := by linarith [ht'_abs.1]
    have ht'_upper : t' < 5 * t₀ / 4 := by linarith [ht'_abs.2]
    have hK_bound := hC₀ (x' - y) t' ht'_lower
    simp only [iteratedDeriv_zero] at hK_bound
    rw [Real.norm_eq_abs, abs_mul]
    calc |heatKernel α (x' - y) t'| * |g y|
        ≤ (C₀ * Real.exp (-(x' - y) ^ 2 / (8 * α * t'))) * B :=
          mul_le_mul hK_bound (hB y) (abs_nonneg _) (by positivity)
      _ ≤ (C₀ * Real.exp (-(x' - y) ^ 2 / (10 * α * t₀))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          apply mul_le_mul_of_nonneg_left _ hC₀nn
          exact Real.exp_le_exp_of_le (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith))
      _ ≤ (C₀ * (Real.exp (1 / (10 * α * t₀)) *
            Real.exp (-(x₀ - y) ^ 2 / (20 * α * t₀)))) * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          apply mul_le_mul_of_nonneg_left _ hC₀nn
          rw [show x' - y = (x₀ - y) - (x₀ - x') from by ring]
          have := exp_shift_bound_gen (c := 10 * α * t₀) (by positivity) (x₀ - y) (x₀ - x')
            (by rw [abs_sub_comm]; exact (hx'.trans_le (min_le_left 1 _)).le)
          rw [show 2 * (10 * α * t₀) = 20 * α * t₀ from by ring] at this
          exact this
      _ = D * Real.exp (-(x₀ - y) ^ 2 / (20 * α * t₀)) := by ring
  · -- Integrability of dominating function
    rw [show (fun y ↦ D * Real.exp (-(x₀ - y) ^ 2 / (20 * α * t₀)))
      = fun y ↦ D * Real.exp (-(x₀ - y) ^ 2 * (1 / (20 * α * t₀))) from by ext y; congr 1; ring]
    exact (integrable_gauss hα (by linarith) x₀ (by positivity)).const_mul D
  · -- Pointwise convergence: for each y, K(x'-y, t') g(y) → K(x₀-y, t₀) g(y)
    filter_upwards with y
    have : ContinuousAt (fun p : ℝ × ℝ ↦ heatKernel α (p.1 - y) p.2) (x₀, t₀) :=
      ((contDiffOn_heatKernel hα).continuousOn.continuousAt
        (isOpen_lt continuous_const continuous_snd |>.mem_nhds ht₀)).comp
        (f := fun p : ℝ × ℝ ↦ (p.1 - y, p.2))
        ((continuous_fst.sub continuous_const).prodMk continuous_snd |>.continuousAt)
    exact this.mul continuousAt_const

/-- `∫ |∂ₓK(z,t)| dz = 1/√(π α t)`. -/
theorem integral_abs_HKx (hα : 0 < α) (ht : 0 < t) :
    ∫ z, |HKx α z t| = 1 / Real.sqrt (Real.pi * α * t) := by
  have hC : 0 < 2 * α * t * Real.sqrt (4 * Real.pi * α * t) := by positivity
  -- Express |HKx| using the explicit formula
  have h_formula : (fun z : ℝ ↦ |HKx α z t|) =
      fun z ↦ 1 / (2 * α * t * Real.sqrt (4 * Real.pi * α * t)) *
        (|z| * Real.exp (-(1 / (4 * α * t)) * z ^ 2)) := by
    ext z
    rw [HKx_eq_derivative ht hα,
      show (1 / Real.sqrt (4 * Real.pi * α * t)) * (-(1 / (4 * α * t)) * (2 * z)) *
          Real.exp (-(z ^ 2) / (4 * α * t)) =
        -(z / (2 * α * t * Real.sqrt (4 * Real.pi * α * t))) *
          Real.exp (-(1 / (4 * α * t)) * z ^ 2) from by field_simp; ring,
      abs_mul, abs_neg, abs_div, abs_of_pos hC, abs_of_nonneg (Real.exp_nonneg _)]
    ring
  -- Rewrite the integral and pull out constant
  simp_rw [show (fun z ↦ |HKx α z t|) = fun z ↦
      1 / (2 * α * t * Real.sqrt (4 * Real.pi * α * t)) *
        (|z| * Real.exp (-(1 / (4 * α * t)) * z ^ 2)) from h_formula]
  rw [integral_const_mul]
  -- Compute ∫ |z| * exp(-(1/(4αt)) * z²) using symmetry + half-line integral
  have hb : (0:ℝ) < 1 / (4 * α * t) := by positivity
  set f : ℝ → ℝ := fun u ↦ u * Real.exp (-(1 / (4 * α * t)) * u ^ 2)
  rw [show (fun z : ℝ ↦ |z| * Real.exp (-(1 / (4 * α * t)) * z ^ 2)) =
      (fun z : ℝ ↦ f |z|) from by ext z; simp [f, sq_abs],
    show ∫ z : ℝ, f |z| = 2 * ∫ z in Set.Ioi (0:ℝ), f z from integral_comp_abs,
    show (f : ℝ → ℝ) = fun z ↦ z * Real.exp (-(1 / (4 * α * t)) * z ^ 2) from rfl,
    integral_Ioi_mul_exp_neg_mul_sq hb,
    show (4 : ℝ) * Real.pi * α * t = 2 ^ 2 * (Real.pi * α * t) from by ring,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp; ring

/-- **Gradient bound** `|∂ₓ(K ∗ g)(x,t)| ≤ B / √(π α t)` when `|g| ≤ B`. -/
theorem abs_deriv_x_heatConvolutionHK_le (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) :
    |deriv (fun x' ↦ heatConvolutionHK α g x' t) x| ≤ B / Real.sqrt (Real.pi * α * t) := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  -- Step 1: deriv = ∫ HKx(x-y,t) g(y) dy
  rw [(hasDerivAt_x_heatConvolutionHK_of_bounded hα ht hg hB).deriv]
  -- Step 2: |∫ HKx g| ≤ B ∫ |HKx(x-y,t)| dy = B / √(παt)
  obtain ⟨Cx, hCxnn, hCx⟩ := abs_HKx_le_gaussian hα ht (α := α) (t := t)
  have hint : Integrable (fun y ↦ HKx α (x - y) t * g y) :=
    integrable_kernel_deriv_mul_bounded hα ht (cont_HKx hα ht) hCxnn hCx hg hB_nn hB
  have hint_abs : Integrable (fun y ↦ |HKx α (x - y) t| * B) := by
    have h_bound : Integrable (fun y ↦ B * Cx * Real.exp (-(x - y) ^ 2 / (8 * α * t))) := by
      rw [show (fun y ↦ B * Cx * Real.exp (-(x - y) ^ 2 / (8 * α * t)))
        = fun y ↦ (B * Cx) * Real.exp (-(x - y) ^ 2 * (1 / (8 * α * t))) from by
          ext y; congr 1; ring]
      exact (integrable_gauss hα ht x (by positivity : (0:ℝ) < 1 / (8 * α * t))).const_mul _
    exact h_bound.mono'
      (((cont_HKx hα ht).abs.aestronglyMeasurable).mul aestronglyMeasurable_const)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hB_nn]
        calc |HKx α (x - y) t| * B ≤ Cx * Real.exp (-(x - y) ^ 2 / (8 * α * t)) * B :=
              mul_le_mul_of_nonneg_right (hCx _) hB_nn
          _ = B * Cx * Real.exp (-(x - y) ^ 2 / (8 * α * t)) := by ring)
  calc |∫ y, HKx α (x - y) t * g y|
      ≤ ∫ y, |HKx α (x - y) t * g y| := abs_integral_le_integral_abs
    _ = ∫ y, |HKx α (x - y) t| * |g y| := by congr 1; ext y; exact abs_mul _ _
    _ ≤ ∫ y, |HKx α (x - y) t| * B := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun y ↦ by positivity
        · exact hint_abs
        · exact Eventually.of_forall fun y ↦
            mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
    _ = B * ∫ y, |HKx α (x - y) t| := by
        rw [show (fun y ↦ |HKx α (x - y) t| * B) = fun y ↦ B * |HKx α (x - y) t| from by
          ext y; ring, integral_const_mul]
    _ = B * ∫ z, |HKx α z t| := by
        congr 1
        exact integral_sub_left_eq_self (fun z ↦ |HKx α z t|) volume x
    _ = B * (1 / Real.sqrt (Real.pi * α * t)) := by rw [integral_abs_HKx hα ht]
    _ = B / Real.sqrt (Real.pi * α * t) := by ring

/-- **Integration by parts**: `∫ ∂ₓK(x−y) g(y) dy = ∫ K(x−y) g'(y) dy` for `C¹` data `g` with `g`
and `g'` bounded. -/
theorem integral_HKx_mul_eq_integral_heatKernel_mul_deriv (hα : 0 < α) (ht : 0 < t) {B' : ℝ}
    (hg : ContDiff ℝ 1 g) (hB : ∀ y, |g y| ≤ B) (hB' : ∀ y, |deriv g y| ≤ B') :
    ∫ y, HKx α (x - y) t * g y = ∫ y, heatKernel α (x - y) t * deriv g y := by
  -- HasDerivAt for K(x - y, t) w.r.t. y: d/dy[K(x-y,t)] = -HKx(x-y,t)
  have hu : ∀ y, HasDerivAt (fun y' ↦ heatKernel α (x - y') t) (-HKx α (x - y) t) y := by
    intro y
    have h1 : HasDerivAt (fun z ↦ heatKernel α z t) (HKx α (x - y) t) (x - y) := by
      have := hasDerivAt_heatKernel_x ht hα (x := x - y)
      rwa [← HKx_eq_derivative ht hα] at this
    have h2 : HasDerivAt (fun y' ↦ x - y') (-1 : ℝ) y := by
      have := (hasDerivAt_const y x).sub (hasDerivAt_id y); norm_num at this; exact this
    change HasDerivAt _ (-HKx α (x - y) t) y
    rw [show -HKx α (x - y) t = HKx α (x - y) t * -1 from by ring]
    exact h1.comp y h2
  -- HasDerivAt for g (g is C¹)
  have hv : ∀ y, HasDerivAt g (deriv g y) y :=
    fun y ↦ (hg.differentiable one_ne_zero).differentiableAt.hasDerivAt
  -- Integrability
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (g 0)) (hB 0)
  have hg_meas : AEStronglyMeasurable g := hg.continuous.aestronglyMeasurable
  have hg'_meas : AEStronglyMeasurable (deriv g) :=
    (hg.continuous_deriv le_rfl).aestronglyMeasurable
  -- K * g integrable
  have huv : Integrable (fun y ↦ heatKernel α (x - y) t * g y) :=
    integrable_heatKernel_mul_bounded hα ht hg_meas hB x
  -- K * g' integrable
  have huv' : Integrable (fun y ↦ heatKernel α (x - y) t * deriv g y) :=
    integrable_heatKernel_mul_bounded hα ht hg'_meas hB' x
  -- HKx * g integrable
  obtain ⟨Cx, hCxnn, hCx⟩ := abs_HKx_le_gaussian hα ht (α := α) (t := t)
  have hu'v_raw : Integrable (fun y ↦ HKx α (x - y) t * g y) :=
    integrable_kernel_deriv_mul_bounded hα ht (cont_HKx hα ht) hCxnn hCx hg_meas hB_nn hB
  -- (-HKx) * g integrable
  have hu'v : Integrable (fun y ↦ -HKx α (x - y) t * g y) :=
    hu'v_raw.neg.congr (Eventually.of_forall fun y ↦ by simp [Pi.neg_apply, neg_mul])
  -- Apply Mathlib's IBP: ∫ u * v' = -∫ u' * v
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y ↦ heatKernel α (x - y) t) (v := g)
    (u' := fun y ↦ -HKx α (x - y) t) (v' := deriv g)
    (fun y _ ↦ hu y) (fun y _ ↦ hv y) huv' hu'v huv
  -- ibp gives: ∫ K * g' = -∫ (-HKx) * g = ∫ HKx * g
  rw [ibp, show (fun y ↦ -HKx α (x - y) t * g y) =
    fun y ↦ -(HKx α (x - y) t * g y) from by ext y; ring, integral_neg, neg_neg]

/-- **Strict positivity**: `K ∗ f > 0` for continuous bounded `f > 0`. -/
theorem heatConvolutionHK_pos_of_pos (hα : 0 < α) (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    (hB : ∀ y, |f y| ≤ B) (hpos : ∀ y, 0 < f y) : 0 < heatConvolutionHK α f x t := by
  unfold heatConvolutionHK
  rw [integral_pos_iff_support_of_nonneg
    (fun y ↦ le_of_lt (mul_pos (heatKernel_pos α t hα ht) (hpos y)))
    (integrable_heatKernel_mul_bounded hα ht hf.aestronglyMeasurable hB x)]
  rw [show Function.support (fun y ↦ heatKernel α (x - y) t * f y) = univ from
    Set.eq_univ_of_forall fun y ↦ (mul_pos (heatKernel_pos α t hα ht) (hpos y)).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- **Strict upper bound**: `K ∗ f < 1` for continuous `0 ≤ f ≤ 1` with `f(y₀) < 1` somewhere. -/
theorem heatConvolutionHK_lt_one (hα : 0 < α) (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ y, 0 ≤ f y) (hle : ∀ y, f y ≤ 1) (hlt : ∃ y₀, f y₀ < 1) :
    heatConvolutionHK α f x t < 1 := by
  have h_mass : ∫ y, heatKernel α (x - y) t = 1 := heatKernel_mass_one_x_sub_y_even x hα ht
  have hf_abs : ∀ y, |f y| ≤ 1 := fun y ↦ by rw [abs_le]; exact ⟨by linarith [hnn y], hle y⟩
  have h_int_f : Integrable (fun y ↦ heatKernel α (x - y) t * f y) :=
    integrable_heatKernel_mul_bounded hα ht hf.aestronglyMeasurable hf_abs x
  have h_int_1mf : Integrable (fun y ↦ heatKernel α (x - y) t * (1 - f y)) := by
    have h1 := (integrable_heatKernel_slice hα ht x)
    exact (h1.sub h_int_f).congr (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
  -- 1 - u(x,t) = ∫ K(1-f) > 0
  unfold heatConvolutionHK
  suffices h_diff_pos : 0 < ∫ y, heatKernel α (x - y) t * (1 - f y) by
    have h_eq : ∫ y, heatKernel α (x - y) t * (1 - f y)
        = 1 - ∫ y, heatKernel α (x - y) t * f y := by
      rw [show (fun y ↦ heatKernel α (x - y) t * (1 - f y))
        = fun y ↦ heatKernel α (x - y) t - heatKernel α (x - y) t * f y from by ext y; ring]
      rw [integral_sub (integrable_heatKernel_slice hα ht x) h_int_f, h_mass]
    linarith
  rw [integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (heatKernel_pos α t hα ht).le (by linarith [hle y]))
    h_int_1mf]
  obtain ⟨y₀, hy₀⟩ := hlt
  have hopen : IsOpen {y | 0 < heatKernel α (x - y) t * (1 - f y)} :=
    isOpen_lt continuous_const
      ((cont_heatKernel (α := α) (x := x) (t := t)).mul (continuous_const.sub hf))
  have hy₀_mem : y₀ ∈ {y | 0 < heatKernel α (x - y) t * (1 - f y)} :=
    mul_pos (heatKernel_pos α t hα ht) (sub_pos.2 hy₀)
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨y₀, hy₀_mem⟩)
    (measure_mono fun y hy ↦ hy.ne')

end Heat

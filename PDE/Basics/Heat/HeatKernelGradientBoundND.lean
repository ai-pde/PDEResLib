import PDE.Basics.Heat.HeatSolutionND
import PDE.Basics.Heat.HeatSolutionPropertyND
import PDE.Basics.Heat.HeatKernelMomentsND

/-!
# Heat-kernel estimates for bounded data on `ℝⁿ`

For bounded measurable `g` (`|g| ≤ B`) and `u(x,t) = ∫ K_α(x−y,t) g(y) dy = heatConvolutionHKND α g x t`
we prove, for `t > 0`:

* differentiation under the integral in `x`
  (`hasFDerivAt_x_heatConvolutionHKND_of_bounded`, `gradient_heatConvolutionHKND_of_bounded`:
  `∇u(x,t) = ∫ g(y) ∇K(x−y,t) dy`), in `t`
  (`hasDerivAt_t_heatConvolutionHKND_of_bounded`), and for the Hessian
  (`hasFDerivAt_gradient_heatConvolutionHKND_of_bounded`), all via
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` with Gaussian dominating functions;
* the heat equation `u_t = α Δu` (`heat_eq_heatConvolutionHKND_of_bounded`);
* the `L¹` norm of the kernel gradient: `∫ ‖∇K(z,t)‖ dz = gradKernelL1Const n α / √t`
  (`integral_norm_HKgradND`), by the scaling `z = √t w`;
* the **gradient bound** `‖∇u(x,t)‖ ≤ gradKernelL1Const n α · B / √t`
  (`norm_gradient_heatConvolutionHKND_le`);
* the sup bound `|u(x,t)| ≤ B` (`abs_heatConvolutionHKND_le_of_bounded`).

The dominating functions are all of the form `C · exp(−‖x−y‖²/c)`; the key auxiliary facts are the
shift bound `exp(−‖z−a‖²/c) ≤ exp(1/c) exp(−‖z‖²/(2c))` for `‖a‖ ≤ 1`
(`exp_neg_norm_sq_shift_le`) and Gaussian decay of `∇K`, `∂ₜK`, `∇²K`.
-/

open MeasureTheory Filter Topology Set InnerProductSpace

namespace Heat

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

/-! ### Gaussian domination toolkit -/

section GaussianDomination

/-- Translated Gaussians are integrable. -/
lemma integrable_exp_neg_norm_sq_div {c : ℝ} (hc : 0 < c) (x : E n) :
    Integrable (fun y : E n ↦ Real.exp (-‖x - y‖ ^ 2 / c)) := by
  have h4 : (0 : ℝ) < c / 4 := by positivity
  have h_eq : (fun y : E n ↦ Real.exp (-‖x - y‖ ^ 2 / c)) =
      fun y ↦ Real.sqrt (4 * Real.pi * 1 * (c / 4)) ^ n * heatKernelND 1 (x - y) (c / 4) := by
    ext y; unfold heatKernelND
    have hne : Real.sqrt (4 * Real.pi * 1 * (c / 4)) ^ n ≠ 0 := by positivity
    rw [show (4 : ℝ) * 1 * (c / 4) = c from by ring]
    field_simp
  rw [h_eq]
  exact (integrable_heatKernelND_slice one_pos h4 x).const_mul _

/-- Shift bound: for `‖a‖ ≤ 1`, `exp(−‖z−a‖²/c) ≤ exp(1/c) · exp(−‖z‖²/(2c))`. -/
lemma exp_neg_norm_sq_shift_le {c : ℝ} (hc : 0 < c) (z a : E n) (ha : ‖a‖ ≤ 1) :
    Real.exp (-‖z - a‖ ^ 2 / c) ≤ Real.exp (1 / c) * Real.exp (-‖z‖ ^ 2 / (2 * c)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp_of_le
  have h1 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
    calc ‖z‖ = ‖(z - a) + a‖ := by congr 1; abel
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
  have h2 : ‖z‖ ^ 2 ≤ 2 * ‖z - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg (z - a), norm_nonneg a, sq_nonneg (‖z - a‖ - ‖a‖)]
  have h3 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have e1 : 1 / c + -‖z‖ ^ 2 / (2 * c) = (2 - ‖z‖ ^ 2) / (2 * c) := by
    field_simp; ring
  have e2 : -‖z - a‖ ^ 2 / c = (-2 * ‖z - a‖ ^ 2) / (2 * c) := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- `‖z‖ e^{−‖z‖²/c} ≤ √(2c) · e^{−‖z‖²/(2c)}`-type bound: `‖z‖ exp(−‖z‖²/c) ≤ √(c/2) · exp(−‖z‖²/(2c))`.
We only record the existence of the constant. -/
lemma norm_mul_exp_neg_norm_sq_le {c : ℝ} (hc : 0 < c) (z : E n) :
    ‖z‖ * Real.exp (-‖z‖ ^ 2 / c) ≤ (Real.sqrt (1 / (2 * c)))⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * c)) := by
  have hε : (0 : ℝ) < 1 / (2 * c) := by positivity
  have h_split : Real.exp (-‖z‖ ^ 2 / c) =
      Real.exp (-(1 / (2 * c) * ‖z‖ * ‖z‖)) * Real.exp (-‖z‖ ^ 2 / (2 * c)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h_split, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have h := Real.abs_mulExpNegMulSq_le hε (x := ‖z‖)
  rw [Real.mulExpNegSq_apply] at h
  exact le_trans (le_abs_self _) h

/-- `‖z‖² e^{−‖z‖²/c} ≤ (c/e) · e^{−‖z‖²/(2c)}`. -/
lemma norm_sq_mul_exp_neg_norm_sq_le' {c : ℝ} (hc : 0 < c) (z : E n) :
    ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / c) ≤
      (Real.exp (-1) / (1 / (2 * c))) * Real.exp (-‖z‖ ^ 2 / (2 * c)) := by
  have hb : (0 : ℝ) < 1 / (2 * c) := by positivity
  have h_split : Real.exp (-‖z‖ ^ 2 / c) =
      Real.exp (-(1 / (2 * c) * ‖z‖ ^ 2)) * Real.exp (-‖z‖ ^ 2 / (2 * c)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_sq_mul_exp_neg_mul_norm_sq_le hb ‖z‖) (Real.exp_nonneg _)

/-- Integrability of `g(y) • F(x − y)` for bounded measurable `g` and a continuous kernel `F` with
Gaussian decay. -/
lemma integrable_smul_gaussianKernel_of_bounded {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E n → G} (hF : Continuous F) {C c : ℝ} (hc : 0 < c)
    (hFb : ∀ z, ‖F z‖ ≤ C * Real.exp (-‖z‖ ^ 2 / c))
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    Integrable (fun y ↦ g y • F (x - y)) := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hC_nn : 0 ≤ C := by
    have := hFb 0; have h0 : 0 ≤ ‖F 0‖ := norm_nonneg _
    have : 0 ≤ C * Real.exp (-‖(0 : E n)‖ ^ 2 / c) := le_trans h0 this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ((integrable_exp_neg_norm_sq_div hc x).const_mul (B * C)).mono'
    (hg.smul (hF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |g y| * ‖F (x - y)‖ ≤ B * (C * Real.exp (-‖x - y‖ ^ 2 / c)) :=
        mul_le_mul (hB y) (hFb _) (norm_nonneg _) hB_nn
    _ = B * C * Real.exp (-‖x - y‖ ^ 2 / c) := by ring

/-- Uniform-in-`x'` domination on the unit ball: `|g(y)| ‖F(x' − y)‖ ≤ B C e^{1/c} e^{−‖x−y‖²/(2c)}`. -/
lemma norm_smul_gaussianKernel_le_of_mem_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E n → G} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hFb : ∀ z, ‖F z‖ ≤ C * Real.exp (-‖z‖ ^ 2 / c))
    (hB : ∀ y, |g y| ≤ B) (x : E n) :
    ∀ y, ∀ x' ∈ Metric.ball x 1,
      ‖g y • F (x' - y)‖ ≤ (B * C * Real.exp (1 / c)) * Real.exp (-‖x - y‖ ^ 2 / (2 * c)) := by
  intro y x' hx'
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  rw [norm_smul, Real.norm_eq_abs]
  calc |g y| * ‖F (x' - y)‖ ≤ B * (C * Real.exp (-‖x' - y‖ ^ 2 / c)) :=
        mul_le_mul (hB y) (hFb _) (norm_nonneg _) hB_nn
    _ ≤ B * (C * (Real.exp (1 / c) * Real.exp (-‖x - y‖ ^ 2 / (2 * c)))) := by
        apply mul_le_mul_of_nonneg_left _ hB_nn
        apply mul_le_mul_of_nonneg_left _ hC
        rw [show x' - y = (x - y) - (x - x') from by abel]
        exact exp_neg_norm_sq_shift_le hc _ _ (by rw [norm_sub_rev]; exact hx'.le)
    _ = (B * C * Real.exp (1 / c)) * Real.exp (-‖x - y‖ ^ 2 / (2 * c)) := by ring

end GaussianDomination

/-! ### Gaussian decay of the kernel gradient -/

/-- `‖∇K(z,t)‖ = (1/(2αt)) K(z,t) ‖z‖`. -/
lemma norm_HKgradND_eq (hα : 0 < α) (ht : 0 < t) (z : E n) :
    ‖HKgradND α z t‖ = 1 / (2 * α * t) * (heatKernelND α z t * ‖z‖) := by
  rw [HKgradND_eq_derivative ht hα, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * α * t)),
    abs_of_nonneg (Real.exp_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (4 * Real.pi * α * t) ^ n)]
  unfold heatKernelND; ring

/-- Gaussian decay of `∇K`: `‖∇K(z,t)‖ ≤ C exp(−‖z‖²/(8αt))`. -/
lemma norm_HKgradND_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n, ‖HKgradND α z t‖ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * α * t)) := by
  refine ⟨1 / (2 * α * t) * (1 / Real.sqrt (4 * Real.pi * α * t) ^ n) *
    (Real.sqrt (1 / (2 * (4 * α * t))))⁻¹, by positivity, fun z ↦ ?_⟩
  rw [norm_HKgradND_eq hα ht]
  unfold heatKernelND
  have h := norm_mul_exp_neg_norm_sq_le (by positivity : (0 : ℝ) < 4 * α * t) z
  rw [show (2 : ℝ) * (4 * α * t) = 8 * α * t from by ring] at h ⊢
  calc 1 / (2 * α * t) * (1 / Real.sqrt (4 * Real.pi * α * t) ^ n * Real.exp (-‖z‖ ^ 2 / (4 * α * t)) * ‖z‖)
      = 1 / (2 * α * t) * (1 / Real.sqrt (4 * Real.pi * α * t) ^ n) *
        (‖z‖ * Real.exp (-‖z‖ ^ 2 / (4 * α * t))) := by ring
    _ ≤ 1 / (2 * α * t) * (1 / Real.sqrt (4 * Real.pi * α * t) ^ n) *
        ((Real.sqrt (1 / (8 * α * t)))⁻¹ * Real.exp (-‖z‖ ^ 2 / (8 * α * t))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-! ### Differentiation under the integral in `x` -/

/-- Integrability of `K(x−y,t) g(y)` for bounded measurable `g`. -/
lemma integrable_heatKernelND_mul_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    Integrable (fun y ↦ heatKernelND α (x - y) t * g y) := by
  refine (integrable_heatKernelND_mul_of_Linfty g hα ht hg hB (x := x)).mono'
    (cont_heatKernelND.aestronglyMeasurable.mul hg) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernelND_bound_pointwise hα ht y).1]

/-- `z ↦ ∇K(z,t)` is continuous. -/
lemma continuous_HKgradND (hα : 0 < α) (ht : 0 < t) :
    Continuous (fun z : E n ↦ HKgradND α z t) := by
  have h : (fun z : E n ↦ HKgradND α z t) = fun z ↦
      (-(1 / (2 * α * t)) * Real.exp (-‖z‖ ^ 2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n)) • z :=
    funext fun z ↦ HKgradND_eq_derivative ht hα
  rw [h]; fun_prop

/-- Integrability of `g(y) • ∇K(x−y,t)` for bounded measurable `g`. -/
lemma integrable_smul_HKgradND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    Integrable (fun y ↦ g y • HKgradND α (x - y) t) := by
  obtain ⟨C, hC, hCb⟩ := norm_HKgradND_le_gaussian (n := n) hα ht
  exact integrable_smul_gaussianKernel_of_bounded (continuous_HKgradND hα ht)
    (by positivity : (0 : ℝ) < 8 * α * t) hCb hg hB x

/-- **Differentiation under the integral in `x`** for bounded measurable data:
`D_x u(x,t) = ∫ g(y) ⟨∇K(x−y,t), ·⟩ dy`. -/
theorem hasFDerivAt_x_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    HasFDerivAt (fun x' ↦ heatConvolutionHKND α g x' t)
      (∫ y, g y • (toDual ℝ (E n)) (HKgradND α (x - y) t)) x := by
  obtain ⟨C, hC, hCb⟩ := norm_HKgradND_le_gaussian (n := n) hα ht
  have hc : (0 : ℝ) < 8 * α * t := by positivity
  set F : E n → (E n →L[ℝ] ℝ) := fun z ↦ (toDual ℝ (E n)) (HKgradND α z t) with hF_def
  have hFb : ∀ z : E n, ‖F z‖ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * α * t)) :=
    fun z ↦ by rw [hF_def, LinearIsometryEquiv.norm_map]; exact hCb z
  have hF_meas : ∀ᶠ x' in 𝓝 x,
      AEStronglyMeasurable (fun y ↦ heatKernelND α (x' - y) t * g y) volume :=
    Eventually.of_forall fun x' ↦ cont_heatKernelND.aestronglyMeasurable.mul hg
  have hF_int : Integrable (fun y ↦ heatKernelND α (x - y) t * g y) :=
    integrable_heatKernelND_mul_of_bounded hα ht hg hB x
  have hF'_meas : AEStronglyMeasurable (fun y ↦ g y • F (x - y)) volume :=
    hg.smul (((toDual ℝ (E n)).continuous.comp (continuous_HKgradND hα ht)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      ‖g y • F (x' - y)‖ ≤ (B * C * Real.exp (1 / (8 * α * t))) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * (8 * α * t))) :=
    Eventually.of_forall fun y ↦ norm_smul_gaussianKernel_le_of_mem_ball hc hC hFb hB x y
  have h_int : Integrable (fun y : E n ↦ (B * C * Real.exp (1 / (8 * α * t))) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * (8 * α * t)))) :=
    (integrable_exp_neg_norm_sq_div (by positivity) x).const_mul _
  have h_diff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' ↦ heatKernelND α (x'' - y) t * g y) (g y • F (x' - y)) x' :=
    diff_HKgradND_mul g ht hα
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x' y ↦ heatKernelND α (x' - y) t * g y) (F' := fun x' y ↦ g y • F (x' - y))
    (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound h_int h_diff

/-- **Gradient under the integral**: `∇u(x,t) = ∫ g(y) ∇K(x−y,t) dy` for bounded measurable `g`. -/
theorem gradient_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    gradient (fun x' ↦ heatConvolutionHKND α g x' t) x = ∫ y, g y • HKgradND α (x - y) t := by
  unfold gradient
  rw [(hasFDerivAt_x_heatConvolutionHKND_of_bounded hα ht hg hB x).fderiv]
  have h_eq : (fun y ↦ g y • (toDual ℝ (E n)) (HKgradND α (x - y) t)) =
      fun y ↦ toDual ℝ (E n) (g y • HKgradND α (x - y) t) := by
    funext y; exact (map_smul (toDual ℝ (E n)) (g y) (HKgradND α (x - y) t)).symm
  have h2 : ∫ y, (toDual ℝ (E n)) (g y • HKgradND α (x - y) t) =
      (toDual ℝ (E n)) (∫ y, g y • HKgradND α (x - y) t) :=
    (toDual ℝ (E n)).toLinearIsometry.integral_comp_comm _
  rw [h_eq, h2]
  exact LinearIsometryEquiv.symm_apply_apply (toDual ℝ (E n)) _

/-- `u(·,t)` is differentiable in `x` for `t > 0`. -/
theorem differentiableAt_x_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    DifferentiableAt ℝ (fun x' ↦ heatConvolutionHKND α g x' t) x :=
  (hasFDerivAt_x_heatConvolutionHKND_of_bounded hα ht hg hB x).differentiableAt

/-! ### The `L¹` norm of the kernel gradient -/

/-- The dimensional constant `C(n,α) = (1/(2α)) ∫ K_α(z,1) ‖z‖ dz`, so that
`∫ ‖∇K_α(z,t)‖ dz = C(n,α)/√t`. -/
noncomputable def gradKernelL1Const (n : ℕ) (α : ℝ) : ℝ :=
  (∫ z : E n, heatKernelND α z 1 * ‖z‖) / (2 * α)

lemma gradKernelL1Const_nonneg (hα : 0 < α) : 0 ≤ gradKernelL1Const n α := by
  unfold gradKernelL1Const
  apply div_nonneg _ (by positivity)
  exact integral_nonneg fun z ↦ mul_nonneg (heatKernelND_pos α 1 hα one_pos).le (norm_nonneg _)

/-- `y ↦ ‖∇K(x−y,t)‖` is integrable. -/
lemma integrable_norm_HKgradND_slice (hα : 0 < α) (ht : 0 < t) (x : E n) :
    Integrable (fun y ↦ ‖HKgradND α (x - y) t‖) := by
  have h := integrable_smul_HKgradND_of_bounded (g := fun _ ↦ (1 : ℝ)) (B := 1) hα ht
    aestronglyMeasurable_const (fun _ ↦ by simp) x
  simp only [one_smul] at h
  exact h.norm

/-- `∫ ‖∇K(z,t)‖ dz = C(n,α)/√t` (scaling `z = √t w`). -/
theorem integral_norm_HKgradND (hn : 0 < n) (hα : 0 < α) (ht : 0 < t) :
    ∫ z : E n, ‖HKgradND α z t‖ = gradKernelL1Const n α / Real.sqrt t := by
  simp_rw [norm_HKgradND_eq hα ht]
  rw [integral_const_mul]
  have h1 := integral_heatKernelND_mul_norm_rpow hn hα ht (p := 1) zero_le_one
  simp only [Real.rpow_one] at h1
  rw [h1, show (1 : ℝ) / 2 = ((1 : ℝ) / 2) from rfl, ← Real.sqrt_eq_rpow]
  unfold gradKernelL1Const
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hts : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
  rw [show (1 : ℝ) / (2 * α * t) = 1 / (2 * α * (Real.sqrt t * Real.sqrt t)) from by rw [← hts]]
  field_simp

/-! ### The gradient bound -/

/-- **Gradient bound**: `‖∇u(x,t)‖ ≤ C(n,α) B / √t` for `|g| ≤ B`. -/
theorem norm_gradient_heatConvolutionHKND_le (hn : 0 < n) (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    ‖gradient (fun x' ↦ heatConvolutionHKND α g x' t) x‖ ≤ gradKernelL1Const n α * B / Real.sqrt t := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  rw [gradient_heatConvolutionHKND_of_bounded hα ht hg hB x]
  calc ‖∫ y, g y • HKgradND α (x - y) t‖
      ≤ ∫ y, ‖g y • HKgradND α (x - y) t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖HKgradND α (x - y) t‖ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _)
          ((integrable_norm_HKgradND_slice hα ht x).const_mul B)
          (Eventually.of_forall fun y ↦ ?_)
        show ‖g y • HKgradND α (x - y) t‖ ≤ B * ‖HKgradND α (x - y) t‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
    _ = B * ∫ z, ‖HKgradND α z t‖ := by
        rw [integral_const_mul]; congr 1
        exact integral_sub_left_eq_self (fun z ↦ ‖HKgradND α z t‖) volume x
    _ = gradKernelL1Const n α * B / Real.sqrt t := by
        rw [integral_norm_HKgradND hn hα ht]; ring

/-- **Sup bound**: `|u(x,t)| ≤ B` for `|g| ≤ B` (reuse of `heatND_maximum_principle`). -/
theorem abs_heatConvolutionHKND_le_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    |heatConvolutionHKND α g x t| ≤ B :=
  heatND_maximum_principle x hα ht hg.aemeasurable hB

/-! ### Time derivative under the integral -/

/-- Gaussian decay of `∂ₜK(z,τ)`, uniformly for `τ ∈ (t/2, 3t/2)`. -/
lemma abs_HKtND_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : E n), ∀ τ ∈ Metric.ball t (t / 2),
      |HKtND α z τ| ≤ C * Real.exp (-‖z‖ ^ 2 / (12 * α * t)) := by
  set P₀ : ℝ := 1 / Real.sqrt (4 * Real.pi * α * (t / 2)) ^ n with hP₀
  have hP₀_nn : 0 ≤ P₀ := by positivity
  refine ⟨P₀ * (n / t) + P₀ * (1 / (α * t ^ 2)) * (Real.exp (-1) / (1 / (2 * (6 * α * t)))),
    by positivity, fun z τ hτ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hτ
  have hτ1 : t / 2 < τ := by linarith [abs_sub_lt_iff.mp hτ]
  have hτ2 : τ < 3 * t / 2 := by linarith [abs_sub_lt_iff.mp hτ]
  have hτ_pos : 0 < τ := by linarith
  rw [HKtND_eq_derivative hα hτ_pos]
  set P : ℝ := 1 / Real.sqrt (4 * Real.pi * α * τ) ^ n with hP
  set e : ℝ := Real.exp (-‖z‖ ^ 2 / (4 * α * τ)) with he
  set e₆ : ℝ := Real.exp (-‖z‖ ^ 2 / (6 * α * t)) with he₆
  set e₁₂ : ℝ := Real.exp (-‖z‖ ^ 2 / (2 * (6 * α * t))) with he₁₂
  have hP_le : P ≤ P₀ := mono_CoeffND (by positivity) hα hτ1.le
  have hP_nn : 0 ≤ P := by positivity
  have he_le : e ≤ e₆ := by
    apply Real.exp_le_exp_of_le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have he₆_le : e₆ ≤ e₁₂ := by
    apply Real.exp_le_exp_of_le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have he_nn : 0 ≤ e := Real.exp_nonneg _
  have he₆_nn : 0 ≤ e₆ := Real.exp_nonneg _
  have hz := norm_sq_mul_exp_neg_norm_sq_le' (by positivity : (0 : ℝ) < 6 * α * t) z
  -- term 1
  have h1 : |(-((n : ℝ) / (2 * τ)) * P) * e| ≤ P₀ * (n / t) * e₁₂ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (2 * τ)),
      abs_of_nonneg hP_nn, abs_of_nonneg he_nn]
    have hn_le : (n : ℝ) / (2 * τ) ≤ n / t :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) ht (by linarith)
    calc (n : ℝ) / (2 * τ) * P * e ≤ (n / t) * P₀ * e₁₂ :=
          mul_le_mul (mul_le_mul hn_le hP_le hP_nn (by positivity)) (he_le.trans he₆_le) he_nn
            (by positivity)
      _ = P₀ * (n / t) * e₁₂ := by ring
  -- term 2
  have h2 : |P * ((1 / (4 * α)) * (1 / τ ^ 2) * ‖z‖ ^ 2) * e| ≤
      P₀ * (1 / (α * t ^ 2)) * (Real.exp (-1) / (1 / (2 * (6 * α * t)))) * e₁₂ := by
    rw [abs_of_nonneg (by positivity)]
    have hτ_sq : 1 / τ ^ 2 ≤ 4 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc P * ((1 / (4 * α)) * (1 / τ ^ 2) * ‖z‖ ^ 2) * e
        ≤ P₀ * ((1 / (4 * α)) * (4 / t ^ 2) * ‖z‖ ^ 2) * e₆ := by
          apply mul_le_mul (mul_le_mul hP_le _ (by positivity) hP₀_nn) he_le he_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_sq (by positivity))
            (sq_nonneg _)
      _ = P₀ * (1 / (α * t ^ 2)) * (‖z‖ ^ 2 * e₆) := by
          have : α ≠ 0 := hα.ne'
          have : t ≠ 0 := ht.ne'
          field_simp
      _ ≤ P₀ * (1 / (α * t ^ 2)) * ((Real.exp (-1) / (1 / (2 * (6 * α * t)))) * e₁₂) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  calc |(-((n : ℝ) / (2 * τ)) * P) * e + P * ((1 / (4 * α)) * (1 / τ ^ 2) * ‖z‖ ^ 2) * e|
      ≤ |(-((n : ℝ) / (2 * τ)) * P) * e| + |P * ((1 / (4 * α)) * (1 / τ ^ 2) * ‖z‖ ^ 2) * e| :=
        abs_add_le _ _
    _ ≤ P₀ * (n / t) * e₁₂ +
        P₀ * (1 / (α * t ^ 2)) * (Real.exp (-1) / (1 / (2 * (6 * α * t)))) * e₁₂ := add_le_add h1 h2
    _ = _ := by rw [he₁₂, show (2 : ℝ) * (6 * α * t) = 12 * α * t from by ring]; ring

/-- **Differentiation under the integral in `t`** for bounded measurable data:
`∂ₜu(x,t) = ∫ ∂ₜK(x−y,t) g(y) dy`. -/
theorem hasDerivAt_t_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    HasDerivAt (fun τ ↦ heatConvolutionHKND α g x τ) (∫ y, HKtND α (x - y) t * g y) t := by
  obtain ⟨C, hC, hCb⟩ := abs_HKtND_le_gaussian (n := n) hα ht
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have mem_nhds : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (by positivity)
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun y ↦ heatKernelND α (x - y) τ * g y) volume :=
    Eventually.of_forall fun τ ↦ cont_heatKernelND.aestronglyMeasurable.mul hg
  have hF_int : Integrable (fun y ↦ heatKernelND α (x - y) t * g y) :=
    integrable_heatKernelND_mul_of_bounded hα ht hg hB x
  have hF'_meas : AEStronglyMeasurable (fun y ↦ HKtND α (x - y) t * g y) volume :=
    (meas_HKtND hα ht).mul hg
  have h_bound : ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t / 2),
      ‖HKtND α (x - y) τ * g y‖ ≤ (C * B) * Real.exp (-‖x - y‖ ^ 2 / (12 * α * t)) := by
    filter_upwards with y
    intro τ hτ
    rw [Real.norm_eq_abs, abs_mul]
    calc |HKtND α (x - y) τ| * |g y|
        ≤ (C * Real.exp (-‖x - y‖ ^ 2 / (12 * α * t))) * B :=
          mul_le_mul (hCb _ τ hτ) (hB y) (abs_nonneg _) (by positivity)
      _ = (C * B) * Real.exp (-‖x - y‖ ^ 2 / (12 * α * t)) := by ring
  have h_int : Integrable (fun y : E n ↦ (C * B) * Real.exp (-‖x - y‖ ^ 2 / (12 * α * t))) :=
    (integrable_exp_neg_norm_sq_div (by positivity) x).const_mul _
  have h_diff : ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t / 2),
      HasDerivAt (fun τ' ↦ heatKernelND α (x - y) τ' * g y) (HKtND α (x - y) τ * g y) τ :=
    diff_HKtND_mul g ht hα
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ y ↦ heatKernelND α (x - y) τ * g y) (F' := fun τ y ↦ HKtND α (x - y) τ * g y)
    mem_nhds hF_meas hF_int hF'_meas
    h_bound h_int h_diff).2

/-! ### Second derivatives and the heat equation -/

/-- `z ↦ ∇²K(z,t)` is continuous. -/
lemma continuous_HKhessianND : Continuous (fun z : E n ↦ HKhessianND α z t) := by
  have h : (fun z : E n ↦ HKhessianND α z t) =
      (fun y : E n ↦ HKhessianND α ((0 : E n) - y) t) ∘ (fun z ↦ -z) := by
    ext z; simp
  rw [h]
  exact cont_HKhessianND.comp continuous_neg

/-- Gaussian decay of the Hessian: `‖∇²K(z,t)‖ ≤ C exp(−‖z‖²/(8αt))`. -/
lemma norm_HKhessianND_le_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E n, ‖HKhessianND α z t‖ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * α * t)) := by
  set P : ℝ := 1 / Real.sqrt (4 * Real.pi * α * t) ^ n with hP
  have hP_nn : 0 ≤ P := by positivity
  refine ⟨(1 / (2 * α * t)) * P + (1 / (4 * α ^ 2 * t ^ 2)) * P *
    (Real.exp (-1) / (1 / (2 * (4 * α * t)))), by positivity, fun z ↦ ?_⟩
  set e : ℝ := Real.exp (-‖z‖ ^ 2 / (4 * α * t)) with he
  set e₈ : ℝ := Real.exp (-‖z‖ ^ 2 / (2 * (4 * α * t))) with he₈
  have he_nn : 0 ≤ e := Real.exp_nonneg _
  have he_le : e ≤ e₈ := by
    apply Real.exp_le_exp_of_le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hz := norm_sq_mul_exp_neg_norm_sq_le' (by positivity : (0 : ℝ) < 4 * α * t) z
  have h1 : ‖(-(1 / (2 * α * t)) * e * P) • ContinuousLinearMap.id ℝ (E n)‖ ≤
      (1 / (2 * α * t)) * P * e₈ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * α * t)), abs_of_nonneg he_nn,
      abs_of_nonneg hP_nn]
    calc 1 / (2 * α * t) * e * P * ‖ContinuousLinearMap.id ℝ (E n)‖
        ≤ 1 / (2 * α * t) * e * P * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ ≤ 1 / (2 * α * t) * e₈ * P * 1 := by gcongr
      _ = (1 / (2 * α * t)) * P * e₈ := by ring
  have h2 : ‖(((1 / (4 * α ^ 2 * t ^ 2)) * e * P) • innerSL ℝ z).smulRight z‖ ≤
      (1 / (4 * α ^ 2 * t ^ 2)) * P * (Real.exp (-1) / (1 / (2 * (4 * α * t)))) * e₈ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    calc 1 / (4 * α ^ 2 * t ^ 2) * e * P * ‖z‖ * ‖z‖
        = 1 / (4 * α ^ 2 * t ^ 2) * P * (‖z‖ ^ 2 * e) := by ring
      _ ≤ 1 / (4 * α ^ 2 * t ^ 2) * P * ((Real.exp (-1) / (1 / (2 * (4 * α * t)))) * e₈) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  calc ‖HKhessianND α z t‖
      ≤ ‖(-(1 / (2 * α * t)) * e * P) • ContinuousLinearMap.id ℝ (E n)‖ +
        ‖(((1 / (4 * α ^ 2 * t ^ 2)) * e * P) • innerSL ℝ z).smulRight z‖ := norm_add_le _ _
    _ ≤ (1 / (2 * α * t)) * P * e₈ +
        (1 / (4 * α ^ 2 * t ^ 2)) * P * (Real.exp (-1) / (1 / (2 * (4 * α * t)))) * e₈ :=
        add_le_add h1 h2
    _ = _ := by rw [he₈, show (2 : ℝ) * (4 * α * t) = 8 * α * t from by ring]; ring

/-- Integrability of `g(y) • ∇²K(x−y,t)` for bounded measurable `g`. -/
lemma integrable_smul_HKhessianND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    Integrable (fun y ↦ g y • HKhessianND α (x - y) t) := by
  obtain ⟨C, hC, hCb⟩ := norm_HKhessianND_le_gaussian (n := n) hα ht
  exact integrable_smul_gaussianKernel_of_bounded continuous_HKhessianND
    (by positivity : (0 : ℝ) < 8 * α * t) hCb hg hB x

/-- **Second derivatives under the integral**: `D_x(∇u)(x,t) = ∫ g(y) ∇²K(x−y,t) dy`. -/
theorem hasFDerivAt_gradient_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    HasFDerivAt (fun x' ↦ ∫ y, g y • HKgradND α (x' - y) t)
      (∫ y, g y • HKhessianND α (x - y) t) x := by
  obtain ⟨C, hC, hCb⟩ := norm_HKhessianND_le_gaussian (n := n) hα ht
  have hc : (0 : ℝ) < 8 * α * t := by positivity
  have hF_meas : ∀ᶠ x' in 𝓝 x,
      AEStronglyMeasurable (fun y ↦ g y • HKgradND α (x' - y) t) volume :=
    Eventually.of_forall fun x' ↦ hg.smul ((continuous_HKgradND hα ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun y ↦ g y • HKgradND α (x - y) t) :=
    integrable_smul_HKgradND_of_bounded hα ht hg hB x
  have hF'_meas : AEStronglyMeasurable (fun y ↦ g y • HKhessianND α (x - y) t) volume :=
    hg.smul cont_HKhessianND.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      ‖g y • HKhessianND α (x' - y) t‖ ≤ (B * C * Real.exp (1 / (8 * α * t))) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * (8 * α * t))) :=
    Eventually.of_forall fun y ↦ norm_smul_gaussianKernel_le_of_mem_ball hc hC hCb hB x y
  have h_int : Integrable (fun y : E n ↦ (B * C * Real.exp (1 / (8 * α * t))) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * (8 * α * t)))) :=
    (integrable_exp_neg_norm_sq_div (by positivity) x).const_mul _
  have h_diff : ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' ↦ g y • HKgradND α (x'' - y) t) (g y • HKhessianND α (x' - y) t) x' := by
    filter_upwards [diff_HKlaplacianND_mul (x := x) g ht hα] with y hy
    intro x' hx'
    exact hy x' hx'
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x' y ↦ g y • HKgradND α (x' - y) t) (F' := fun x' y ↦ g y • HKhessianND α (x' - y) t)
    (Metric.ball_mem_nhds x zero_lt_one)
    hF_meas hF_int hF'_meas h_bound h_int h_diff

/-- The trace commutes with the integral of `g(y) • ∇²K(x−y,t)`. -/
lemma trace_integral_smul_HKhessianND (hα : 0 < α) (ht : 0 < t) {x : E n}
    (hint : Integrable (fun y ↦ g y • HKhessianND α (x - y) t)) :
    LinearMap.trace ℝ (E n) ((∫ y, g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      ∫ y, HKlaplacianND α (x - y) t * g y := by
  let Tr_lin : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ := {
    toFun := fun A ↦ LinearMap.trace ℝ (E n) (A : E n →ₗ[ℝ] E n)
    map_add' := fun A B ↦ by
      have h_add : ((A + B : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
        (A : E n →ₗ[ℝ] E n) + (B : E n →ₗ[ℝ] E n) := rfl
      rw [h_add, map_add]
    map_smul' := fun c A ↦ by
      have h_smul : ((c • A : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = c • (A : E n →ₗ[ℝ] E n) := rfl
      rw [h_smul, map_smul, RingHom.id_apply] }
  let Tr : (E n →L[ℝ] E n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tr_lin
  calc LinearMap.trace ℝ (E n) ((∫ y, g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)
      = Tr (∫ y, g y • HKhessianND α (x - y) t) := rfl
    _ = ∫ y, Tr (g y • HKhessianND α (x - y) t) := (ContinuousLinearMap.integral_comp_comm Tr hint).symm
    _ = ∫ y, HKlaplacianND α (x - y) t * g y := by
        congr 1; ext y
        calc Tr (g y • HKhessianND α (x - y) t)
            = LinearMap.trace ℝ (E n) ((g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) :=
              rfl
          _ = g y • LinearMap.trace ℝ (E n) (HKhessianND α (x - y) t : E n →ₗ[ℝ] E n) := by
              have h_smul : ((g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
                g y • (HKhessianND α (x - y) t : E n →ₗ[ℝ] E n) := rfl
              rw [h_smul, map_smul]
          _ = HKlaplacianND α (x - y) t * g y := by
              rw [trace_HKhessianND _ ht hα, smul_eq_mul, mul_comm]

/-- **Laplacian under the integral**: `Δu(x,t) = ∫ ΔK(x−y,t) g(y) dy` for bounded measurable `g`. -/
theorem laplacian_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    laplacian (fun x' ↦ heatConvolutionHKND α g x' t) x = ∫ y, HKlaplacianND α (x - y) t * g y := by
  have h_grad_eq : gradient (fun x' ↦ heatConvolutionHKND α g x' t) =
      fun x' ↦ ∫ y, g y • HKgradND α (x' - y) t :=
    funext fun x' ↦ gradient_heatConvolutionHKND_of_bounded hα ht hg hB x'
  unfold laplacian div_field
  rw [h_grad_eq, (hasFDerivAt_gradient_heatConvolutionHKND_of_bounded hα ht hg hB x).fderiv]
  exact trace_integral_smul_HKhessianND hα ht (integrable_smul_HKhessianND_of_bounded hα ht hg hB x)

/-- **Heat equation** `u_t = α Δu` for `u = K ∗ g`, bounded measurable `g`, `t > 0`. -/
theorem heat_eq_heatConvolutionHKND_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    deriv (fun τ ↦ heatConvolutionHKND α g x τ) t =
      α * laplacian (fun x' ↦ heatConvolutionHKND α g x' t) x := by
  rw [(hasDerivAt_t_heatConvolutionHKND_of_bounded hα ht hg hB x).deriv,
    laplacian_heatConvolutionHKND_of_bounded hα ht hg hB x, ← integral_const_mul]
  congr 1; ext y
  have hpde : HKtND α (x - y) t = α * HKlaplacianND α (x - y) t :=
    heatKernelND_solves_heat_eq α hα ht
  rw [hpde]; ring

/-- `HasDerivAt` form of the heat equation for bounded data. -/
theorem hasDerivAt_t_heatConvolutionHKND_eq_laplacian (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    HasDerivAt (fun τ ↦ heatConvolutionHKND α g x τ)
      (α * laplacian (fun x' ↦ heatConvolutionHKND α g x' t) x) t :=
  (hasDerivAt_t_heatConvolutionHKND_of_bounded hα ht hg hB x).congr_deriv
    (by rw [← heat_eq_heatConvolutionHKND_of_bounded hα ht hg hB x,
      (hasDerivAt_t_heatConvolutionHKND_of_bounded hα ht hg hB x).deriv])

/-! ### Positivity of the gradient constant -/

/-- The constant `C(n,α) = (1/(2α)) ∫ K(w,1)|w| dw` is positive for `n ≥ 1`. -/
lemma gradKernelL1Const_pos (hn : 0 < n) (hα : 0 < α) : 0 < gradKernelL1Const n α := by
  unfold gradKernelL1Const
  apply div_pos _ (by positivity)
  have hint : Integrable (fun z : E n ↦ heatKernelND α z 1 * ‖z‖) := by
    have h := integrable_heatKernelND_mul_norm_rpow (n := n) hα one_pos (p := 1) zero_le_one
    simpa only [Real.rpow_one] using h
  rw [integral_pos_iff_support_of_nonneg
    (fun z ↦ mul_nonneg (heatKernelND_pos α 1 hα one_pos).le (norm_nonneg _)) hint]
  have hsupp : Function.support (fun z : E n ↦ heatKernelND α z 1 * ‖z‖) = {0}ᶜ := by
    ext z
    simp only [Function.mem_support, Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, mul_eq_zero,
      norm_eq_zero, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(heatKernelND_pos α 1 hα one_pos).ne', h⟩⟩
  rw [hsupp]
  refine isOpen_compl_singleton.measure_pos volume ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  have := congrArg (fun v : E n ↦ v ⟨0, hn⟩) h
  simp at this

/-! ### Initial trace at continuity points (bounded measurable data) -/

lemma integrable_heatKernelND_mul_sub_of_bounded (hα : 0 < α) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) (x : E n) :
    Integrable (fun y : E n ↦ heatKernelND α (x - y) t * (g y - g x)) :=
  ((integrable_heatKernelND_slice hα ht x).const_mul (B + |g x|)).mono
    (cont_heatKernelND.aestronglyMeasurable.mul (hg.sub aestronglyMeasurable_const))
    (Eventually.of_forall fun y ↦ heatKernelND_mul_g_sub_bound x y B g hα ht hB)

/-- **Initial trace at a continuity point**: for bounded measurable `g` continuous at `x`,
`u(x,t) → g(x)` as `t ↓ 0`. -/
theorem tendsto_heatConvolutionHKND_of_continuousAt (hn : 0 < n) (hα : 0 < α)
    (hg : AEStronglyMeasurable g) (hB : ∀ y, |g y| ≤ B) {x : E n} (hx : ContinuousAt g x) :
    Tendsto (fun t : ℝ ↦ heatConvolutionHKND α g x t) (𝓝[>] 0) (𝓝 (g x)) := by
  classical
  have h_approx : Tendsto (fun t : ℝ ↦ ∫ y : E n, heatKernelND α (x - y) t * (g y - g x))
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    rcases Metric.mem_nhds_iff.1 (Metric.tendsto_nhds.1 hx (ε / 2) (half_pos hε)) with
      ⟨δ, hδ_pos, hsub⟩
    have hδ : ∀ ⦃y⦄, ‖y - x‖ < δ → |g y - g x| < ε / 2 := fun y hy ↦ by
      have := hsub (show y ∈ Metric.ball x δ from by rwa [Metric.mem_ball, dist_eq_norm])
      simpa [Real.dist_eq] using this
    have h_B_nonneg : 0 ≤ B := (abs_nonneg (g x)).trans (hB x)
    refine eventually_nhdsWithin_iff.mpr ((eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.1 (heatKernelND_tail_tendsto_zero x hα hδ_pos hn.ne') _
        (by positivity : 0 < ε / (4 * (B + |g x| + 1))))).mono fun t ht_imp ht_pos ↦ ?_)
    rw [Real.dist_eq, sub_zero]
    have hInt_whole := integrable_heatKernelND_mul_sub_of_bounded hα ht_pos hg hB x
    have hS : MeasurableSet {z : E n | δ ≤ ‖z - x‖} :=
      (isClosed_le continuous_const (by continuity : Continuous (fun z : E n ↦ ‖z - x‖))).measurableSet
    have hInt_far := hInt_whole.indicator hS
    have hInt_near := hInt_whole.indicator hS.compl
    rw [show (∫ y : E n, heatKernelND α (x - y) t * (g y - g x)) =
        (∫ y : E n, (Set.indicator {z | δ ≤ ‖z - x‖}ᶜ
          (fun y ↦ heatKernelND α (x - y) t * (g y - g x))) y) +
        (∫ y : E n, (Set.indicator {z | δ ≤ ‖z - x‖}
          (fun y ↦ heatKernelND α (x - y) t * (g y - g x))) y) by
          rw [← integral_add hInt_near hInt_far]
          congr 1; ext y; by_cases hy : y ∈ {z : E n | δ ≤ ‖z - x‖}
          · rw [Set.indicator_of_notMem (show y ∉ {z : E n | δ ≤ ‖z - x‖}ᶜ from fun h ↦ h hy),
              Set.indicator_of_mem hy, zero_add]
          · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hy, add_zero]]
    rw [← add_halves ε]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    exact add_lt_add_of_le_of_lt (heatKernelND_approx_near x g hα ht_pos hε hδ hInt_near)
      (heatKernelND_approx_far x g hα ht_pos hε hB
        (show _ < _ by simpa [Real.dist_eq] using ht_imp ht_pos).le hInt_far)
  refine (tendsto_congr' (f₂ := fun t ↦ g x + ∫ y : E n, heatKernelND α (x - y) t * (g y - g x))
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)).mpr ?_
  · unfold heatConvolutionHKND
    rw [show (fun y : E n ↦ heatKernelND α (x - y) t * g y) =
      fun y : E n ↦ heatKernelND α (x - y) t * g x + heatKernelND α (x - y) t * (g y - g x) by
        ext y; ring]
    rw [integral_add ((integrable_heatKernelND_slice hα ht x).mul_const (g x))
      (integrable_heatKernelND_mul_sub_of_bounded hα ht hg hB x)]
    rw [integral_mul_const, heatKernelND_mass_one_x_sub_y_even x hα ht, one_mul]
  · simpa using tendsto_const_nhds.add h_approx

end Heat

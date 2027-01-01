import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Tactic.NormNum.RealSqrt
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel

/-!
# Solving the heat equation by convolution with the heat kernel

For integrable data `g`, the function `u(x, t) = ∫ Φ(x - y, t) g(y) dy` solves the heat equation for
`t > 0`. The derivatives are taken under the integral sign, using pointwise bounds for the time
derivative, gradient and Hessian of the kernel.

## Main definitions

* `Heat.heatConvolutionHKND`: the convolution of the data with the heat kernel.
* `Heat.HKtND`, `Heat.HKgradND`, `Heat.HKlaplacianND`: the derivatives of the kernel.

## Main results

* `Heat.heat_from_convolution_heatKernelND`: `∂ₜ u = α Δ u` for `t > 0`.
* `Heat.heat_eq_decayND`: `u(x, t) → 0` as `t → ∞`, in dimension `n ≥ 1`.
-/

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Laplacian

namespace Heat

/-- Convolution of the initial profile `g` with the heat kernel at time `t`. -/
noncomputable def heatConvolutionHKND {n : ℕ} (α : ℝ) (g : E n → ℝ) (x : E n) (t : ℝ) : ℝ :=
  ∫ y, heatKernelND α (x - y) t * g y

/-- The time derivative of the heat kernel at fixed spatial displacement. -/
noncomputable def HKtND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ heatKernelND α x τ) t

/-- The spatial gradient of the heat kernel at fixed time. -/
noncomputable def HKgradND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n :=
  gradient (fun ξ ↦ heatKernelND α ξ t) x

/-- The spatial Laplacian of the heat kernel at fixed time. -/
noncomputable def HKlaplacianND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  Δ (fun ξ ↦ heatKernelND α ξ t) x

/-- If `0 < α` and `0 < t`, then `HKtND α x t` equals `(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4
* Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 * Real.pi * α *
t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))`. -/
lemma HKtND_eq_derivative {n : ℕ} (hα : 0 < α) {t : ℝ} {x : E n} (ht : 0 < t) :
    HKtND α x t = ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  exact deriv_heatKernelND_t hα ht

/-- If `0 < t` and `0 < α`, then `HKgradND α x t` equals `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 /
(4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x`. -/
lemma HKgradND_eq_derivative {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HKgradND α x t = (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x := by
  unfold HKgradND
  rw [gradient_heatKernelND_x hα ht]

/-- If `0 < t` and `0 < α`, then `HKlaplacianND α x t` equals `(-((n : ℝ) / (2 * α * t)) * (1 /
(Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 *
Real.pi * α * t))^n) * ((1 / (4 * α^2)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))`.
-/
lemma HKlaplacianND_eq_derivative {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HKlaplacianND α x t = ((-((n : ℝ) / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α^2)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  exact laplacian_heatKernelND_x hα ht

/-- The time derivative of the heat kernel is continuous in `y`. -/
lemma cont_HKtND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  Continuous (fun y : E n ↦ HKtND α (x - y) t) := by
  simp_rw [HKtND_eq_derivative hα ht]
  continuity

/-- If `0 < α` and `0 < t`, then `(fun y : E n ↦ HKtND α (x - y) t)` is almost everywhere
strongly measurable. -/
lemma meas_HKtND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  AEStronglyMeasurable (fun y : E n ↦ HKtND α (x - y) t) :=
  (cont_HKtND hα ht).aestronglyMeasurable

/-- If `0 < α` and `0 < t`, then `(fun y : E n ↦ HKgradND α (x - y) t)` is continuous. -/
lemma cont_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  Continuous (fun y : E n ↦ HKgradND α (x - y) t) := by
  simp_rw [HKgradND_eq_derivative ht hα]
  fun_prop

/-- If `0 < α` and `0 < t`, then `(fun y : E n ↦ HKgradND α (x - y) t)` is almost everywhere
strongly measurable. -/
lemma meas_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  AEStronglyMeasurable (fun y : E n ↦ HKgradND α (x - y) t) :=
  (cont_HKgradND hα ht).aestronglyMeasurable

/-- The Laplacian of the heat kernel is continuous in `y`. -/
lemma cont_HKlaplacianND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    Continuous (fun y : E n ↦ HKlaplacianND α (x - y) t) := by
  simp_rw [HKlaplacianND_eq_derivative ht hα]
  continuity

/-- The Laplacian of the heat kernel is almost everywhere strongly measurable in `y`. -/
lemma meas_HKlaplacianND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y : E n ↦ HKlaplacianND α (x - y) t) :=
  (cont_HKlaplacianND hα ht).aestronglyMeasurable

/-- `(fun y : E n ↦ heatKernelND α (x - y) t)` is continuous. -/
lemma cont_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} :
  Continuous (fun y : E n ↦ heatKernelND α (x - y) t) := by
  continuity

/-- `(fun y : E n ↦ heatKernelND α (x - y) t)` is almost everywhere strongly measurable. -/
lemma meas_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} :
  AEStronglyMeasurable (fun y : E n ↦ heatKernelND α (x - y) t) :=
  cont_heatKernelND.aestronglyMeasurable

/-- The time-dependent uniform bound for the spatial gradient of the heat kernel. -/
noncomputable def KgradND (n : ℕ) (α t : ℝ) : ℝ :=
  1 / (Real.sqrt (α * t) * (Real.sqrt (4 * Real.pi * α * t))^n)

/-- The time-dependent uniform bound for the spatial Laplacian of the heat kernel. -/
noncomputable def KlaplacianND (n : ℕ) (α t : ℝ) : ℝ :=
  ((n : ℝ) + 2 * Real.exp (-1)) / (2 * α * t * (Real.sqrt (4 * Real.pi * α * t))^n)

/-- If `0 < α` and `0 < t`, then the exponential of `-‖v‖^2 / (4 * α * t)` is bounded above by
`1`. -/
lemma exp_heatND_le_one {n : ℕ} (v : E n) (α t : ℝ) (hα : 0 < α) (ht : 0 < t) :
    Real.exp (-‖v‖^2 / (4 * α * t)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (by positivity)

/-- If `0 < α` and `0 < t`, then for every `y : E n`, `heatKernelND α (x - y) t` is bounded below
by `0` and `heatKernelND α (x - y) t` is bounded above by `1 / (Real.sqrt (4 * Real.pi * α *
t))^n`. -/
lemma heatKernelND_bound_pointwise {n : ℕ} {α t : ℝ} {x : E n}
    (hα : 0 < α) (ht : 0 < t) :
    ∀ y : E n, heatKernelND α (x - y) t ≥ 0 ∧
      heatKernelND α (x - y) t ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n := by
  intro y
  unfold heatKernelND
  refine ⟨by positivity, ?_⟩
  simpa using mul_le_mul_of_nonneg_left (exp_heatND_le_one (x - y) α t hα ht)
      (by positivity : 0 ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n)

/-- If `0 < α` and `0 < t`, then `(fun y : E n ↦ heatKernelND α (x - y) t)` belongs to $L^\infty$
with respect to `volume`. -/
lemma Linfty_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    MemLp (fun y : E n ↦ heatKernelND α (x - y) t) ∞ volume := by
  refine memLp_top_of_bound meas_heatKernelND (1 / (Real.sqrt (4 * Real.pi * α * t))^n) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (heatKernelND_bound_pointwise hα ht y).1]
  exact (heatKernelND_bound_pointwise hα ht y).2

/-- The function `x² exp (-b x²)` is bounded by `1 / (e b)`. -/
lemma norm_sq_mul_exp_neg_mul_norm_sq_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    x^2 * Real.exp (-(b * x^2)) ≤ Real.exp (-1) / b := by
  rw [le_div_iff₀ hb]
  convert Real.mul_exp_neg_le_exp_neg_one (b * x^2) using 1
  ring

/-- `|(s - m) e^{-s}| ≤ e^{-1} + m` for `s, m ≥ 0`. -/
lemma abs_sub_mul_exp_neg_le {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) :
    |(s - m) * Real.exp (-s)| ≤ Real.exp (-1) + m := by
  have h1 := Real.mul_exp_neg_le_exp_neg_one s
  have h2 : m * Real.exp (-s) ≤ m := mul_le_of_le_one_right hm (Real.exp_le_one_iff.2 (by linarith))
  have h3 : 0 ≤ s * Real.exp (-s) := by positivity
  have h4 : 0 ≤ m * Real.exp (-s) := by positivity
  rw [sub_mul, abs_le]
  constructor <;> linarith [Real.exp_pos (-1)]

/-- If `0 < t` and `0 < α`, then the absolute value of `HKtND α x t` is bounded above by `((n + 2)
/ (2 * t)) * cND n α t`. -/
lemma pointwise_bound_HKtND {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    |HKtND α x t| ≤ ((n + 2) / (2 * t)) * cND n α t := by
  have h := abs_sub_mul_exp_neg_le (s := ‖x‖ ^ 2 / (4 * α * t)) (m := n / 2) (by positivity)
    (by positivity)
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  calc |HKtND α x t| = |1 / t * cND n α t * ((‖x‖ ^ 2 / (4 * α * t) - n / 2) *
        Real.exp (-(‖x‖ ^ 2 / (4 * α * t))))| := by
        rw [HKtND_eq_derivative hα ht, cND, heatKND, neg_div]
        congr 1
        ring
    _ ≤ 1 / t * cND n α t * (Real.exp (-1) + n / 2) := by
        have hc := cND_pos (n := n) hα ht
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr
    _ ≤ 1 / t * cND n α t * (1 + n / 2) := by
        have hc := cND_pos (n := n) hα ht
        gcongr
    _ = _ := by ring

/-- The time derivative of the heat kernel is bounded in `y`. -/
lemma HKtND_Linfinity_bound {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    MemLp (fun y : E n ↦ HKtND α (x - y) t) ∞ volume := by
  refine memLp_top_of_bound (meas_HKtND hα ht) (((n + 2) / (2 * t)) * cND n α t) ?_
  filter_upwards with y
  exact pointwise_bound_HKtND ht hα

/-- If `0 < t` and `0 < α`, then the norm of `HKgradND α x t` is bounded above by `KgradND n α t`.
-/
lemma pointwise_bound_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    ‖HKgradND α x t‖ ≤ KgradND n α t := by
  have hq : 0 < √(α * t) := by positivity
  have hq2 : √(α * t) ^ 2 = α * t := Real.sq_sqrt (by positivity)
  have h2 : 2 * α * t = 2 * √(α * t) ^ 2 := by rw [hq2, mul_assoc]
  set y := ‖x‖ / (2 * √(α * t)) with hy
  have hs : -‖x‖ ^ 2 / (4 * α * t) = -y ^ 2 := by
    rw [hy, div_pow, mul_pow, hq2]
    ring
  have hexp : y * Real.exp (-y ^ 2) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (y ^ 2), sq_nonneg (y - 1)]
  calc ‖HKgradND α x t‖ = KgradND n α t * (y * Real.exp (-y ^ 2)) := by
        rw [HKgradND_eq_derivative ht hα, norm_smul, hs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_neg, abs_of_pos (by positivity), Real.abs_exp, abs_of_pos (by positivity), h2,
          KgradND, hy]
        field_simp
    _ ≤ KgradND n α t := mul_le_of_le_one_right (by unfold KgradND; positivity) hexp

/-- The gradient of the heat kernel is bounded in `y`. -/
lemma HKgradND_Linfinity_bound {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    MemLp (fun y : E n ↦ HKgradND α (x - y) t) ∞ volume := by
  refine memLp_top_of_bound (meas_HKgradND hα ht) (KgradND n α t) ?_
  filter_upwards with y
  exact pointwise_bound_HKgradND ht hα

/-- The Laplacian of the heat kernel is bounded uniformly in `x`. -/
lemma HKlaplacianND_uniform_bound {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∀ x : E n, |HKlaplacianND α x t| ≤ KlaplacianND n α t := by
  intro x
  have h := abs_sub_mul_exp_neg_le (s := ‖x‖ ^ 2 / (4 * α * t)) (m := n / 2) (by positivity)
    (by positivity)
  calc |HKlaplacianND α x t| = |1 / (α * t * √(4 * Real.pi * α * t) ^ n) *
        ((‖x‖ ^ 2 / (4 * α * t) - n / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * α * t))))| := by
        rw [HKlaplacianND_eq_derivative ht hα, neg_div]
        congr 1
        ring
    _ ≤ 1 / (α * t * √(4 * Real.pi * α * t) ^ n) * (Real.exp (-1) + n / 2) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        gcongr
    _ = KlaplacianND n α t := by rw [KlaplacianND]; ring

/-- The Laplacian of the heat kernel is in `L^∞` as a function of `y`. -/
lemma HKlaplacianND_Linfinity_bound {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    MemLp (fun y : E n ↦ HKlaplacianND α (x - y) t) ∞ volume := by
  refine memLp_top_of_bound (meas_HKlaplacianND hα ht) (KlaplacianND n α t) ?_
  filter_upwards with y
  exact HKlaplacianND_uniform_bound hα ht _

/-- Assume `0 < τ`, `0 < α`, and `τ ≤ t`. Then `cND n α t` is bounded above by `cND n α τ`. -/
lemma mono_CoeffND {n : ℕ} {α t τ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hsize : τ ≤ t) :
    cND n α t ≤ cND n α τ := by
  unfold cND heatKND
  gcongr

/-- If `0 < α` and `0 < t`, then `(fun x : E n ↦ heatKernelND α x t)` is integrable. -/
lemma integrable_heatKernelND {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun x : E n ↦ heatKernelND α x t) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E n)
    (b := ((1 / (4 * α * t) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
  refine (h.const_mul (1 / (√(4 * Real.pi * α * t)) ^ n)).congr (.of_forall fun x ↦ ?_)
  simp only [heatKernelND, Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring_nf

/-- If `0 < α` and `0 < t`, then `(fun y : E n ↦ heatKernelND α (x - y) t)` is integrable. -/
lemma integrable_heatKernelND_slice {n : ℕ} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (x : E n) :
    Integrable (fun y : E n ↦ heatKernelND α (x - y) t) := by
  simp_rw [sub_eq_neg_add]
  exact (integrable_heatKernelND hα ht).comp_add_right x |>.comp_neg

/-- The heat kernel times a bounded function is integrable. -/
lemma integrable_heatKernelND_mul_of_Linfty
    {n : ℕ} {B α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg_meas : AEStronglyMeasurable g)
    (hBound : ∀ y, |g y| ≤ B) :
    Integrable (fun y : E n ↦ heatKernelND α (x - y) t * |g y|) := by
  have h : Integrable (fun y ↦ |g y| * heatKernelND α (x - y) t) :=
    (integrable_heatKernelND_slice hα ht x).bdd_mul (c := B) hg_meas.norm
      (Eventually.of_forall fun y ↦ (norm_norm (g y)).trans_le (hBound y))
  simpa [mul_comm] using h

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then `(fun y : E n ↦ heatKernelND α (x - y) t
* g y)` is integrable. -/
lemma integrable_heatKernelND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n ↦ heatKernelND α (x - y) t * g y) := by
  let C := 1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n
  refine (hg.norm.const_mul C).mono' (meas_heatKernelND.mul hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y ↦ by
    have hy := heatKernelND_bound_pointwise (x := x) hα ht y
    rw [norm_mul, Real.norm_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)

/-- Assume `0 < α`, `0 < t`, and `g` is integrable with respect to `volume`. Then `(fun y : E n ↦
heatKernelND α (x - y) t * g y)` is almost everywhere strongly measurable with respect to
`volume`. -/
lemma aestronglyMeasurable_heatKernelND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) (g : E n → ℝ) (hg : Integrable g volume) :
      AEStronglyMeasurable (fun y : E n ↦ heatKernelND α (x - y) t * g y) volume := by
  exact (integrable_heatKernelND_mul_of_L1 g hα ht hg).aestronglyMeasurable

/-- For times near `t`, the heat kernel times an almost everywhere strongly measurable function is
measurable. -/
lemma eventually_aestronglyMeasurable_heatKernelND_mul
    {n : ℕ} {α : ℝ} (g : E n → ℝ) (hg : AEStronglyMeasurable g volume) {x : E n} {t : ℝ}
    (ht : 0 < t) :
    ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun y : E n ↦ heatKernelND α (x - y) τ * g y) volume := by
  filter_upwards [eventually_gt_nhds ht] with τ hτ
  have h_cont : Continuous (fun y : E n ↦ heatKernelND α (x - y) τ) := by continuity
  exact h_cont.aestronglyMeasurable.mul hg

/-- Assume `g` is almost everywhere strongly measurable, `0 < α`, and `0 < t`. Then
`(fun y : E n ↦ HKtND α (x - y) t * g y)` is almost everywhere strongly measurable with respect to
`volume`. -/
lemma aestronglyMeasurable_HKtND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hg : AEStronglyMeasurable g) (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y : E n ↦ HKtND α (x - y) t * g y) volume := by
  exact (meas_HKtND hα ht).mul hg

/-- The time derivative of the heat kernel times an integrable function is integrable. -/
lemma integ_HKtND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n ↦ HKtND α (x - y) t * g y) := by
  exact hg.bdd_mul (c := ((n + 2) / (2 * t)) * cND n α t) (meas_HKtND hα ht)
    (Eventually.of_forall fun y ↦ pointwise_bound_HKtND ht hα)

/-- Assume `g` is almost everywhere strongly measurable, `0 < α`, and `0 < t`. Then
`(fun y : E n ↦ g y • HKgradND α (x - y) t)` is almost everywhere strongly measurable with respect
to `volume`. -/
lemma aestronglyMeasurable_HKgradND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hg : AEStronglyMeasurable g) (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y : E n ↦ g y • HKgradND α (x - y) t) volume := by
  exact hg.smul (meas_HKgradND hα ht)

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then `(fun y : E n ↦ g y • HKgradND α (x - y)
t)` is integrable. -/
lemma integ_HKgradND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n ↦ g y • HKgradND α (x - y) t) := by
  refine (hg.norm.const_mul (KgradND n α t)).mono'
    (aestronglyMeasurable_HKgradND_mul (x := x) g hg.aestronglyMeasurable hα ht)
    (.of_forall fun y ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (pointwise_bound_HKgradND ht hα) (norm_nonneg _)

/-- The Laplacian of the heat kernel times an almost everywhere strongly measurable function is
measurable. -/
lemma aestronglyMeasurable_HKlaplacianND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hg : AEStronglyMeasurable g) (ht : 0 < t) (hα : 0 < α) :
    AEStronglyMeasurable (fun y : E n ↦ HKlaplacianND α (x - y) t * g y) volume := by
  exact (meas_HKlaplacianND hα ht).mul hg

/-- The Laplacian of the heat kernel times an integrable function is integrable. -/
lemma integ_HKlaplacianND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n ↦ HKlaplacianND α (x - y) t * g y) := by
  exact hg.bdd_mul (c := KlaplacianND n α t) (meas_HKlaplacianND hα ht)
    (Eventually.of_forall fun y ↦ HKlaplacianND_uniform_bound hα ht _)

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `τ ∈
Metric.ball t (t / 2)`, the derivative of `fun τ' ↦ heatKernelND α (x - y) τ' * g y` at `τ` is
`HKtND α (x - y) τ * g y`. -/
lemma diff_HKtND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t / 2),
      HasDerivAt (fun τ' ↦ heatKernelND α (x - y) τ' * g y) (HKtND α (x - y) τ * g y) τ := by
  filter_upwards with y
  intro τ hτ
  have τ_pos : 0 < τ := by rw [Metric.mem_ball, Real.dist_eq] at hτ; linarith [abs_sub_lt_iff.mp hτ]
  simp_rw [HKtND_eq_derivative hα τ_pos]
  exact (hasDerivAt_heatKernelND_t α hα τ_pos).mul_const (g y)

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `x' ∈
Metric.ball x 1`, the Fréchet derivative of `fun x'' ↦ heatKernelND α (x'' - y) t * g y` at `x'`
is `(g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t)`. -/
lemma diff_HKgradND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' ↦ heatKernelND α (x'' - y) t * g y) ((g y) •
          (toDual ℝ (E n)) (HKgradND α (x' - y) t)) x' := by
  refine .of_forall fun y x' _ ↦ ?_
  simp only [mul_comm _ (g y)]
  refine (((hasFDerivAt_heatKernelND_x (x := x' - y) ht.ne' hα.ne').comp x'
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x') y)).const_smul (g y)).congr_fderiv ?_
  rw [HKgradND_eq_derivative ht hα]
  congr 1
  exact (map_smul (toDual ℝ (E n)) _ _).symm

/-- The derivative of the scalar coefficient in the gradient of the heat kernel. -/
lemma hasFDerivAt_HKgradND_coeff {n : ℕ} {α t : ℝ} (ξ : E n) (ht : t ≠ 0) (hα : α ≠ 0) :
    HasFDerivAt (fun ξ' ↦ -(1 / (2 * α * t)) * Real.exp (-‖ξ'‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
      (((1 / (4 * α^2 * t^2)) * Real.exp (-‖ξ‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ ξ) ξ := by
  rw [show (fun ξ' : E n ↦ -(1 / (2 * α * t)) * Real.exp (-‖ξ'‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) =
    fun ξ' : E n ↦ (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
        Real.exp (-‖ξ'‖^2 / (4 * α * t)) from funext fun _ ↦ by ring]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_exp_neg_norm_sq ξ ht hα).const_mul
      (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n))) ?_
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the gradient of the heat kernel, that is, its Hessian. -/
lemma hasFDerivAt_HKgradND {n : ℕ} {α t : ℝ} {y x' : E n} (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun x'' ↦ HKgradND α (x'' - y) t)
      ((-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n) +
       (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
           (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y))
           x' := by
  simp only [HKgradND_eq_derivative ht hα]
  exact ((hasFDerivAt_HKgradND_coeff (x' - y) ht.ne' hα.ne').comp x'
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x') y)).smul
      (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x') y)

/-- Multiplication by the fixed data value gives the spatial derivative of the weighted heat
kernel gradient in terms of its Hessian. -/
lemma diff_HKlaplacianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' ↦ g y • HKgradND α (x'' - y) t)
        (g y • (
          (-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
              (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)
          +
          (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
              (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)
        )) x' := by
  filter_upwards with y
  exact fun x' _ ↦ (hasFDerivAt_HKgradND ht hα).const_smul (g y)

/-- If `0 < α` and `0 < t`, then for every `τ ∈ Metric.ball t (t / 2)`, the absolute value of
`HKtND α (x - y) τ * g y` is bounded above by `((n + 2) / t) * cND n α (t / 2) * |g y|`. -/
lemma bound_HKtND_mul_loc {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x y : E n) (g : E n → ℝ) :
    ∀ τ ∈ Metric.ball t (t / 2), |HKtND α (x - y) τ * g y| ≤ ((n + 2) / t) *
        cND n α (t / 2) * |g y| := by
  intro τ hτ
  have hτ_le : t / 2 ≤ τ := by
    rw [Metric.mem_ball, Real.dist_eq] at hτ; linarith [abs_sub_lt_iff.mp hτ]
  have hτ_pos : 0 < τ := by linarith
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (pointwise_bound_HKtND hτ_pos hα) (abs_nonneg _))
  gcongr
  · exact (cND_pos hα hτ_pos).le
  · linarith
  · exact mono_CoeffND (by positivity) hα hτ_le

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then the derivative of `(fun τ ↦ ∫ y,
heatKernelND α (x - y) τ * g y ∂volume)` at `t` is `(∫ y, HKtND α (x - y) t * g y ∂volume)`. -/
lemma swap_t_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α)
    (hg : Integrable g) :
    HasDerivAt (fun τ ↦ ∫ y, heatKernelND α (x - y) τ * g y ∂volume) (∫ y, HKtND α (x - y) t *
        g y ∂volume) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t (by positivity : 0 < t / 2)) ?_
    (integrable_heatKernelND_mul_of_L1 g hα ht hg)
    (aestronglyMeasurable_HKtND_mul g hg.aestronglyMeasurable hα ht)
    (Eventually.of_forall fun y ↦ bound_HKtND_mul_loc hα ht x y g)
    (by simpa using hg.abs.const_mul (((n + 2) / t) * cND n α (t / 2)))
    (diff_HKtND_mul g ht hα)).2
  filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < t / 2)] with τ hτ
  have hτ_pos : 0 < τ := by
    rw [Metric.mem_ball, Real.dist_eq] at hτ; linarith [abs_sub_lt_iff.mp hτ]
  exact aestronglyMeasurable_heatKernelND_mul hα hτ_pos g hg

/-- If `0 < t` and `0 < α`, then for every `x' ∈ Metric.ball x 1`, the norm of `(g y) • (toDual ℝ
(E n)) (HKgradND α (x' - y) t)` is bounded above by `KgradND n α t * ‖g y‖`. -/
lemma bound_HKgradND_mul_loc {n : ℕ} {α t : ℝ} (ht : 0 < t) (hα : 0 < α) (x y : E n) (g : E n → ℝ) :
    ∀ x' ∈ Metric.ball x 1, ‖(g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t)‖ ≤
        KgradND n α t * ‖g y‖ := by
  intro x' _
  rw [norm_smul, LinearIsometryEquiv.norm_map, mul_comm]
  exact mul_le_mul_of_nonneg_right (pointwise_bound_HKgradND ht hα) (norm_nonneg _)

/-- Assume `g` is almost everywhere strongly measurable, `0 < α`, and `0 < t`. Then
`fun y ↦ (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)` is almost everywhere strongly measurable
with respect to `volume`. -/
lemma meas_HKgradND_mul_dual {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (hg : AEStronglyMeasurable g)
    (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y ↦ (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)) volume := by
  have h_eq : (fun y ↦ (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)) = fun y ↦
      (toDual ℝ (E n)) (g y • HKgradND α (x - y) t) := by simp
  rw [h_eq]
  exact Continuous.comp_aestronglyMeasurable (ContinuousLinearMap.continuous
      (toDual ℝ (E n)).toContinuousLinearMap)
      (aestronglyMeasurable_HKgradND_mul g hg hα ht)

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then the gradient of `(fun x' ↦ ∫ y,
heatKernelND α (x' - y) t * g y ∂volume)` at `x` is the integral `∫ y, g y • HKgradND α (x - y) t
∂volume`. -/
lemma swap_grad_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α)
    (hg : Integrable g) :
    gradient (fun x' ↦ ∫ y, heatKernelND α (x' - y) t * g y ∂volume) x = ∫ y, g y •
        HKgradND α (x - y) t ∂volume := by
  have h_deriv_full : HasFDerivAt (fun x' ↦ ∫ y, heatKernelND α (x' - y) t * g y ∂volume)
    (∫ y, (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t) ∂volume) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' y ↦ heatKernelND α (x' - y) t * g y)
      (F' := fun x' y ↦ (g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t))
      (μ := (volume : Measure (E n))) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun x' ↦ aestronglyMeasurable_heatKernelND_mul (x := x') hα ht g hg)
      (integrable_heatKernelND_mul_of_L1 g hα ht hg)
      (meas_HKgradND_mul_dual g hg.aestronglyMeasurable hα ht)
      (Eventually.of_forall fun y ↦ bound_HKgradND_mul_loc ht hα x y g)
      (hg.norm.const_mul (KgradND n α t))
      (diff_HKgradND_mul g ht hα)
  rw [h_deriv_full.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_eq]
  exact (integral_congr_ae (.of_forall fun y ↦ (map_smul (toDual ℝ (E n)) (g y) _).symm)).trans
    ((toDual ℝ (E n)).toContinuousLinearEquiv.integral_comp_comm _)

/-- The spatial Hessian of the heat kernel as a continuous linear map. -/
noncomputable def HKhessianND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n →L[ℝ] E n :=
  (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
      • ContinuousLinearMap.id ℝ (E n) +
  (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ x).smulRight x

/-- The time-dependent uniform bound for the operator norm of the spatial Hessian of the heat
kernel. -/
noncomputable def KHessianND (n : ℕ) (α t : ℝ) : ℝ :=
  (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) +
  (1 / (α * t)) * Real.exp (-1) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)

/-- The map `fun y ↦ HKhessianND α (x - y) t` is continuous. -/
lemma cont_HKhessianND {n : ℕ} {α t : ℝ} {x : E n} :
    Continuous (fun y ↦ HKhessianND α (x - y) t) := by
  unfold HKhessianND
  fun_prop

/-- If `g` is almost everywhere strongly measurable, then `fun y ↦ g y • HKhessianND α (x - y) t` is
almost everywhere strongly measurable with respect to `volume`. -/
lemma meas_HKhessianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (hg : AEStronglyMeasurable g) :
    AEStronglyMeasurable (fun y ↦ g y • HKhessianND α (x - y) t) volume :=
  hg.smul cont_HKhessianND.aestronglyMeasurable

/-- Bound for the first term of the Hessian of the heat kernel. -/
lemma norm_HKhessianND_term1 {n : ℕ} {α t : ℝ} (v : E n) (ht : 0 < t) (hα : 0 < α) :
    ‖(-(1 / (2 * α * t)) * Real.exp (-‖v‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)‖ ≤
    (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans ?_
  rw [mul_one]
  have := exp_heatND_le_one v α t hα ht
  gcongr
  aesop

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `x' ∈
Metric.ball x 1`, the norm of `g y • HKhessianND α (x' - y) t` is bounded above by `KHessianND n α
t * ‖g y‖`. -/
lemma bound_HKhessianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1, ‖g y • HKhessianND α (x' - y) t‖ ≤
        KHessianND n α t * ‖g y‖ := by
  refine .of_forall fun y x' _ ↦ ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_HKhessianND_term1 (x' - y) ht hα) ?_)) (norm_nonneg _)
  set v := x' - y
  calc _ = 1 / (α * t) * (‖v‖ ^ 2 / (4 * α * t) * Real.exp (-(‖v‖ ^ 2 / (4 * α * t)))) *
        (1 / √(4 * Real.pi * α * t) ^ n) := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm,
          Real.norm_of_nonneg (by positivity), neg_div]
        field_simp
    _ ≤ _ := by
        gcongr
        exact Real.mul_exp_neg_le_exp_neg_one _

/-- `LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n)` equals `c * ‖x‖^2`.
-/
lemma trace_smulRight_innerSL_eq {n : ℕ} (c : ℝ) (x : E n) :
    LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n) = c * ‖x‖^2 := by simp

/-- If `0 < t` and `0 < α`, then `LinearMap.trace ℝ (E n) (HKhessianND α x t : E n →ₗ[ℝ] E n)`
equals `HKlaplacianND α x t`. -/
lemma trace_HKhessianND {n : ℕ} {α t : ℝ} (x : E n) (ht : 0 < t) (hα : 0 < α) :
    LinearMap.trace ℝ (E n) (HKhessianND α x t : E n →ₗ[ℝ] E n) = HKlaplacianND α x t := by
  dsimp [HKhessianND]
  rw [map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
  rw [trace_smulRight_innerSL_eq, HKlaplacianND_eq_derivative ht hα]
  ring

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then `LinearMap.trace ℝ (E n) ((∫ y, g y •
HKhessianND α (x - y) t ∂volume : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)` is the integral `∫ y,
HKlaplacianND α (x - y) t * g y ∂volume`. -/
lemma integral_trace_comm_HKhessianND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t)
    (hα : 0 < α) (hg : Integrable g) :
    LinearMap.trace ℝ (E n) ((∫ y, g y • HKhessianND α (x - y) t ∂volume : E n →L[ℝ] E
        n) : E n →ₗ[ℝ] E n) =
    ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
  let Tr : (E n →L[ℝ] E n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℝ (E n) ∘ₗ ContinuousLinearMap.coeLM ℝ)
  have hTr (A : E n →L[ℝ] E n) : Tr A = LinearMap.trace ℝ (E n) A := rfl
  have h_integ_D : Integrable (fun y ↦ g y • HKhessianND α (x - y) t) volume :=
    (hg.norm.const_mul (KHessianND n α t)).mono' (meas_HKhessianND_mul g hg.aestronglyMeasurable)
      ((bound_HKhessianND_mul g ht hα).mono fun y hy ↦ hy x (Metric.mem_ball_self one_pos))
  rw [← hTr, ← Tr.integral_comp_comm h_integ_D]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change Tr (g y • HKhessianND α (x - y) t) = HKlaplacianND α (x - y) t * g y
  rw [map_smul, hTr, trace_HKhessianND _ ht hα, smul_eq_mul, mul_comm]

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then `Δ (fun x' ↦ ∫ y, heatKernelND α (x' -
y) t * g y ∂volume) x` is the integral `∫ y, HKlaplacianND α (x - y) t * g y ∂volume`. -/
lemma swap_laplacian_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t)
    (hα : 0 < α) (hg : Integrable g) :
    Δ (fun x' ↦ ∫ y, heatKernelND α (x' - y) t * g y ∂volume) x =
      ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
  have h_grad_eq : gradient (fun x' ↦ ∫ y, heatKernelND α (x' - y) t * g y ∂volume) =
    fun x' ↦ ∫ y, g y • HKgradND α (x' - y) t ∂volume :=
    funext fun x' ↦ swap_grad_heatKernelND g ht hα hg
  rw [PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient, h_grad_eq]
  have h_deriv_full : HasFDerivAt (fun x' ↦ ∫ y, g y • HKgradND α (x' - y) t ∂volume)
    (∫ y, g y • HKhessianND α (x - y) t ∂volume) x := by
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' y ↦ g y • HKgradND α (x' - y) t)
      (F' := fun x' y ↦ g y • HKhessianND α (x' - y) t)
      (μ := (volume : Measure (E n))) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun x' ↦
        aestronglyMeasurable_HKgradND_mul (x := x') g hg.aestronglyMeasurable hα ht)
      (integ_HKgradND_mul_of_L1 g hα ht hg)
      (meas_HKhessianND_mul g hg.aestronglyMeasurable)
      (bound_HKhessianND_mul g ht hα)
      (hg.norm.const_mul (KHessianND n α t))
      (diff_HKlaplacianND_mul g ht hα)
  simpa [h_deriv_full.fderiv] using integral_trace_comm_HKhessianND g ht hα hg

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then for every `x : E n`, the derivative of
`fun τ ↦ heatConvolutionHKND α g x τ` at `t` equals `α * Δ (fun x' ↦ heatConvolutionHKND α g x'
t) x`. -/
theorem heat_from_convolution_heatKernelND {n : ℕ} {α : ℝ} (g : E n → ℝ) (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    ∀ x : E n, deriv (fun τ ↦ heatConvolutionHKND α g x τ) t =
      α * Δ (fun x' ↦ heatConvolutionHKND α g x' t) x := by
  intro x
  simp only [heatConvolutionHKND]
  rw [(swap_t_heatKernelND g ht hα hg).deriv, swap_laplacian_heatKernelND g ht hα hg,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  exact (congrArg (· * g y) (heatKernelND_solves_heat_eq α hα ht (x := x - y))).trans
    (mul_assoc _ _ _)

variable {n : ℕ} {g : E n → ℝ} (hg_int : Integrable g volume)

/-- The `L¹` norm of `g`, as a real number. -/
noncomputable def CND (g : E n → ℝ) : ℝ := ∫ y, |g y|

/-- The heat kernel is bounded by its value at the origin. -/
lemma integrable_heatKernelND_bound_helper {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α)
    (ht : 0 < t) (y : E n) :
    ‖heatKernelND α (x - y) t‖ ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n := by
  rw [Real.norm_of_nonneg (heatKernelND_bound_pointwise hα ht y).1]
  exact (heatKernelND_bound_pointwise hα ht y).2

/-- The heat kernel times the modulus of an integrable function is integrable. -/
lemma integrable_heatKernelND_abs_g {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y ↦ heatKernelND α (x - y) t * |g y|) :=
  integrable_heatKernelND_mul_of_L1 (fun y ↦ |g y|) hα ht hg.abs

/-- For integrable data the solution of the heat equation tends to zero as `t → ∞`. -/
theorem heat_eq_decayND (x : E n) (α : ℝ) (hα : 0 < α) (hg_int : Integrable g) (hn : n ≠ 0) :
    Tendsto (fun t ↦ heatConvolutionHKND α g x t) atTop (𝓝 0) := by
  have h_pow : Tendsto (fun t ↦ (Real.sqrt (4 * Real.pi * α * t))^n) atTop atTop :=
    (tendsto_pow_atTop hn).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := ∫ y, |g y|).div_atTop h_pow)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [heatConvolutionHKND, div_eq_mul_one_div, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg_int.abs.const_mul _) (.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (heatKernelND_bound_pointwise hα ht y).1]
  exact mul_le_mul_of_nonneg_right (heatKernelND_bound_pointwise hα ht y).2 (abs_nonneg _)

end Heat

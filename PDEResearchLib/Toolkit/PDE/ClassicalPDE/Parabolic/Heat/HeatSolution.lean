import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Tactic.NormNum.RealSqrt
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Contrib.B34.Ref.Basics_Heat_HeatSolutionND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSolutionFromPDE
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatKernelEstimatesND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.Library.HeatSemigroupLp

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval Laplacian

namespace Heat

/-
### SECTION 7_2_2 in N dim
-/


/-- Convolution of the initial profile `g` with the heat kernel at time `t`. -/
noncomputable def heatConvolutionHKND {n : ℕ} (α : ℝ) (g : E n → ℝ) (x : E n) (t : ℝ) : ℝ :=
  toolkit_formula% (_root_.Library.Heat.heatConvolutionHKND α g x t) presenting (
    ∫ y, heatKernelND α (x - y) t * g y)

/-- The time derivative of the heat kernel at fixed spatial displacement. -/
noncomputable def HKtND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  toolkit_formula% (_root_.Library.Heat.HKtND α x t) presenting (
    deriv (fun τ => heatKernelND α x τ) t)

/-- The spatial gradient of the heat kernel at fixed time. -/
noncomputable def HKgradND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n :=
  toolkit_formula% (_root_.Library.Heat.HKgradND α x t) presenting (
    gradient (fun ξ => heatKernelND α ξ t) x)

section
/-- The spatial Laplacian of a scalar field on Euclidean space. -/
local prefix:max "Δ" => (fun {d : ℕ} (f : E d → ℝ) => (Laplacian.laplacian f : E d → ℝ))

/-- The spatial Laplacian of the heat kernel at fixed time. -/
noncomputable def HKlaplacianND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  Δ (fun ξ => heatKernelND α ξ t) x

end

/-- If `0 < α` and `0 < t`, then `HKtND α x t` equals `(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4
* Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 * Real.pi * α *
t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))`. -/
lemma HKtND_eq_derivative {n : ℕ} (hα : 0 < α) {t : ℝ} {x : E n} (ht : 0 < t) :
    HKtND α x t = ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) :=
  _root_.Library.Heat.HKtND_eq_derivative hα ht

/-- If `0 < t` and `0 < α`, then `HKgradND α x t` equals `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 /
(4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x`. -/
lemma HKgradND_eq_derivative {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HKgradND α x t = (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x :=
  _root_.Library.Heat.HKgradND_eq_derivative ht hα

/-- If `0 < t` and `0 < α`, then `HKlaplacianND α x t` equals `(-((n : ℝ) / (2 * α * t)) * (1 /
(Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 *
Real.pi * α * t))^n) * ((1 / (4 * α^2)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))`.
-/
lemma HKlaplacianND_eq_derivative {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HKlaplacianND α x t = ((-((n : ℝ) / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α^2)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  unfold HKlaplacianND
  exact laplacian_heatKernelND_x hα ht

/-- If `0 < α` and `0 < t`, then `(fun y : E n => HKtND α (x - y) t)` is almost everywhere
strongly measurable. -/
lemma meas_HKtND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  AEStronglyMeasurable (fun y : E n => HKtND α (x - y) t) :=
  _root_.Library.Heat.meas_HKtND hα ht

/-- If `0 < α` and `0 < t`, then `(fun y : E n => HKgradND α (x - y) t)` is continuous. -/
lemma cont_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  Continuous (fun y : E n => HKgradND α (x - y) t) := by
  simp_rw [HKgradND_eq_derivative ht hα]
  have h_sub : Continuous (fun y : E n => x - y) := continuous_const.sub continuous_id
  have h_norm_sq : Continuous (fun y : E n => ‖x - y‖^2) := Continuous.pow (Continuous.norm h_sub) 2
  have h_exp : Continuous (fun y : E n => Real.exp (-‖x - y‖^2 / (4 * α * t))) :=
    Real.continuous_exp.comp (Continuous.div_const (Continuous.neg h_norm_sq) (4 * α * t))
  have h_coeff : Continuous (fun y : E n => -(1 / (2 * α * t)) * Real.exp (-‖x - y‖^2 / (4 * α * t))
      * (1 / √(4 * Real.pi * α * t) ^ n)) :=
    Continuous.mul (Continuous.mul continuous_const h_exp) continuous_const
  exact Continuous.smul h_coeff h_sub

/-- If `0 < α` and `0 < t`, then `(fun y : E n => HKgradND α (x - y) t)` is almost everywhere
strongly measurable. -/
lemma meas_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  AEStronglyMeasurable (fun y : E n => HKgradND α (x - y) t) :=
  (cont_HKgradND hα ht).aestronglyMeasurable

/-- `(fun y : E n => heatKernelND α (x - y) t)` is continuous. -/
lemma cont_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} :
  Continuous (fun y : E n => heatKernelND α (x - y) t) :=
  _root_.Library.Heat.cont_heatKernelND

/-- `(fun y : E n => heatKernelND α (x - y) t)` is almost everywhere strongly measurable. -/
lemma meas_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} :
  AEStronglyMeasurable (fun y : E n => heatKernelND α (x - y) t) :=
  cont_heatKernelND.aestronglyMeasurable

/-- The time-dependent uniform bound for the spatial gradient of the heat kernel. -/
noncomputable def KgradND (n : ℕ) (α t : ℝ) : ℝ :=
  toolkit_formula% (_root_.GraduateBatchB34.Library.Heat.KgradND n α t) presenting (
    1 / (Real.sqrt (α * t) * (Real.sqrt (4 * Real.pi * α * t))^n))

/-- The time-dependent uniform bound for the spatial Laplacian of the heat kernel. -/
noncomputable def KlaplacianND (n : ℕ) (α t : ℝ) : ℝ :=
  toolkit_formula% (_root_.GraduateBatchB34.Library.Heat.KlaplacianND n α t) presenting (
    ((n : ℝ) + 2 * Real.exp (-1)) / (2 * α * t * (Real.sqrt (4 * Real.pi * α * t))^n))

/-- If `0 < α` and `0 < t`, then the exponential of `-‖v‖^2 / (4 * α * t)` is bounded above by
`1`. -/
lemma exp_heatND_le_one {n : ℕ} (v : E n) (α t : ℝ) (hα : 0 < α) (ht : 0 < t) :
    Real.exp (-‖v‖^2 / (4 * α * t)) ≤ 1 :=
  _root_.Library.Heat.exp_heatND_le_one v α t hα ht

/-- If `0 < α` and `0 < t`, then for every `y : E n`, `heatKernelND α (x - y) t` is bounded below
by `0` and `heatKernelND α (x - y) t` is bounded above by `1 / (Real.sqrt (4 * Real.pi * α *
t))^n`. -/
lemma heatKernelND_bound_pointwise {n : ℕ} {α t : ℝ} {x : E n}
    (hα : 0 < α) (ht : 0 < t) :
    ∀ y : E n, heatKernelND α (x - y) t ≥ 0 ∧
      heatKernelND α (x - y) t ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n :=
  @_root_.Library.Heat.heatKernelND_bound_pointwise n α t x hα ht

/-- If `0 < α` and `0 < t`, then `(fun y : E n => heatKernelND α (x - y) t)` belongs to $L^\infty$
with respect to `volume`. -/
lemma Linfty_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    MemLp (fun y : E n => heatKernelND α (x - y) t) ∞ volume := by
  refine memLp_top_of_bound meas_heatKernelND (1 / (Real.sqrt (4 * Real.pi * α * t))^n) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (heatKernelND_bound_pointwise hα ht y).1]
  exact (heatKernelND_bound_pointwise hα ht y).2

/-- `x * Real.exp (-x)` is bounded above by the exponential of `-1`. -/
lemma bound_norm_exp_neg_norm {x : ℝ} :
    x * Real.exp (-x) ≤ Real.exp (-1) :=
  _root_.Heat.bound_x_exp_neg_x

/-- If `0 < t` and `0 < α`, then the absolute value of `HKtND α x t` is bounded above by `((n + 2)
/ (2 * t)) * cND n α t`. -/
lemma pointwise_bound_HKtND {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    |HKtND α x t| ≤ ((n + 2) / (2 * t)) * cND n α t := by
  simp_rw [HKtND_eq_derivative hα ht]
  have h_cND : cND n α t = 1 / (Real.sqrt (4 * Real.pi * α * t))^n := by
    unfold cND heatKND
    rfl
  have bound_1 : |(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
      Real.exp (-‖x‖^2 / (4 * α * t))| ≤ ((n : ℝ) / (2 * t)) * cND n α t := by
    rw [h_cND]
    have h_pos : 0 ≤ ((n : ℝ) / (2 * t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
        Real.exp (-‖x‖^2 / (4 * α * t)) := by positivity
    have h_abs : |(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
        Real.exp (-‖x‖^2 / (4 * α * t))| = ((n : ℝ) / (2 * t) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) := by
      calc |(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
            Real.exp (-‖x‖^2 / (4 * α * t))|
        _ = |- (((n : ℝ) / (2 * t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
            Real.exp (-‖x‖^2 / (4 * α * t)))| := by congr 1; ring
        _ = (((n : ℝ) / (2 * t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
            Real.exp (-‖x‖^2 / (4 * α * t))) := by rw [abs_neg, abs_of_nonneg h_pos]
    rw [h_abs]
    have hexp := exp_heatND_le_one x α t hα ht
    calc ((n : ℝ) / (2 * t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
          Real.exp (-‖x‖^2 / (4 * α * t))
      _ ≤ ((n : ℝ) / (2 * t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by ring

  have bound_2 : |(1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) *
      Real.exp (-‖x‖^2 / (4 * α * t))| ≤ (1 / t) * cND n α t := by
    rw [h_cND]
    have h_pos : 0 ≤ (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2)
        * Real.exp (-‖x‖^2 / (4 * α * t)) := by positivity
    rw [abs_of_nonneg h_pos]
    have rearrange : (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2)
        * Real.exp (-‖x‖^2 / (4 * α * t)) =
      (1 / t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
          ((‖x‖^2 / (4 * α * t)) * Real.exp (-(‖x‖^2 / (4 * α * t)))) := by ring_nf
    rw [rearrange]
    have bound_exp : (‖x‖^2 / (4 * α * t)) * Real.exp (-(‖x‖^2 / (4 * α * t))) ≤ 1 := by
      calc (‖x‖^2 / (4 * α * t)) * Real.exp (-(‖x‖^2 / (4 * α * t)))
        _ ≤ Real.exp (-1) := bound_norm_exp_neg_norm
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc (1 / t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
          ((‖x‖^2 / (4 * α * t)) * Real.exp (-(‖x‖^2 / (4 * α * t))))
      _ ≤ (1 / t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * 1 := mul_le_mul_of_nonneg_left
          bound_exp (by positivity)
      _ = (1 / t) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := mul_one _
  calc
    |(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
        Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
        ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))|
      ≤ |(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
          Real.exp (-‖x‖^2 / (4 * α * t))| + |(1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
          ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))| := abs_add_le _ _
    _ ≤ ((n : ℝ) / (2 * t)) * cND n α t + (1 / t) * cND n α t := add_le_add bound_1 bound_2
    _ = ((n + 2) / (2 * t)) * cND n α t := by
      ring

/-- If `0 < t` and `0 < α`, then the norm of `HKgradND α x t` is bounded above by `KgradND n α t`.
-/
lemma pointwise_bound_HKgradND {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    ‖HKgradND α x t‖ ≤ KgradND n α t := by
  rw [HKgradND_eq_derivative ht hα]
  have h_norm : ‖(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x‖ =
    (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
        (‖x‖ * Real.exp (-(1 / (4 * α * t)) * ‖x‖^2)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have h1 : 0 ≤ 1 / (2 * α * t) := by positivity
    have h2 : 0 ≤ Real.exp (-‖x‖^2 / (4 * α * t)) := by positivity
    have h3 : 0 ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n := by positivity
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
    have h_exp : Real.exp (-‖x‖^2 / (4 * α * t)) = Real.exp (-(1 / (4 * α * t)) *
        ‖x‖^2) := by congr 1; ring
    rw [h_exp]
    ring

  have h_base : ‖x‖ * Real.exp (-(1 / (4 * α * t)) * ‖x‖^2) ≤ (Real.sqrt (1 / (4 * α * t)))⁻¹ := by
    have hε : 0 < 1 / (4 * α * t) := by positivity
    have h_bound := Real.abs_mulExpNegMulSq_le (hε := hε) (x := ‖x‖)
    have h_pos : 0 ≤ ‖x‖ * Real.exp (-(1 / (4 * α * t)) * ‖x‖^2) := by positivity
    calc ‖x‖ * Real.exp (-(1 / (4 * α * t)) * ‖x‖^2)
      _ = |‖x‖ * Real.exp (-(1 / (4 * α * t)) * ‖x‖^2)| := (abs_of_nonneg h_pos).symm
      _ ≤ (Real.sqrt (1 / (4 * α * t)))⁻¹ := by
        simpa [Real.mulExpNegMulSq, mul_comm, mul_left_comm, mul_assoc, pow_two] using h_bound

  have h_KgradND : KgradND n α t = (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
      (Real.sqrt (1 / (4 * α * t)))⁻¹ := by
    have h1 : 0 < α * t := mul_pos hα ht
    have h2 : Real.sqrt (1 / (4 * α * t)) = 1 / (2 * Real.sqrt (α * t)) := by
      have hd : (0 : ℝ) ≤ 4 := by norm_num
      rw [Real.sqrt_div (by positivity), Real.sqrt_one]
      field_simp
      ring_nf
      simp[hd]
      left
      ring
    have h3 : (Real.sqrt (α * t))^2 = α * t := Real.sq_sqrt (le_of_lt h1)
    rw [h2, inv_div, div_one]
    unfold KgradND
    calc 1 / (Real.sqrt (α * t) * (Real.sqrt (4 * Real.pi * α * t)) ^ n)
      _ = (1 / (2 * (Real.sqrt (α * t))^2)) * (1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n) *
          (2 * Real.sqrt (α * t)) := by
        have h_ne : Real.sqrt (α * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
        have hp_pos : 0 < Real.sqrt (4 * Real.pi * α * t) := Real.sqrt_pos.mpr (by positivity)
        have hp_ne : (Real.sqrt (4 * Real.pi * α * t)) ^ n ≠ 0 := ne_of_gt (pow_pos hp_pos n)
        field_simp
      _ = (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t)) ^ n) *
          (2 * Real.sqrt (α * t)) := by
        rw[h3]
        field_simp
  rw [h_norm, h_KgradND]
  have h_pos : 0 ≤ (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
    positivity
  exact mul_le_mul_of_nonneg_left h_base h_pos

/-- Assume `0 < τ`, `0 < α`, and `τ ≤ t`. Then `cND n α t` is bounded above by `cND n α τ`. -/
lemma mono_CoeffND {n : ℕ} {α t τ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hsize : τ ≤ t) :
    cND n α t ≤ cND n α τ :=
  _root_.Library.Heat.mono_CoeffND hτ hα hsize

/-- If `0 < α` and `0 < t`, then `(fun x : E n => heatKernelND α x t)` is integrable. -/
lemma integrable_heatKernelND {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun x : E n => heatKernelND α x t) :=
  _root_.Library.Heat.integrable_heatKernelND hα ht

/-- If `0 < α` and `0 < t`, then `(fun y : E n => heatKernelND α (x - y) t)` is integrable. -/
lemma integrable_heatKernelND_slice {n : ℕ} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (x : E n) :
    Integrable (fun y : E n => heatKernelND α (x - y) t) :=
  _root_.Library.Heat.integrable_heatKernelND_slice hα ht x

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then `(fun y : E n => heatKernelND α (x - y) t
* g y)` is integrable. -/
lemma integrable_heatKernelND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n => heatKernelND α (x - y) t * g y) := by
  exact Integrable.smul_of_top_right hg (Linfty_heatKernelND hα ht)

/-- Assume `0 < α`, `0 < t`, and `g` is integrable with respect to `volume`. Then `(fun y : E n =>
heatKernelND α (x - y) t * g y)` is almost everywhere strongly measurable with respect to
`volume`. -/
lemma aestronglyMeasurable_heatKernelND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) (g : E n → ℝ) (hg : Integrable g volume) :
      AEStronglyMeasurable (fun y : E n => heatKernelND α (x - y) t * g y) volume := by
  exact (integrable_heatKernelND_mul_of_L1 g hα ht hg).aestronglyMeasurable

/-- Assume `g` is integrable, `0 < α`, and `0 < t`. Then `(fun y : E n => HKtND α (x - y) t * g
y)` is almost everywhere strongly measurable with respect to `volume`. -/
lemma aestronglyMeasurable_HKtND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hg : Integrable g) (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y : E n => HKtND α (x - y) t * g y) volume := by
  exact (meas_HKtND hα ht).mul hg.aestronglyMeasurable

/-- Assume `g` is integrable, `0 < α`, and `0 < t`. Then `(fun y : E n => g y • HKgradND α (x - y)
t)` is almost everywhere strongly measurable with respect to `volume`. -/
lemma aestronglyMeasurable_HKgradND_mul
    {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ)
    (hg : Integrable g) (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y : E n => g y • HKgradND α (x - y) t) volume := by
  exact hg.aestronglyMeasurable.smul (meas_HKgradND hα ht)

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then `(fun y : E n => g y • HKgradND α (x - y)
t)` is integrable. -/
lemma integ_HKgradND_mul_of_L1
    {n : ℕ} {α : ℝ} (g : E n → ℝ) {x : E n} {t : ℝ}
    (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    Integrable (fun y : E n => g y • HKgradND α (x - y) t) := by
  have h_meas := aestronglyMeasurable_HKgradND_mul (x := x) g hg hα ht
  have h_bound : ∀ᵐ y ∂volume, ‖g y • HKgradND α (x - y) t‖ ≤ ‖KgradND n α t * ‖g y‖‖ := by
    filter_upwards with y
    calc ‖g y • HKgradND α (x - y) t‖
      _ = ‖HKgradND α (x - y) t‖ * ‖g y‖ := by rw [norm_smul, mul_comm]
      _ ≤ KgradND n α t * ‖g y‖ := mul_le_mul_of_nonneg_right
          (pointwise_bound_HKgradND ht hα) (norm_nonneg _)
      _ = ‖KgradND n α t * ‖g y‖‖ := by
        have hp : 0 ≤ KgradND n α t := by unfold KgradND; positivity
        exact (Real.norm_of_nonneg (mul_nonneg hp (norm_nonneg _))).symm
  exact Integrable.mono (hg.norm.const_mul (KgradND n α t)) h_meas h_bound

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `τ ∈
Metric.ball t (t / 2)`, the derivative of `fun τ' => heatKernelND α (x - y) τ' * g y` at `τ` is
`HKtND α (x - y) τ * g y`. -/
lemma diff_HKtND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t / 2),
      HasDerivAt (fun τ' => heatKernelND α (x - y) τ' * g y) (HKtND α (x - y) τ * g y) τ :=
  _root_.Library.Heat.diff_HKtND_mul g ht hα

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `x' ∈
Metric.ball x 1`, the Fréchet derivative of `fun x'' => heatKernelND α (x'' - y) t * g y` at `x'`
is `(g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t)`. -/
lemma diff_HKgradND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' => heatKernelND α (x'' - y) t * g y) ((g y) •
          (toDual ℝ (E n)) (HKgradND α (x' - y) t)) x' :=
  _root_.Library.Heat.diff_HKgradND_mul g ht hα

/-- Multiplication by the fixed data value gives the spatial derivative of the weighted heat
kernel gradient in terms of its Hessian. -/
lemma diff_HKlaplacianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' => g y • HKgradND α (x'' - y) t)
        (g y • (
          (-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
              (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)
          +
          (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
              (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)
        )) x' :=
  _root_.Library.Heat.diff_HKlaplacianND_mul g ht hα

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

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then the derivative of `(fun τ => ∫ y,
heatKernelND α (x - y) τ * g y ∂volume)` at `t` is `(∫ y, HKtND α (x - y) t * g y ∂volume)`. -/
lemma swap_t_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α)
    (hg : Integrable g) :
    HasDerivAt (fun τ => ∫ y, heatKernelND α (x - y) τ * g y ∂volume) (∫ y, HKtND α (x - y) t *
        g y ∂volume) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t (by positivity : 0 < t / 2)) ?_
    (integrable_heatKernelND_mul_of_L1 g hα ht hg)
    (aestronglyMeasurable_HKtND_mul g hg hα ht)
    (Eventually.of_forall fun y => bound_HKtND_mul_loc hα ht x y g)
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

/-- Assume `g` is integrable, `0 < α`, and `0 < t`. Then `fun y => (g y) • (toDual ℝ (E n))
(HKgradND α (x - y) t)` is almost everywhere strongly measurable with respect to `volume`. -/
lemma meas_HKgradND_mul_dual {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (hg : Integrable g)
    (hα : 0 < α) (ht : 0 < t) :
    AEStronglyMeasurable (fun y => (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)) volume := by
  have h_eq : (fun y => (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)) = fun y =>
      (toDual ℝ (E n)) (g y • HKgradND α (x - y) t) := by
    funext y
    exact (map_smul (toDual ℝ (E n)) (g y) (HKgradND α (x - y) t)).symm
  rw [h_eq]
  exact Continuous.comp_aestronglyMeasurable (ContinuousLinearMap.continuous
      (toDual ℝ (E n)).toContinuousLinearMap) (aestronglyMeasurable_HKgradND_mul g hg hα ht)

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then the gradient of `(fun x' => ∫ y,
heatKernelND α (x' - y) t * g y ∂volume)` at `x` is the integral `∫ y, g y • HKgradND α (x - y) t
∂volume`. -/
lemma swap_grad_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α)
    (hg : Integrable g) :
    gradient (fun x' => ∫ y, heatKernelND α (x' - y) t * g y ∂volume) x = ∫ y, g y •
        HKgradND α (x - y) t ∂volume := by
  have h_deriv_full : HasFDerivAt (fun x' => ∫ y, heatKernelND α (x' - y) t * g y ∂volume)
    (∫ y, (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t) ∂volume) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun _ => aestronglyMeasurable_heatKernelND_mul hα ht g hg)
      (integrable_heatKernelND_mul_of_L1 g hα ht hg)
      (meas_HKgradND_mul_dual g hg hα ht)
      (Eventually.of_forall fun y => bound_HKgradND_mul_loc ht hα x y g)
      (hg.norm.const_mul (KgradND n α t))
      (diff_HKgradND_mul g ht hα)
  unfold gradient
  rw [h_deriv_full.fderiv]
  have h_integrand_eq : (fun y => (g y) • (toDual ℝ (E n)) (HKgradND α (x - y) t)) = fun y =>
      toDual ℝ (E n) (g y • HKgradND α (x - y) t) := by
    funext y
    exact (map_smul (toDual ℝ (E n)) (g y) (HKgradND α (x - y) t)).symm
  erw [h_integrand_eq, ContinuousLinearMap.integral_comp_comm (toDual ℝ (E n)).toContinuousLinearMap
      (integ_HKgradND_mul_of_L1 g hα ht hg)]
  exact LinearIsometryEquiv.symm_apply_apply (toDual ℝ (E n)) _

/-- The spatial Hessian of the heat kernel as a continuous linear map. -/
noncomputable def HKhessianND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n →L[ℝ] E n :=
  toolkit_formula% (_root_.Library.Heat.HKhessianND α x t) presenting (
    (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
          • ContinuousLinearMap.id ℝ (E n) +
      (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ x).smulRight x)

/-- The time-dependent uniform bound for the operator norm of the spatial Hessian of the heat
kernel. -/
noncomputable def KHessianND (n : ℕ) (α t : ℝ) : ℝ :=
  (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) +
  (1 / (α * t)) * Real.exp (-1) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)

/-- `(fun p : (E n →L[ℝ] ℝ) × E n => p.1.smulRight p.2)` is a bounded bilinear map over `ℝ`. -/
lemma isBoundedBilinearMap_smulRight {n : ℕ} :
    IsBoundedBilinearMap ℝ (fun p : (E n →L[ℝ] ℝ) × E n => p.1.smulRight p.2) := {
  add_left := fun f₁ f₂ v => by
    ext1 z; simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, add_smul]
  smul_left := fun c f v => by
    ext1 z
    simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_smul]
  add_right := fun f v₁ v₂ => by
    ext1 z; simp only [ContinuousLinearMap.smulRight_apply, smul_add]; rfl
  smul_right := fun c f v => by
    ext1 z
    simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    exact smul_comm (f z) c v
  bound := ⟨1, zero_lt_one, fun f v => by
    simp only [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f z) (norm_nonneg _)⟩
}

/-- The map `fun y => HKhessianND α (x - y) t` is continuous. -/
lemma cont_HKhessianND {n : ℕ} {α t : ℝ} {x : E n} :
    Continuous (fun y => HKhessianND α (x - y) t) :=
  _root_.Library.Heat.cont_HKhessianND

/-- If `g` is integrable, then `fun y => g y • HKhessianND α (x - y) t` is almost everywhere
strongly measurable with respect to `volume`. -/
lemma meas_HKhessianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (hg : Integrable g):
    AEStronglyMeasurable (fun y => g y • HKhessianND α (x - y) t) volume :=
  hg.aestronglyMeasurable.smul cont_HKhessianND.aestronglyMeasurable

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `x' ∈
Metric.ball x 1`, the norm of `g y • HKhessianND α (x' - y) t` is bounded above by `KHessianND n α
t * ‖g y‖`. -/
lemma bound_HKhessianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1, ‖g y • HKhessianND α (x' - y) t‖ ≤
        KHessianND n α t * ‖g y‖ := by
  filter_upwards with y
  intro x' _

  have bound_term1 : ‖(-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)‖ ≤
      (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
    calc ‖(-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)‖
      _ ≤ |-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)| * 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = (1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
        rw [mul_one, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ (1 / (2 * α * t)) * 1 * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
        gcongr
        exact exp_heatND_le_one (x' - y) α t hα ht
      _ = (1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by rw [mul_one]

  have bound_term2 : ‖(((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)‖ ≤
      (1 / (α * t)) * Real.exp (-1) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
    have h_coeff_pos : 0 ≤ (1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by positivity
    have h_op : ‖(((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)‖ ≤
        ((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
            (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * ‖x' - y‖^2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, coe_innerSL_apply,
          smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h_coeff_pos]
      have h_alg : ∀ C V W : ℝ, C * (V * W) * V = C * V^2 * W := fun _ _ _ => by ring
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x' - y)
          v) h_coeff_pos) (norm_nonneg _)).trans_eq (h_alg _ _ _)
    calc ‖(((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)‖
      _ ≤ ((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) *
          (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * ‖x' - y‖^2 := h_op
      _ = (1 / (α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
          ((‖x' - y‖^2 / (4 * α * t)) * Real.exp (-(‖x' - y‖^2 / (4 * α * t)))) := by
        have h_alg2 : ∀ a t V E S : ℝ, ((1 / (4 * a^2 * t^2)) * E * S) * V^2 = (1 / (a * t)) * S *
            ((V^2 / (4 * a * t)) * E) := fun _ _ _ _ _ => by ring
        have h_sign : ∀ V a t : ℝ, -V^2 / (4 * a * t) = -(V^2 / (4 * a * t)) := fun _ _ _ => by ring
        rw [h_sign ‖x' - y‖ α t]
        exact h_alg2 α t ‖x' - y‖ (Real.exp (-(‖x' - y‖^2 / (4 * α * t))))
            (1 / (Real.sqrt (4 * Real.pi * α * t))^n)
      _ ≤ (1 / (α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * Real.exp (-1) := by
        gcongr
        exact bound_norm_exp_neg_norm (x := ‖x' - y‖^2 / (4 * α * t))
      _ = (1 / (α * t)) * Real.exp (-1) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n) := by
        have h_alg3 : ∀ A S E : ℝ, A * S * E = A * E * S := fun _ _ _ => by ring
        exact h_alg3 _ _ _

  have bound_D : ‖HKhessianND α (x' - y) t‖ ≤ KHessianND n α t := by
    unfold HKhessianND KHessianND
    exact (norm_add_le _ _).trans (add_le_add bound_term1 bound_term2)

  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right bound_D (norm_nonneg _)

/-- `LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n)` equals `c * ‖x‖^2`.
-/
lemma trace_smulRight_innerSL_eq {n : ℕ} (c : ℝ) (x : E n) :
    LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n) = c * ‖x‖^2 :=
  _root_.Library.Heat.trace_smulRight_innerSL_eq c x

/-- If `0 < t` and `0 < α`, then `LinearMap.trace ℝ (E n) (HKhessianND α x t : E n →ₗ[ℝ] E n)`
equals `HKlaplacianND α x t`. -/
lemma trace_HKhessianND {n : ℕ} {α t : ℝ} (x : E n) (ht : 0 < t) (hα : 0 < α) :
    LinearMap.trace ℝ (E n) (HKhessianND α x t : E n →ₗ[ℝ] E n) = HKlaplacianND α x t := by
  dsimp [HKhessianND]
  rw [map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
  rw [trace_smulRight_innerSL_eq, HKlaplacianND_eq_derivative ht hα]
  simp only [smul_eq_mul]
  ring

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then `LinearMap.trace ℝ (E n) ((∫ y, g y •
HKhessianND α (x - y) t ∂volume : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)` is the integral `∫ y,
HKlaplacianND α (x - y) t * g y ∂volume`. -/
lemma integral_trace_comm_HKhessianND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t)
    (hα : 0 < α) (hg : Integrable g) :
    LinearMap.trace ℝ (E n) ((∫ y, g y • HKhessianND α (x - y) t ∂volume : E n →L[ℝ] E
        n) : E n →ₗ[ℝ] E n) =
    ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
  let Tr_lin : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ := {
    toFun := fun A => LinearMap.trace ℝ (E n) (A : E n →ₗ[ℝ] E n)
    map_add' := fun A B => by
      have h_add : ((A + B : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = (A : E n →ₗ[ℝ] E n) +
          (B : E n →ₗ[ℝ] E n) := rfl
      rw [h_add, map_add]
    map_smul' := fun c A => by
      have h_smul : ((c • A : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = c • (A : E n →ₗ[ℝ] E n) := rfl
      rw [h_smul, map_smul, RingHom.id_apply]
  }
  let Tr : (E n →L[ℝ] E n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tr_lin
  have h_integ_D : Integrable (fun y => g y • HKhessianND α (x - y) t) volume := by
    have h_pos : 0 ≤ KHessianND n α t := by unfold KHessianND; positivity
    have h_bound : ∀ᵐ y ∂volume, ‖g y • HKhessianND α (x - y) t‖ ≤ ‖KHessianND n α t * ‖g y‖‖ := by
      filter_upwards [bound_HKhessianND_mul g ht hα] with y hy
      calc ‖g y • HKhessianND α (x - y) t‖
        _ ≤ KHessianND n α t * ‖g y‖ := hy x (Metric.mem_ball_self (by norm_num))
        _ = ‖KHessianND n α t * ‖g y‖‖ := (Real.norm_of_nonneg
            (mul_nonneg h_pos (norm_nonneg _))).symm
    exact Integrable.mono (hg.norm.const_mul (KHessianND n α t)) (meas_HKhessianND_mul g hg) h_bound
  calc LinearMap.trace ℝ (E n) ((∫ y, g y • HKhessianND α (x - y) t ∂volume : E n →L[ℝ] E n) : E n
        →ₗ[ℝ] E n)
    _ = Tr (∫ y, g y • HKhessianND α (x - y) t ∂volume) := rfl
    _ = ∫ y, Tr (g y • HKhessianND α (x - y) t) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm Tr h_integ_D).symm
    _ = ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
      congr 1
      ext y
      calc Tr (g y • HKhessianND α (x - y) t)
        _ = LinearMap.trace ℝ (E n) ((g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) :
            E n →ₗ[ℝ] E n) := rfl
        _ = g y • LinearMap.trace ℝ (E n) (HKhessianND α (x - y) t : E n →ₗ[ℝ] E n) := by
          have h_smul : ((g y • HKhessianND α (x - y) t : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = g y •
              (HKhessianND α (x - y) t : E n →ₗ[ℝ] E n) := rfl
          rw [h_smul, map_smul]
        _ = g y * HKlaplacianND α (x - y) t := by rw [trace_HKhessianND _ ht hα]; rfl
        _ = HKlaplacianND α (x - y) t * g y := mul_comm _ _

/-- Assume `0 < t`, `0 < α`, and `g` is integrable. Then `Δ (fun x' => ∫ y, heatKernelND α (x' -
y) t * g y ∂volume) x` is the integral `∫ y, HKlaplacianND α (x - y) t * g y ∂volume`. -/
lemma swap_laplacian_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t)
    (hα : 0 < α) (hg : Integrable g) :
    Δ (fun x' => ∫ y, heatKernelND α (x' - y) t * g y ∂volume) x =
      ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
  have h_grad_eq : gradient (fun x' => ∫ y, heatKernelND α (x' - y) t * g y ∂volume) =
    fun x' => ∫ y, g y • HKgradND α (x' - y) t ∂volume := by
    funext x'
    exact swap_grad_heatKernelND g ht hα hg
  rw [PDEResLib.Laplace.laplacian_eq_trace_fderiv_gradient, h_grad_eq]
  have h_deriv_full : HasFDerivAt (fun x' => ∫ y, g y • HKgradND α (x' - y) t ∂volume)
    (∫ y, g y • HKhessianND α (x - y) t ∂volume) x := by
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun _ => aestronglyMeasurable_HKgradND_mul g hg hα ht)
      (integ_HKgradND_mul_of_L1 g hα ht hg)
      (meas_HKhessianND_mul g hg)
      (bound_HKhessianND_mul g ht hα)
      (hg.norm.const_mul (KHessianND n α t))
      (diff_HKlaplacianND_mul g ht hα)
  rw [h_deriv_full.fderiv]
  exact integral_trace_comm_HKhessianND g ht hα hg

/-- Assume `0 < α`, `0 < t`, and `g` is integrable. Then for every `x : E n`, the derivative of
`fun τ => heatConvolutionHKND α g x τ` at `t` equals `α * Δ (fun x' => heatConvolutionHKND α g x'
t) x`. -/
theorem heat_from_convolution_heatKernelND {n : ℕ} {α : ℝ} (g : E n → ℝ) (hα : 0 < α) (ht : 0 < t)
    (hg : Integrable g) :
    ∀ x : E n, deriv (fun τ => heatConvolutionHKND α g x τ) t =
      α * Δ (fun x' => heatConvolutionHKND α g x' t) x := by
  intro x
  have h_lap : Δ (fun x' => heatConvolutionHKND α g x' t) x =
      ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := by
    have h_expand : (fun x' => heatConvolutionHKND α g x' t) = fun x' => ∫ y,
        heatKernelND α (x' - y) t * g y ∂volume := by
      ext x'
      rw [heatConvolutionHKND]
    rw [h_expand]
    exact swap_laplacian_heatKernelND g ht hα hg
  calc deriv (fun τ => heatConvolutionHKND α g x τ) t
    _ = deriv (fun τ => ∫ y, heatKernelND α (x - y) τ * g y ∂volume)
        t := by simp_rw [heatConvolutionHKND]
    _ = ∫ y, HKtND α (x - y) t * g y ∂volume := (swap_t_heatKernelND g ht hα hg (x := x)).deriv
    _ = ∫ y, α * (HKlaplacianND α (x - y) t * g y) ∂volume := by
      have h_eq : ∀ y, HKtND α (x - y) t * g y = α *
          (HKlaplacianND α (x - y) t * g y) := fun y => by
        have hpde : HKtND α (x - y) t = α * HKlaplacianND α (x - y) t := by
          unfold HKtND HKlaplacianND
          exact heatKernelND_solves_heat_eq α hα ht (x := x - y)
        rw [hpde]
        ring
      simp_rw [h_eq]
    _ = α * ∫ y, HKlaplacianND α (x - y) t * g y ∂volume := MeasureTheory.integral_const_mul α
        (fun y => HKlaplacianND α (x - y) t * g y)
    _ = α * Δ (fun x' => heatConvolutionHKND α g x' t) x := by rw [h_lap]

variable {n : ℕ} {g : E n → ℝ} (hg_int : Integrable g volume)

end Heat

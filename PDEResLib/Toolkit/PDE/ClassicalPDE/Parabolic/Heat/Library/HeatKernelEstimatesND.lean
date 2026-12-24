import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PDEResLib.Toolkit.Calculus.DivergenceTheorem.Library.DivergenceTheoremApparatus
import PDEResLib.Toolkit.Calculus.GraphHausdorffMeasure.Library.HypersurfaceIntegration
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus
import PDEResLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResLib.Toolkit.MeasureTheory.Library.LebesgueDifferentiation
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! ## L140: Internal apparatus of the whole-space heat Cauchy problem: derivatives and Gaussian bounds of the heat kernel on ℝⁿ, approximation of the identity, differentiation of heat convolutions -/

/-!
# The heat kernel on `ℝⁿ`: derivatives, Gaussian bounds, approximation of the identity

For `heatKernelND α x t = (4παt)^{−n/2} e^{−|x|²/(4αt)}` and the heat convolution
`heatConvolutionHKND α g` of L63 on `E n = EuclideanSpace ℝ (Fin n)`:

* `integral_gaussian_norm_euclidean`, `integral_heatKernelND_one_gaussian` — Gaussian integrals
  (unit mass of the kernel);
* `hasDerivAt_heatKernelND_t`, `hasFDerivAt_heatKernelND_x`, `laplacian_heatKernelND_x`,
  `heatKernelND_solves_heat_eq` — the kernel solves `∂ₜK = αΔK` for `t > 0`;
* `HKtND`, `HKgradND`, `HKhessianND` — its time derivative, gradient and Hessian with Gaussian
  bounds (`norm_HKgradND_le_gaussian`, `norm_HKhessianND_le_gaussian`, `abs_HKtND_le_gaussian`);
* `heatKernelND_approx_identity`, `heatKernelND_IVP_limit`,
  `tendsto_heatConvolutionHKND_of_bounded_continuous` — approximation of the identity: for bounded
  continuous `g`, `heatConvolutionHKND α g (x', t) → g x` as `(x', t) → (x, 0⁺)`;
* `hasFDerivAt_x_heatConvolutionHKND_of_bounded`, `laplacian_heatConvolutionHKND_of_bounded`,
  `hasDerivAt_t_heatConvolutionHKND_eq_laplacian` — differentiation under the integral sign:
  the heat convolution of bounded data solves the heat equation for `t > 0`;
* `heatExtND α g` — the convolution for `t > 0` extended by `g` at `t ≤ 0`, continuous on
  `ℝⁿ × [0, ∞)` (`continuousOn_heatExtND`).

Adapted from the reference modules `PDE/Basics/Heat/{HeatKernelND, HeatSolutionND,
HeatSolutionPropertyND, HeatKernelGradientBoundND, HeatKernelBoundedDataND}.lean`.
-/

section

namespace Library
open RefRoot

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
variable (α t : ℝ)


/-- The constant $4πα$ in the normalization of the heat kernel. -/
noncomputable def heatKND (α : ℝ) : ℝ := 4 * Real.pi * α

/-- The normalization factor $(4παt)^{-n/2}$ of the heat kernel. -/
@[simp]
noncomputable def cND (n : ℕ) (α : ℝ) (t : ℝ) : ℝ := 1 / (Real.sqrt ((heatKND α) * t))^n

/-- `(fun x : ℝ => Real.exp (-x^2))` is integrable. -/
lemma integrable_exp_neg_sq : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one


/-- `(fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(u i)^2))` is integrable. -/
lemma integrable_pi_gaussian (m : ℕ) :
    Integrable (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-(u i)^2)) := by
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod_dep (E := fun _ : Fin m => ℝ)
    (f := fun _ x => Real.exp (-x ^ 2)) (μ := fun _ => volume)
    (fun _ => integrable_exp_neg_sq)

section Derivatives
/-- If `x > 0`, then the derivative of `fun τ => 1 / (Real.sqrt τ)^n` at `x` is `-((n : ℝ) / (2 *
x)) * (1 / (Real.sqrt x)^n)`. -/
lemma deriv_sqrt_inv_pow_n {x : ℝ} {n : ℕ} (hx : x > 0) :
    HasDerivAt (fun τ => 1 / (Real.sqrt τ)^n)
                (-((n : ℝ) / (2 * x)) * (1 / (Real.sqrt x)^n)) x := by
  apply HasDerivAt.congr_deriv ((hasDerivAt_const _ (1 : ℝ)).div ((Real.hasDerivAt_sqrt (ne_of_gt hx)).pow n) (ne_of_gt (pow_pos (Real.sqrt_pos.mpr hx) n)))
  cases n with
  | zero => simp
  | succ m =>
    rw [show (m + 1 - 1 : ℕ) = m from rfl]
    simp only [Pi.pow_apply]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt (pow_pos (Real.sqrt_pos.mpr hx) (m + 1))]
    have hx_sq : x = (Real.sqrt x)^2 := (Real.sq_sqrt (le_of_lt hx)).symm
    generalize Real.sqrt x = s at hx_sq ⊢
    rw [hx_sq]
    ring_nf


/-- If `0 < t` and `0 < α`, then the Fréchet derivative of `fun x' => Real.exp (-‖x'‖^2 / (4 * α *
t))` at `x` is `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t))) • innerSL ℝ x`. -/
lemma hasFDerivAt_exp_neg_norm_sq {n : ℕ} {α t : ℝ} (x : E n) (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun x' => Real.exp (-‖x'‖^2 / (4 * α * t)))
      ((-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t))) • innerSL ℝ x) x := by
  let c : ℝ := 4 * α * t
  let R : ℝ := ‖x‖ ^ 2
  have hg : HasDerivAt (fun r : ℝ => -r / c) (-1 / c) R :=
    (hasDerivAt_id R).neg.div_const c
  have he : HasDerivAt (fun r : ℝ => Real.exp (-r / c))
      (Real.exp (-R / c) * (-1 / c)) R :=
    hg.exp
  have coeff : (Real.exp (-R / c) * (-1 / c)) * 2 =
      -(1 / (2 * α * t)) * Real.exp (-R / c) := by
    dsimp only [c]
    field_simp
    ring
  have hnorm : HasFDerivAt (fun y : E n => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    hasFDerivAt_norm_sq x
  exact (he.comp_hasFDerivAt x hnorm).congr_fderiv (by rw [smul_smul, coeff])


/-- If `0 < α` and `0 < t`, then the derivative of `fun τ => heatKernelND α x τ` at `t` is `(-((n
: ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) +
(1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2
/ (4 * α * t))`. -/
lemma hasDerivAt_heatKernelND_t {n : ℕ} (hα : 0 < α) {t : ℝ} {x : E n} (ht : 0 < t) :
    HasDerivAt (fun τ => heatKernelND α x τ)
      ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
         Real.exp (-‖x‖^2 / (4 * α * t))
       + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
         ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) t := by
  unfold heatKernelND
  generalize ‖x‖ = R
  clear x
  have ha : 4 * Real.pi * α * t > 0 := by positivity
  have hb : 4 * α * t ≠ 0 := by positivity
  have hA : HasDerivAt (fun τ : ℝ => 4 * Real.pi * α * τ) (4 * Real.pi * α) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 * Real.pi * α)
  have hB : HasDerivAt (fun τ : ℝ => 4 * α * τ) (4 * α) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 * α)
  have h1 := (deriv_sqrt_inv_pow_n (n := n) ha).comp t hA
  have hExp : HasDerivAt (fun τ => -R ^ 2 / (4 * α * τ))
      ((0 * (4 * α * t) - -R ^ 2 * (4 * α)) / (4 * α * t) ^ 2) t :=
    (hasDerivAt_const t (-R ^ 2)).div hB hb
  have h2 := hExp.exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp_apply]
  ring_nf
  field_simp


/-- If `0 < t` and `0 < α`, then the Fréchet derivative of `fun x' => heatKernelND α x' t` at `x`
is `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α *
t))^n)) • (innerSL ℝ x)`. -/
lemma hasFDerivAt_heatKernelND_x {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun x' => heatKernelND α x' t)
      ((-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
        (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • (innerSL ℝ x)) x := by
  unfold heatKernelND
  apply HasFDerivAt.congr_fderiv ((hasFDerivAt_exp_neg_norm_sq x ht hα).const_mul (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

end Derivatives
/-- If `0 < α` and `0 < t`, then the derivative of `fun τ => heatKernelND α x τ` at `t` equals
`(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α *
t)) + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp
(-‖x‖^2 / (4 * α * t))`. -/
lemma deriv_heatKernelND_t {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
    deriv (fun τ => heatKernelND α x τ) t =
    ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  exact (hasDerivAt_heatKernelND_t α hα ht).deriv

/-- If `0 < α` and `0 < t`, then the gradient of `fun (x' : E n) => heatKernelND α x' t` is given
pointwise by `fun (x' : E n) => (-(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) * (1 /
(Real.sqrt (4 * Real.pi * α * t))^n)) • x'`. -/
lemma gradient_heatKernelND_x {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    gradient (fun (x' : E n) => heatKernelND α x' t) =
    fun (x' : E n) => (-(1 / (2 * α * t)) * Real.exp (-‖x'‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x' := by
  funext x'
  unfold gradient
  rw [(hasFDerivAt_heatKernelND_x ht hα).fderiv]
  have h_isom : (toDual ℝ (E n)).symm (innerSL ℝ x') = x' := by
    change (toDual ℝ (E n)).symm (toDual ℝ (E n) x') = x'
    exact LinearIsometryEquiv.symm_apply_apply (toDual ℝ (E n)) x'
  rw [map_smul, h_isom]

end Heat

end Library

end

section

namespace Library
open RefRoot

open MeasureTheory Filter InnerProductSpace Measure Set
open scoped Topology ENNReal Interval
namespace Heat
/-- The time derivative of the heat kernel at fixed spatial displacement. -/
noncomputable def HKtND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : ℝ :=
  deriv (fun τ => heatKernelND α x τ) t

/-- The spatial gradient of the heat kernel at fixed time. -/
noncomputable def HKgradND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n :=
  gradient (fun ξ => heatKernelND α ξ t) x

/-- If `0 < α` and `0 < t`, then `HKtND α x t` equals `(-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4
* Real.pi * α * t))^n)) * Real.exp (-‖x‖^2 / (4 * α * t)) + (1 / (Real.sqrt (4 * Real.pi * α *
t))^n) * ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))`. -/
lemma HKtND_eq_derivative {n : ℕ} (hα : 0 < α) {t : ℝ} {x : E n} (ht : 0 < t) :
    HKtND α x t = ((-((n : ℝ) / (2 * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) *
       Real.exp (-‖x‖^2 / (4 * α * t))
     + (1 / (Real.sqrt (4 * Real.pi * α * t))^n) *
       ((1 / (4 * α)) * (1 / t^2) * ‖x‖^2) * Real.exp (-‖x‖^2 / (4 * α * t))) := by
  unfold HKtND
  exact deriv_heatKernelND_t hα ht

/-- If `0 < t` and `0 < α`, then `HKgradND α x t` equals `(-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 /
(4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x`. -/
lemma HKgradND_eq_derivative {n : ℕ} {α t : ℝ} {x : E n} (ht : 0 < t) (hα : 0 < α) :
    HKgradND α x t = (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) *
      (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • x := by
  unfold HKgradND
  rw [gradient_heatKernelND_x hα ht]

/-- If `0 < α` and `0 < t`, then `(fun y : E n => HKtND α (x - y) t)` is continuous. -/
lemma cont_HKtND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  Continuous (fun y : E n => HKtND α (x - y) t) := by
  simp_rw [HKtND_eq_derivative hα ht]
  continuity

/-- If `0 < α` and `0 < t`, then `(fun y : E n => HKtND α (x - y) t)` is almost everywhere
strongly measurable. -/
lemma meas_HKtND {n : ℕ} {α t : ℝ} {x : E n} (hα : 0 < α) (ht : 0 < t) :
  AEStronglyMeasurable (fun y : E n => HKtND α (x - y) t) :=
  (cont_HKtND hα ht).aestronglyMeasurable

/-- `(fun y : E n => heatKernelND α (x - y) t)` is continuous. -/
lemma cont_heatKernelND {n : ℕ} {α t : ℝ} {x : E n} :
  Continuous (fun y : E n => heatKernelND α (x - y) t) := by
  unfold heatKernelND
  continuity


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
  constructor
  · positivity
  · have hexp := exp_heatND_le_one (x - y) α t hα ht
    simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / (Real.sqrt (4 * Real.pi * α * t))^n)

/-- Assume `0 < τ`, `0 < α`, and `τ ≤ t`. Then `cND n α t` is bounded above by `cND n α τ`. -/
lemma mono_CoeffND {n : ℕ} {α t τ : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hsize : τ ≤ t) :
    cND n α t ≤ cND n α τ := by
  have ht : 0 < t := lt_of_lt_of_le hτ hsize
  have h_cND_t : cND n α t = 1 / (Real.sqrt (4 * Real.pi * α * t))^n := by
    unfold cND heatKND
    rfl
  have h_cND_τ : cND n α τ = 1 / (Real.sqrt (4 * Real.pi * α * τ))^n := by
    unfold cND heatKND
    rfl
  rw [h_cND_t, h_cND_τ]
  have h_sqrt : Real.sqrt (4 * Real.pi * α * τ) ≤ Real.sqrt (4 * Real.pi * α * t) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_left hsize (by positivity)
  have h_le : (Real.sqrt (4 * Real.pi * α * τ))^n ≤ (Real.sqrt (4 * Real.pi * α * t))^n := by
    exact pow_le_pow_left₀ (by positivity) h_sqrt n
  exact (one_div_le_one_div (by positivity) (by positivity)).mpr h_le

/-- If `0 < α` and `0 < t`, then `(fun x : E n => heatKernelND α x t)` is integrable. -/
lemma integrable_heatKernelND_ref {n : ℕ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun x : E n => heatKernelND α x t) := by
  unfold heatKernelND
  have h_eq : (fun x : E n => (1 / (Real.sqrt (4 * Real.pi * α * t))^n) * Real.exp (-‖x‖^2 / (4 * α * t))) =
    (1 / (Real.sqrt (4 * Real.pi * α * t))^n) • (fun x : E n => Real.exp (-(1 / (4 * α * t)) * ‖x‖^2)) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    ring_nf
  rw [h_eq]
  refine Integrable.smul (1 / (Real.sqrt (4 * Real.pi * α * t))^n) ?_
  have h_pos : 0 < 1 / (4 * α * t) := by positivity

  have h_norm_sq : (fun x : E n => Real.exp (-(1 / (4 * α * t)) * ‖x‖^2)) =
    (fun x : E n => Real.exp (-(1 / (4 * α * t)) * ∑ i : Fin n, (x i)^2)) := by
    ext x
    congr 2
    rw [EuclideanSpace.norm_sq_eq x]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [h_norm_sq]

  have h_prod : (fun x : E n => Real.exp (-(1 / (4 * α * t)) * ∑ i : Fin n, (x i)^2)) =
    (fun u : E n => ∏ i : Fin n, Real.exp (-(u i)^2)) ∘ (fun x : E n => Real.sqrt (1 / (4 * α * t)) • x) := by
    ext x
    simp only [Function.comp_apply]
    rw [← Real.exp_sum]
    congr 1
    have h_sqrt : (Real.sqrt (1 / (4 * α * t)))^2 = 1 / (4 * α * t) := Real.sq_sqrt (le_of_lt h_pos)
    calc -(1 / (4 * α * t)) * ∑ i : Fin n, (x i)^2
      _ = ∑ i : Fin n, (-(1 / (4 * α * t)) * (x i)^2) := by rw [Finset.mul_sum]
      _ = ∑ i : Fin n, -((Real.sqrt (1 / (4 * α * t)) * x i)^2) := by
        congr 1
        ext i
        rw [mul_pow, h_sqrt]
        ring
  rw [h_prod]

  have hc : Real.sqrt (1 / (4 * α * t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_pos)

  have h_base_int : Integrable (fun u : E n => ∏ i : Fin n, Real.exp (-(u i)^2)) := by
    have h_int := integrable_pi_gaussian n
    change Integrable ((fun v : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(v i)^2)) ∘ fun u : E n => u.ofLp)
    exact ((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp h_int.1).mpr h_int

  exact MeasureTheory.Integrable.comp_smul h_base_int hc

/-- If `0 < α` and `0 < t`, then `(fun y : E n => heatKernelND α (x - y) t)` is integrable. -/
lemma integrable_heatKernelND_slice {n : ℕ} {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (x : E n) :
    Integrable (fun y : E n => heatKernelND α (x - y) t) := by
  simp_rw [sub_eq_neg_add]
  exact (integrable_heatKernelND_ref hα ht).comp_add_right x |>.comp_neg

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `τ ∈
Metric.ball t (t / 2)`, the derivative of `fun τ' => heatKernelND α (x - y) τ' * g y` at `τ` is
`HKtND α (x - y) τ * g y`. -/
lemma diff_HKtND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ τ ∈ Metric.ball t (t / 2),
      HasDerivAt (fun τ' => heatKernelND α (x - y) τ' * g y) (HKtND α (x - y) τ * g y) τ := by
  filter_upwards with y
  intro τ hτ
  have τ_pos : 0 < τ := by rw [Metric.mem_ball, Real.dist_eq] at hτ; linarith [abs_sub_lt_iff.mp hτ]
  simp_rw [HKtND_eq_derivative hα τ_pos]
  exact (hasDerivAt_heatKernelND_t α hα τ_pos).mul_const (g y)

/-- If `0 < t` and `0 < α`, then for almost every `y` with respect to `volume`, for every `x' ∈
Metric.ball x 1`, the Fréchet derivative of `fun x'' => heatKernelND α (x'' - y) t * g y` at `x'`
is `(g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t)`. -/
lemma diff_HKgradND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' => heatKernelND α (x'' - y) t * g y) ((g y) • (toDual ℝ (E n)) (HKgradND α (x' - y) t)) x' := by
  filter_upwards with y
  intro x' _
  have h_eq : (fun x'' => heatKernelND α (x'' - y) t * g y) = fun x'' => (g y) • heatKernelND α (x'' - y) t := by
    ext x''
    exact mul_comm _ _
  rw [h_eq]
  have h1 := hasFDerivAt_heatKernelND_x (x := x' - y) ht hα
  have h_inner := (hasFDerivAt_id (𝕜 := ℝ) x').sub (hasFDerivAt_const (𝕜 := ℝ) y x')
  have h_comp_clean : HasFDerivAt (fun x'' => heatKernelND α (x'' - y) t)
    (toDual ℝ (E n) (HKgradND α (x' - y) t)) x' := by
    apply HasFDerivAt.congr_fderiv (h1.comp x' h_inner)
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_zero]
    have h_map : toDual ℝ (E n) (HKgradND α (x' - y) t) =
      (-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • toDual ℝ (E n) (x' - y) := by
      rw [HKgradND_eq_derivative ht hα]
      exact map_smul (toDual ℝ (E n)) _ _
    rw [h_map]
    rfl
  exact h_comp_clean.const_smul (g y)

/-- The Fréchet derivative of `fun x'' => x'' - y` at `x` is `ContinuousLinearMap.id ℝ (E n)`. -/
lemma hasFDerivAt_sub_const {n : ℕ} (x y : E n) :
    HasFDerivAt (fun x'' => x'' - y) (ContinuousLinearMap.id ℝ (E n)) x := by
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) y x)) ?_
  ext v
  simp only [ContinuousLinearMap.id_apply, sub_zero]

/-- If `0 < t` and `0 < α`, then the Fréchet derivative of `fun ξ' => -(1 / (2 * α * t)) *
Real.exp (-‖ξ'‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)` at `ξ` is `((1 / (4
* α^2 * t^2)) * Real.exp (-‖ξ‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) •
innerSL ℝ ξ`. -/
lemma hasFDerivAt_HKgradND_coeff {n : ℕ} {α t : ℝ} (ξ : E n) (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun ξ' => -(1 / (2 * α * t)) * Real.exp (-‖ξ'‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n))
      (((1 / (4 * α^2 * t^2)) * Real.exp (-‖ξ‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ ξ) ξ := by
  rw [show (fun ξ' : E n => -(1 / (2 * α * t)) * Real.exp (-‖ξ'‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) =
    fun ξ' : E n => (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) * Real.exp (-‖ξ'‖^2 / (4 * α * t)) from funext fun _ => by ring]
  refine HasFDerivAt.congr_fderiv ((hasFDerivAt_exp_neg_norm_sq ξ ht hα).const_mul (-(1 / (2 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n))) ?_
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The spatial gradient of the heat kernel has Fréchet derivative given by its explicit Hessian
at positive time and diffusivity. -/
lemma hasFDerivAt_HKgradND {n : ℕ} {α t : ℝ} {y x' : E n} (ht : 0 < t) (hα : 0 < α) :
    HasFDerivAt (fun x'' => HKgradND α (x'' - y) t)
      ((-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n) +
       (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)) x' := by
  have h_eq : (fun x'' => HKgradND α (x'' - y) t) = fun x'' => (-(1 / (2 * α * t)) * Real.exp (-‖x'' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • (x'' - y) := by
    ext x''
    rw [HKgradND_eq_derivative ht hα]
  rw [h_eq]
  exact ((hasFDerivAt_HKgradND_coeff (x' - y) ht hα).comp x' (hasFDerivAt_sub_const x' y)).smul (hasFDerivAt_sub_const x' y)

/-- Multiplication by the fixed data value gives the spatial derivative of the weighted heat
kernel gradient in terms of its Hessian. -/
lemma diff_HKlaplacianND_mul {n : ℕ} {α t : ℝ} {x : E n} (g : E n → ℝ) (ht : 0 < t) (hα : 0 < α) :
    ∀ᵐ y ∂volume, ∀ x' ∈ Metric.ball x 1,
      HasFDerivAt (fun x'' => g y • HKgradND α (x'' - y) t)
        (g y • (
          (-(1 / (2 * α * t)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n)
          +
          (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x' - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x' - y)).smulRight (x' - y)
        )) x' := by
  filter_upwards with y
  intro x' _
  exact (hasFDerivAt_HKgradND ht hα).const_smul (g y)

/-- The spatial Hessian of the heat kernel as a continuous linear map. -/
noncomputable def HKhessianND {n : ℕ} (α : ℝ) (x : E n) (t : ℝ) : E n →L[ℝ] E n :=
  (-(1 / (2 * α * t)) * Real.exp (-‖x‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • ContinuousLinearMap.id ℝ (E n) +
  (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ x).smulRight x

/-- `(fun p : (E n →L[ℝ] ℝ) × E n => p.1.smulRight p.2)` is a bounded bilinear map over `ℝ`. -/
lemma isBoundedBilinearMap_smulRight {n : ℕ} :
    IsBoundedBilinearMap ℝ (fun p : (E n →L[ℝ] ℝ) × E n => p.1.smulRight p.2) := {
  add_left := fun f₁ f₂ v => by ext1 z; simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, add_smul]
  smul_left := fun c f v => by ext1 z; simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_smul]
  add_right := fun f v₁ v₂ => by ext1 z; simp only [ContinuousLinearMap.smulRight_apply, smul_add]; rfl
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
    Continuous (fun y => HKhessianND α (x - y) t) := by
  unfold HKhessianND
  have h_dist : Continuous (fun y => x - y) := continuous_const.sub continuous_id
  have h_exp : Continuous (fun y => Real.exp (-‖x - y‖^2 / (4 * α * t))) := by continuity
  have h_term2 : Continuous (fun y => (((1 / (4 * α^2 * t^2)) * Real.exp (-‖x - y‖^2 / (4 * α * t)) * (1 / (Real.sqrt (4 * Real.pi * α * t))^n)) • innerSL ℝ (x - y)).smulRight (x - y)) :=
    isBoundedBilinearMap_smulRight.continuous.comp ((((continuous_const.mul h_exp).mul continuous_const).smul ((innerSL ℝ).continuous.comp h_dist)).prodMk h_dist)
  exact (((continuous_const.mul h_exp).mul continuous_const).smul continuous_const).add h_term2

/-- `LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n)` equals `c * ‖x‖^2`.
-/
lemma trace_smulRight_innerSL_eq {n : ℕ} (c : ℝ) (x : E n) :
    LinearMap.trace ℝ (E n) ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n) = c * ‖x‖^2 := by
  have h_eq : ((c • innerSL ℝ x).smulRight x : E n →ₗ[ℝ] E n) = LinearMap.smulRight (c • (innerSL ℝ x : E n →ₗ[ℝ] ℝ)) x := rfl
  erw [h_eq, LinearMap.trace_smulRight, LinearMap.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]

variable {n : ℕ} {g : E n → ℝ} (hg_int : Integrable g volume)
end Heat

end Library

end

section

namespace Library
open RefRoot

namespace Heat
noncomputable section
open Real Set MeasureTheory Metric Filter Function Pointwise
open scoped BigOperators Topology Measure
/-- `heatKernelND α (-z) t` equals `heatKernelND α z t`. -/
lemma heatKernelND_even (z : E n) : heatKernelND α (-z) t = heatKernelND α z t := by
  unfold heatKernelND
  rw [norm_neg]

end
end Heat

end Library

end

section

namespace Library
open RefRoot

open MeasureTheory Filter Topology Set InnerProductSpace
namespace Heat
variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}
section GaussianDomination

end GaussianDomination

end Heat

end Library

end

section

namespace Library
open RefRoot

open MeasureTheory Filter Topology Set Heat
namespace Heat
variable {n : ℕ} {α B : ℝ} {g : E n → ℝ}

end Heat

end Library

end

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ENNReal

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace

variable {n : ℕ} {α t B : ℝ} {g : E n → ℝ}

end Heat

end Library

namespace Library

namespace Heat

open scoped Laplacian

end Heat

end Library

namespace Library

namespace Heat

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff

variable {n : ℕ} {α t : ℝ}

end Heat

end Library

/-!
# Gaussian decay of heat convolutions away from the support of the data

For `g` vanishing outside the closed ball `B̄(c,M)` and `u = K_α(·,t) ∗ g`
(`heatConvolutionHKND α g x t`), the kernel bound
`K_α(x − y, t) ≤ (4παt)^{−n/2} e^{−(‖x−c‖−M)²/(4αt)}` for `‖y − c‖ ≤ M ≤ ‖x − c‖` and the formula
`∇K_α(z,t) = −z/(2αt) K_α(z,t)` give Gaussian decay of `u` and `∇u` at points `‖x − c‖ ≥ M`.
These control the boundary flux `∫_{∂B_R} u ∂_νu` in energy identities on `B_R × (0,T)`.
-/

namespace Library

open MeasureTheory Filter Topology Set Metric

namespace Heat

variable {n : ℕ} {α t : ℝ} {g : E n → ℝ}

end Heat

end Library

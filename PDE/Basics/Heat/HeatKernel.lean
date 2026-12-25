import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Heat Kernel and the 1D Heat Equation

## Main Definitions

* `heatKernel α x t`: The fundamental solution to the 1D heat equation with diffusivity `α`
* `heatK α`: Helper constant `4πα` appearing in the normalization
* `a α t`: Helper function `1/(4αt)` appearing in the exponential
* `c α t`: Normalization constant `1/√(4παt)`

## Main Results

* `heatKernel_pos`: The heat kernel is strictly positive for all `x` when `α > 0` and `t > 0`
* `integral_heatKernel_one_gaussian`: The heat kernel integrates to one (normalization property)
* `heatKernel_solves_heat_eq`: The heat kernel satisfies the heat equation `∂u/∂t = α ∂²u/∂x²`

## Reference

This formalization follows Chapter 7.2.1, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/) by Professor [Rustom Choksi](https://scholar.google.com/citations?user=Fk1zaTgAAAAJ&hl=en).

-/

open MeasureTheory Filter
open scoped Topology

namespace Heat



variable (α t : ℝ)

/-! ## Core Definitions -/

/-- The one-dimensional heat kernel (fundamental solution) with diffusivity `α`.

    For `α > 0` and `t > 0`, this function gives the temperature distribution at time `t`
    resulting from a unit point source at `x = 0` at time `t = 0`. -/

noncomputable def heatKernel (α : ℝ) (x t : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * α * t)) * Real.exp (-(x^2) / (4 * α * t))


/-- Helper constant `k = 4πα` used in the normalization factor. -/
noncomputable def heatK (α : ℝ) : ℝ := 4 * Real.pi * α


/-- The coefficient `a(α,t) = 1/(4αt)` appearing in the exponential term. -/
@[simp]
noncomputable def a (α : ℝ) (t : ℝ) : ℝ := 1 / (4 * α * t)


/-- The normalization constant `c(α,t) = 1/√(4παt)`. -/
@[simp]
noncomputable def c (α : ℝ) (t : ℝ) : ℝ := 1 / Real.sqrt ((heatK α) * t)


/-! ## Basic Properties and Positivity -/

lemma heatK_pos {α : ℝ} (hα : α > 0) : heatK α > 0 := by
  unfold heatK; positivity


lemma a_pos {α t : ℝ} (hα : α > 0) (ht : t > 0) : a α t > 0 := by
  unfold a; positivity


lemma c_pos {α t : ℝ} (hα : α > 0) (ht : t > 0) : c α t > 0 := by
  unfold c heatK; positivity


/-- **Property 1**: The heat kernel is strictly positive for all `x` when `α > 0` and `t > 0`. -/
lemma heatKernel_pos {x : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < heatKernel α x t := by
  unfold heatKernel
  positivity


/-! ## Normalization Property -/

/-- **Property 2**: The heat kernel integrates to one over all of ℝ.

    This shows that the heat kernel is properly normalized and can be interpreted
    as a probability density function (specifically, a Gaussian distribution). -/
lemma integral_heatKernel_one_gaussian (hα : 0 < α) (ht : 0 < t) :
    ∫ x : ℝ, heatKernel α x t = 1 := by
  let b := 1 / (4 * α * t)
  have b_pos : 0 < b := by positivity
  calc ∫ x : ℝ, heatKernel α x t
      = ∫ x : ℝ, (1 / Real.sqrt (Real.pi / b)) * Real.exp (-b * x^2) := by
          congr 1; funext x; simp [heatKernel, b, div_eq_mul_inv]; ring_nf
    _ = (1 / Real.sqrt (Real.pi / b)) * ∫ x : ℝ, Real.exp (-b * x^2) :=
          integral_const_mul _ _
    _ = (1 / Real.sqrt (Real.pi / b)) * Real.sqrt (Real.pi / b) := by
          rw [integral_gaussian b]
    _ = 1 := by field_simp [ne_of_gt b_pos]


/-! ## Derivative Lemmas

We establish the derivatives of the heat kernel with respect to both space and time variables.
These are needed to verify that the heat kernel satisfies the heat equation.
-/

section Derivatives

/-! ### Helper Lemmas for Derivatives -/

/-- Derivative of `1/√x` at a positive point. -/
lemma deriv_sqrt_inv {x : ℝ} (hx : x > 0) :
    HasDerivAt (fun τ => 1 / Real.sqrt τ)
                (-(1 / (2 * x)) * (1 / Real.sqrt x)) x := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx.ne.symm
  have hpos : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h_fun : (fun τ => 1 / Real.sqrt τ) = Real.sqrt⁻¹ := by
    ext τ
    exact one_div (Real.sqrt τ)
  have h_deriv : -(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2 = -(1 / (2 * x)) * (1 / Real.sqrt x) := by
    rw [Real.sq_sqrt hx.le]
    have hx_ne : x ≠ 0 := hx.ne.symm
    field_simp [hpos, hx_ne]
  rw [h_fun, ← h_deriv]
  exact HasDerivAt.inv hsqrt hpos


/-- Derivative of the exponential term `exp(-(x²)/(4αt))` with respect to `x`. -/
lemma deriv_exp_heatKernel {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) :
    HasDerivAt (fun x' => Real.exp (-(x'^2) / (4 * α * t)))
                ((-(1 / (4 * α * t)) * (2 * x)) * Real.exp (-(x^2) / (4 * α * t))) x := by
  have hpow : HasDerivAt (fun x' : ℝ => x' ^ 2) (2 * x) x := by
    simpa [pow_two] using (hasDerivAt_pow (x := x) (n := 2))
  have hg : HasDerivAt (fun x' => -(x'^2) / (4 * α * t))
                        (-(1 / (4 * α * t)) * (2 * x)) x := by
    have h_fun : (fun x' => -(1 / (4 * α * t)) * x'^2) = (fun x' => -(x'^2) / (4 * α * t)) := by
      ext x'; ring
    have h_base := hpow.const_mul (-(1 / (4 * α * t)))
    rwa [h_fun] at h_base
  have h_comp := (Real.hasDerivAt_exp (x := (-(x^2) / (4 * α * t)))).comp x hg
  have h_deriv : Real.exp (-(x^2) / (4 * α * t)) * (-(1 / (4 * α * t)) * (2 * x)) =
                 (-(1 / (4 * α * t)) * (2 * x)) * Real.exp (-(x^2) / (4 * α * t)) := mul_comm _ _
  rwa [h_deriv] at h_comp


/-! ### Time Derivative -/

/-- The time derivative of the heat kernel `∂/∂t heatKernel(α, x, t)`. -/
lemma hasDerivAt_heatKernel_t (hα : 0 < α) {t x : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => heatKernel α x τ)
      ((-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * α * t))) *
         Real.exp (-(x^2) / (4 * α * t))
       + (1 / Real.sqrt (4 * Real.pi * α * t)) *
         ((1 / (4 * α)) * (1 / t^2) * x^2) * Real.exp (-(x^2) / (4 * α * t))) t := by
  unfold heatKernel

  -- Derivative of the prefactor 1/√(4παt) with respect to t
  have h_coef : HasDerivAt (fun τ => 1 / Real.sqrt (4 * Real.pi * α * τ))
                            (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * α * t))) t := by
    have hg : HasDerivAt (fun τ ↦ 4 * Real.pi * α * τ) (4 * Real.pi * α) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * α)
    have hpos : 4 * Real.pi * α * t > 0 := by positivity
    have h_comp := (deriv_sqrt_inv hpos).comp t hg
    have h_deriv : (-(1 / (2 * (4 * Real.pi * α * t))) * (1 / Real.sqrt (4 * Real.pi * α * t))) * (4 * Real.pi * α) =
                   -(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * α * t)) := by
      have ht_ne : t ≠ 0 := ht.ne.symm
      have h_denom : 4 * Real.pi * α * t ≠ 0 := hpos.ne.symm
      have hsqrt_ne : Real.sqrt (4 * Real.pi * α * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne.symm
      field_simp [ht_ne, h_denom, hsqrt_ne]
    rwa [h_deriv] at h_comp

  -- Derivative of the exponent -(x²)/(4ατ) with respect to t
  have h_inside : HasDerivAt (fun τ => -(x^2) / (4 * α * τ))
                              ((1 / (4 * α)) * (1 / t^2) * x^2) t := by
    have ht_ne : t ≠ 0 := ht.ne.symm
    have h_base := (hasDerivAt_inv ht_ne).const_mul (-(x^2) / (4 * α))
    have h_fun : (fun τ => (-(x^2) / (4 * α)) * τ⁻¹) = (fun τ => -(x^2) / (4 * α * τ)) := by
      ext τ
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have h_deriv : (-(x^2) / (4 * α)) * -(t^2)⁻¹ = (1 / (4 * α)) * (1 / t^2) * x^2 := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rwa [h_fun, h_deriv] at h_base

  -- Apply chain rule through the exponential
  have h_exp : HasDerivAt (fun τ => Real.exp (-(x^2) / (4 * α * τ)))
                          (((1 / (4 * α)) * (1 / t^2) * x^2) *
                           Real.exp (-(x^2) / (4 * α * t))) t := by
    have h_comp := (Real.hasDerivAt_exp (x := (-(x^2) / (4 * α * t)))).comp t h_inside
    have h_deriv : Real.exp (-(x^2) / (4 * α * t)) * ((1 / (4 * α)) * (1 / t^2) * x^2) =
                   ((1 / (4 * α)) * (1 / t^2) * x^2) * Real.exp (-(x^2) / (4 * α * t)) := mul_comm _ _
    rwa [h_deriv] at h_comp

  -- Apply product rule to combine the two parts
  have h_mul := h_coef.mul h_exp
  have h_deriv : (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * α * t))) * Real.exp (-(x^2) / (4 * α * t)) +
                 (1 / Real.sqrt (4 * Real.pi * α * t)) * (((1 / (4 * α)) * (1 / t^2) * x^2) * Real.exp (-(x^2) / (4 * α * t))) =
                 (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * α * t))) * Real.exp (-(x^2) / (4 * α * t)) +
                 (1 / Real.sqrt (4 * Real.pi * α * t)) * ((1 / (4 * α)) * (1 / t^2) * x^2) * Real.exp (-(x^2) / (4 * α * t)) := by ring
  rwa [h_deriv] at h_mul


/-! ### First Spatial Derivative -/

/-- The first spatial derivative of the heat kernel `∂/∂x heatKernel(α, x, t)`. -/
lemma hasDerivAt_heatKernel_x {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) :
    HasDerivAt (fun x' => heatKernel α x' t)
      ((1 / Real.sqrt (4 * Real.pi * α * t)) * (-(1 / (4 * α * t)) * (2 * x)) *
       Real.exp (-(x^2) / (4 * α * t))) x := by
  unfold heatKernel
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (deriv_exp_heatKernel ht hα).const_mul (1 / Real.sqrt (4 * Real.pi * α * t))


/-! ### Second Spatial Derivative -/

/-- Auxiliary lemma: derivative of the first spatial derivative's formula. -/
lemma hasDerivAt_heatKernel_x_x {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) :
    HasDerivAt
      (fun x' => (1 / Real.sqrt (4 * Real.pi * α * t)) *
                 (-(1 / (4 * α * t)) * (2 * x')) *
                 Real.exp (-(x'^2) / (4 * α * t)))
      ((1 / Real.sqrt (4 * Real.pi * α * t)) *
        ((-(1 / (4 * α * t)) * 2) * Real.exp (-(x^2) / (4 * α * t))
         + (-(1 / (4 * α * t)) * (2 * x)) * (-(1 / (4 * α * t)) * (2 * x)) *
           Real.exp (-(x^2) / (4 * α * t)))) x := by
  have h1 : HasDerivAt (fun x' => (-(1 / (4 * α * t))) * (2 * x'))
                        (-(1 / (4 * α * t)) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_mul (-(1 / (4 * α * t)))

  -- Apply product rule: f(x') * h(x') where f is linear and h is exponential
  have hprod : HasDerivAt
      (fun x' => ((-(1 / (4 * α * t))) * (2 * x')) * Real.exp (-(x'^2) / (4 * α * t)))
      ((-(1 / (4 * α * t)) * 2) * Real.exp (-(x^2) / (4 * α * t))
       + ((-(1 / (4 * α * t)) * (2 * x)) *
          ((-(1 / (4 * α * t)) * (2 * x)) * Real.exp (-(x^2) / (4 * α * t))))) x :=
    h1.mul (deriv_exp_heatKernel ht hα (x := x))

  -- Simplify the second term
  have hprod' : HasDerivAt
      (fun x' => (-(1 / (4 * α * t)) * (2 * x')) * Real.exp (-(x'^2) / (4 * α * t)))
      ((-(1 / (4 * α * t)) * 2) * Real.exp (-(x^2) / (4 * α * t))
       + (-(1 / (4 * α * t)) * (2 * x)) * (-(1 / (4 * α * t)) * (2 * x)) *
         Real.exp (-(x^2) / (4 * α * t))) x := by
    simpa [mul_assoc] using hprod

  simpa [mul_assoc] using hprod'.const_mul (1 / Real.sqrt (4 * Real.pi * α * t))


/-- The second spatial derivative of the heat kernel `∂²/∂x² heatKernel(α, x, t)`. -/
lemma hasDerivAt_heatKernel_xx {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) :
    HasDerivAt
      (fun x' => deriv (fun x'' => heatKernel α x'' t) x')
      ((1 / Real.sqrt (4 * Real.pi * α * t)) *
        ((-(1 / (4 * α * t)) * 2) * Real.exp (-(x^2) / (4 * α * t))
         + (-(1 / (4 * α * t)) * (2 * x)) * (-(1 / (4 * α * t)) * (2 * x)) *
           Real.exp (-(x^2) / (4 * α * t)))) x := by
  have : deriv (fun x'' => heatKernel α x'' t) =
         fun x' => (1 / Real.sqrt (4 * Real.pi * α * t)) *
                   (-(1 / (4 * α * t)) * (2 * x')) *
                   Real.exp (-(x'^2) / (4 * α * t)) := by
    ext x'
    exact (hasDerivAt_heatKernel_x ht hα (x := x')).deriv
  rw [this]
  exact (hasDerivAt_heatKernel_x_x ht hα (x := x))

end Derivatives


/-! ## Main Theorem: The Heat Equation

The heat kernel satisfies the one-dimensional heat equation `∂u/∂t = α ∂²u/∂x²`.
This is the fundamental property that makes it the fundamental solution to the heat equation.
-/

/-- **Main Theorem**: The heat kernel satisfies the heat equation.

    For any `α > 0`, `t > 0`, and `x ∈ ℝ`, we have:
```
    ∂/∂t heatKernel(α, x, t) = α * ∂²/∂x² heatKernel(α, x, t)
```

    This establishes that the heat kernel is indeed the fundamental solution
    to the one-dimensional heat equation. -/

theorem heatKernel_solves_heat_eq (hα : 0 < α) {t x : ℝ} (ht : 0 < t) :
    deriv (fun τ => heatKernel α x τ) t
      = α * deriv (fun x' => deriv (fun x'' => heatKernel α x'' t) x') x := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have ht_ne : t ≠ 0 := ne_of_gt ht
  rw [(hasDerivAt_heatKernel_t α hα ht).deriv, (hasDerivAt_heatKernel_xx ht hα).deriv]
  field_simp [hα_ne, ht_ne]
  ring_nf


/-! ## Property 4: Convergence to Dirac Delta

As `t → 0⁺`, the heat kernel `heatKernel(α, x, t)` concentrates at the origin and
converges to the Dirac delta distribution `δ₀` in the sense of distributions.

More precisely, for any test funciton φ(x)
```
lim_{t → 0⁺} ∫ heatKernel(α, x, t) · φ(x) dx = φ(0)
```

This property explains why the heat kernel serves as the fundamental solution:
it represents the evolution of an initial point source of heat at `x = 0`.

**Formal proof**: See Section [7.2.3] for the complete formalization of this convergence result.
-/


/-! ## Smoothness, Off-Origin Decay, and Unboundedness

Blueprint: `PDE_Basics_Heat_HeatKernel.tex`, sections "Smoothness" and
"Concentration as t → 0⁺" (labels `lem:heatKernel-contDiff`,
`lem:heatKernel-off-origin-bound`, `lem:heatKernel-decay-off-origin`,
`lem:heatKernel-unbounded`). Source: Math 418, HW-5, Problem 4 (stated there
with `α = 1`; here with general diffusivity `α > 0`).
-/

section Concentration

open scoped ContDiff

/- Planner strategy (blueprint `lem:heatKernel-contDiff`):
The kernel is a product of two maps, each smooth on `{p : ℝ × ℝ | 0 < p.2}`.
NOTE the exponent is `∞` (`open scoped ContDiff`), NOT `⊤` — on this
toolchain `⊤` means analytic.
1. Prefactor `p ↦ 1 / Real.sqrt (4 * π * α * p.2)`: the map
   `p ↦ 4 * π * α * p.2` is smooth (`contDiffOn_snd` [verified] composed with
   `const_smul`/`.mul`), takes positive values on the set, and
   `Real.contDiffAt_sqrt : x ≠ 0 → ContDiffAt ℝ n (fun x ↦ √x) x` [verified]
   (or the composition form `ContDiffAt.sqrt` [verified]) makes `√` smooth
   there; conclude with `ContDiffOn.div` [verified, needs nonvanishing
   denominator: `√(4παt) ≠ 0` from positivity] applied to the constant `1`.
   Work pointwise via `ContDiffWithinAt`/`ContDiffAt.contDiffWithinAt` since
   `{p | 0 < p.2}` is open (`isOpen_lt continuous_const continuous_snd`) —
   `ContDiffOn` on an open set reduces to `ContDiffAt` at each point
   (`IsOpen.contDiffOn_iff` or `ContDiffAt.contDiffOn`).
2. Gaussian factor `p ↦ Real.exp (-(p.1^2) / (4 * α * p.2))`: the exponent is
   `ContDiffOn.div` [verified] of the polynomial `p ↦ -(p.1^2)`
   (`contDiffOn_fst` [verified] + `.pow`/`.neg`) by `p ↦ 4 * α * p.2`,
   nonvanishing on the set; compose with `Real.contDiff_exp` [verified] via
   `ContDiff.comp_contDiffOn`.
Combine with `ContDiffOn.mul` [verified]. -/
lemma contDiffOn_heatKernel {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatKernel α p.1 p.2) {p : ℝ × ℝ | 0 < p.2} := by
  intro p hp
  have ht : 0 < p.2 := hp
  apply ContDiffAt.contDiffWithinAt
  unfold heatKernel
  -- the linear map q ↦ 4παq.2 is smooth with positive value at p
  have hlin : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 4 * Real.pi * α * q.2) p :=
    contDiffAt_const.mul contDiffAt_snd
  have hlin_pos : 0 < 4 * Real.pi * α * p.2 := by positivity
  -- prefactor q ↦ 1/√(4παq.2)
  have hsqrt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sqrt (4 * Real.pi * α * q.2)) p :=
    hlin.sqrt hlin_pos.ne'
  have hpre : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 / Real.sqrt (4 * Real.pi * α * q.2)) p :=
    contDiffAt_const.div hsqrt (Real.sqrt_pos.mpr hlin_pos).ne'
  -- Gaussian factor q ↦ exp(-(q.1²)/(4αq.2))
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 4 * α * q.2) p :=
    contDiffAt_const.mul contDiffAt_snd
  have hden_ne : 4 * α * p.2 ≠ 0 := by positivity
  have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ -(q.1 ^ 2)) p :=
    (contDiffAt_fst.pow 2).neg
  have hexpo : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ -(q.1 ^ 2) / (4 * α * q.2)) p :=
    hnum.div hden hden_ne
  have hgauss : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ Real.exp (-(q.1 ^ 2) / (4 * α * q.2))) p :=
    Real.contDiff_exp.contDiffAt.comp p hexpo
  exact hpre.mul hgauss


/- Planner strategy (blueprint `lem:heatKernel-off-origin-bound`):
Gaussian is even and radially decreasing. Unfold `heatKernel`; the positive
prefactor `1/√(4παt)` is shared, so it suffices to compare the exponentials
(`mul_le_mul_of_nonneg_left`). From `δ ≤ |x|` with `0 ≤ δ` get
`δ^2 ≤ |x|^2 = x^2` via `pow_le_pow_left₀` [verified — NOT `pow_le_pow_left`,
renamed on this toolchain] and `sq_abs` [verified: `|a|^2 = a^2`]. Then
`x^2/(4αt) ≥ δ^2/(4αt)` (`div_le_div_of_nonneg_left` [verified] or
`div_le_div_of_le_left`; mind the direction — after `neg_div`/`neg_le_neg`
the exponents compare as `-(x^2)/(4αt) ≤ -(δ^2)/(4αt)`), and conclude with
`Real.exp_le_exp` [verified: `exp x ≤ exp y ↔ x ≤ y`]. -/
lemma heatKernel_off_origin_bound {α t δ : ℝ} (hα : 0 < α) (ht : 0 < t) (hδ : 0 < δ)
    {x : ℝ} (hx : δ ≤ |x|) :
    heatKernel α x t ≤ heatKernel α δ t := by
  unfold heatKernel
  have hpre : (0:ℝ) ≤ 1 / Real.sqrt (4 * Real.pi * α * t) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpre
  rw [Real.exp_le_exp]
  have hsq : δ^2 ≤ x^2 := by
    have h := pow_le_pow_left₀ hδ.le hx 2
    rwa [sq_abs] at h
  have h4 : (0:ℝ) < 4 * α * t := by positivity
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) h4.le


/- Planner strategy (blueprint `lem:heatKernel-decay-off-origin`):
Substitute `s = 1/t`: for `t > 0`,
`heatKernel α δ t = (1/√(4πα)) · √s · exp(-(δ²/(4α)) · s)` with `s = t⁻¹`.
Key Mathlib pieces, all verified on this toolchain:
- `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero : ∀ (s b : ℝ), 0 < b →
    Tendsto (fun x ↦ x ^ s * exp (-b * x)) atTop (𝓝 0)`
  — use exponent `s = 1/2` (`Real.rpow`; convert `√s` via
  `Real.rpow_natCast`/`Real.sqrt_eq_rpow : √x = x ^ (1/2 : ℝ)` for `x ≥ 0`)
  and `b = δ^2/(4α) > 0`.
- `tendsto_inv_nhdsGT_zero : Tendsto (fun x ↦ x⁻¹) (𝓝[>] 0) atTop`
  — composes the substitution: `(fun s ↦ …) ∘ (fun t ↦ t⁻¹)`.
- Also available if needed: `Real.tendsto_exp_neg_atTop_nhds_zero` [verified].
Plan: show the composed map tends to `0`, multiply by the constant
`1/√(4πα)` (`Tendsto.const_mul`, limit `c·0 = 0` via `mul_zero`), then
rewrite `heatKernel α δ t` into the composed form eventually on `𝓝[>] 0`
(`Tendsto.congr'` with `eventually_nhdsWithin_of_forall` — for `t > 0`:
`√(4παt) = √(4πα)·√t`, `1/√t = √(t⁻¹)` [`Real.sqrt_inv`], and
`-(δ^2)/(4αt) = -(δ^2/(4α)) * t⁻¹` by `field_simp`/`ring`). -/
lemma heatKernel_off_origin_tendsto_zero {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Tendsto (fun t ↦ heatKernel α δ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hb : 0 < δ^2 / (4 * α) := by positivity
  -- exponential decay beats the polynomial growth of √s as s = t⁻¹ → ∞
  have hmain : Tendsto
      (fun t : ℝ ↦ (t⁻¹) ^ (1/2 : ℝ) * Real.exp (-(δ^2 / (4 * α)) * t⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) _ hb).comp
      tendsto_inv_nhdsGT_zero
  have hconst := hmain.const_mul (1 / Real.sqrt (4 * Real.pi * α))
  rw [mul_zero] at hconst
  refine Filter.Tendsto.congr' ?_ hconst
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (0:ℝ) < t := ht
  unfold heatKernel
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have h1 : Real.sqrt (4 * Real.pi * α * t)
      = Real.sqrt (4 * Real.pi * α) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  have h2 : -(δ^2) / (4 * α * t) = -(δ^2 / (4 * α)) * t⁻¹ := by
    field_simp
  rw [h1, h2]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsa : Real.sqrt (4 * Real.pi * α) ≠ 0 := by positivity
  field_simp


/- Planner strategy (blueprint `lem:heatKernel-unbounded`):
At `x = 0` the Gaussian factor is `exp 0 = 1` (`Real.exp_zero`; note
`-(0^2)/(4αt) = 0` needs `zero_pow`/`neg_zero`/`zero_div`), so
`heatKernel α 0 t = 1/√(4παt)`. Given `M`, pick the explicit witness
`t = 1/(4πα(max M 1)^2 + 1)`-shaped, or as in the blueprint: any
`0 < t < 1/(4πα · (max M 1)^2)` gives `√(4παt) < 1/(max M 1)`, hence
`1/√(4παt) > max M 1 ≥ M`. Useful lemmas: `Real.sqrt_lt'` /
`Real.sqrt_lt_sqrt` / `Real.lt_sqrt`, `one_div_lt_one_div_iff`,
`lt_of_lt_of_le`, `le_max_left`, `lt_max_iff`; positivity of `4πα·t` by
`positivity`. Alternative route: `Tendsto (fun t ↦ heatKernel α 0 t) (𝓝[>] 0)
atTop` + `Filter.Eventually`, but the explicit witness is more elementary. -/
lemma heatKernel_not_bddAbove {α : ℝ} (hα : 0 < α) :
    ∀ M : ℝ, ∃ t : ℝ, 0 < t ∧ M < heatKernel α 0 t := by
  intro M
  set N : ℝ := max M 1 with hN_def
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right M 1)
  refine ⟨1 / (4 * Real.pi * α * (2 * N)^2), by positivity, ?_⟩
  unfold heatKernel
  have hkey : 4 * Real.pi * α * (1 / (4 * Real.pi * α * (2 * N)^2)) = (1 / (2 * N))^2 := by
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hkey, Real.sqrt_sq (by positivity : (0:ℝ) ≤ 1 / (2 * N))]
  have hx0 : -((0:ℝ)^2) / (4 * α * (1 / (4 * Real.pi * α * (2 * N)^2))) = 0 := by
    simp
  rw [hx0, Real.exp_zero, mul_one, one_div_one_div]
  calc M ≤ N := le_max_left M 1
    _ < 2 * N := by linarith

end Concentration


/-! ## Derivative Structure and Uniform Gaussian Bounds

Blueprint: `PDE_Basics_Heat_HeatKernel.tex`, section "Derivative structure and
uniform Gaussian bounds" (labels `lem:heatKernel-iteratedDeriv-scale`,
`lem:heatKernel-iteratedDeriv-t`, `lem:heatKernel-iteratedDeriv-x-hermite`,
`lem:heatKernel-poly-gaussian-absorb`, `lem:heatKernel-mixed-deriv-bound`).
Source: Math 418/718, HW-6, Problem 3 (stated there with `α = 1`; here with
general diffusivity `α > 0`).

Every mixed derivative `∂ₓᵐ ∂ₜⁿ Φ` of the kernel is a polynomial correction
times the kernel itself; quantitatively, on any region `t > δ₀ > 0` each mixed
derivative is dominated uniformly by `C · exp (-x²/(8αt))` — half the decay
rate of the kernel's own exponential. Three ingredients: (i) the heat equation
converts time derivatives into space derivatives; (ii) spatial derivatives of
a Gaussian are Hermite polynomials times the Gaussian; (iii) a polynomial
factor is absorbed into a Gaussian of halved decay rate.
-/

section DerivativeBounds

open scoped ContDiff

/- Planner strategy (blueprint `lem:heatKernel-iteratedDeriv-scale`):
Mathlib ALREADY HAS this: `_root_.iteratedDeriv_comp_const_mul`
[verified: Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean,
`(h : ContDiff 𝕜 n f) (c : 𝕜) : iteratedDeriv n (fun x ↦ f (c * x)) =
fun x ↦ c ^ n * iteratedDeriv n f (c * x)`, with `n : ℕ` coerced].
This wrapper only restates it pointwise with a `C^∞` hypothesis. The
following ONE-LINE proof was verified to compile on this toolchain:
  `rw [_root_.iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast le_top)) c]`
(the `_root_.` prefix is REQUIRED inside `namespace Heat` to avoid
self-reference; the `.of_le` downgrades `ContDiff ℝ ∞ f` to
`ContDiff ℝ (↑m) f`). -/
theorem iteratedDeriv_comp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun x' ↦ f (c * x')) x = c ^ m * iteratedDeriv m f (c * x) := by
  rw [_root_.iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast le_top)) c]


/- Planner strategy (blueprint `lem:heatKernel-deriv-slice-x`):
The slice `x' ↦ g (x', t)` is `g ∘ (fun x' ↦ (x', t))`. Follow the PROVEN
pattern of `Wave.hasDerivAt_slice_fst`
(`PDE/Basics/Wave/WaveGeneralSolution1D.lean:82`): build
`HasDerivAt (fun x' : ℝ ↦ (x', t)) (1, 0) x` from
`(hasDerivAt_id x).prodMk (hasDerivAt_const x t)` [both verified], compose
with `hg.hasFDerivAt` via `HasFDerivAt.comp_hasDerivAt` [verified] to get
`HasDerivAt (fun x' ↦ g (x', t)) (fderiv ℝ g (x, t) (1, 0)) x`, and finish
with `HasDerivAt.deriv` [verified]. (Alternative embedding derivative:
`hasFDerivAt_prodMk_left` [verified,
Mathlib/Analysis/Calculus/FDeriv/Prod.lean:74] with `HasFDerivAt.comp`,
but the `prodMk`-of-`hasDerivAt` route above avoids `inl`-unfolding.) -/
theorem deriv_slice_x_eq_fderiv {g : ℝ × ℝ → ℝ} {x t : ℝ}
    (hg : DifferentiableAt ℝ g (x, t)) :
    deriv (fun x' ↦ g (x', t)) x = fderiv ℝ g (x, t) (1, 0) := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ ((x' : ℝ), t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hg.hasFDerivAt.comp_hasDerivAt x h1).deriv


/- Planner strategy (blueprint `lem:heatKernel-deriv-slice-t`):
Mirror of `deriv_slice_x_eq_fderiv` with the coordinates exchanged (cf.
`Wave.hasDerivAt_slice_snd`, `PDE/Basics/Wave/WaveGeneralSolution1D.lean:72`):
`HasDerivAt (fun t' : ℝ ↦ (x, t')) (0, 1) t` from
`(hasDerivAt_const t x).prodMk (hasDerivAt_id t)`, then
`hg.hasFDerivAt.comp_hasDerivAt` and `.deriv`. (Alternative:
`hasFDerivAt_prodMk_right` [verified].) -/
theorem deriv_slice_t_eq_fderiv {g : ℝ × ℝ → ℝ} {x t : ℝ}
    (hg : DifferentiableAt ℝ g (x, t)) :
    deriv (fun t' ↦ g (x, t')) t = fderiv ℝ g (x, t) (0, 1) := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ ((x : ℝ), t')) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hg.hasFDerivAt.comp_hasDerivAt t h1).deriv


/- Planner strategy (blueprint `lem:heatKernel-deriv-comm`):
One-step Schwarz interchange — the HARDEST stub of this chain; two
sub-moves (a)/(b) below, and the prover is PRE-AUTHORIZED to split each
off as a `private` helper lemma if the inline proof gets long.
Skeleton (mirrors the blueprint proof):
1. Symmetry core: `hg.isSymmSndFDerivAt` [verified:
   `ContDiffAt.isSymmSndFDerivAt`, Mathlib/Analysis/Calculus/FDeriv/
   Symmetric.lean:533; side condition `minSmoothness ℝ 2 ≤ 2` closes by
   `simp` — `minSmoothness_of_isRCLikeNormedField` [verified] is `@[simp]`]
   gives, via `IsSymmSndFDerivAt.eq` [verified, protected — spell it
   `(hg.isSymmSndFDerivAt (by simp)).eq v w`]:
   `fderiv ℝ (fderiv ℝ g) (x,t) (0,1) (1,0)
      = fderiv ℝ (fderiv ℝ g) (x,t) (1,0) (0,1)`.
2. Sub-move (a) — differentiability of `F : p ↦ fderiv ℝ g p (1,0)`:
   `hg.fderiv_right (m := 1)` [verified: `ContDiffAt.fderiv_right`, needs
   `m + 1 ≤ n` i.e. `1 + 1 ≤ 2`, `le_rfl`/`by norm_num`] gives
   `ContDiffAt ℝ 1 (fderiv ℝ g) (x,t)`; then `.clm_apply contDiffAt_const`
   [verified: `ContDiffAt.clm_apply`] evaluates at the fixed vector
   (cf. the PROVEN `Wave.contDiff_one_tderiv`,
   `PDE/Basics/Wave/WaveGeneralSolution1D.lean:103`, which uses exactly
   `fderiv_right ... |>.clm_apply contDiff_const`). For the VALUE of `DF`:
   `HasFDerivAt.clm_apply` [verified] with `c := fderiv ℝ g` (its
   `HasFDerivAt` from `(hg.fderiv_right (m:=1)).differentiableAt le_rfl
   |>.hasFDerivAt` — mind: this needs `ContDiffAt ℝ 1 → DifferentiableAt`)
   and `u := const` gives `DF(x,t) v = fderiv ℝ (fderiv ℝ g) (x,t) v (1,0)`
   (the `(c x).comp u'` term vanishes since `u' = 0`; `c'.flip (u x)` is
   the survivor). Same for `G : p ↦ fderiv ℝ g p (0,1)`.
3. Sub-move (b) — eventual-equality transport of the inner slice deriv:
   `hg.eventually (by simp)` [verified: protected `ContDiffAt.eventually`,
   needs `n ≠ ∞`] gives `∀ᶠ p in 𝓝 (x,t), ContDiffAt ℝ 2 g p`, hence
   differentiability near `(x,t)`; restrict along the continuous slice
   embedding `t' ↦ (x, t')` (`Filter.Tendsto.eventually` of
   `ContinuousAt.prodMk` [verified] style, or extract an open ball) to get
   `(fun t' ↦ deriv (fun x' ↦ g (x', t')) x) =ᶠ[𝓝 t] (fun t' ↦ F (x, t'))`
   pointwise by `deriv_slice_x_eq_fderiv` (stub above). Transport the outer
   `deriv` through it via `Filter.EventuallyEq.deriv_eq` [verified].
4. Assemble: LHS = `deriv (fun t' ↦ F (x,t')) t` = (by
   `deriv_slice_t_eq_fderiv` applied to `F`, differentiable by (a))
   `DF(x,t) (0,1) = fderiv ℝ (fderiv ℝ g) (x,t) (0,1) (1,0)`; RHS
   symmetrically = `fderiv ℝ (fderiv ℝ g) (x,t) (1,0) (0,1)`; close by
   step 1. -/
theorem deriv_comm_of_contDiffAt {g : ℝ × ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 2 g (x, t)) :
    deriv (fun t' ↦ deriv (fun x' ↦ g (x', t')) x) t
      = deriv (fun x' ↦ deriv (fun t' ↦ g (x', t')) t) x := by
  -- Step 1: symmetry of the second Fréchet derivative.
  have hsymm : fderiv ℝ (fderiv ℝ g) (x, t) (0, 1) (1, 0)
      = fderiv ℝ (fderiv ℝ g) (x, t) (1, 0) (0, 1) :=
    (hg.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  -- Sub-move (a): the derivative map `p ↦ fderiv ℝ g p` is differentiable at `(x,t)`,
  -- hence so are its evaluations at the fixed directions `(1,0)` and `(0,1)`.
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (x, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0))
      ((fderiv ℝ (fderiv ℝ g) (x, t)).flip ((1 : ℝ), (0 : ℝ))) (x, t) := by
    have := hDg.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) ((x : ℝ), (t : ℝ)))
    simpa using this
  have hG : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1))
      ((fderiv ℝ (fderiv ℝ g) (x, t)).flip ((0 : ℝ), (1 : ℝ))) (x, t) := by
    have := hDg.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) ((x : ℝ), (t : ℝ)))
    simpa using this
  -- Sub-move (b): `g` is differentiable on a neighbourhood of `(x,t)`.
  have hev : ∀ᶠ p in nhds (x, t), DifferentiableAt ℝ g p :=
    (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  -- LHS: transport the inner slice derivative through the eventual equality,
  -- then evaluate the outer time-slice derivative of `p ↦ Dg p (1,0)`.
  have hslice_t : Filter.Tendsto (fun t' : ℝ ↦ ((x : ℝ), t')) (nhds t) (nhds (x, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hLeq : (fun t' ↦ deriv (fun x' ↦ g (x', t')) x)
      =ᶠ[nhds t] fun t' ↦ fderiv ℝ g (x, t') (1, 0) :=
    (hslice_t.eventually hev).mono fun t' ht' ↦ deriv_slice_x_eq_fderiv ht'
  have hL : deriv (fun t' ↦ deriv (fun x' ↦ g (x', t')) x) t
      = fderiv ℝ (fderiv ℝ g) (x, t) (0, 1) (1, 0) := by
    rw [hLeq.deriv_eq,
      deriv_slice_t_eq_fderiv (g := fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0))
        hF.differentiableAt,
      hF.fderiv]
    rfl
  -- RHS: mirror argument with the roles of the coordinates exchanged.
  have hslice_x : Filter.Tendsto (fun x' : ℝ ↦ ((x' : ℝ), t)) (nhds x) (nhds (x, t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hReq : (fun x' ↦ deriv (fun t' ↦ g (x', t')) t)
      =ᶠ[nhds x] fun x' ↦ fderiv ℝ g (x', t) (0, 1) :=
    (hslice_x.eventually hev).mono fun x' hx' ↦ deriv_slice_t_eq_fderiv hx'
  have hR : deriv (fun x' ↦ deriv (fun t' ↦ g (x', t')) t) x
      = fderiv ℝ (fderiv ℝ g) (x, t) (1, 0) (0, 1) := by
    rw [hReq.deriv_eq,
      deriv_slice_x_eq_fderiv (g := fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1))
        hG.differentiableAt,
      hG.fderiv]
    rfl
  rw [hL, hR, hsymm]


/- Planner strategy (blueprint `lem:heatKernel-iteratedDeriv-x-hermite`):
Note `(1/√(2αt))^m` is the Lean spelling of the chapter's `(2αt)^{-m/2}`
(avoids `rpow`). Route, for fixed `t > 0` with `λ := 1/√(2αt)`:
1. Factor the kernel through the STANDARD Gaussian `g y := exp (-(y^2/2))`:
   `heatKernel α x t = (1/√(4παt)) * g (λ * x)`. Check the algebra against
   `heatKernel`'s definition (:46): `(λx)²/2 = x²/(2·2αt) = x²/(4αt)`, so
   `g (λx) = exp (-(x²)/(4αt))`. Needs `Real.sq_sqrt` (`2αt > 0`),
   `div_pow`, `field_simp`; mind the sign spelling `-(y^2/2)` vs `-y^2/2`
   (`neg_div`).
2. Pull the `x`-constant prefactor out of `iteratedDeriv m` via
   `iteratedDeriv_const_mul` [verified: needs `ContDiffAt ℝ m` of the inner
   function — supply from `Real.contDiff_exp.comp` of a polynomial, or from
   a slice of `contDiffOn_heatKernel`].
3. Apply `Heat.iteratedDeriv_comp_const_mul` (stub above) with `f = g`,
   `c = λ` (smoothness of `g`: `(Real.contDiff_exp).comp` of
   `contDiff_id.pow.neg.div_const` — assemble with `ContDiff.comp`).
4. Rewrite `iteratedDeriv m g (λx)` by
   `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian` [verified in pin:
   Mathlib/RingTheory/Polynomial/Hermite/Gaussian.lean —
   `deriv^[n] (fun y ↦ exp (-(y^2/2))) x = (-1)^n * aeval x (hermite n) *
   exp (-(x^2/2))`; convert `iteratedDeriv` ↔ `deriv^[·]` by
   `iteratedDeriv_eq_iterate` [verified]].
5. Recombine `g (λx)` with the prefactor into `heatKernel α x t` and
   `λ^m = (1/√(2αt))^m`. Note `λ * x = x / √(2αt)` (`div_eq_mul_inv`,
   `one_div`, `mul_comm`). -/
theorem iteratedDeriv_x_heatKernel_hermite {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun x' ↦ heatKernel α x' t) x
      = (-1) ^ m * (1 / Real.sqrt (2 * α * t)) ^ m *
          Polynomial.aeval (x / Real.sqrt (2 * α * t)) (Polynomial.hermite m) *
          heatKernel α x t := by
  have h2at : (0:ℝ) < 2 * α * t := by positivity
  set s : ℝ := Real.sqrt (2 * α * t) with hs
  have hsq : s ^ 2 = 2 * α * t := Real.sq_sqrt h2at.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h2at
  have hne : (2 * α * t) ≠ 0 := h2at.ne'
  have h4ne : (4 * α * t) ≠ 0 := by positivity
  -- factor the kernel through the standard Gaussian rescaled by 1/s
  have hfact : ∀ x' : ℝ, heatKernel α x' t
      = (1 / Real.sqrt (4 * Real.pi * α * t)) *
          Real.exp (-((1 / s * x') ^ 2 / 2)) := by
    intro x'
    unfold heatKernel
    congr 1
    rw [mul_pow, div_pow, one_pow, hsq]
    field_simp
    norm_num
    ring_nf
  -- smoothness of the standard Gaussian
  have hgsmooth : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) := by
    have hin : ContDiff ℝ ∞ (fun y : ℝ ↦ -(y ^ 2 / 2)) :=
      ((contDiff_id.pow 2).div_const 2).neg
    exact Real.contDiff_exp.comp hin
  have hgc : ContDiffAt ℝ (m : ℕ∞) (fun x' ↦ Real.exp (-((1 / s * x') ^ 2 / 2))) x := by
    have : ContDiff ℝ ∞ (fun x' : ℝ ↦ Real.exp (-((1 / s * x') ^ 2 / 2))) :=
      hgsmooth.comp (contDiff_const.mul contDiff_id)
    exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
  have hlx : 1 / s * x = x / s := by ring
  calc iteratedDeriv m (fun x' ↦ heatKernel α x' t) x
      = iteratedDeriv m (fun x' ↦ (1 / Real.sqrt (4 * Real.pi * α * t)) *
          Real.exp (-((1 / s * x') ^ 2 / 2))) x := by
        congr 1; funext x'; exact hfact x'
    _ = (1 / Real.sqrt (4 * Real.pi * α * t)) *
          iteratedDeriv m (fun x' ↦ Real.exp (-((1 / s * x') ^ 2 / 2))) x :=
        iteratedDeriv_const_mul _ hgc
    _ = (1 / Real.sqrt (4 * Real.pi * α * t)) *
          ((1 / s) ^ m *
            iteratedDeriv m (fun y ↦ Real.exp (-(y ^ 2 / 2))) (1 / s * x)) := by
        rw [iteratedDeriv_comp_const_mul hgsmooth (1 / s) m x]
    _ = (1 / Real.sqrt (4 * Real.pi * α * t)) *
          ((1 / s) ^ m *
            ((-1) ^ m * Polynomial.aeval (x / s) (Polynomial.hermite m) *
              Real.exp (-((1 / s * x) ^ 2 / 2)))) := by
        rw [iteratedDeriv_eq_iterate,
          Polynomial.deriv_gaussian_eq_hermite_mul_gaussian m (1 / s * x), hlx]
    _ = (-1) ^ m * (1 / s) ^ m * Polynomial.aeval (x / s) (Polynomial.hermite m) *
          heatKernel α x t := by
        rw [hfact x]; ring


/- Planner strategy (blueprint `lem:heatKernel-iteratedDeriv-x-contDiff`):
NOTE the exponent is `∞` (`open scoped ContDiff`), NOT `⊤` — on this
toolchain `⊤` means analytic.
ORDERING CAVEAT: the intended proof rewrites by
`iteratedDeriv_x_heatKernel_hermite`, which currently sits BELOW this stub
in the file (:743). That lemma is fully proved and
depends only on `iteratedDeriv_comp_const_mul` (above) and section
`Concentration` — the prover should MOVE it (verbatim, with its strategy
comment) above this stub; it is not protected.
Route: `{p | 0 < p.2}` is open (`isOpen_lt continuous_const continuous_snd`
— the pattern used in `contDiffOn_heatKernel`, this file). On it, rewrite
the function by the Hermite closed form via `ContDiffOn.congr` [verified]:
for `p` with `0 < p.2`, `iteratedDeriv_x_heatKernel_hermite hα (ht := hp)`
gives `iteratedDeriv k (fun x' ↦ heatKernel α x' p.2) p.1 =
(-1)^k * (1/√(2αp.2))^k * aeval (p.1/√(2αp.2)) (hermite k) *
heatKernel α p.1 p.2`. The closed form is smooth by the SAME toolkit as
the proven `contDiffOn_heatKernel` (this file — work pointwise via
`ContDiffAt.contDiffWithinAt`): `q ↦ 2*α*q.2` is `contDiffAt_const.mul
contDiffAt_snd` with positive value, so `.sqrt` (`ContDiffAt.sqrt`,
nonzero from `positivity`) and `contDiffAt_const.div` handle
`(1/√(2αq.2))^k` (`.pow`); the polynomial factor is
`Polynomial.contDiff_aeval` [verified,
Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean] composed
(`ContDiff.comp_contDiffAt` or `.contDiffAt.comp`) with the smooth
`q ↦ q.1/√(2αq.2)` (`contDiffAt_fst.div` of the sqrt, nonzero); the kernel
factor is `contDiffOn_heatKernel` (this file) at the point
(`.contDiffAt` via `IsOpen.mem_nhds` [both verified]). Combine with
`ContDiffAt.mul` throughout; constants via `contDiffAt_const`. -/
theorem contDiffOn_iteratedDeriv_x_heatKernel {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x' ↦ heatKernel α x' p.2) p.1)
      {p : ℝ × ℝ | 0 < p.2} := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  -- rewrite by the Hermite closed form, which is smooth on the open half-plane
  refine ContDiffOn.congr (f := fun p : ℝ × ℝ ↦
      (-1) ^ k * (1 / Real.sqrt (2 * α * p.2)) ^ k *
        Polynomial.aeval (p.1 / Real.sqrt (2 * α * p.2)) (Polynomial.hermite k) *
        heatKernel α p.1 p.2) ?_ ?_
  · intro p hp
    have ht : 0 < p.2 := hp
    apply ContDiffAt.contDiffWithinAt
    have hlin : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 2 * α * q.2) p :=
      contDiffAt_const.mul contDiffAt_snd
    have hlin_pos : 0 < 2 * α * p.2 := by positivity
    have hsqrt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sqrt (2 * α * q.2)) p :=
      hlin.sqrt hlin_pos.ne'
    have hsqrt_ne : Real.sqrt (2 * α * p.2) ≠ 0 := (Real.sqrt_pos.mpr hlin_pos).ne'
    have hinv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ 1 / Real.sqrt (2 * α * q.2)) p :=
      contDiffAt_const.div hsqrt hsqrt_ne
    have hpow : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (1 / Real.sqrt (2 * α * q.2)) ^ k) p :=
      hinv.pow k
    have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / Real.sqrt (2 * α * q.2)) p :=
      contDiffAt_fst.div hsqrt hsqrt_ne
    have hpoly : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
        Polynomial.aeval (q.1 / Real.sqrt (2 * α * q.2)) (Polynomial.hermite k)) p :=
      (Polynomial.contDiff_aeval (Polynomial.hermite k) ∞).contDiffAt.comp p harg
    have hker : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ heatKernel α q.1 q.2) p :=
      (contDiffOn_heatKernel hα).contDiffAt (hopen.mem_nhds hp)
    exact ((contDiffAt_const.mul hpow).mul hpoly).mul hker
  · intro p hp
    exact iteratedDeriv_x_heatKernel_hermite hα hp k p.1


/- Planner strategy (blueprint `lem:heatKernel-deriv-t-iteratedDeriv-x-comm`):
Induction on `k`, with `x` and `t > 0` quantified IN the inductive claim
(revert/generalize before `induction k`).
Base `k = 0`: both sides are definitionally the same after
`iteratedDeriv_zero` [verified] — `rfl`-ish.
Step `k → k+1`: peel the outer spatial derivative with `iteratedDeriv_succ`
[verified]. Let `g_k : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv k
(fun x' ↦ heatKernel α x' p.2) p.1`.
1. `g_k` is `ContDiffAt ℝ 2` at `(x, t)`: from
   `contDiffOn_iteratedDeriv_x_heatKernel` (stub above) via
   `.contDiffAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) ht)`
   [verified: `ContDiffOn.contDiffAt`, `IsOpen.mem_nhds`], downgraded
   `∞ → 2` by `ContDiffAt.of_le` [verified] (`le_top`-style cast, cf. the
   `(by exact_mod_cast le_top)` idiom used at :521 in this file).
2. Apply `deriv_comm_of_contDiffAt` (stub above) to `g_k`:
   `deriv (fun t' ↦ deriv (fun x' ↦ g_k (x', t')) x) t
      = deriv (fun x' ↦ deriv (fun t' ↦ g_k (x', t')) t) x`,
   where `(fun x' ↦ g_k (x', t'))` IS `iteratedDeriv k (fun x'' ↦ …) ·`
   viewed jointly — the LHS inner `deriv ∘ iteratedDeriv k` is
   `iteratedDeriv (k+1)` by `iteratedDeriv_succ`.
3. Transport the IH through the outer spatial `deriv`: the IH holds at
   EVERY `x'` (same `t`), so the functions
   `x' ↦ deriv (fun t' ↦ iteratedDeriv k (fun x'' ↦ heatKernel α x'' t') x') t`
   and `x' ↦ iteratedDeriv k (fun x'' ↦ deriv (fun t' ↦ heatKernel α x'' t') t) x'`
   agree EVERYWHERE — a plain `funext`/`congr`-rewrite under `deriv`
   suffices (no filter needed here; the eventual-equality transport
   `Filter.EventuallyEq.deriv_eq` [verified] is the fallback if the
   statement is massaged to only hold on `t' > 0`).
4. Merge `deriv ∘ iteratedDeriv k = iteratedDeriv (k+1)` on the RHS
   (`iteratedDeriv_succ` again). -/
theorem deriv_t_iteratedDeriv_x_heatKernel_comm {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : 0 < t) (x : ℝ) (k : ℕ) :
    deriv (fun t' ↦ iteratedDeriv k (fun x' ↦ heatKernel α x' t') x) t
      = iteratedDeriv k (fun x' ↦ deriv (fun t' ↦ heatKernel α x' t') t) x := by
  induction k generalizing x t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} :=
      isOpen_lt continuous_const continuous_snd
    -- the joint spatial-derivative function is C² at (x, t)
    have hg2 : ContDiffAt ℝ 2
        (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x' ↦ heatKernel α x' p.2) p.1) (x, t) := by
      have hinf := (contDiffOn_iteratedDeriv_x_heatKernel hα k).contDiffAt
        (hopen.mem_nhds (show (x, t) ∈ {p : ℝ × ℝ | 0 < p.2} from ht))
      exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)
    -- peel the outermost spatial derivative and interchange via the one-step Schwarz
    have hL : (fun t' ↦ iteratedDeriv (k + 1) (fun x' ↦ heatKernel α x' t') x)
        = fun t' ↦ deriv
            (fun x' ↦ iteratedDeriv k (fun x'' ↦ heatKernel α x'' t') x') x := by
      funext t'
      rw [iteratedDeriv_succ]
    rw [hL, deriv_comm_of_contDiffAt hg2]
    -- transport the inductive hypothesis under the outer spatial derivative
    have hstep : (fun x' ↦ deriv
          (fun t' ↦ iteratedDeriv k (fun x'' ↦ heatKernel α x'' t') x') t)
        = fun x' ↦ iteratedDeriv k
            (fun x'' ↦ deriv (fun t' ↦ heatKernel α x'' t') t) x' := by
      funext x'
      exact ih ht x'
    rw [hstep, iteratedDeriv_succ]


/- Planner strategy (blueprint `lem:heatKernel-iteratedDeriv-t`, REWRITTEN
after the effort-break — the Schwarz machinery now lives in the five stubs
above; this proof is a four-move induction on `n`):
Base `n = 0`: both sides are `heatKernel α x t` (`iteratedDeriv_zero`
[verified], `pow_zero`, `one_mul`, `mul_zero`).
Step (`iteratedDeriv_succ` [verified] on the LHS):
1. IH as EVENTUAL equality: the IH holds at every `t' > 0`, and
   `{t' | 0 < t'}` is open, so
   `(fun t' ↦ iteratedDeriv n (fun t'' ↦ heatKernel α x t'') t')
      =ᶠ[𝓝 t] (fun t' ↦ α ^ n * iteratedDeriv (2*n) (fun x' ↦ heatKernel α x' t') x)`
   (`Filter.eventuallyEq_of_mem` [verified] with
   `(isOpen_lt continuous_const continuous_id).mem_nhds ht`-style
   membership); transport the `deriv` via `Filter.EventuallyEq.deriv_eq`
   [verified].
2. Pull the constant `α ^ n` out of `deriv` (`deriv_const_mul` [verified];
   its differentiability side condition — the map
   `t' ↦ iteratedDeriv (2*n) (fun x' ↦ heatKernel α x' t') x` is
   differentiable at `t` — comes from the `t`-slice of
   `contDiffOn_iteratedDeriv_x_heatKernel` (stub above) at `k = 2*n`,
   e.g. through its `ContDiffAt` at `(x,t)` and a slice-differentiability
   argument as in `deriv_slice_t_eq_fderiv`'s recipe).
3. Commute via `deriv_t_iteratedDeriv_x_heatKernel_comm` (stub above) at
   `k = 2*n`:
   `deriv (fun t' ↦ iteratedDeriv (2*n) (fun x' ↦ heatKernel α x' t') x) t
      = iteratedDeriv (2*n) (fun x' ↦ deriv (fun t' ↦ heatKernel α x' t') t) x`.
4. Rewrite the inner `deriv (fun t' ↦ heatKernel α x' t') t` by
   `heatKernel_solves_heat_eq` (this file, :295 — spelled with NESTED
   `deriv`; convert `iteratedDeriv 2 f = deriv (deriv f)` via
   `iteratedDeriv_succ`/`iteratedDeriv_one` [both verified]) — this holds
   at EVERY `x'`, so rewrite under `iteratedDeriv (2*n)` by `funext`-style
   congruence; pull `α` out by `iteratedDeriv_const_mul` [verified — used
   at :782 below; `ContDiffAt` side condition from the slice smoothness,
   cf. `hslice` at :933]. Merge
   `iteratedDeriv (2*n) (iteratedDeriv 2 f) = iteratedDeriv (2*n+2) f` via
   `iteratedDeriv_eq_iterate` [verified] + `Function.iterate_add_apply`
   [verified], and `α^n · α = α^(n+1)` (`pow_succ`, `two_mul`/`ring_nf`
   for the exponent bookkeeping `2*(n+1) = 2*n + 2`). -/
theorem iteratedDeriv_t_heatKernel_eq {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t' ↦ heatKernel α x t') t
      = α ^ n * iteratedDeriv (2 * n) (fun x' ↦ heatKernel α x' t) x := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} :=
      isOpen_lt continuous_const continuous_snd
    -- Move 1: the IH holds at every t' > 0, an open set, so it is an
    -- eventual equality near t; transport the outer deriv through it.
    rw [iteratedDeriv_succ]
    have hev : (fun t' ↦ iteratedDeriv n (fun t'' ↦ heatKernel α x t'') t')
        =ᶠ[nhds t] fun t' ↦ α ^ n *
            iteratedDeriv (2 * n) (fun x' ↦ heatKernel α x' t') x := by
      refine Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_id).mem_nhds ht) fun t' ht' ↦ ?_
      exact ih ht'
    rw [hev.deriv_eq]
    -- Move 2: pull the constant α^n out of the deriv; the slice is
    -- differentiable by the joint smoothness of the spatial derivatives.
    have hslice_diff : DifferentiableAt ℝ
        (fun t' ↦ iteratedDeriv (2 * n) (fun x' ↦ heatKernel α x' t') x) t := by
      have hjoint : ContDiffAt ℝ 1
          (fun p : ℝ × ℝ ↦ iteratedDeriv (2 * n) (fun x' ↦ heatKernel α x' p.2) p.1)
          (x, t) := by
        have hinf := (contDiffOn_iteratedDeriv_x_heatKernel hα (2 * n)).contDiffAt
          (hopen.mem_nhds (show (x, t) ∈ {p : ℝ × ℝ | 0 < p.2} from ht))
        exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)
      have hd : DifferentiableAt ℝ
          (fun p : ℝ × ℝ ↦ iteratedDeriv (2 * n) (fun x' ↦ heatKernel α x' p.2) p.1)
          (x, t) := hjoint.differentiableAt (by norm_num)
      have h1 : HasDerivAt (fun t' : ℝ ↦ ((x : ℝ), t')) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (hd.hasFDerivAt.comp_hasDerivAt t h1).differentiableAt
    rw [deriv_const_mul _ hslice_diff]
    -- Move 3: commute ∂ₜ past the 2n spatial derivatives.
    rw [deriv_t_iteratedDeriv_x_heatKernel_comm hα ht x (2 * n)]
    -- Move 4: the heat equation converts the inner time derivative into two
    -- spatial derivatives; merge the iterated derivatives and the powers.
    have hheat : (fun x' ↦ deriv (fun t' ↦ heatKernel α x' t') t)
        = fun x' ↦ α * iteratedDeriv 2 (fun x'' ↦ heatKernel α x'' t) x' := by
      funext x'
      rw [heatKernel_solves_heat_eq α hα ht]
      congr 1
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hheat]
    have hslice_smooth : ContDiff ℝ ∞ (fun x' : ℝ ↦ heatKernel α x' t) := by
      unfold heatKernel
      exact contDiff_const.mul
        (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const _))
    have h2smooth : ContDiff ℝ ∞ (iteratedDeriv 2 (fun x'' : ℝ ↦ heatKernel α x'' t)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv _ hslice_smooth
    rw [iteratedDeriv_const_mul _
      ((h2smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
    have hmerge : iteratedDeriv (2 * n) (iteratedDeriv 2 (fun x'' ↦ heatKernel α x'' t)) x
        = iteratedDeriv (2 * (n + 1)) (fun x' ↦ heatKernel α x' t) x := by
      simp only [iteratedDeriv_eq_iterate]
      rw [← Function.iterate_add_apply]
      congr 1
    rw [hmerge]
    ring




/- Planner strategy (blueprint `lem:heatKernel-poly-gaussian-absorb`):
Let `h z := |aeval z p| * exp (-z^2/4)` (note `aeval z p = eval z p` for
`p : Polynomial ℝ` — `Polynomial.coe_aeval_eq_eval` [verified]).
1. `h` is continuous: `p.continuous_aeval`/`Polynomial.continuous`,
   `.abs`, `.mul`, `Real.continuous_exp.comp`.
2. `h → 0` along `cocompact ℝ = atBot ⊔ atTop`
   (`cocompact_eq_atBot_atTop` [verified — the directive's guess
   `Polynomial.tendsto_abs_atTop_atTop` DOES NOT EXIST; the closest real
   name is `Polynomial.abs_tendsto_atTop`, not needed here]).
   For atTop: bound `|eval z p| ≤ ∑ i ∈ range (natDegree+1),
   |coeff i| * |z|^i` (`Polynomial.eval_eq_sum_range` + triangle ineq) and
   for each monomial `|z|^k * exp (-z^2/4) → 0`: substitute `u = z^2`
   (`tendsto_pow_atTop`/`tendsto_sq_atTop... : z^2 → ∞`) into
   `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k/2) (1/4) (by norm_num)`
   [verified: `x ^ s * exp (-b*x) → 0` for `0 < b`], with
   `|z|^k = (z^2) ^ (k/2 : ℝ)` via `Real.rpow_natCast` /
   `Real.rpow_two`-style rewrites. Also available:
   `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` [verified:
   `x^n * exp (-x) → 0`] — with `x := z^2/4` and a constant `4^k` this
   avoids `rpow` entirely; either route works.
   For atBot: `h (-z)` has the same shape with `p.comp (-X)` (or compose
   with `tendsto_neg_atBot_atTop` and use evenness of `exp (-z^2/4)`).
3. Boundedness from decay — this exact chain was VERIFIED to compile:
   `have h1 : IsCompact (insert 0 (Set.range h)) :=
      htends.isCompact_insert_range_of_cocompact hcont`
   `have h2 : BddAbove (Set.range h) := h1.bddAbove.mono (Set.subset_insert _ _)`
   Extract `C₀` with `∀ z, h z ≤ C₀`; take `C := max C₀ 0` for `0 ≤ C`.
4. Multiply `h z ≤ C` through by `exp (-z^2/4) > 0`
   (`mul_le_mul_of_nonneg_right`) and merge the exponentials:
   `exp (-z^2/4) * exp (-z^2/4) = exp (-z^2/2)` (`← Real.exp_add`, `ring_nf`). -/
theorem polynomial_gaussian_absorb (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
      |Polynomial.aeval z p| * Real.exp (-z ^ 2 / 2) ≤ C * Real.exp (-z ^ 2 / 4) := by
  set h : ℝ → ℝ := fun z ↦ |Polynomial.aeval z p| * Real.exp (-z ^ 2 / 4) with hh
  have hcont : Continuous h :=
    (p.continuous_aeval).abs.mul (Real.continuous_exp.comp (by continuity))
  -- exponential decay beats each monomial, hence beats the whole polynomial
  have htends : Tendsto h (cocompact ℝ) (nhds 0) := by
    have hexp_eq : ∀ z : ℝ, Real.exp (-z ^ 2 / 4) = Real.exp (-(1/4) * z ^ 2) := by
      intro z; congr 1; ring
    have hbound : ∀ z : ℝ, h z ≤
        ∑ i ∈ Finset.range (p.natDegree + 1),
          |p.coeff i| * (|z| ^ (i : ℝ) * Real.exp (-(1/4) * z ^ 2)) := by
      intro z
      have haev : (Polynomial.aeval z) p = Polynomial.eval z p := by
        simp [Polynomial.coe_aeval_eq_eval]
      have habs : |Polynomial.eval z p| ≤
          ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |z| ^ i := by
        rw [Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
      calc h z = |Polynomial.eval z p| * Real.exp (-(1/4) * z ^ 2) := by
                  rw [hh]; simp only [haev, hexp_eq z]
        _ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |z| ^ i) *
              Real.exp (-(1/4) * z ^ 2) :=
                mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
        _ = ∑ i ∈ Finset.range (p.natDegree + 1),
              |p.coeff i| * (|z| ^ (i : ℝ) * Real.exp (-(1/4) * z ^ 2)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.rpow_natCast]; ring
    have hsum : Tendsto
        (fun z : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
          |p.coeff i| * (|z| ^ (i : ℝ) * Real.exp (-(1/4) * z ^ 2)))
        (cocompact ℝ) (nhds 0) := by
      have := tendsto_finsetSum (Finset.range (p.natDegree + 1))
        (f := fun i (z : ℝ) ↦ |p.coeff i| * (|z| ^ (i : ℝ) * Real.exp (-(1/4) * z ^ 2)))
        (a := fun _ ↦ 0) (x := cocompact ℝ)
        (fun i _ ↦ by
          simpa [mul_zero] using
            (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
              (by norm_num : (0:ℝ) < 1/4) (i : ℝ)).const_mul |p.coeff i|)
      simpa using this
    exact squeeze_zero (fun z ↦ by positivity) hbound hsum
  -- boundedness from decay
  have h1 : IsCompact (insert 0 (Set.range h)) :=
    htends.isCompact_insert_range_of_cocompact hcont
  have h2 : BddAbove (Set.range h) := h1.bddAbove.mono (Set.subset_insert _ _)
  obtain ⟨C₀, hC₀⟩ := h2
  refine ⟨max C₀ 0, le_max_right _ _, fun z ↦ ?_⟩
  have hz : h z ≤ max C₀ 0 := le_trans (hC₀ (Set.mem_range_self z)) (le_max_left _ _)
  have hsplit : Real.exp (-z ^ 2 / 2) = Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |Polynomial.aeval z p| * Real.exp (-z ^ 2 / 2)
      = h z * Real.exp (-z ^ 2 / 4) := by rw [hh, hsplit]; ring
    _ ≤ max C₀ 0 * Real.exp (-z ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hz (Real.exp_nonneg _)


/- Planner strategy (blueprint `lem:heatKernel-mixed-deriv-bound`):
Derivative convention: `t`-derivatives are applied FIRST, then `x`
(matching the chapter). Set `M := m + 2*n` and `z := x/√(2αt)`, so
`z²/2 = x²/(4αt)` and `z²/4 = x²/(8αt)`.
Assembly (fix `x`, `t > δ₀ > 0`; all pointwise, no new analysis):
1. Reduce to spatial derivatives. `iteratedDeriv_t_heatKernel_eq` (stub
   above) holds at every `x'`, so under `iteratedDeriv m (fun x' ↦ …) x`
   rewrite the inner function (`iteratedDeriv` congruence: the equality of
   inner functions is pointwise in `x'`, so `funext`-style rewrite is fine
   — it holds EVERYWHERE in `x'` at this fixed `t`, not just at `x`). Pull
   out `α^n` by `iteratedDeriv_const_mul` [verified; `ContDiffAt` side
   condition from slices of `contDiffOn_heatKernel`] and merge
   `iteratedDeriv m (iteratedDeriv (2n) f) = iteratedDeriv M f` via
   `iteratedDeriv_eq_iterate` + `Function.iterate_add_apply` [both
   verified] (mind the order: `deriv^[m] (deriv^[2n] f) = deriv^[m+2n] f`).
2. Closed form: `iteratedDeriv_x_heatKernel_hermite` (stub above) at `M`,
   then `abs_mul`, `abs_pow`, `abs_neg`, `abs_one` kill `|(-1)^M| = 1`;
   `heatKernel_pos` (this file) gives `|Φ| = Φ` (`abs_of_pos`).
3. Absorb the Hermite polynomial: `polynomial_gaussian_absorb` (stub above)
   applied to `(Polynomial.hermite M).map (algebraMap ℤ ℝ)`; connect the
   two `aeval` spellings by `Polynomial.aeval_map_algebraMap` [verified].
   Rewrite `Φ α x t = (1/√(4παt)) * exp (-z²/2)` and
   `exp (-z²/4) = exp (-x²/(8αt))` (`Real.sq_sqrt`, `div_pow`,
   `field_simp`).
4. Uniform constants for `t > δ₀`: prefactors are antitone in `t` —
   `(1/√(2αt))^M ≤ (1/√(2αδ₀))^M` and `1/√(4παt) ≤ 1/√(4παδ₀)`
   (`Real.sqrt_le_sqrt`, `one_div_le_one_div_of_le`, `pow_le_pow_left₀`;
   positivity throughout by `positivity`).
   Final constant: `C = α^n * (1/√(2αδ₀))^M * (1/√(4παδ₀)) * C_M` where
   `C_M` is the absorption constant; `0 ≤ C` by `positivity`. -/
theorem heatKernel_mixed_deriv_bound {α : ℝ} (hα : 0 < α) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, δ₀ < t →
      |iteratedDeriv m (fun x' ↦ iteratedDeriv n (fun t' ↦ heatKernel α x' t') t) x|
        ≤ C * Real.exp (-x ^ 2 / (8 * α * t)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    polynomial_gaussian_absorb ((Polynomial.hermite (m + 2 * n)).map (algebraMap ℤ ℝ))
  refine ⟨α ^ n * (1 / Real.sqrt (2 * α * δ₀)) ^ (m + 2 * n) *
      (1 / Real.sqrt (4 * Real.pi * α * δ₀)) * C₁, by positivity, fun x t hδt ↦ ?_⟩
  have ht : 0 < t := hδ₀.trans hδt
  have h2at : (0:ℝ) < 2 * α * t := by positivity
  have h2aδ : (0:ℝ) < 2 * α * δ₀ := by positivity
  have h4πat : (0:ℝ) < 4 * Real.pi * α * t := by positivity
  have h4πaδ : (0:ℝ) < 4 * Real.pi * α * δ₀ := by positivity
  -- Step 1: reduce the time derivatives to spatial derivatives.
  have hslice : ContDiff ℝ ∞ (fun x' : ℝ ↦ heatKernel α x' t) := by
    unfold heatKernel
    exact contDiff_const.mul
      (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const _))
  have hstruct : iteratedDeriv m
        (fun x' ↦ iteratedDeriv n (fun t' ↦ heatKernel α x' t') t) x
      = α ^ n * iteratedDeriv (m + 2 * n) (fun x' ↦ heatKernel α x' t) x := by
    have h1 : (fun x' ↦ iteratedDeriv n (fun t' ↦ heatKernel α x' t') t)
        = fun x' ↦ α ^ n *
            iteratedDeriv (2 * n) (fun x'' ↦ heatKernel α x'' t) x' := by
      funext x'
      exact iteratedDeriv_t_heatKernel_eq hα ht x' n
    rw [h1]
    have h2 : ContDiff ℝ ∞ (iteratedDeriv (2 * n) (fun x'' ↦ heatKernel α x'' t)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv _ hslice
    rw [iteratedDeriv_const_mul _ ((h2.of_le (by exact_mod_cast le_top)).contDiffAt)]
    congr 1
    simp only [iteratedDeriv_eq_iterate]
    rw [Function.iterate_add_apply]
  rw [hstruct]
  -- Step 2: closed form via Hermite polynomials.
  rw [iteratedDeriv_x_heatKernel_hermite hα ht (m + 2 * n) x]
  set s : ℝ := Real.sqrt (2 * α * t) with hs
  set z : ℝ := x / s with hz
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h2at
  have hlam_pos : (0:ℝ) < 1 / s := by positivity
  have hK : 0 < heatKernel α x t := heatKernel_pos α t hα ht
  have habs : |α ^ n * ((-1) ^ (m + 2 * n) * (1 / s) ^ (m + 2 * n) *
        Polynomial.aeval z (Polynomial.hermite (m + 2 * n)) * heatKernel α x t)|
      = α ^ n * (1 / s) ^ (m + 2 * n) *
          |Polynomial.aeval z (Polynomial.hermite (m + 2 * n))| *
          heatKernel α x t := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hα, abs_of_pos hlam_pos, abs_of_pos hK]
    ring
  rw [habs]
  -- Step 3: identify the Gaussian factors in terms of z.
  have hz2 : z ^ 2 = x ^ 2 / (2 * α * t) := by
    rw [hz, div_pow, hs, Real.sq_sqrt h2at.le]
  have hK_eq : heatKernel α x t
      = (1 / Real.sqrt (4 * Real.pi * α * t)) * Real.exp (-z ^ 2 / 2) := by
    unfold heatKernel
    congr 1
    rw [hz2]
    congr 1
    field_simp
    ring
  have hexp4 : Real.exp (-x ^ 2 / (8 * α * t)) = Real.exp (-z ^ 2 / 4) := by
    congr 1
    rw [hz2]
    field_simp
    ring
  -- Step 4: absorb the polynomial and bound the prefactors uniformly for t > δ₀.
  have hAE : |Polynomial.aeval z (Polynomial.hermite (m + 2 * n))| *
        Real.exp (-z ^ 2 / 2) ≤ C₁ * Real.exp (-z ^ 2 / 4) := by
    have := hC₁ z
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hlam_le : 1 / s ≤ 1 / Real.sqrt (2 * α * δ₀) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr h2aδ)
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hw_le : 1 / Real.sqrt (4 * Real.pi * α * t)
      ≤ 1 / Real.sqrt (4 * Real.pi * α * δ₀) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr h4πaδ)
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  calc α ^ n * (1 / s) ^ (m + 2 * n) *
        |Polynomial.aeval z (Polynomial.hermite (m + 2 * n))| * heatKernel α x t
      = α ^ n * (1 / s) ^ (m + 2 * n) * (1 / Real.sqrt (4 * Real.pi * α * t)) *
          (|Polynomial.aeval z (Polynomial.hermite (m + 2 * n))| *
            Real.exp (-z ^ 2 / 2)) := by
        rw [hK_eq]; ring
    _ ≤ α ^ n * (1 / Real.sqrt (2 * α * δ₀)) ^ (m + 2 * n) *
          (1 / Real.sqrt (4 * Real.pi * α * δ₀)) * (C₁ * Real.exp (-z ^ 2 / 4)) := by
        gcongr
    _ = α ^ n * (1 / Real.sqrt (2 * α * δ₀)) ^ (m + 2 * n) *
          (1 / Real.sqrt (4 * Real.pi * α * δ₀)) * C₁ *
          Real.exp (-x ^ 2 / (8 * α * t)) := by
        rw [hexp4]; ring

end DerivativeBounds

end Heat

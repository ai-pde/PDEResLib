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


/-- If `α > 0` and `t > 0`, then `c α t` is strictly greater than `0`. -/
lemma c_pos {α t : ℝ} (hα : α > 0) (ht : t > 0) : c α t > 0 := by
  unfold c heatK; positivity


/-! ## Normalization Property -/


/-! ## Derivative Lemmas

We establish the derivatives of the heat kernel with respect to both space and time variables.
These are needed to verify that the heat kernel satisfies the heat equation.
-/

section Derivatives

/-! ### Helper Lemmas for Derivatives -/


/-! ### Time Derivative -/


/-! ### First Spatial Derivative -/


/-! ### Second Spatial Derivative -/

end Derivatives


/-! ## Main Theorem: The Heat Equation

The heat kernel satisfies the one-dimensional heat equation `∂u/∂t = α ∂²u/∂x²`.
This is the fundamental property that makes it the fundamental solution to the heat equation.
-/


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
/-- If `f` is smooth, then `iteratedDeriv m (fun x' ↦ f (c * x')) x` equals `c ^ m * iteratedDeriv
m f (c * x)`. -/
theorem iteratedDeriv_comp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun x' ↦ f (c * x')) x = c ^ m * iteratedDeriv m f (c * x) := by
  rw [_root_.iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast le_top)) c]

end DerivativeBounds

end Heat

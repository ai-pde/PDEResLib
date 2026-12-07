import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Topology.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelFromPDE

/-!
# The Fundamental Solution of Heat Equation

This file formalizes the properties of the heat kernel and its convolution solution
following Rustom Choksi's Partial Differential Equations book (Chapter 7.2.2).

We establish:
1.  Regularity properties (continuity and measurability).
2.  $L^\infty$ bounds and decay estimates essential for dominated convergence.
3.  Integrability of the kernel and its derivatives against a function $g$.
4.  differentiation under the integral sign to prove the convolution solves the heat equation.

## Reference

This formalization follows Chapter 7.2.2, ["Partial Differential Equations, A First Course"](https://bookstore.ams.org/amstext-54/) by Professor [Rustom Choksi](https://scholar.google.com/citations?user=Fk1zaTgAAAAJ&hl=en).

-/

open MeasureTheory Filter
open scoped Topology ENNReal Interval

namespace Heat

/-!
### 1. Definitions and Derivative Shorthands
We define the convolution of the heat kernel with a function $g$ and introduce
shorthand notation for the partial derivatives of the heat kernel.
-/


/-- `(y - x)^2` equals `(x - y)^2`. -/
@[simp] lemma sq_sub_comm (x y : ℝ) : (y - x)^2 = (x - y)^2 := by ring


/-!
### 2. Explicit Derivative Formulas
We use the explicit calculations of the derivatives of the Heat Kernel from the
previous chapter and make them consistent with the notation `HKt`, `HKx`, `HKxx`
-/


/-!
### 3. Regularity: Continuity and Measurability
Here we establish that the heat kernel and its derivatives are continuous and
strongly measurable functions. These properties are mainly used here as a prerequisite to
showing that the solution formula indeed solves the heat equation, which requires us to
differentiate under the integral.
-/

section Regularity

end Regularity


/-!
### 4. Pointwise Bounds and L-infinity Estimates
We define bounding constants `K`, `Kx`, `Kxx` and for the heat kernel's derivatives.
This implies they belong to $L^\infty$.
-/

noncomputable section Bounds

-- Technical lemmas for bounds


/-- `x * Real.exp (-x)` is bounded above by the exponential of `-1`. -/
lemma bound_x_exp_neg_x {x : ℝ} :
  x * Real.exp (-x) ≤ Real.exp (-1) := by
  have hx : x ≤ Real.exp (x - 1) := by
    simpa using (Real.add_one_le_exp (x - 1))
  simpa [← Real.exp_add, sub_eq_add_neg] using
    (mul_le_mul_of_nonneg_right hx (le_of_lt (Real.exp_pos (-x))))

end Bounds


/-!
### 5. Integrability of the Kernels
We demonstrate that the heat kernel and its derivatives are integrable when
multiplied by an integrable function $g$
-/

section Integrability

end Integrability


/-!
### 6. Differentiation under the Integral Sign
We establish the validity of swapping the integral and derivative operators.
This requires checking the Dominated Convergence Theorem conditions using the
bounds established in Section 4.
-/

section SwapDerivatives

end SwapDerivatives


/-!
### 7. Main Result: The Heat Equation
Finally, we combine the pointwise heat equation property of the kernel with the
differentiation-under-integral results to show that the convolution $u(x,t) = (K * g)(x)$
solves the heat equation $u_t = \alpha u_{xx}$.
-/

end Heat

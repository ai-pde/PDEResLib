import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.OneVariableCalculus

/-! ## L133: Linear non-autonomous ODEs: uniqueness, fundamental solutions, variation of constants, parameter derivatives -/

/-!
# Linear non-autonomous ODEs: uniqueness, fundamental solutions, variation of constants,
parameter derivatives

For `A : ℝ → E →L[ℝ] E` continuous on a real normed space `E`:

* `ODE.eq_of_hasDerivAt_linear` — uniqueness for `z' = A(t) z + b(t)` on `ℝ`;
* `ODE.isUnit_fundamental` — a solution of the matrix (variational) equation `M' = A M`,
  `M(0) = 1` is invertible at every time (finite dimension);
* `ODE.hasDerivAt_inverse_of_hasDerivAt_mul` — `(M⁻¹)' = −M⁻¹ A` in any complete normed algebra
  (operators or matrices), with `M⁻¹ = Ring.inverse M`;
* `ODE.eq_fundamental_integral`, `ODE.eq_integral_evolution` — variation of constants,
  `z(t) = M(t) ∫₀ᵗ M(s)⁻¹ b(s) ds = ∫₀ᵗ M(t) M(s)⁻¹ b(s) ds`;
* `ODE.exp_smul_mul_exp_smul_neg` — `e^{tL} e^{−sL} = e^{(t−s)L}` (constant coefficients);
* `ODE.variationOfConstants L g t₀ x₀` — the solution `e^{(t−t₀)L} x₀ + ∫_{t₀}^t e^{(t−s)L} g(s) ds`
  of `x' = L x + g(t)` (`hasDerivAt_variationOfConstants`, `eq_variationOfConstants`); periodic
  forcing: `periodic_of_endpoint`, `periodicInitialValue` and
  `hasDerivAt_and_periodic_iff_eq_variationOfConstants` under nonresonance `IsUnit (1 − e^{TL})`;
  a priori bounds `exists_bound_periodic_solution` (nonresonant, periodic) and
  `norm_le_of_exp_decay` (`‖e^{tL}‖ ≤ M e^{−αt}`, bounded solutions);
* `ODE.hasDerivAt_deriv_param` — the parameter derivative `z(t) = ∂_ε Φ(t, ε)|_{ε=0}` of a `C¹`
  family of solutions of `y' = f(y, ε u(t))`, `y(0) = y₀`, solves the forced variational
  equation `z' = D₁f z + D₂f u`.
* `ODE.nonneg_of_linear_ode` — positivity for the scalar linear ODE `W' = −αW − β` with `β ≤ 0`.

Encoding: operators are `E →L[ℝ] E`, products in this algebra are compositions
(`A t * M t = (A t).comp (M t)` definitionally), inverses are `Ring.inverse` (the junk value `0`
off the units, so no invertibility witness has to be manufactured to state a formula); the
parameter derivative is Mathlib's `deriv (fun ε => Φ t ε) 0`, with no wrapper definition.
The flow-side companions (`Dφ_t` solves `M' = Db(φ_t) M`, `Dφ₀ = id`) are in L36
(`Library.ODE.IsODEFlow.hasDerivAt_fderiv`, `Library.ODE.IsODEFlow.fderiv_zero`).

Sources: `PDE/Methods/ODEMethods/ParameterVariationalEquation.lean`,
`PDE/Methods/ODEMethods/ParameterFlowAlongSolution.lean`,
`PDE/Methods/ODEMethods/LinearPeriodicFundamentalMatrix.lean`,
`PDE/Methods/ODEMethods/PeriodicPerturbationVariation.lean`.
-/

open Set Filter Topology MeasureTheory

namespace Library

namespace ODE

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Linear

section Parameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Parameter

/-! ### A positivity principle for scalar linear ODEs -/

end ODE

end Library

namespace Library

namespace ODE

section VariationOfConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Variation of constants** for `x' = L x + g(t)`, `x(t₀) = x₀`:
`x(t) = e^{(t−t₀)L} x₀ + ∫_{t₀}^t e^{(t−s)L} g(s) ds`.

Encoding: textbook form (the form in which periodic initial values and first variations are
written), arbitrary base time `t₀`; the exponential is `NormedSpace.exp` in `E →L[ℝ] E`. The
group-times-primitive form used for differentiation is `variationOfConstants_eq_exp_smul_apply`. -/
noncomputable def variationOfConstants (L : E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    E :=
  NormedSpace.exp ((t - t₀) • L) x₀ + ∫ s in t₀..t, NormedSpace.exp ((t - s) • L) (g s)

/-- The initial value: `variationOfConstants L g t₀ x₀ t₀ = x₀`. -/
@[simp]
theorem variationOfConstants_self (L : E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x₀ : E) :
    variationOfConstants L g t₀ x₀ t₀ = x₀ := by
  simp [variationOfConstants]

end VariationOfConstants

section ScalarIntegratingFactor

open intervalIntegral

/-! ### The scalar equation `x' = a(t) x + g(t)`: the integrating-factor formula -/

end ScalarIntegratingFactor

end ODE

end Library

open Matrix

namespace Library

namespace ODE

end ODE

end Library

/-! ### The constant-coefficient damped oscillator `F'' + aF' + kF = 0` -/

namespace Library

namespace ODE

open Real

end ODE

end Library

/-! ### The resonantly forced oscillator `Q'' + ω² Q = 2ω cos(ωt)` -/

namespace Library

namespace ODE

open Real

end ODE

end Library

/-!
### The damped oscillator: the normalized solution and the general solution

* `dampedOscillatorUnit a k`, the solution of `q'' + aq' + kq = 0` with `q(0) = 1`, `q'(0) = 0`
  in the classical `cos/sin`, linear, `cosh/sinh` form (the modal time factor of every separated
  solution of a damped wave / telegraph equation with zero initial velocity), with its ODE and
  initial values;
* `exists_eq_dampedOscillatorSolution`: every `C²` solution on `(0, ∞)` agrees on `[0, ∞)` with a
  member of the family `dampedOscillatorSolution a k A B`.

Reference: `PDE/Methods/ODEMethods/DampedOscillatorGeneralSolution.lean`,
`PDE/Basics/Wave/TelegrapherSeparation1D.lean` (`modeFactor`),
`PDE/Basics/Wave/DampedWaveDirichletModes1D.lean` (`timeFactor`).
-/

namespace Library

namespace ODE

open Real

end ODE

end Library

/-!
### The normalized damped oscillator in the underdamped `(γ, ω)` form

`Library.ODE.dampedOscillatorUnit a k` (the solution of `q'' + aq' + kq = 0`, `q(0) = 1`,
`q'(0) = 0`) written in the parametrization `a = 2γ`, `k = γ² + ω²` of damped-mode separation:
the textbook underdamped factor `e^{−γt}(cos ωt + (γ/ω) sin ωt)`.
-/

namespace Library

namespace ODE

open Real

end ODE

end Library

/-!
### The harmonic oscillator `Z'' = −β²Z` with values in a normed space

`Z(t) = cos(βt) Z(0) + t sinc(βt) Z'(0)` for every real `β` (the quotient `sin(βt)/β` read as `t`
at `β = 0`, encoded by Mathlib's `Real.sinc`, see `Library.mul_sinc_mul_eq_sin_div`), on `[0, ∞)`
with derivatives only for `t > 0` and continuity up to `t = 0`, and on all of `ℝ`.

Encoding: `Z, Z' : ℝ → E` with `E` any real normed space (complex Fourier coefficients
`t ↦ 𝓕(u(·,t))(ξ)` are the case `E = ℂ`, entered with `Complex.real_smul`); the derivative of `Z'`
is `-(β ^ 2) • Z t`. The `β ≠ 0` and `β = 0` forms of the references are one-line corollaries.
Reference: `FourierEvolution.complex_ode_trig`, `FourierEvolution.complex_ode_linear`
(`PDE/Background/HarmonicAnalysis/FourierEvolution.lean`) and `Wave.complex_ode_trig_Ici`,
`Wave.complex_ode_linear_Ici` (`PDE/Basics/Wave/WaveFourierSliceFormulaC2ND.lean`), there
`ℂ`-valued.
-/

namespace Library

namespace ODE

section HarmonicOscillator

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end HarmonicOscillator

end ODE

end Library

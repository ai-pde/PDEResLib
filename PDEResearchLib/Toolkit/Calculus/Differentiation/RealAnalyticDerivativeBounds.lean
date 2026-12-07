import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PDEResearchLib.Toolkit.Calculus.Library.RealAnalyticFunctions
import PDEResearchLib.Toolkit.DeclarationCompatibility

/-!
# Real analyticity from factorial bounds on the derivatives

Reference: `pde_latex/PDE/Background/Calculus/RealAnalyticFunctions.tex` (characterisation of
real-analytic functions by Cauchy-type derivative estimates).

A `C^∞` function `f : E → F` on a ball `B(x₀, R)` whose derivatives satisfy the **factorial
estimate** `‖D^k f(x)‖ ≤ C K^k k!` for all `k` and all `x ∈ B(x₀, R)` is real analytic at `x₀`:
its Taylor series `Σ_k D^k f(x₀)[h, …, h] / k!` converges to `f(x₀ + h)` for
`‖h‖ < min(R, 1/K)`. The proof is the classical one via **Taylor's theorem with remainder**
(Mathlib's `taylor_mean_remainder_bound`) applied to the one-variable function
`φ(t) = f(x₀ + t h)`, `t ∈ [0, 1]`, whose derivatives are the directional derivatives
`φ^{(k)}(t) = D^k f(x₀ + t h)[h, …, h]`.

Main declarations:

* `RealAnalytic.lineDerivIter f x₀ h k t = D^k f(x₀ + t h)[h, …, h]`, with
  `RealAnalytic.hasDerivAt_lineDerivIter` (`φ_k' = φ_{k+1}`) and
  `RealAnalytic.iteratedDerivWithin_comp_line_eq` (`φ^{(k)} = φ_k` on `[0, 1]`);
* `RealAnalytic.taylorFormalSeries f x₀ : FormalMultilinearSeries ℝ E F`, `p_k = D^k f(x₀)/k!`;
* `RealAnalytic.hasFPowerSeriesOnBall_of_iteratedFDeriv_le` — the Taylor series converges to
  `f` on the ball of radius `min R K⁻¹`;
* `RealAnalytic.analyticAt_of_iteratedFDeriv_le` — `f` is real analytic at `x₀`.
-/

open Filter Topology Set
open scoped ContDiff Nat

namespace RealAnalytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The `k`-th derivative of `f` along the line `t ↦ x₀ + t • h`: `D^k f(x₀ + t h)[h, …, h]`. -/
noncomputable def lineDerivIter (f : E → F) (x₀ h : E) (k : ℕ) (t : ℝ) : F :=
  toolkit_unfold% (_root_.Library.RealAnalytic.lineDerivIter f x₀ h k t)

/-- `lineDerivIter f x₀ h 0 t` equals `f (x₀ + t • h)`. -/
@[simp] theorem lineDerivIter_zero (f : E → F) (x₀ h : E) (t : ℝ) :
    lineDerivIter f x₀ h 0 t = f (x₀ + t • h) :=
  _root_.Library.RealAnalytic.lineDerivIter_zero f x₀ h t



/-- The Taylor series of `f` at `x₀`: `p_k = D^k f(x₀) / k!`. -/
noncomputable def taylorFormalSeries (f : E → F) (x₀ : E) : FormalMultilinearSeries ℝ E F :=
  toolkit_unfold% (_root_.Library.RealAnalytic.taylorFormalSeries f x₀)


/-- **Analyticity from factorial derivative bounds.** If `f` is `C^∞` on `B(x₀, R)` and
`‖D^k f(x)‖ ≤ C K^k k!` there for every `k`, then `f` is real analytic at `x₀`. -/
theorem analyticAt_of_iteratedFDeriv_le {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) {C K : ℝ} (hK : 0 < K)
    (hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k f x‖ ≤ C * K ^ k * k !) :
    AnalyticAt ℝ f x₀ :=
  _root_.Library.RealAnalytic.analyticAt_of_iteratedFDeriv_le hR hf hK hbound

end RealAnalytic

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  RealAnalytic.lineDerivIter.eq_1
  RealAnalytic.taylorFormalSeries.eq_1

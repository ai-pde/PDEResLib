import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Minkowski's integral inequality

For a measurable `F : α × β → ℝ≥0∞` on a product of σ-finite measure spaces and `1 ≤ p < ∞`,

  `(∫ (∫ F(x,y) dν(y))^p dμ(x))^{1/p} ≤ ∫ (∫ F(x,y)^p dμ(x))^{1/p} dν(y)`

(`MinkowskiIntegral.lintegral_rpow_lintegral_le`), i.e. `‖∫ F(·,y) dy‖_{L^p_x} ≤ ∫ ‖F(·,y)‖_{L^p_x} dy`.
For vector-valued `f` this gives (`MinkowskiIntegral.eLpNorm_integral_le`)

  `‖x ↦ ∫ f(x,y) dν(y)‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν(y)`.

The proof is the classical duality/Hölder argument: with `H(x) = ∫ F(x,y) dy` and a truncation
`H_N = min(H, N) 𝟙_{S_N}` (`S_N` the spanning sets of `μ`, so that `∫ H_N^p < ∞`),

  `∫ H_N^p ≤ ∫ H_N^{p-1} H = ∫∫ H_N(x)^{p-1} F(x,y) dx dy ≤ (∫ H_N^p)^{1/q} ∫ ‖F(·,y)‖_p dy`

by Tonelli and Hölder in `x` for each `y`; cancelling `(∫ H_N^p)^{1/q}` and letting `N → ∞`
(monotone convergence) gives the result. The case `p = 1` is Tonelli's theorem.
-/

open MeasureTheory ENNReal
open scoped ENNReal

namespace MinkowskiIntegral

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-! ### Truncation of a nonnegative function on a σ-finite space -/

section Truncation

variable [SigmaFinite μ]

end Truncation

/-! ### Minkowski's integral inequality, `ℝ≥0∞` version -/

section Main

variable [SigmaFinite μ] [SFinite ν]

end Main

/-! ### The case `p = ∞` -/

section Top

variable [SFinite μ] [SFinite ν]

end Top

/-! ### The `L^p`-norm formulation -/

section Lp

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Minkowski's integral inequality** for vector-valued functions, `1 ≤ p < ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_ne_top {f : α × β → E} (hf : StronglyMeasurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν :=
  _root_.Library.MinkowskiIntegral.eLpNorm_integral_le_of_ne_top hf hp hp_top

/-- **Minkowski's integral inequality** for vector-valued functions, `p = ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^∞(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^∞(μ)} dν`. -/
theorem eLpNorm_integral_le_top {f : α × β → E} (hf : StronglyMeasurable f) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) ∞ μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) ∞ μ ∂ν :=
  _root_.Library.MinkowskiIntegral.eLpNorm_integral_le_top hf

end Lp

/-! ### Consequences: the inner integral is genuine a.e., and the a.e.-measurable version -/

section Consequences

variable [SigmaFinite μ] [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E]

/-- **Minkowski's integral inequality** for `f` merely a.e.-strongly measurable with respect to
the product measure (e.g. a Lebesgue measurable function on `Ω₁ × Ω₂`), all `1 ≤ p ≤ ∞`:
`‖x ↦ ∫ f(x,y) dν‖_{L^p(μ)} ≤ ∫⁻ ‖f(·,y)‖_{L^p(μ)} dν`. -/
theorem eLpNorm_integral_le_of_aestronglyMeasurable [NormedSpace ℝ E] {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ y, f (x, y) ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x => f (x, y)) p μ ∂ν :=
  _root_.Library.MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hf hp

end Consequences

end MinkowskiIntegral

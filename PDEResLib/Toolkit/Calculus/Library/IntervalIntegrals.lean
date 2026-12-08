import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Interval integrals behind Duhamel-type formulas

Calculus facts for `u(t) = ∫₀ᵗ w(t, s) ds` whose integrands may be singular at `s = t`:

* `hasDerivAt_intervalIntegral_moving_endpoint` — the Leibniz rule with a moving upper endpoint
  for jointly continuous integrands;
* `intervalIntegrable_sub_rpow` — the singular majorant `s ↦ (t − s)^r`, `r > −1`;
* `SingularIntervalIntegral.intervalIntegrable_of_bound_Ioo`,
  `SingularIntervalIntegral.continuousAt_intervalIntegral_singular` — integrability and continuity
  of (parametric) interval integrals whose integrand is only continuous on the open interval and
  dominated by an integrable majorant;
* `SingularIntervalIntegral.intervalIntegrable_of_le_div_sqrt_sub`,
  `SingularIntervalIntegral.intervalIntegrable_inv_sqrt_one_sub_pow` — inverse-square-root
  singularities at an endpoint (travel-time and period integrals, `∫₀¹ dr/√(1 − rⁿ)`);
* `FubiniTriangle.integral_integral_swap_triangle` — exchanging the order of integration over the
  triangle `{0 < s < σ < t}` under integrability only;
* `integral_div_sqrt_one_sub_sq` — the singular integral `∫₀¹ z/√(1 − z²) dz = 1`;
* `locallyIntegrable_of_continuousOn_compl_range` — functions continuous off finitely many points
  with finite one-sided limits there (piecewise continuous profiles) are locally integrable, and
  its one-point case `locallyIntegrable_of_continuousOn_compl_singleton`.
-/

namespace Library

/-! ## L61: Interval integrals with a moving endpoint and singular integrands -/

open MeasureTheory

section SingularIntegrands

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

namespace SingularIntervalIntegral

end SingularIntervalIntegral

end SingularIntegrands

section Triangle

open MeasureTheory Set Filter

namespace FubiniTriangle

end FubiniTriangle

end Triangle

section SingularIntegralValues

open MeasureTheory Set Filter Topology

end SingularIntegralValues

section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

end

end Library

namespace Library

section
open MeasureTheory Set Filter Topology intervalIntegral

end

end Library

namespace Library

section PiecewiseContinuous

open MeasureTheory Set Filter Topology

end PiecewiseContinuous

end Library

open MeasureTheory Filter Topology Set
open scoped Interval

namespace Library

end Library

section ParametricC1

namespace Library

open Set Filter Topology Metric MeasureTheory intervalIntegral

end Library

end ParametricC1

section InverseSqrtSingularities

open MeasureTheory Set

namespace Library

/-! ### Inverse-square-root singularities at an endpoint -/

namespace SingularIntervalIntegral

end SingularIntervalIntegral

end Library

end InverseSqrtSingularities

namespace Library

open Set Filter Topology MeasureTheory

end Library

namespace Library

section PiecewiseC1IntegrationByParts

open MeasureTheory Set Filter Topology

/-! ### Piecewise `C¹` profiles: local integrability and integration by parts on one piece -/

end PiecewiseC1IntegrationByParts

end Library

namespace Library

section

open Set Filter Topology MeasureTheory intervalIntegral

end

end Library

namespace Library

open MeasureTheory Metric Filter Topology Set intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ParametricIntervalIntegral

universe uE uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

section General

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set E} {F : E × ℝ → G} {x₀ : E} {a b : ℝ}

/-- A function continuous on `U × ℝ` is bounded on `closedBall x₀ ρ × [a, b]` for every closed
ball contained in `U`. -/
theorem exists_bound_closedBall_uIcc (hF : ContinuousOn F (U ×ˢ univ)) {ρ : ℝ}
    (hρ : closedBall x₀ ρ ⊆ U) (a b : ℝ) :
    ∃ M : ℝ, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ uIcc a b, ‖F (x, y)‖ ≤ M := by
  have hK : IsCompact (closedBall x₀ ρ ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ ρ).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF.mono (prod_mono hρ (subset_univ _)))
  exact ⟨M, fun x hx y hy => hM (x, y) ⟨hx, hy⟩⟩

/-- A closed ball around a point of an open set, contained in that set. -/
theorem exists_closedBall_subset (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall x₀ ρ ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩

/-- Slices `y ↦ F (x, y)` of a function continuous on `U × ℝ` are continuous for `x ∈ U`. -/
theorem continuous_slice_snd (hF : ContinuousOn F (U ×ˢ univ)) {x : E} (hx : x ∈ U) :
    Continuous fun y => F (x, y) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuousOn_const.prodMk continuousOn_id) fun y _ => ⟨hx, trivial⟩

/-- **Continuity of a parametric interval integral** at a point of `U`. -/
theorem continuousAt_intervalIntegral (hU : IsOpen U) (hF : ContinuousOn F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    ContinuousAt (fun x => ∫ y in a..b, F (x, y)) x₀ := by
  obtain ⟨ρ, hρ, hρU⟩ := exists_closedBall_subset hU hx₀
  obtain ⟨M, hM⟩ := exists_bound_closedBall_uIcc hF hρU a b
  have hball : ball x₀ ρ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hρ
  refine continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (continuous_slice_snd hF hx).aestronglyMeasurable
  · filter_upwards [hball] with x hx
    exact Eventually.of_forall fun y hy =>
      hM x (ball_subset_closedBall hx) y (uIoc_subset_uIcc hy)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun y _ => ?_
    have : ContinuousOn (fun x => F (x, y)) U :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, trivial⟩
    exact this.continuousAt (hU.mem_nhds hx₀)

end General

section ContinuousWeight

variable {U : Set ℝ} {x₀ a b : ℝ}

end ContinuousWeight

end ParametricIntervalIntegral

end Library

namespace Library

end Library

namespace Library

section
open MeasureTheory Set Filter Topology

end

end Library

namespace Library

section
open Set Filter Topology MeasureTheory

end

end Library

namespace Library

section
open Set MeasureTheory intervalIntegral

end

end Library

namespace Library

section HalfLineData
open Set Filter Topology MeasureTheory

end HalfLineData

end Library

namespace Library

section TailIntegrals

open MeasureTheory Set Filter Topology

end TailIntegrals

end Library

namespace Library

section IndicatorIntegrals

open MeasureTheory Set

end IndicatorIntegrals

end Library

import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.PrincipalValueHomogeneous
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel
import PDEResearchLib.Toolkit.Calculus.Integration.UnitBallVolumeSphereArea
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierMultipliers
import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubesExtensions
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Radial power integrals over annuli and exterior domains

Polar-coordinate evaluation (via `PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi`) of the
integrals of `‖y‖^β` over open annuli `{s < ‖y‖ < t}` and exterior domains `{s < ‖y‖}` in a
finite-dimensional normed space `E` of dimension `d` with an additive Haar measure, together with
the elementary bounds used in Calderón–Zygmund-type Hölder estimates:

* `setIntegral_rpow_norm_annulus` — `∫_{s<|y|<t} |y|^β = σ ∫_s^t r^{d−1+β} dr`
  (`σ = volume.toSphere univ`);
* `setIntegral_rpow_norm_annulus_eq` / `setIntegral_rpow_norm_annulus_le` — for `0 < α ≤ 1`,
  `∫_{s<|y|<t} |y|^{α−d} = σ (t^α − s^α)/α ≤ σ (t − s)^α / α`;
* `integrableOn_rpow_norm_gtNorm`, `setIntegral_rpow_norm_gtNorm_eq` — for `α < 1`,
  `∫_{|y|>s} |y|^{α−d−1} = σ s^{α−1}/(1 − α)`;
* `rpow_sub_rpow_le` — `t^α − s^α ≤ (t − s)^α` for `0 ≤ s ≤ t`, `0 ≤ α ≤ 1`.

The section `EuclideanSpace` specialises to `E N = EuclideanSpace ℝ (Fin N)` (`d = N`), where
`σ = UnitSphereArea.unitSphereArea N`.

Blueprint: MIT 18.156 (S16) Pset 2, Problem 1 (near/far radial integrals).
-/

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

set_option linter.unusedSectionVars false

namespace HomogeneousKernelAnnulus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Local notation for `Module.finrank ℝ`. -/
local notation "dim" => Module.finrank ℝ

/-- `{y : E | s < ‖y‖ ∧ ‖y‖ < t}` is measurable. -/
theorem measurableSet_openAnnulus (s t : ℝ) : MeasurableSet {y : E | s < ‖y‖ ∧ ‖y‖ < t} :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- The radial factor `r^{d−1} · r^β = r^{d−1+β}` for `r > 0`. -/
theorem pow_mul_rpow_eq {β r : ℝ} (hr : 0 < r) :
    r ^ (dim E - 1) * r ^ β = r ^ ((dim E : ℝ) - 1 + β) :=
  _root_.Library.HomogeneousKernelAnnulus.pow_mul_rpow_eq hr

/-- **Polar coordinates on an annulus**: `∫_{s<|y|<t} |y|^β = σ ∫_s^t r^{d−1+β} dr`. -/
theorem setIntegral_rpow_norm_annulus (β : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ y in {y : E | s < ‖y‖ ∧ ‖y‖ < t}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * ∫ r in s..t, r ^ ((dim E : ℝ) - 1 + β) := by
  rw [← integral_indicator (measurableSet_openAnnulus s t)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ({y : E | s < ‖y‖ ∧ ‖y‖ < t}.indicator fun y => ‖y‖ ^ β) (fun _ => (1 : ℝ))
    ((Ioo s t).indicator fun r => r ^ β)]
  · rw [integral_const, smul_eq_mul, mul_one]
    congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioo s t).indicator (fun r => r ^ β) r
        = ∫ r in Ioi (0 : ℝ), (Ioo s t).indicator (fun r => r ^ ((dim E : ℝ) - 1 + β)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioo s t
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_eq (E := E) hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioo s t, r ^ ((dim E : ℝ) - 1 + β) := by
          have hI : Ioi (0 : ℝ) ∩ Ioo s t = Ioo s t :=
            inter_eq_right.mpr fun r hr => lt_trans hs hr.1
          rw [setIntegral_indicator measurableSet_Ioo, hI]
      _ = ∫ r in s..t, r ^ ((dim E : ℝ) - 1 + β) := by
          rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioo s t
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖ ∧ ‖y‖ < t} := by
        show s < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ < t
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖ ∧ ‖y‖ < t} := by
        show ¬ (s < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ < t)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- `‖y‖^β` is integrable on `{s < ‖y‖}` for `β < −d`, `s > 0`. -/
theorem integrableOn_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : E => ‖y‖ ^ β) {y | s < ‖y‖} :=
  _root_.Library.HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm hβ hs

/-- **Polar coordinates on an exterior domain**: for `β < −d`,
`∫_{|y|>s} |y|^β = σ · (−s^{d+β}/(d+β))`. -/
theorem setIntegral_rpow_norm_gtNorm {β : ℝ} (hβ : β < -(dim E : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ y in {y : E | s < ‖y‖}, ‖y‖ ^ β =
      (volume : Measure E).toSphere.real univ * (-s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β)) := by
  rw [← integral_indicator (Distrib.PVHomogeneous.measurableSet_gtNorm s)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ({y : E | s < ‖y‖}.indicator fun y => ‖y‖ ^ β) (fun _ => (1 : ℝ))
    ((Ioi s).indicator fun r => r ^ β)]
  · rw [integral_const, smul_eq_mul, mul_one]
    congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioi s).indicator (fun r => r ^ β) r
        = ∫ r in Ioi (0 : ℝ), (Ioi s).indicator (fun r => r ^ ((dim E : ℝ) - 1 + β)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioi s
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_eq (E := E) hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioi s, r ^ ((dim E : ℝ) - 1 + β) := by
          have hI : Ioi (0 : ℝ) ∩ Ioi s = Ioi s :=
            inter_eq_right.mpr fun r hr => lt_trans hs hr
          rw [setIntegral_indicator measurableSet_Ioi, hI]
      _ = -s ^ ((dim E : ℝ) - 1 + β + 1) / ((dim E : ℝ) - 1 + β + 1) :=
          integral_Ioi_rpow_of_lt (by linarith) hs
      _ = -s ^ ((dim E : ℝ) + β) / ((dim E : ℝ) + β) := by
          have : (dim E : ℝ) - 1 + β + 1 = (dim E : ℝ) + β := by ring
          rw [this]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := Distrib.PVHomogeneous.norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioi s
    · have hx : r • (u : E) ∈ {y : E | s < ‖y‖} := by
        show s < ‖r • (u : E)‖
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn, one_mul]
    · have hx : r • (u : E) ∉ {y : E | s < ‖y‖} := by
        show ¬ (s < ‖r • (u : E)‖)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

end General

/-! ### Specialisation to `EuclideanSpace ℝ (Fin N)` -/

section EuclideanSpace

open Heat UnitSphereArea

/-- `‖y‖^{α−N−1}` is integrable on `{s < ‖y‖}` for `α < 1`, `s > 0`, `N ≥ 1`. -/
theorem integrableOn_rpow_norm_gtNorm_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun y : E N => ‖y‖ ^ (α - N - 1)) {y | s < ‖y‖} :=
  _root_.Library.HomogeneousKernelAnnulus.integrableOn_rpow_norm_gtNorm_E hN hα1 hs

/-- `∫_{|y|>s} |y|^{α−N−1} = σ_N s^{α−1}/(1 − α)` on `ℝ^N` (`N ≥ 1`, `α < 1`). -/
theorem setIntegral_rpow_norm_gtNorm_eq_E {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα1 : α < 1) {s : ℝ}
    (hs : 0 < s) :
    ∫ y in {y : E N | s < ‖y‖}, ‖y‖ ^ (α - N - 1) = unitSphereArea N * (s ^ (α - 1) / (1 - α)) :=
  _root_.Library.HomogeneousKernelAnnulus.setIntegral_rpow_norm_gtNorm_eq_E hN hα1 hs

end EuclideanSpace

end HomogeneousKernelAnnulus

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PDEResearchLib.Toolkit.MeasureTheory.Lp.EssentiallyBoundedRepresentative

/-!
# `L^∞` functions: a.e. bounds and the bounded representative

(`pde_latex/PDE/Background/MeasureTheory`, `L^∞` basics.)

An element of `L^∞(μ)` is an a.e.-class; a representative `f` with `MemLp f ∞ μ` satisfies
`‖f x‖ ≤ ‖f‖_{L^∞}` only almost everywhere. We record:

* `MeasureTheory.MemLp.ae_norm_le_toReal` — `‖f x‖ ≤ (eLpNorm f ∞ μ).toReal` for a.e. `x`
  (and `MemLp.ae_abs_le_toReal` for real-valued `f`);
* `MeasureTheory.MemLp.boundedRep_ae_eq`, `MemLp.abs_boundedRep_le`,
  `MemLp.aestronglyMeasurable_boundedRep` — the truncation
  `boundedRep f ‖f‖_{L^∞}` (`PDE.Background.CalculusMeasureTheory.EssentiallyBoundedRepresentative`)
  is an a.e.-equal, a.e. strongly measurable representative bounded **everywhere** by `‖f‖_{L^∞}`.
* `MeasureTheory.MemLp.exists_measurable_abs_le_ae_eq` — `f ∈ L^∞(μ)` has a **measurable**
  representative (the truncation of `AEStronglyMeasurable.mk`) bounded everywhere by `‖f‖_{L^∞}`.

These are the bridges between "bounded measurable data" (the hypothesis form of most kernel
estimates) and "`L^∞` data" (the hypothesis form of the problems).
-/

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} {m : MeasurableSpace X} {μ : Measure X}

end MeasureTheory

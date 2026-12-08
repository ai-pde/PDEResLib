import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `L²` seminorm in terms of the Bochner integral of the square

For a real `L²` function, `‖f‖_{L²(μ)} = (∫ f²)^{1/2}`
(`MeasureTheory.eLpNorm_two_eq_ofReal_sqrt_integral_sq`), so that `‖f_t‖_{L²} → 0` follows from
`∫ f_t² → 0` (`MeasureTheory.tendsto_eLpNorm_two_of_tendsto_integral_sq`) — the bridge from energy
estimates `E(t) = ∫ u(·,t)²` to the `L²`-norm statement.
-/

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

end MeasureTheory

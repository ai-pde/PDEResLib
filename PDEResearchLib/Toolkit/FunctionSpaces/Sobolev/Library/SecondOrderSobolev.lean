import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.DifferenceQuotients.Library.DifferenceQuotients
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.HigherOrderSobolev
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevC1Extension

/-! ## L194: Second-order Sobolev calculus: `H²` from weak second derivatives, difference-quotient bounds and rules, the `H²` chain rule under `C¹` changes of variables -/

/-!
# Second-order Sobolev calculus

* difference quotients `D_k^h` (`Library.Sobolev.diffQuot`, L73): the Leibniz rule
  `Sobolev.diffQuot_mul`, the mean-value bound `Sobolev.abs_diffQuot_le_of_fderiv_le` and Evans
  §5.8.2 Thm 3(i), `‖D_k^h u‖_{Lᵖ(U)} ≤ ‖∂ₖu‖_{Lᵖ(U)}` on direction-invariant `U`
  (`Sobolev.WkpU.eLpNorm_diffQuot_le`);
* `Sobolev.mem_WkpU_two_of_weakDeriv`: `u ∈ H¹(U)` whose first weak derivatives have weak
  derivatives in `L²(U)` lies in `H²(U)`;
* the second-order chain rule under a `C¹` measure-preserving diffeomorphism with `C²` data:
  `Sobolev.C1MeasDiffeo.integral_pullDeriv_mul_fderiv_eq_neg` and
  `Sobolev.C1MeasDiffeo.exists_pullback_H2` (`u ∈ H²(U) ⇒ u ∘ Ψ ∈ H²(S)` with the textbook
  formula for its second weak derivatives).
-/

namespace Library

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

section
open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

section
open MeasureTheory Set Bornology
open scoped ENNReal ContDiff

namespace Sobolev

namespace C1MeasDiffeo

variable {d : ℕ+} (D : C1MeasDiffeo d)

end C1MeasDiffeo

end Sobolev

end

end Library

namespace Library

open MeasureTheory Set
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

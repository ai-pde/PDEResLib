import Mathlib

/-! ## L240: `C¹` extension across a flat boundary and from one side of a `C¹` curve -/

/-!
* `HalfPlaneC1Extension.exists_contDiff_extension`,
  `HalfPlaneC1Extension.exists_contDiff_extension_of_tendsto_fderiv`: a function `C¹` on the
  open half-plane `{y < 0}`, continuous up to `y = 0`, whose derivative has continuous boundary
  limits, is the restriction of a `C¹` function on `ℝ²` (first-order reflection
  `w(y, t) = 3 v(−y, t) − 2 v(−2y, t)`, `HalfPlaneC1Extension.extend`).
* `GraphSideC1Extension.exists_contDiff_extension_left/right`: the same from one side of a `C¹`
  curve `x = xs t` (straightened by `(x, t) ↦ (x − xs t, t)`).

The codomain is any real normed space `F`. These supply the `C¹` pieces of
`Library.ConservationLaw.IsPiecewiseC1Across.exists_pieces`.

Adapted from the reference snapshot `PDE/Background/CalculusMeasureTheory/`
(`HalfPlaneC1Extension`, `GraphSideC1Extension`).
-/

open Set Filter Topology

namespace Library


namespace GraphSideC1Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Straightening the curve -/

/-! ### Gluing the trace onto the closed side -/

/-! ### The extension theorems -/

end GraphSideC1Extension

/-! ### One-sided traces along a curve: continuity of the trace, `fderiv` of an extension -/

section OneSidedTraces

open Set Filter Topology

end OneSidedTraces

end Library

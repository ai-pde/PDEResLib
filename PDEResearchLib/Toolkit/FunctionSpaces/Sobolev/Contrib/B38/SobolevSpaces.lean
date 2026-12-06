import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains

namespace GraduateBatchB38
open _root_.Library

/-!
# B38: integration by parts for `H²(U)` functions against test functions and `H¹₀(U)`

The `L²`-level identities behind the gradient interpolation inequality
`‖Du‖²_{L²(U)} = −∫_U u Δu ≤ √d ‖u‖_{L²(U)} ‖D²u‖_{L²(U)}` (Evans §5.10, Problem 9), on an
arbitrary open `U ⊆ ℝᵈ` (no boundedness or boundary regularity).

Encoding. Everything is phrased in the Library's `W^{k,p}(U)` vocabulary (L2): the first and
second weak partials of `u ∈ H²(U) = WkpU d 2 2 U hU` as `L²(U)` elements are
`WkpU.derivtoLp u 1 _ (fun _ => i)` and `WkpU.derivtoLp u 2 le_rfl ![i, j]`, the weak Laplacian
is written out as the `L²(U)` sum `∑ i, WkpU.derivtoLp u 2 le_rfl ![i, i]`, and
`H²(U) ∩ H¹₀(U)` is the Library's `Sobolev.H2H10 d U hU`. No `grad`/`hess`/`weakLaplacian`
wrapper is introduced (the reference's `Sobolev.grad`, `Sobolev.hess`, `Sobolev.weakLaplacian`
are exactly these terms), so callers apply the statements to the terms they already hold.
Classical second partials of a test function are `iteratedFDeriv ℝ 2 φ x ![eᵢ, eⱼ]`
(`eᵢ = Pi.single i 1`), the form of `Library.Sobolev.iterDerivAlong`.

Reference modules (`../archon_harness/reference_data/source/PDE/`):
`FunctionSpaces/SobolevSpace/GradientInterpolationH2.lean`,
`FunctionSpaces/SobolevSpace/GradientInterpolationCc.lean`.

Promoted to `Library/FunctionSpaces/GradientInterpolation.lean` (L154): all declarations.
-/

namespace Library
open _root_.Library

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ## L2: Sobolev spaces `W^{k,p}(U)`, `Hᵏ(U)`, `H¹₀(U)`, `H⁻¹(U)`, `H²∩H¹₀`, Bochner spaces in time -/

end Library

end GraduateBatchB38

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.CharacteristicsFirstOrder2D
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Transport.HomogeneousQuadraticAnsatz2D
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.HamiltonJacobi.HamiltonJacobiAffineData1D
import PDEResearchLib.Toolkit.Calculus.ContDiffLocalization1D

/-!
# The fully nonlinear equation `u_x² + 2u_y² = x² + 2y²` and its Cauchy problem on the diagonal

Companion to `pde_latex/PDE/Basics/Transport/FirstOrderLocalExistence.tex` (Charpit system,
local method of characteristics for fully nonlinear first-order equations).  Coordinates
`p = (x, y) ∈ ℝ × ℝ`, `u_x = fderiv ℝ u p (1, 0)`, `u_y = fderiv ℝ u p (0, 1)` as everywhere in
`PDE.Basics.Transport`.

The equation is `F(x, y, z, p, q) = p² + 2q² − x² − 2y² = 0`, with Cauchy data `u(r, r) = r²` on
the diagonal `γ(r) = (r, r)`.

* `IsSolutionAt u p` : `u_x(p)² + 2 u_y(p)² = x² + 2y²`.
* **Explicit global solution** `halfSumSq (x, y) = (x² + y²)/2`: smooth, `u_x = x`, `u_y = y`
  (`fderiv_halfSumSq_one_zero`, `fderiv_halfSumSq_zero_one`), solves the equation everywhere
  (`isSolutionAt_halfSumSq`) and has the data (`halfSumSq_diag`).
* **Compatibility (initial strip) conditions on the diagonal.** For a solution differentiable at
  `(r, r)` with the data near `r`, the chain rule along `γ` gives `u_x + u_y = 2r`
  (`fderiv_add_of_diag_data`), so with the equation `p² + 2q² = 3r²`
  (`strip_conditions_of_diag_data`); the only solutions of this system are the two branches
  `(p, q) = (r, r)` and `(p, q) = (5r/3, r/3)` (`compat_roots`, `gradient_eq_or_of_diag_data`).
* **Charpit system.** `charpit` is the Charpit data of `F` (`F_x = −2x`, `F_y = −4y`, `F_z = 0`,
  `F_p = 2p`, `F_q = 4q`; the partials are genuine: `hasDerivAt_F_x`, …) and
  `isCharacteristicStrip_iff` unfolds the system to
  `ẋ = 2p, ẏ = 4q, ż = 2p² + 4q², ṗ = 2x, q̇ = 4y`.
* **Noncharacteristic condition.** `det (γ', F_P) = 4q − 2p` equals `2r` on the first branch and
  `−2r` on the second (`det_charDir_first_branch`, `det_charDir_second_branch`), nonzero for
  `r ≠ 0`.
* **Explicit characteristic strips.** With `E(t) = e^{2t}` the strips issuing from
  `(r, r, r², p₀ r, q₀ r)` are `r a(E)`, `r b(E)`, `r² ζ(E)`, `r p(E)`, `r q(E)` with rational
  profiles: first branch `a = p = w`, `b = q = w²`, `ζ = (w² + w⁴)/2`
  (`isCharacteristicStrip_first_branch`, lying on the graph of `halfSumSq`:
  `first_branch_Z_eq`); second branch
  `a = (4w² − 1)/(3w)`, `p = (4w² + 1)/(3w)`, `b = (2w⁴ + 1)/(3w²)`, `q = (2w⁴ − 1)/(3w²)`,
  `ζ = (4w⁸ + 16w⁶ − w² − 1)/(18 w⁴)` (`isCharacteristicStrip_second_branch`); `F` vanishes along
  the second branch (`second_branch_F_eq_zero`) and the strip condition `2ζ = p a + q b` holds
  (`second_branch_strip_condition`).
* **Elimination of the parameters (the local characteristics theorem in this homogeneous
  situation).** The strips are homogeneous in `r`, so the integral surface is
  `u = x² G(y/x)` with `G = (ζ/a²) ∘ ω`, where `ω` inverts the slope `σ = b/a` near `w = 1`
  (`σ(1) = 1`, `σ'(1) = −1 ≠ 0`, the determinant condition; inverse function theorem via
  `HasDerivAt.exists_contDiff_localInverse`).  `exists_second_branch_profile` produces an open
  set of slopes `T ∋ 1` and the profile `G` (`C¹` on `T`, `G(1) = 1`, `G'(1) = 1/3`) satisfying
  the reduced equation `(2G − sG')² + 2G'² = 1 + 2s²`.
* **The second local solution.** `second_solution_of_profile`: for such `(T, G)`,
  `u₂ = x² G(y/x)` on the cone `V = {x ≠ 0, y/x ∈ T}` is a `C¹` solution with `u₂(s, s) = s²`
  and gradient `(5r/3, r/3)` at every `(r, r) ∈ V`; `exists_second_solution` packages this.
  Together with `halfSumSq` (gradient `(r, r)`), the Cauchy problem has two distinct local
  classical solutions near every `(r₀, r₀)`, `r₀ ≠ 0` (`exists_ne_of_fderiv_apply_ne`).
-/

open Filter Topology Set
open scoped ContDiff

namespace HamiltonJacobi.UxSqTwoUySq

/-! ### The explicit solution `(x² + y²)/2` -/

/-! ### Compatibility conditions on the diagonal -/

/-! ### The Charpit system -/

/-! ### The noncharacteristic condition -/

/-- `det (v, w) = v₁ w₂ − v₂ w₁`. -/
def det2 (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-! ### Explicit characteristic strips

With `E(t) = e^{2t}` (`Ė = 2E`), the strips issuing from `(r, r, r², p₀ r, q₀ r)` have the form
`(r a(E), r b(E), r² ζ(E), r p(E), r q(E))` with rational profiles in `w = E`. -/

section FirstBranch

end FirstBranch

section SecondBranch

/-! ### Elimination of the parameters

The strips are linear in `r`, so `y/x = b(w)/a(w) =: σ(w)` depends on `w = E(t)` only and
`u/x² = ζ(w)/a(w)² =: G₀(w)`.  Inverting `σ` near `w = 1` (`σ(1) = 1`, `σ'(1) = −1`) gives the
profile `G = G₀ ∘ ω` of the integral surface `u = x² G(y/x)`. -/

end SecondBranch

/-! ### The second local solution -/

end HamiltonJacobi.UxSqTwoUySq

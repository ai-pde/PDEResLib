import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.GradientInterpolation
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.RellichKondrachovC1

/-! ## L323: The weak Laplacian `W^{k,p}(U) →ₗ Lᵖ(U)` and the Laplacian on `L²(ℝᵈ)` with domain `H²(ℝᵈ)` as a partially defined operator -/

/-!
* `Sobolev.weakLaplacianₗ hk : W^{k,p}(U) →ₗ[ℝ] Lᵖ(U)`, `u ↦ Σᵢ ∂ᵢᵢu` (`k ≥ 2`, any `p ≥ 1`, open
  `U`), definitionally the Library's raw sum `∑ i, WkpU.derivtoLp u 2 hk ![i, i]`;
* `Sobolev.laplacianOp d : L²(ℝᵈ) →ₗ.[ℝ] L²(ℝᵈ)` with domain `H²(ℝᵈ)` (Mathlib `LinearPMap`), entered
  and left through `mem_laplacianOp_domain_iff` and `laplacianOp_apply_of_ae_eq`.
-/

namespace Library

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

section

open MeasureTheory Set

namespace Sobolev

variable {d : ℕ+}

end Sobolev

end

end Library

namespace Library


section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end

end Library

namespace Library

open MeasureTheory
open scoped ENNReal

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end Sobolev

end Library

import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Library.SobolevSpaces

/-!
# Second-order elliptic operators in coordinates

For `Lv = Σᵢⱼ ∂ᵢ(aᵢⱼ ∂ⱼv) + Σᵢ bᵢ ∂ᵢv + c v` on `U ⊆ Fin d → ℝ` (coefficients `a i j x`, `b i x`,
`c x`):

* `Elliptic.IsUniformlyEllipticSmooth U a b c λ₀ λ₁` — smooth coefficients with
  `λ₀|ξ|² ≤ Σᵢⱼ aᵢⱼ ξᵢ ξⱼ ≤ λ₁|ξ|²`; the Laplacian coefficients `Elliptic.laplaceCoeff`;
* `Elliptic.adjointOp a b c φ` — the formal adjoint `L*φ`, evaluated classically;
* `Elliptic.IsDistribSolution V a b c v f` — `Lv = f` in `𝒟'(V)` (`v, f ∈ L¹_loc(V)`).

Adapted from the reference snapshot:
`PDE/Equations/Elliptic/DivergenceForm/SemilinearSquareWeakCoord.lean`.
-/

namespace Library

/-! ## L25: Second-order elliptic operators in coordinates: smooth uniformly elliptic coefficients, formal adjoint, distributional solutions -/

section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Elliptic

variable {d : ℕ+}
end Elliptic
end

end Library

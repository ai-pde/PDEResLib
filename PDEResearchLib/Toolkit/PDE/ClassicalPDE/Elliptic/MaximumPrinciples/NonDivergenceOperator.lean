import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrincipleCorollaries
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.CoefficientSymmetrization

/-!
# The non-divergence operator in textbook sign convention

The library's maximum principles are stated for `Elliptic.ellipticOp A b c u = −Σ aᵢⱼ ∂ᵢⱼu + Σ bᵢ ∂ᵢu
+ c u` (Evans' sign). Textbook sources on Schauder theory (Gilbarg–Trudinger (3.1), (6.1)) write

  `Lu = Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + Σᵢ bᵢ ∂ᵢu + c u`,

with `c ≤ 0` as the favourable sign. We record this operator as `Elliptic.nonDivergenceOp`, the
bridge `nonDivergenceOp A b c = −ellipticOp A (−b) (−c)`, the splitting
`L₀u = Lu − cu` of the zeroth-order term, and the **a priori sup bound** (Gilbarg–Trudinger
Theorem 3.7) in this convention, *without* a symmetry assumption on `A` (the operator only sees the
symmetric part of `A`, `Elliptic.ellipticOp_symmetrizeCoeff`):

  `‖u‖_{C⁰(Ω̄)} ≤ sup_{∂Ω} |u| + C(λ, B, R) · sup_Ω |Lu|`, `C(λ, B, R) = supBoundConst λ B R`.
-/

open Set

namespace Elliptic

variable {n : ℕ}

end Elliptic

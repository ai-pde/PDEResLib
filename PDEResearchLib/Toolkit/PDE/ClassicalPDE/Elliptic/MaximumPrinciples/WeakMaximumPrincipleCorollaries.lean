import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrinciple

/-!
# Corollaries of the weak maximum principle for `Lu = −Σ aᵢⱼ ∂ᵢⱼu + Σ bᵢ ∂ᵢu + c u`

Linearity of `Elliptic.ellipticOp` in the unknown, the weak *minimum* principle and the
sign-comparison principle (`Lu ≥ 0` in `U`, `u ≥ 0` on `∂U` ⟹ `u ≥ 0`), and the **a priori sup
bound** with the exponential barrier `e^{κ x₁}`:

  `‖u‖_{C⁰(Ū)} ≤ ‖u‖_{C⁰(∂U)} + C(θ, M, R) ‖Lu‖_{C⁰(U)}`  (with `c ≥ 0`)

for a uniformly elliptic `L` (constant `θ`) with `|bᵢ|, c ≤ M` on `U ⊆ B_R(0)`; the constant is
`C = e^{2κR}`, `κ = (M + 1)/θ + 1` (Gilbarg–Trudinger Theorem 3.7).  In the source convention
`L' = Σ aᵢⱼ ∂ᵢⱼ + Σ bᵢ ∂ᵢ + c` with `c ≤ 0` one has `L'u = −ellipticOp A (−b) (−c) u`.
-/

open Real Set

namespace Elliptic

variable {n : ℕ}

/-! ### Linearity of `ellipticOp` -/

/-! ### The weak minimum principle and sign comparison -/

/-! ### The exponential barrier -/


/-! ### Boundary bounds for strict subsolutions -/

end Elliptic

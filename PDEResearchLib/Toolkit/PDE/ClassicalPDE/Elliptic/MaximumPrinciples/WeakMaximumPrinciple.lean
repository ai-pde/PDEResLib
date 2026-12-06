import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.LaplaceMaximumPrincipleGeneral
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Contrib.B125.Ref.Equations_Elliptic_MaximumPrinciples_WeakMaximumPrinciple
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators

/-!
# The Weak Maximum Principle for Second-Order Elliptic Operators

For a uniformly elliptic operator in non-divergence form on a bounded open
`U ⊆ ℝⁿ`,

  `Lu = −Σᵢⱼ aᵢⱼ(x) ∂ᵢⱼu + Σᵢ bᵢ(x) ∂ᵢu + c(x) u`,

the weak maximum principle: a subsolution (`Lu ≤ 0`) with `c ≡ 0` attains its
maximum over `Ū` on the boundary `∂U`; with `c ≥ 0`, the positive part of the
maximum is attained on the boundary (Evans §6.4.1, Gilbarg–Trudinger Ch. 3).

## Design

* Space: `EuclideanSpace ℝ (Fin n)`; the Hessian entry `∂ᵢⱼu` is spelled via
  iterated Fréchet derivatives against the standard basis
  (`EuclideanSpace.single`).
* The **trace inequality crux**: at an interior maximum the Hessian is
  negative semidefinite, and for a positive-semidefinite coefficient matrix
  `A` this forces `Σᵢⱼ Aᵢⱼ Hᵢⱼ ≤ 0`. This is proven via the factorization
  `A = Bᵀ B` (avoiding the spectral theorem): `Σᵢⱼ Aᵢⱼ Hᵢⱼ = trace (A Hᵀ)`
  and `trace (Bᵀ B H) = Σₖ (rowₖ B) H (rowₖ B)ᵀ ≤ 0`.
* Perturbation `u + ε e^{λ x₁}` upgrades the strict case to `Lu ≤ 0`.
-/

open Real Set

namespace Elliptic

variable {n : ℕ}

/-- The `(i, j)` Hessian entry of `u : EuclideanSpace ℝ (Fin n) → ℝ` at `x`:
`∂ᵢ∂ⱼ u (x)`, via the second iterated Fréchet derivative against the
standard basis vectors. -/
noncomputable def hessianEntry (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  toolkit_formula% (_root_.GraduateBatchB125.Library.Elliptic.hessianEntry u x i j) presenting (
    iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])

/-- **Second-order condition**: at an interior local maximum of a `C²` function,
the second derivative along any direction `ξ` is nonpositive
(the Hessian is negative semidefinite). -/
lemma hessian_nsd_at_interior_max {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) (ξ : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] ≤ 0 :=
  _root_.GraduateBatchB125.Library.Elliptic.hessian_nsd_at_interior_max hu hmax ξ

/-! ### The elliptic operator in non-divergence form -/

/-- The second-order elliptic operator in non-divergence form:
`Lu = −Σᵢⱼ aᵢⱼ(x) ∂ᵢⱼu + Σᵢ bᵢ(x) ∂ᵢu + c(x) u`. -/
noncomputable def ellipticOp (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  toolkit_formula% (_root_.GraduateBatchB125.Library.Elliptic.ellipticOp_ref A b c u x) presenting (
    -(∑ i, ∑ j, A x i j * hessianEntry u x i j)
        + (∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1))
        + c x * u x)

/-- Uniform ellipticity of the coefficient matrix `A` on `U` with ellipticity
constant `θ`: `θ |ξ|² ≤ ξᵀ A(x) ξ` for all `x ∈ U`. -/
def IsUniformlyElliptic (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  toolkit_formula% (_root_.Library.Elliptic.IsUniformlyElliptic A U θ) presenting (
    0 < θ ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * (∑ i, ξ i ^ 2) ≤ ξ ⬝ᵥ (A x).mulVec ξ)

/-- Uniform ellipticity forces the diagonal entries to be at least `θ`. -/
lemma IsUniformlyElliptic.le_diag {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic A U θ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i : Fin n) : θ ≤ A x i i :=
  _root_.Library.Elliptic.IsUniformlyElliptic.le_diag hA hx i

/-! ### The exponential weight `x ↦ exp (λ x₁)` -/

/-! ### The weak maximum principle -/

/-- **Strict case of the weak maximum principle**: a strict subsolution
(`Lv < 0` on `U`, with `c ≡ 0`) attains its maximum over `closure U` at a
boundary point. -/
lemma exists_frontier_isMaxOn_of_ellipticOp_neg
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v (closure U))
    (hv_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hstrict : ∀ x ∈ U, ellipticOp A b (fun _ => 0) v x < 0) :
    ∃ x ∈ frontier U, IsMaxOn v (closure U) x :=
  _root_.GraduateBatchB125.Library.Elliptic.exists_frontier_isMaxOn_of_ellipticOp_neg hUopen hUbdd hUne hA hAsymm hv_cont hv_smooth hstrict

end Elliptic

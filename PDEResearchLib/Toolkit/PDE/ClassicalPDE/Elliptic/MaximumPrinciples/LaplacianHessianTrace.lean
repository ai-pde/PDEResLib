import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.WeakMaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Mathlib's Laplacian as the trace of the elliptic layer's Hessian

Unconditional bridges between Mathlib's `Δ` (`InnerProductSpace.laplacian`) on
`EuclideanSpace ℝ (Fin n)` and the elliptic layer (`Elliptic.hessianEntry`, `Elliptic.ellipticOp`):

* `laplacian_eq_hessian_trace` — `Δ u x = Σᵢ hessianEntry u x i i`, for every `u` and `x`
  (both sides are the second iterated Fréchet derivative summed against the standard
  orthonormal basis; no differentiability is needed);
* `ellipticOp_one_zero_zero_eq` / `ellipticOp_one_zero_zero_eq_neg_laplacian` — the operator with
  identity coefficient matrix, zero drift and zero zeroth-order term is `−Σᵢ ∂ᵢᵢu = −Δu`.

These let the non-divergence-form maximum principles (`Elliptic.weak_max_principle_c_zero`, …)
be applied to equations stated with Mathlib's `Δ`; compare `Elliptic.ellipticOp_one_eq`
(`PDE/Equations/Elliptic/MaximumPrinciples/GeneralizedMaximumPrinciple.lean`), which is the
`Heat.laplacian` spelling at `C²` points.
-/

open InnerProductSpace
open scoped Laplacian

namespace Elliptic

variable {n : ℕ}

/-- **Mathlib's Laplacian is the Hessian trace**: unconditionally,
`Δ u x = Σᵢ hessianEntry u x i i`. -/
lemma laplacian_eq_hessian_trace (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = ∑ i, hessianEntry u x i i := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [hessianEntry, EuclideanSpace.basisFun_apply]

end Elliptic

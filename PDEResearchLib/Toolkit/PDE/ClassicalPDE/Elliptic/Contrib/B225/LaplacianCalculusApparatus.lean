import Mathlib
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.LaplacianCalculusApparatus

namespace GraduateBatchB225
open _root_.Library

/-!
# The trace inequality `(Δu)² ≤ n |D²u|²` (batch B225)

* `Laplace.Bochner.sq_laplacian_le_mul_hessFrobSq` — for `u` of class `C²` at `x ∈ ℝⁿ`,
  `(Δu(x))² ≤ n Σᵢⱼ (∂ᵢ∂ⱼu(x))²` (Cauchy–Schwarz for the trace of the Hessian).

Encoding as in L53: `ℝⁿ = EuclideanSpace ℝ (Fin n)`, Mathlib's `Δ`, the squared Frobenius norm
of the Hessian `Laplace.Bochner.hessFrobSq` (the quantity of the Library's Bochner identity
`Laplace.Bochner.laplacian_norm_sq_gradient_at`).

All declarations of this file were promoted to `Library/Elliptic/LaplacianCalculusApparatus.lean`.
-/

end GraduateBatchB225

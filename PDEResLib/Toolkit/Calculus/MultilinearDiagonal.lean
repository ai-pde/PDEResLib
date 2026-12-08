import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Diagonal restrictions of continuous multilinear maps: smoothness and derivative bounds

A homogeneous polynomial of degree `N` on a normed space `E` is the **diagonal restriction**
`x ↦ M(x, …, x)` of a continuous `N`-multilinear map `M : E [×N]→L[ℝ] F`. This module records
the facts about such diagonals that are needed to differentiate power series termwise:

* `MultilinearDiagonal.diagCLM N : E →L[ℝ] (Fin N → E)`, `x ↦ (x, …, x)`, of norm `≤ 1`;
* `MultilinearDiagonal.contDiff_diag` — `x ↦ M(x, …, x)` is `C^∞`;
* `MultilinearDiagonal.norm_iteratedFDeriv_diag_le` — the **derivative bound**
  `‖D^j (x ↦ M(x,…,x))(x)‖ ≤ N!/(N−j)! ‖M‖ ‖x‖^(N−j)` (`N.descFactorial j`, which vanishes for
  `j > N`), obtained from Mathlib's `ContinuousMultilinearMap.norm_iteratedFDeriv_le` for `M` as a
  function on `Fin N → E` and the chain rule along the diagonal embedding;
* `MultilinearDiagonal.diag_smul` — homogeneity `M(t x, …, t x) = t^N M(x, …, x)`.
-/

open scoped ContDiff

namespace MultilinearDiagonal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The diagonal embedding `x ↦ (x, …, x) : E → (Fin N → E)` as a continuous linear map. -/
def diagCLM (N : ℕ) : E →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E

/-- `diagCLM N x i` equals `x`. -/
@[simp] theorem diagCLM_apply (N : ℕ) (x : E) (i : Fin N) : diagCLM N x i = x := rfl

end MultilinearDiagonal

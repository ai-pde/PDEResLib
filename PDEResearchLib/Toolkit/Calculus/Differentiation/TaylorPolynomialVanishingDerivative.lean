import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.MvPolynomial.Degrees
import PDEResearchLib.Toolkit.Calculus.Library.TaylorFormula

/-!
# Functions with a vanishing iterated derivative are polynomials

A smooth function `u : E → ℝ` on a real normed space whose `(k+1)`-st Fréchet derivative vanishes
identically is a polynomial of degree at most `k`:

* `TaylorPolynomial.eq_sum_iteratedDeriv_of_iteratedDeriv_eq_zero` — one variable: if
  `g^{(k+1)} ≡ 0` then `g(1) = Σ_{j ≤ k} g^{(j)}(0)/j!` (Taylor's formula with Lagrange remainder);
* `TaylorPolynomial.eq_sum_iteratedFDeriv_of_eq_zero` — Taylor's formula along rays:
  `u(x) = Σ_{j ≤ k} (1/j!) D^j u(0)[x, …, x]`;
* `TaylorPolynomial.multilinearPoly` — the polynomial `Σ_r T(b_{r 0}, …, b_{r (j-1)}) X_{r 0} ⋯ X_{r (j-1)}`
  representing a (continuous) multilinear form `T` on the diagonal in the coordinates of a basis `b`;
* `TaylorPolynomial.exists_mvPolynomial_of_iteratedFDeriv_eq_zero` — the polynomial
  representation `u x = eval (b.repr x) p` with `p.totalDegree ≤ k` for a basis `b`, and
  `TaylorPolynomial.exists_mvPolynomial_of_iteratedFDeriv_eq_zero_orthonormal` in the coordinates
  `⟪bᵢ, x⟫` of an orthonormal basis.
-/

namespace TaylorPolynomial

open Set
open scoped ContDiff RealInnerProductSpace

/-! ### One variable -/

/-! ### Taylor's formula along rays -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ray `t ↦ t • x` as a continuous linear map `ℝ →L[ℝ] E`. -/
noncomputable def ray (x : E) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x

/-- `ray x t` equals `t • x`. -/
@[simp] lemma ray_apply (x : E) (t : ℝ) : ray x t = t • x := by
  simp [ray]

/-! ### Multilinear forms on the diagonal are polynomials -/

variable {ι : Type*} [Fintype ι]

/-- **A smooth function with `D^{k+1} u ≡ 0` is a polynomial of degree at most `k`**, in the
coordinates of any basis `b` of `E`. -/
theorem exists_mvPolynomial_of_iteratedFDeriv_eq_zero (b : Module.Basis ι ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x, u x = MvPolynomial.eval (fun i => b.repr x i) p :=
  _root_.Library.exists_mvPolynomial_of_iteratedFDeriv_eq_zero b hu hk

end TaylorPolynomial

namespace TaylorPolynomial

open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- **A smooth function with `D^{k+1} u ≡ 0` is a polynomial of degree at most `k`**, in the
coordinates `⟪bᵢ, x⟫` of an orthonormal basis `b`. -/
theorem exists_mvPolynomial_of_iteratedFDeriv_eq_zero_orthonormal (b : OrthonormalBasis ι ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x, u x = MvPolynomial.eval (fun i => ⟪b i, x⟫) p := by
  obtain ⟨p, hp, hpx⟩ := exists_mvPolynomial_of_iteratedFDeriv_eq_zero b.toBasis hu hk
  refine ⟨p, hp, fun x => ?_⟩
  rw [hpx x]
  have h : (fun i => b.toBasis.repr x i) = fun i => ⟪b i, x⟫ := funext fun i => by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [h]

end TaylorPolynomial

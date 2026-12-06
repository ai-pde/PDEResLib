import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexBasic
import PDEResearchLib.Toolkit.Calculus.MultilinearDiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Monomials `xᵅ` on `ℝⁿ` as diagonals of continuous multilinear maps

For a multi-index `α : Fin n → ℕ` of order `N = |α|`, the monomial
`xᵅ = x₁^{α₁} ⋯ xₙ^{αₙ}` on `EuclideanSpace ℝ (Fin n)` is the diagonal restriction
`x ↦ M_α(x, …, x)` of the continuous `N`-multilinear map
`M_α(v₁, …, v_N) = ∏ₗ (v_l)_{w(l)}`, where the **word** `w = MultiIndex.word α : Fin N → Fin n`
lists the index `i` exactly `αᵢ` times (`finSigmaFinEquiv`). This gives, uniformly in `α`:

* `MultiIndex.monomialMap α` — the multilinear map `M_α`, with `‖M_α‖ ≤ 1`
  (`MultiIndex.norm_monomialMap_le`) and diagonal `M_α(x, …, x) = xᵅ`
  (`MultiIndex.monomialMap_apply_diag`);
* `MultiIndex.contDiff_monomial` — `x ↦ xᵅ` is `C^∞`;
* `MultiIndex.norm_iteratedFDeriv_monomial_le` — the **derivative bound**
  `‖D^j (xᵅ)(x)‖ ≤ |α|!/(|α|−j)! ‖x‖^(|α|−j)` (`(order α).descFactorial j`, zero for `j > |α|`),
  which is what the Weierstrass M-test needs to differentiate multi-index power series termwise;
* `MultiIndex.monomial_smul` — homogeneity `(t x)ᵅ = t^{|α|} xᵅ` for every real `t`.
-/

open scoped ContDiff

namespace MultiIndex

variable {n : ℕ}

/-- **Homogeneity of monomials**: `(t x)ᵅ = t^{|α|} xᵅ` for every real `t`. -/
theorem monomial_smul (α : Fin n → ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∏ i, (t • x) i ^ α i = t ^ order α * ∏ i, x i ^ α i := by
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rfl

end MultiIndex

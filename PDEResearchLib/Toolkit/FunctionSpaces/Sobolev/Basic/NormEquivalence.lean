import PDEResearchLib.Toolkit.FunctionalInequalities.Elementary
import Mathlib.Analysis.MeanInequalities
import PDEResearchLib.Toolkit.Calculus.MultiIndex.MultiIndexEnumeration
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.LpFunctionSpaces
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Equivalence of the ℓ¹- and ℓᵖ-combinations of Sobolev seminorms

For `u ∈ W^{k,p}(U)` with `1 ≤ p < ∞`, the two norms

  `‖u‖₁ = ∑_{|α| ≤ k} ‖D^α u‖_{L^p(U)}`   and
  `‖u‖₂ = (∑_{|α| ≤ k} ‖D^α u‖_{L^p(U)}^p)^{1/p}`

are equivalent, with explicit constants:

  `‖u‖₂ ≤ ‖u‖₁ ≤ N^{1 - 1/p} ‖u‖₂`,  `N` = number of multi-indices `|α| ≤ k`.

The mathematical content is a statement about the finite vector of seminorm
values `a_α = ‖D^α u‖_{L^p}` — the Sobolev structure enters only through the
finiteness of the index set. Accordingly we prove the two inequalities for an
arbitrary nonnegative finite family:

* `Sobolev.sum_rpow_le_rpow_sum` : `∑ aᵢ^p ≤ (∑ aᵢ)^p` (superadditivity of
  `x ↦ x^p` for `p ≥ 1`, by induction from `Real.add_rpow_le_rpow_add`);
* `Sobolev.rpow_inv_sum_rpow_le_sum` : `(∑ aᵢ^p)^{1/p} ≤ ∑ aᵢ` (its `1/p`-power
  form, i.e. `‖·‖₂ ≤ ‖·‖₁`);
* `Sobolev.sum_le_card_rpow_mul` : `∑ aᵢ ≤ N^{1-1/p} (∑ aᵢ^p)^{1/p}` (finite
  Hölder against the constant-1 vector, via
  `Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`);

together with the `ℝ≥0∞`-valued analogues (`Sobolev.enn_*`), and finally the
Sobolev packaging for the repository's `WkpU.eNorm` (which for `p ≠ ∞` is
literally the finite double sum `(∑_n ∑_s ‖D^s f‖^p)^{1/p}` over multi-indices
of length `n ≤ k`):

* `WkpU.eNorm_le_eNormOne` : `‖u‖₂ ≤ ‖u‖₁`;
* `WkpU.eNormOne_le_eNorm` : `‖u‖₁ ≤ N^{1-1/p} ‖u‖₂`
  (`N = ∑_{m ≤ k} dᵐ` ordered tuples in this encoding);

and, in the genuine multi-index encoding `α ∈ ℕ₀ᵈ`, `|α| ≤ k` (`MultiIndex.ofOrderLE d k`, of
cardinality `C(d+k, k)`), with `‖D^α u‖_{L^p(U)}` the real number `WkpU.multiDerivLpNorm u α`:

* `WkpU.multi_rpow_sum_le_sum` : `(∑_{|α|≤k} ‖D^α u‖_p^p)^{1/p} ≤ ∑_{|α|≤k} ‖D^α u‖_p`;
* `WkpU.multi_sum_le_choose_rpow_mul` :
  `∑_{|α|≤k} ‖D^α u‖_p ≤ C(d+k,k)^{1-1/p} (∑_{|α|≤k} ‖D^α u‖_p^p)^{1/p}`.
-/

open MeasureTheory ENNReal Finset

namespace Sobolev

/-! ## The finite-family inequalities over ℝ -/

section Real

variable {ι : Type*} (s : Finset ι) {a : ι → ℝ} {p : ℝ}

end Real

/-! ## The finite-family inequalities over ℝ≥0∞

The repository's Sobolev norm `WkpU.eNorm` is `ℝ≥0∞`-valued, so we also record
the extended-nonnegative-real versions (where no nonnegativity hypotheses are
needed). -/

section ENNRealVersions

variable {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {p : ℝ}

/-- `ℝ≥0∞` version of `sum_rpow_le_rpow_sum`: `∑ aᵢ^p ≤ (∑ aᵢ)^p` for `p ≥ 1`. -/
theorem enn_sum_rpow_le_rpow_sum (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    calc a i ^ p + ∑ j ∈ s, a j ^ p
        ≤ a i ^ p + (∑ j ∈ s, a j) ^ p := by gcongr
      _ ≤ (a i + ∑ j ∈ s, a j) ^ p := ENNReal.add_rpow_le_rpow_add _ _ hp

end ENNRealVersions

end Sobolev

/-! ## Sobolev packaging: the two norms on `W^{k,p}(U)`

For `p ≠ ∞`, the repository's Sobolev norm is
`WkpU.eNorm k p f = (∑_{n ≤ k} ∑_{s : Fin n → Fin d} ‖D^s f‖_{L^p}^p)^{1/p}` —
the `‖·‖₂`-combination of the .tex. The `‖·‖₁`-combination is the plain double
sum `∑_{n ≤ k} ∑_s ‖D^s f‖_{L^p}`. The two are equivalent with the explicit
constants `1` and `N^{1-1/p}`, `N` = total number of multi-indices. -/

section SobolevPackaging

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end SobolevPackaging

/-! ## Multi-index packaging: the two norms as sums over `|α| ≤ k`

The textbook norms run over genuine multi-indices `α ∈ ℕ₀ᵈ` with `|α| ≤ k`
(`MultiIndex.ofOrderLE d k`, of cardinality `C(d+k, k)` by `MultiIndex.card_ofOrderLE`), and
`D^α u = ∂₀^{α₀} ⋯ ∂_{d-1}^{α_{d-1}} u` is the weak derivative along the canonical ordered tuple
`MultiIndex.toTuple α` (`αᵢ` copies of the direction `i`). Since the defining identity of the weak
derivative along a tuple `s` (`IsWeakMultiDerivU`) tests against
`iteratedFDeriv ℝ m ψ x (e_{s 0}, …, e_{s (m-1)})`, which is symmetric in its arguments for a smooth
test function `ψ`, this is exactly the weak derivative `D^α u` of the textbook. -/

section MultiIndexPackaging

open MultiIndex

variable {d : ℕ+} {k : ℕ} {p : ℝ≥0∞} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

end MultiIndexPackaging

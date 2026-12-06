import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Taylor's formula in several variables (multi-index form)

* `integral_deriv_eq_sub_of_contDiff_one` — `∫_a^b g' = g(b) − g(a)` for `g ∈ C¹(ℝ)`;
* `iteratedDeriv_ray` — `(d/dt)ʲ φ(t x) = Dʲφ(t x)[x, …, x]` on any real normed space;
* `exists_abs_le_of_isBounded_of_continuous` — continuous functions are bounded on bounded sets
  of a proper space;
* `iteratedFDeriv_apply_const_eq_sum_multiDeriv` — the multinomial expansion
  `Dʲf(y)[x, …, x] = Σ_{|α| = j} (j!/α!) xᵅ Dᵅf(y)` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`;
* `eq_sum_iteratedFDeriv_of_eq_zero` — a `C^∞` function with `D^{k+1}u ≡ 0` is its degree-`k` Taylor
  polynomial at `0`;
* `isBigO_sub_sum_multiDeriv` — **Taylor's formula in multi-index notation**
  `f(x₀ + h) = Σ_{|α| ≤ k} (1/α!) Dᵅf(x₀) hᵅ + O(|h|^{k+1})`.

Encoding: `Dᵅ` is the Library's Evans derivative `HolderSpace.multiDeriv α` on
`EuclideanSpace ℝ (Fin n)`, `hᵅ = ∏ᵢ hᵢ^{αᵢ}`, `α! = ∏ᵢ αᵢ!`,
`j!/α! = Nat.multinomial Finset.univ α`; multi-index sums run over
`Finset.Nat.antidiagonalTuple n j` (`|α| = j`) and `MultiIndex.ofOrderLE n k` (`|α| ≤ k`).
-/

namespace Library

/-! ## L125: Taylor's formula in several variables: derivatives along rays, the multinomial expansion of `Dʲf(y)[x,…,x]`, multi-index Taylor polynomials -/

section
open Set Filter Topology Asymptotics
open scoped ContDiff

/-- [tbnode: ref:b2a5844b7cec25ad9fcf5186] **Derivatives along a ray**: for a real normed space
`E`, `φ ∈ Cʲ(E)` and `x ∈ E`, the `j`-th derivative of `t ↦ φ(t x)` is
`(d/dt)ʲ φ(t x) = Dʲφ(t x)[x, …, x]` for every `t ∈ ℝ`.
Reference: `PDE.Background.FunctionalAnalysis.TaylorSubtractedExtension.iteratedDeriv_ray`
(`PDE/Background/FunctionalAnalysis/TaylorSubtractedExtension.lean`), there for smooth `φ` on
`EuclideanSpace`; only `Cʲ` is used. -/
theorem iteratedDeriv_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {φ : E → ℝ} (hφ : ContDiff ℝ j φ) (x : E) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => φ (s • x)) t = iteratedFDeriv ℝ j φ (t • x) (fun _ => x) := by
  have hL : (fun s : ℝ => φ (s • x)) = φ ∘ (ContinuousLinearMap.toSpanSingleton ℝ x) := by
    funext s; simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv, hL,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ t le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

end

end Library

namespace Library

section
open Set Metric InnerProductSpace
open scoped RealInnerProductSpace

end

end Library

namespace Library

section
open Set Filter Topology
open scoped ContDiff

/-- [tbnode: ref:e25d9f8d1668a54f961f76e3] **Taylor's formula with vanishing remainder**: if
`u : E → ℝ` is `C^∞` on a real normed space and `D^{k+1}u ≡ 0`, then for every `x`,
`u(x) = Σ_{j=0}^{k} (1/j!) Dʲu(0)[x, …, x]`. With `iteratedFDeriv_apply_const_eq_sum_multiDeriv`
this is the polynomial `Σ_{|α| ≤ k} Dᵅu(0) xᵅ/α!` on `ℝⁿ`.
Reference: `TaylorPolynomial.eq_sum_iteratedFDeriv_of_eq_zero`
(`PDE/Background/CalculusMeasureTheory/TaylorPolynomialVanishingDerivative.lean`, lines 85–97).
[uses: Library.iteratedDeriv_ray] -/
theorem eq_sum_iteratedFDeriv_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0)
    (x : E) :
    u x = ∑ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j u 0 (fun _ => x) := by
  have hiterR : ∀ j : ℕ, ∀ t : ℝ,
      iteratedDeriv j (fun s : ℝ => u (s • x)) t = iteratedFDeriv ℝ j u (t • x) (fun _ => x) :=
    fun j t => Library.iteratedDeriv_ray (hu.of_le (WithTop.coe_le_coe.mpr le_top)) x t
  set g : ℝ → ℝ := fun s => u (s • x) with hgdef
  have hg : ContDiff ℝ ∞ g := hu.comp (contDiff_id.smul contDiff_const)
  have hk' : ∀ t, iteratedDeriv (k + 1) g t = 0 := by
    intro t
    rw [hiterR, hk]
    rfl
  -- Taylor's formula with Lagrange remainder for `g` on `[0, 1]`
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  have hs : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hud : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
    rw [hs]
    exact uniqueDiffOn_Icc zero_lt_one
  have hsub : uIoo (0 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIoo_of_le zero_le_one, hs]
    exact Ioo_subset_Icc_self
  have hgk : ContDiffOn ℝ k g (uIcc 0 1) := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hiter : ∀ n : ℕ, ∀ y ∈ uIcc (0 : ℝ) 1,
      iteratedDerivWithin n g (uIcc 0 1) y = iteratedDeriv n g y := fun n y hy =>
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (n := n)) hy
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k g (uIcc 0 1)) (uIoo 0 1) := by
    intro y hy
    have hd : DifferentiableAt ℝ (iteratedDeriv k g) y :=
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv' k y
    exact hd.differentiableWithinAt.congr (fun z hz => hiter k z (hsub hz)) (hiter k y (hsub hy))
  obtain ⟨x', hx', htaylor⟩ := taylor_mean_remainder_lagrange hne hgk hdiff
  rw [hiter (k + 1) x' (hsub hx'), hk' x', zero_mul, zero_div, sub_eq_zero] at htaylor
  have h1 : u x = g 1 := by simp [hgdef]
  rw [h1, htaylor, taylor_within_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hiter j 0 left_mem_uIcc, sub_zero, one_pow, mul_one, smul_eq_mul, hiterR, zero_smul]

end

end Library

/-! ### The Taylor polynomial at the origin -/

namespace Library

section TaylorPolynomial

open Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end TaylorPolynomial

end Library

namespace Library

section
open scoped ContDiff

/-- [tbnode: ref:7d53b1b8aea375ac09e67cdd] **Functions with a vanishing iterated derivative are
polynomials**: let `E` be a real normed space with a finite basis `b` indexed by `ι`, and
`u : E → ℝ` a `C^∞` function with `D^{k+1}u ≡ 0`. Then `u` is a polynomial of total degree
`≤ k` in the coordinates of `b`: `u(x) = p(b.repr x)` for some `p` with `p.totalDegree ≤ k`.
The reference node (an orthonormal basis `b` of an inner product space, coordinates `⟪bᵢ, x⟫`) is
the case `b.toBasis`, since `b.toBasis.repr x i = ⟪b i, x⟫` (`OrthonormalBasis.coe_toBasis_repr_apply`,
`OrthonormalBasis.repr_apply_apply`); on `EuclideanSpace ℝ (Fin n)` take
`(EuclideanSpace.basisFun (Fin n) ℝ).toBasis`, whose coordinates are `x i`.
Reference: `TaylorPolynomial.exists_mvPolynomial_of_iteratedFDeriv_eq_zero` and
`…_orthonormal` (`PDE/Background/CalculusMeasureTheory/TaylorPolynomialVanishingDerivative.lean`,
lines 105–170, with `multilinearPoly`).
[uses: Library.eq_sum_iteratedFDeriv_of_eq_zero] -/
theorem exists_mvPolynomial_of_iteratedFDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧ ∀ x, u x = MvPolynomial.eval (b.repr x) p := by
  -- the polynomial `Σ_{r : Fin j → ι} T(b_{r 0}, …) X_{r 0} ⋯ X_{r (j-1)}` of a multilinear form
  let mlp : ∀ {j : ℕ}, ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ → MvPolynomial ι ℝ :=
    fun {j} T => ∑ r : Fin j → ι, MvPolynomial.C (T (fun l => b (r l))) * ∏ l, MvPolynomial.X (r l)
  have hdeg : ∀ {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ),
      (mlp T).totalDegree ≤ j := by
    intro j T
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have heval : ∀ {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) (c : ι → ℝ),
      MvPolynomial.eval c (mlp T) = T (fun _ => ∑ i, c i • b i) := by
    intro j T c
    simp only [mlp]
    rw [map_sum, ContinuousMultilinearMap.map_sum (f := T) (g := fun _ i => c i • b i)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod, ContinuousMultilinearMap.map_smul_univ]
    simp [MvPolynomial.eval_X, smul_eq_mul, mul_comm]
  refine ⟨∑ j ∈ Finset.range (k + 1),
    MvPolynomial.C ((j.factorial : ℝ)⁻¹) * mlp (iteratedFDeriv ℝ j u 0), ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (hdeg _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro x
    rw [Library.eq_sum_iteratedFDeriv_of_eq_zero hu hk x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.eval_C, heval]
    congr 2
    ext l
    exact (b.sum_repr x).symm

end

end Library

namespace Library

section
open Filter Topology Asymptotics

end

end Library

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import PDEResearchLib.Toolkit.Calculus.Library.UniformLimits
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Cast

/-!
# Hölder seminorms and norms on subsets of a metric space

`HolderSpace.holderSeminorm`, `HolderSpace.supENorm`, `HolderSpace.holderENorm` (all `ℝ≥0∞`-valued),
the Banach-algebra inequality `holderENorm_mul_le`, the bridge
`holderSeminorm_le_iff_holderOnWith` to Mathlib's `HolderOnWith`, and the local Hölder classes
`HolderSpace.IsHolderLoc m α V v` (`v ∈ C^{m,α}_loc(V)`).

The global spaces `C^{k,γ}(Ū)` with Evans' multi-index norm (Evans §5.1), on
`ℝⁿ = EuclideanSpace ℝ (Fin n)`:

* `HolderSpace.partialDeriv i u = ∂ᵢu` and `HolderSpace.multiDeriv α u = Dᵅu =
  ∂₀^{α₀} ∂₁^{α₁} ⋯ ∂_{n−1}^{α_{n−1}} u` for a multi-index `α : Fin n → ℕ`;
* `HolderSpace.ckHolderNorm k γ U u = Σ_{|α| ≤ k} sup_U |Dᵅu| + Σ_{|α| = k} [Dᵅu]_{C^{0,γ}(U)}`
  and `HolderSpace.MemCkHolder k γ U u` (`u ∈ C^{k,γ}(Ū)`); `ckHolderNorm_zero` identifies the
  `k = 0` norm with `holderENorm`;
* `HolderSpace.listDeriv`, `listDeriv_perm`, `listDeriv_eq_iteratedFDeriv`,
  `multiDeriv_eq_listDeriv`, `norm_le_sum_single` — iterated partials along lists of directions:
  order-independence on `C^k` (Schwarz), identification with entries of `iteratedFDeriv`, and the
  entrywise bound of the operator norm;
* `HolderSpace.exists_tendsto_ckHolderNorm_of_cauchy` — `C^{k,γ}(Ū)` is complete (Evans §5.1,
  Theorem 1);
* `fderiv_comp_real_apply` — `D(φ ∘ u)(x)[v] = φ'(u x) Du(x)[v]` for `φ : ℝ → ℝ` on any normed space.

Encoding of `C^{k,γ}`: Evans' norm is a sum over multi-indices `α ∈ Finset.Nat.antidiagonalTuple n m`
(so `|α| = m` is definitional); the Euclidean distance gives the Hölder quotient. The Library's
`Library.Sobolev.dirDeriv` / `Library.Sobolev.multiDeriv` live on `Fin d → ℝ` (sup metric) and are
indexed by direction sequences, so they are not reused here. `Dᵅu` is built from the global
`fderiv`; on an open `U` it only depends on `u|_U`. Norms are `ℝ≥0∞`-valued, so finiteness is
part of membership.

Adapted from the reference snapshot: `PDE/FunctionSpaces/HolderSpace/HolderSeminorm.lean`,
`PDE/FunctionSpaces/HolderSpace/HolderNormAlgebra.lean`.
-/

namespace Library

/-! ## L24: Hölder seminorms and norms -/

section
open ENNReal

namespace HolderSpace

variable {X : Type*} [MetricSpace X]

end HolderSpace
end

section
open ENNReal

namespace HolderSpace

variable {n : ℕ}

/-- The coordinate partial derivative `∂ᵢu(x) = Du(x) eᵢ` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDeriv (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The multi-index derivative `Dᵅu = ∂₀^{α₀} ∂₁^{α₁} ⋯ ∂_{n−1}^{α_{n−1}} u` of order
`|α| = Σᵢ αᵢ`, for `α : Fin n → ℕ` (Evans' `Dᵅ`). `D⁰u = u`. -/
noncomputable def multiDeriv (α : Fin n → ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  (List.finRange n).foldr (fun i f => (partialDeriv i)^[α i] f) u

/-- The list of directions of `Dᵅ = ∂₀^{α₀} ⋯ ∂_{n−1}^{α_{n−1}}`, innermost derivative first:
`α (n−1)` copies of `n − 1`, then …, then `α 0` copies of `0`.
Reuse rationale: converts a multi-index into a list of directions for `listDeriv`. -/
def dirList (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).reverse.flatMap fun i => List.replicate (α i) i

/-- `|dirList α| = |α| = Σᵢ αᵢ`.
Reuse rationale: the order bookkeeping for `dirList`. -/
theorem length_dirList (α : Fin n → ℕ) : (dirList α).length = ∑ i, α i := by
  simp [dirList, List.length_flatMap, Fin.sum_univ_def]

section
variable {U : Set (EuclideanSpace ℝ (Fin n))}

/-- `∂ᵢ` maps `C^{k+1}(U)` to `C^k(U)` (`U` open).
Reuse rationale: the basic regularity step for coordinate partials on `ℝⁿ`. -/
theorem contDiffOn_partialDeriv (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 1) u U) (i : Fin n) : ContDiffOn ℝ k (partialDeriv i u) U :=
  (hu.fderiv_of_isOpen hU (le_of_eq (Nat.cast_succ k).symm)).clm_apply contDiffOn_const

/-- [tbnode: ref:a273e0357033420378024cd6] **Schwarz**: `∂_a ∂_b u = ∂_b ∂_a u` on `U` for `u ∈ C²(U)`, `U` open.
Reuse rationale: symmetry of mixed coordinate partials, from Mathlib's
`ContDiffAt.isSymmSndFDerivAt`. -/
theorem partialDeriv_comm (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (a b : Fin n) :
    Set.EqOn (partialDeriv a (partialDeriv b u)) (partialDeriv b (partialDeriv a u)) U := by
  intro x hx
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hd : ∀ c : Fin n, ∀ w, fderiv ℝ (partialDeriv c u) x w =
      fderiv ℝ (fderiv ℝ u) x w (EuclideanSpace.single c 1) := by
    intro c w
    have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hux.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have : partialDeriv c u = fun y => fderiv ℝ u y (EuclideanSpace.single c 1) := rfl
    rw [this, fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  simp only [partialDeriv] at hd ⊢
  rw [hd, hd]
  exact (hux.isSymmSndFDerivAt (by simp)) _ _

/-- The operator norm of a real multilinear form on `ℝⁿ` is at most the sum of the absolute
values of its entries on the standard basis: `‖M‖ ≤ Σ_r |M(e_{r 0}, …, e_{r (m−1)})|`.
Reuse rationale: ambient finite-dimensional estimate; it turns entrywise (multi-index) control of
derivatives into control of `iteratedFDeriv` in operator norm. -/
theorem norm_le_sum_single {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖M‖ ≤ ∑ r : Fin m → Fin n, |M (fun t => EuclideanSpace.single (r t) 1)| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  have hv : (fun t => v t) = fun t => ∑ i, v t i • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    ext i
    simp [Pi.single_apply]
  have hcoord : ∀ (w : EuclideanSpace ℝ (Fin n)) i, |w i| ≤ ‖w‖ := fun w i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  calc ‖M v‖ = ‖M (fun t => ∑ i, v t i • EuclideanSpace.single i (1 : ℝ))‖ := by
        rw [← hv]
    _ = ‖∑ r : Fin m → Fin n, (∏ t, v t (r t)) • M (fun t => EuclideanSpace.single (r t) 1)‖ := by
        rw [M.map_sum]
        simp_rw [M.map_smul_univ]
    _ ≤ ∑ r : Fin m → Fin n, ‖(∏ t, v t (r t)) • M (fun t => EuclideanSpace.single (r t) 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin m → Fin n, (∏ t, ‖v t‖) * |M (fun t => EuclideanSpace.single (r t) 1)| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => hcoord _ _) (abs_nonneg _)
    _ = (∑ r : Fin m → Fin n, |M (fun t => EuclideanSpace.single (r t) 1)|) * ∏ t, ‖v t‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

open Filter Topology

end HolderSpace
end

section
open Set Filter Topology

namespace HolderSpace

variable {n : ℕ}

/-- [tbnode: ref:331fb60f952d9f3c152d3156] **Product rule for coordinate partials**: if `f, g`
are differentiable at `x`, then `∂ₖ(fg)(x) = ∂ₖf(x) g(x) + f(x) ∂ₖg(x)`.
Reference: `Elliptic.pd_mul` (`PDE/Basics/Laplace/PartialDerivativeCalculus.lean`), there for the
reference's `pd`, which is definitionally `partialDeriv`.
[uses: partialDeriv] -/
theorem partialDeriv_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (k : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y => f y * g y) x = partialDeriv k f x * g x + f x * partialDeriv k g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

end HolderSpace
end

end Library

/-! ### Multi-indices, the Leibniz formula and the norm algebra of `C^{k,γ}(Ū)` -/

namespace Library

section
open Finset

namespace MultiIndex

variable {n : ℕ}

/-- The finset of all multi-indices `α : Fin n → ℕ` of order `|α| = Σᵢ αᵢ ≤ k`.
Encoding: the union over `m ≤ k` of Mathlib's `Finset.Nat.antidiagonalTuple n m` (`|α| = m`), the
index set of the Library's `HolderSpace.ckHolderNorm`; membership is `mem_ofOrderLE`.
Reference: `MultiIndex.ofOrderLE` (`PDE/Background/CalculusMeasureTheory/MultiIndexEnumeration.lean`). -/
def ofOrderLE (n k : ℕ) : Finset (Fin n → ℕ) :=
  (range (k + 1)).biUnion fun m => Finset.Nat.antidiagonalTuple n m

/-- `α ∈ ofOrderLE n k ↔ |α| ≤ k`. -/
theorem mem_ofOrderLE {k : ℕ} {α : Fin n → ℕ} : α ∈ ofOrderLE n k ↔ ∑ i, α i ≤ k := by
  simp only [ofOrderLE, mem_biUnion, mem_range, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨∑ i, α i, by omega, rfl⟩

/-- The ordered tuple of coordinate directions of `Dᵅ`, `toTuple α : Fin |α| → Fin n`: the
entries of the Library's direction list `HolderSpace.dirList α` (`αᵢ` copies of each `i`).
Encoding: this is the bridge from multi-indices to the ordered-tuple derivatives
`s : Fin m → Fin n` of the Sobolev library (`IsWeakMultiDerivU`, `WkpU.weakDeriv`); since weak and
classical derivatives along a tuple do not depend on the order of its entries, any fixed
enumeration works, and `dirList` is the one through which `HolderSpace.multiDeriv` is computed. -/
def toTuple (α : Fin n → ℕ) : Fin (∑ i, α i) → Fin n :=
  fun j => (HolderSpace.dirList α).get (Fin.cast (HolderSpace.length_dirList α).symm j)

/-- The multi-index binomial coefficient `C(α, β) = ∏ᵢ C(αᵢ, βᵢ)` (`= α!/(β!(α−β)!)` for `β ≤ α`,
`0` otherwise).
Reference: `MultiIndex.multiChoose` (`PDE/Background/CalculusMeasureTheory/MultiIndexLeibniz.lean`). -/
def multiChoose (α β : Fin n → ℕ) : ℕ := ∏ i, (α i).choose (β i)

end MultiIndex
end

section
open ENNReal

namespace HolderSpace

section NormAlgebra

variable {X : Type*} [MetricSpace X] {A : Set X} {γ : ℝ} {u v : X → ℝ}

end NormAlgebra

section Leibniz
open scoped ContDiff

variable {n : ℕ}

end Leibniz

section CkHolder

variable {n k : ℕ} {γ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}

end CkHolder

end HolderSpace
end

section
open ENNReal Set

namespace HolderSpace

section NormAlgebra

variable {X : Type*} [MetricSpace X] {A : Set X} {γ : ℝ} {u v : X → ℝ}

end NormAlgebra

section CkNorm

variable {n : ℕ}

/-- **`D⁰u = u`** for the zero multi-index.
Basic fact of `multiDeriv`: it identifies the `|α| = 0` term `sup_U |u|` of `ckNorm` and
`ckHolderNorm`.
[uses: Library.HolderSpace.multiDeriv] -/
theorem multiDeriv_zero_eq (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiDeriv (0 : Fin n → ℕ) u = u := by
  unfold multiDeriv
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih => simp

end CkNorm

end HolderSpace

/-! ### Chain quasiconvexity and Hölder interpolation -/

section Chain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

end Chain

namespace HolderSpace

section ChainMVT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X}

end ChainMVT


variable {n : ℕ}

end HolderSpace

end

end Library

namespace Library

/-! ### Interpolation of Hölder seminorms; Hölder representatives; lower Hölder norms of
uniform limits; globalization of local Hölder bounds -/

section
open MeasureTheory
open scoped ENNReal NNReal

namespace HolderSpace

variable {X : Type*} [MetricSpace X]

end HolderSpace

end

end Library

open Set

namespace Library

namespace HolderSpace

end HolderSpace

end Library

namespace Library

/-! Multi-index combinatorics and the calculus of `Dᵅ` on open sets: stars and bars,
multinomial coefficients, linearity and product rule of `∂ᵢ`, `D^{α+eᵢ} = ∂ᵢ Dᵅ`, regularity of
`Dᵅu`. -/

section
open Finset
open scoped Nat

namespace MultiIndex

variable {n : ℕ}

end MultiIndex

end

section
open scoped ContDiff

namespace HolderSpace

variable {n : ℕ}

/-- [tbnode: ref:53f0e047bda76eb848289f8c] **`∂ᵢ` is additive over finite sums**: if every
`g β` (`β ∈ s`) is differentiable at `x`, then `∂ᵢ(Σ_{β∈s} g β)(x) = Σ_{β∈s} ∂ᵢ(g β)(x)`.
Reference: `MultiIndex.pd_finset_sum`
(`PDE/Background/CalculusMeasureTheory/MultiIndexLeibniz.lean`).
[uses: Library.HolderSpace.partialDeriv] -/
theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ β ∈ s, DifferentiableAt ℝ (g β) x) (i : Fin n) :
    partialDeriv i (fun y => ∑ β ∈ s, g β y) x = ∑ β ∈ s, partialDeriv i (g β) x := by
  unfold partialDeriv
  rw [fderiv_fun_sum hg, _root_.sum_apply]

/-- [tbnode: ref:1e58cd9dbdf19cd5f5ddaa40] **Product rule for `∂ᵢ` with a constant factor**: if
`f, g` are differentiable at `x` and `c ∈ ℝ`, then
`∂ᵢ(c f g)(x) = c ∂ᵢf(x) g(x) + c f(x) ∂ᵢg(x)`.
Reference: `MultiIndex.pd_const_mul_mul`
(`PDE/Background/CalculusMeasureTheory/MultiIndexLeibniz.lean`).
[uses: Library.HolderSpace.partialDeriv_mul] -/
theorem partialDeriv_const_mul_mul (c : ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin n) :
    partialDeriv i (fun y => c * f y * g y) x =
      c * partialDeriv i f x * g x + c * f x * partialDeriv i g x := by
  have hcf : DifferentiableAt ℝ (fun y => c * f y) x := hf.const_mul c
  have h := partialDeriv_mul i hcf hg
  have hc : partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
    unfold partialDeriv
    rw [fderiv_const_mul hf c]
    simp
  rw [h, hc]

end HolderSpace

end

end Library

namespace Library

section
open ENNReal Filter Topology

namespace HolderSpace

variable {X : Type*} [MetricSpace X]

end HolderSpace

end

end Library

namespace Library

section
open Set Filter Topology

end

end Library

/-! ### Interpolation between `C^{0,β}` and `C^{0,1}`; oscillation as `ediam`

The exponent algebra of `θ = (1−γ)/(1−β)` for `β < γ ≤ 1`, two elementary `ℝ≥0∞` inequalities
(in `Library.Inequalities`, here because L164 `LpInequalities` imports this file), the seminorm and
sum-norm interpolation between `C^{0,β}` and the Lipschitz seminorm, and oscillation facts with
`osc_S u = Metric.ediam (u '' S)` (the L49 encoding: `⊤` exactly when `u` is unbounded on `S`).
Adapted from the reference snapshot `PDE/FunctionSpaces/HolderSpace/HolderMaxNormInterpolation.lean`,
`HolderSeminorm.lean`, `HolderFromOscillationDecay.lean` and
`PDE/Background/CalculusMeasureTheory/Oscillation.lean`.
-/

namespace Library

section
open ENNReal Set Metric

namespace Inequalities

/-- [tbnode: ref:fd366f016a213bba80ba8190] **Geometric-mean bound in `ℝ≥0∞`**: if `a ≤ b` and
`a ≤ c`, then `a ≤ b^θ c^{1−θ}` for `0 ≤ θ ≤ 1`.
Reference: `HolderSpace.le_rpow_mul_rpow_of_le`
(`PDE/FunctionSpaces/HolderSpace/HolderMaxNormInterpolation.lean`, lines 104–110).
[uses: ] -/
theorem le_rpow_mul_rpow_of_le {a b c : ℝ≥0∞} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hab : a ≤ b)
    (hac : a ≤ c) : a ≤ b ^ θ * c ^ (1 - θ) := by
  have ha : a = a ^ θ * a ^ (1 - θ) := by
    rw [← ENNReal.rpow_add_of_nonneg θ (1 - θ) hθ0 (by linarith), add_sub_cancel, ENNReal.rpow_one]
  calc a = a ^ θ * a ^ (1 - θ) := ha
    _ ≤ b ^ θ * c ^ (1 - θ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hab hθ0) (ENNReal.rpow_le_rpow hac (by linarith))

end Inequalities

namespace HolderSpace

section Interpolation

variable {X : Type*} [MetricSpace X]

end Interpolation

/-! #### Oscillation `osc_S u = ediam (u '' S)` and oscillation decay -/

end HolderSpace

end

end Library

namespace Library

open Set Metric
open scoped ENNReal NNReal

namespace HolderSpace

end HolderSpace

end Library

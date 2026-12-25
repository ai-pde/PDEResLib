import PDE.Basics.Laplace.PartialDerivativeCalculus
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-!
# The null Lagrangian `L(P) = tr(P²) − (tr P)²`

For a Lagrangian `L = L(P)` depending only on the gradient matrix `P = Du ∈ 𝕄ⁿˣⁿ` of a map
`u : U ⊆ ℝⁿ → ℝⁿ` (`P_{k i} = p^k_i = ∂_i u^k`), the Euler–Lagrange system of
`I[w] = ∫_U L(Dw) dx` reads

  `−Σ_i ∂_i [ L_{p^k_i}(Du) ] = 0`   (`k = 1, …, n`),

where `L_{p^k_i}(P) = ∂L/∂p^k_i (P)` is the derivative of `L` in the direction of the `(k, i)`
matrix entry (`NullLagrangian.partialP`). Following Evans §8.1.4, `L` is a **null Lagrangian**
(`NullLagrangian.IsNullLagrangian`) if this system is satisfied identically by every smooth map
`u : U → ℝⁿ` on every open `U`.

This file shows that `L(P) = tr(P²) − (tr P)²` (Evans, Ch. 8, Problem 7) is a null Lagrangian:
`L_{p^k_i}(P) = 2 P_{i k} − 2 δ_{k i} tr P` (`partialP_traceLagrangian`), so the `k`-th
Euler–Lagrange expression is `−2 Σ_i ∂_i ∂_k u^i + 2 ∂_k Σ_i ∂_i u^i`, which vanishes by the symmetry
of mixed partial derivatives (`traceLagrangian_isNullLagrangian`).
-/

open Matrix
open scoped ContDiff

namespace NullLagrangian

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "𝕄" => Matrix (Fin n) (Fin n) ℝ

/-- The gradient matrix `Du(x)`, `(Du)_{k i} = ∂_i u^k (x)`. -/
noncomputable def jacobian (u : E → E) (x : E) : 𝕄 :=
  Matrix.of fun k i => Elliptic.pd i (fun y => u y k) x

/-- `∂L/∂p^k_i (P)`: the derivative of `L` at `P` in the direction of the `(k, i)` entry. -/
noncomputable def partialP (L : 𝕄 → ℝ) (k i : Fin n) (P : 𝕄) : ℝ :=
  deriv (fun t : ℝ => L (P + t • Matrix.single k i 1)) 0

/-- The `k`-th **Euler–Lagrange expression** of `I[w] = ∫ L(Dw) dx` along `u`:
`−Σ_i ∂_i [L_{p^k_i}(Du)] (x)`. -/
noncomputable def eulerLagrange (L : 𝕄 → ℝ) (u : E → E) (k : Fin n) (x : E) : ℝ :=
  -∑ i, Elliptic.pd i (fun y => partialP L k i (jacobian u y)) x

/-- **Null Lagrangian** (Evans §8.1.4): the Euler–Lagrange system `EL_k[u] = 0` (`k = 1..n`) holds
for every smooth `u : U → ℝⁿ` on every open set `U`. -/
def IsNullLagrangian (L : 𝕄 → ℝ) : Prop :=
  ∀ U : Set E, IsOpen U → ∀ u : E → E, ContDiffOn ℝ ∞ u U →
    ∀ x ∈ U, ∀ k : Fin n, eulerLagrange L u k x = 0

/-- `L(P) = tr(P²) − (tr P)²`. -/
noncomputable def traceLagrangian (P : 𝕄) : ℝ := trace (P * P) - (trace P) ^ 2

/-- `L(P + tQ) = L(P) + t (tr(PQ) + tr(QP) − 2 tr P tr Q) + t² L(Q)`. -/
theorem traceLagrangian_add_smul (P Q : 𝕄) (t : ℝ) :
    traceLagrangian (P + t • Q) =
      traceLagrangian P + t * (trace (P * Q) + trace (Q * P) - 2 * trace P * trace Q) +
        t ^ 2 * traceLagrangian Q := by
  simp only [traceLagrangian, add_mul, mul_add, trace_add, trace_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_eq_mul]
  ring

/-- `∂L/∂p^k_i` as a genuine derivative: `t ↦ L(P + t E_{k i})` has derivative
`2 P_{i k} − 2 δ_{k i} tr P` at `t = 0`, for `L(P) = tr(P²) − (tr P)²`. -/
theorem hasDerivAt_traceLagrangian_single (k i : Fin n) (P : 𝕄) :
    HasDerivAt (fun t : ℝ => traceLagrangian (P + t • single k i 1))
      (2 * P i k - if k = i then 2 * trace P else 0) 0 := by
  classical
  set b : ℝ := trace (P * single k i 1) + trace (single k i 1 * P) -
    2 * trace P * trace (single k i (1 : ℝ)) with hb
  have hfun : (fun t : ℝ => traceLagrangian (P + t • single k i 1)) =
      fun t => traceLagrangian P + b * t + traceLagrangian (single k i 1) * t ^ 2 := by
    funext t
    rw [traceLagrangian_add_smul]
    ring
  have hd : HasDerivAt (fun t : ℝ => traceLagrangian P + b * t +
      traceLagrangian (single k i 1) * t ^ 2)
      (0 + b * 1 + traceLagrangian (single k i 1) * (2 * (0 : ℝ) ^ 1)) 0 :=
    ((hasDerivAt_const _ _).add ((hasDerivAt_id 0).const_mul b)).add
      ((hasDerivAt_pow 2 0).const_mul _)
  rw [hfun]
  convert hd using 1
  rw [hb, trace_mul_single, trace_single_mul]
  by_cases hki : k = i
  · subst hki
    rw [trace_single_eq_same]
    simp
    ring
  · rw [trace_single_eq_of_ne k i (1 : ℝ) hki]
    simp [hki]
    ring

/-- `∂L/∂p^k_i (P) = 2 P_{i k} − 2 δ_{k i} tr P` for `L(P) = tr(P²) − (tr P)²`. -/
theorem partialP_traceLagrangian (k i : Fin n) (P : 𝕄) :
    partialP traceLagrangian k i P = 2 * P i k - if k = i then 2 * trace P else 0 :=
  (hasDerivAt_traceLagrangian_single k i P).deriv

/-- If `Lp k i P` is the (genuine) derivative of `t ↦ L(P + t E_{k i})` at `0`, then it is
`partialP L k i P`. -/
theorem partialP_eq_of_hasDerivAt {L : 𝕄 → ℝ} {Lp : Fin n → Fin n → 𝕄 → ℝ}
    (h : ∀ (P : 𝕄) (k i : Fin n), HasDerivAt (fun t : ℝ => L (P + t • single k i 1)) (Lp k i P) 0)
    (k i : Fin n) (P : 𝕄) : partialP L k i P = Lp k i P :=
  (h P k i).deriv

/-- The Euler–Lagrange expression written with any genuine partial derivatives `Lp` of `L`:
`−Σ_i ∂_i [Lp k i (Du)] (x) = EL_k[u](x)`. -/
theorem eulerLagrange_eq_of_hasDerivAt {L : 𝕄 → ℝ} {Lp : Fin n → Fin n → 𝕄 → ℝ}
    (h : ∀ (P : 𝕄) (k i : Fin n), HasDerivAt (fun t : ℝ => L (P + t • single k i 1)) (Lp k i P) 0)
    (u : E → E) (k : Fin n) (x : E) :
    -∑ i, Elliptic.pd i (fun y => Lp k i (jacobian u y)) x = eulerLagrange L u k x := by
  unfold eulerLagrange
  simp only [partialP_eq_of_hasDerivAt h]

/-- The `k`-th Euler–Lagrange expression of `tr(P²) − (tr P)²` along `u`, written out:
`−Σ_i ∂_i [2 ∂_k u^i − 2 δ_{k i} Σ_j ∂_j u^j]`. -/
theorem eulerLagrange_traceLagrangian (u : E → E) (k : Fin n) (x : E) :
    eulerLagrange traceLagrangian u k x =
      -∑ i, Elliptic.pd i (fun y => 2 * Elliptic.pd k (fun z => u z i) y -
        if k = i then 2 * ∑ j, Elliptic.pd j (fun z => u z j) y else 0) x := by
  unfold eulerLagrange
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext y
  rw [partialP_traceLagrangian]
  simp only [jacobian, trace, diag, Matrix.of_apply]

/-- `∂ᵢ` of a finite sum of differentiable functions. -/
theorem pd_sum {ι : Type*} (s : Finset ι) (i : Fin n) (g : ι → E → ℝ) {x : E}
    (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) x) :
    Elliptic.pd i (fun y => ∑ j ∈ s, g j y) x = ∑ j ∈ s, Elliptic.pd i (g j) x := by
  have h : Elliptic.pd i (fun y => ∑ j ∈ s, g j y) x =
      fderiv ℝ (fun y => ∑ j ∈ s, g j y) x (EuclideanSpace.single i 1) := rfl
  rw [h, fderiv_fun_sum hg, _root_.sum_apply]
  rfl

/-- The components `u^i` of a `C^k` map `u : U → ℝⁿ` are `C^k` on `U`. -/
theorem contDiffOn_component {U : Set E} {u : E → E} {m : WithTop ℕ∞} (hu : ContDiffOn ℝ m u U)
    (i : Fin n) : ContDiffOn ℝ m (fun z => u z i) U :=
  (contDiffOn_euclidean.mp hu) i

section regularity

variable {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
include hU

/-- For a `C²` map `u` on an open set `U`, every first partial `∂_j u^i` is differentiable at
the points of `U`. -/
theorem differentiableAt_pd_component (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U) (i j : Fin n) :
    DifferentiableAt ℝ (Elliptic.pd j (fun z => u z i)) x :=
  Elliptic.differentiableAt_pd_of_contDiffOn (n := 0) hU (contDiffOn_component hu i) hx j

/-- For a `C²` map `u` on an open set `U`, `div u = Σ_j ∂_j u^j` is differentiable at the points
of `U`. -/
theorem differentiableAt_div (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => ∑ j, Elliptic.pd j (fun z => u z j) y) x :=
  DifferentiableAt.fun_sum fun j _ => differentiableAt_pd_component hU hu hx j j

/-- The integrands `y ↦ L_{p^k_i}(Du(y))` of the Euler–Lagrange expression of
`tr(P²) − (tr P)²` are differentiable at the points of `U` for `u ∈ C²(U; ℝⁿ)`. -/
theorem differentiableAt_partialP_traceLagrangian_jacobian (hu : ContDiffOn ℝ 2 u U) {x : E}
    (hx : x ∈ U) (k i : Fin n) :
    DifferentiableAt ℝ (fun y => partialP traceLagrangian k i (jacobian u y)) x := by
  simp only [partialP_traceLagrangian, jacobian, Matrix.of_apply, trace, diag]
  by_cases hki : k = i
  · simp only [hki, if_true]
    exact ((differentiableAt_pd_component hU hu hx i i).const_mul 2).sub
      ((differentiableAt_div hU hu hx).const_mul 2)
  · simp only [hki, if_false]
    exact ((differentiableAt_pd_component hU hu hx i k).const_mul 2).sub (differentiableAt_const 0)

/-- The `k`-th Euler–Lagrange expression of `tr(P²) − (tr P)²` along `u ∈ C²(U; ℝⁿ)`, at points
of `U`: `EL_k[u] = −2 Σ_i ∂_i ∂_k u^i + 2 ∂_k (div u)`. -/
theorem eulerLagrange_traceLagrangian_eq (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U)
    (k : Fin n) :
    eulerLagrange traceLagrangian u k x =
      -2 * ∑ i, Elliptic.pd i (Elliptic.pd k (fun z => u z i)) x +
        2 * Elliptic.pd k (fun y => ∑ j, Elliptic.pd j (fun z => u z j) y) x := by
  rw [eulerLagrange_traceLagrangian]
  have hdiff := differentiableAt_pd_component hU hu hx
  have hdiv := differentiableAt_div hU hu hx
  have hterm : ∀ i, Elliptic.pd i (fun y => 2 * Elliptic.pd k (fun z => u z i) y -
      if k = i then 2 * ∑ j, Elliptic.pd j (fun z => u z j) y else 0) x =
      2 * Elliptic.pd i (Elliptic.pd k (fun z => u z i)) x -
        if k = i then 2 * Elliptic.pd i (fun y => ∑ j, Elliptic.pd j (fun z => u z j) y) x
        else 0 := by
    intro i
    by_cases hki : k = i
    · subst hki
      simp only [if_true]
      rw [Elliptic.pd_sub _ ((hdiff _ _).const_mul 2) (hdiv.const_mul 2),
        Elliptic.pd_const_mul _ _ (hdiff _ _), Elliptic.pd_const_mul _ _ hdiv]
    · simp only [hki, if_false, sub_zero]
      rw [Elliptic.pd_const_mul _ _ (hdiff i k)]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  ring

/-- `EL_k[u](x) = 0` for `u ∈ C²(U; ℝⁿ)` and `x ∈ U`: `−2 Σ_i ∂_i ∂_k u^i + 2 ∂_k Σ_i ∂_i u^i = 0`
by the symmetry of mixed partials. -/
theorem eulerLagrange_traceLagrangian_eq_zero (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U)
    (k : Fin n) : eulerLagrange traceLagrangian u k x = 0 := by
  rw [eulerLagrange_traceLagrangian_eq hU hu hx k,
    pd_sum Finset.univ k _ fun j _ => differentiableAt_pd_component hU hu hx j j]
  have hsymm : ∀ i, Elliptic.pd i (Elliptic.pd k (fun z => u z i)) x =
      Elliptic.pd k (Elliptic.pd i (fun z => u z i)) x := fun i =>
    Elliptic.pd_comm_on hU (contDiffOn_component hu i) hx i k
  simp only [hsymm]
  ring

end regularity

/-- **`tr(P²) − (tr P)²` is a null Lagrangian.** -/
theorem traceLagrangian_isNullLagrangian : IsNullLagrangian (traceLagrangian (n := n)) :=
  fun _U hU _u hu _x hx k =>
    eulerLagrange_traceLagrangian_eq_zero hU (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hx k

end NullLagrangian

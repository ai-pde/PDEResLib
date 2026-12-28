import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.MvPolynomial.Degrees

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

/-- **Taylor's formula with vanishing remainder** in one variable: if `g` is smooth and
`g^{(k+1)} ≡ 0`, then `g(1) = Σ_{j ≤ k} g^{(j)}(0) / j!`. -/
theorem eq_sum_iteratedDeriv_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (hk : ∀ t, iteratedDeriv (k + 1) g t = 0) :
    g 1 = ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) * iteratedDeriv j g 0 := by
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  have hs : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hud : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
    rw [hs]
    exact uniqueDiffOn_Icc zero_lt_one
  have hsub : uIoo (0 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIoo_of_le zero_le_one, hs]
    exact Ioo_subset_Icc_self
  have hgk : ContDiffOn ℝ k g (uIcc 0 1) := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hiter : ∀ n : ℕ, ∀ x ∈ uIcc (0 : ℝ) 1,
      iteratedDerivWithin n g (uIcc 0 1) x = iteratedDeriv n g x := fun n x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (n := n)) hx
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k g (uIcc 0 1)) (uIoo 0 1) := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := hsub hx
    have hd : DifferentiableAt ℝ (iteratedDeriv k g) x :=
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable_iteratedDeriv' k x
    exact hd.differentiableWithinAt.congr (fun y hy ↦ hiter k y (hsub hy))
      (hiter k x hx')
  obtain ⟨x', hx', htaylor⟩ := taylor_mean_remainder_lagrange hne hgk hdiff
  rw [hiter (k + 1) x' (hsub hx'), hk x', zero_mul, zero_div, sub_eq_zero] at htaylor
  rw [htaylor, taylor_within_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hiter j 0 left_mem_uIcc, sub_zero, one_pow, mul_one, smul_eq_mul]

/-! ### Taylor's formula along rays -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ray `t ↦ t • x` as a continuous linear map `ℝ →L[ℝ] E`. -/
noncomputable def ray (x : E) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x

/-- `ray x t` equals `t • x`. -/
@[simp] lemma ray_apply (x : E) (t : ℝ) : ray x t = t • x := by
  simp [ray]

/-- `d^j/dt^j u(t • x) = D^j u(t • x)[x, …, x]` for smooth `u`. -/
theorem iteratedDeriv_comp_ray {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ u (s • x)) t = iteratedFDeriv ℝ j u (t • x) (fun _ ↦ x) := by
  have h : (fun s : ℝ ↦ u (s • x)) = u ∘ (ray x) := by
    ext s
    simp
  rw [h, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right (ray x) hu t (WithTop.coe_le_coe.mpr le_top)]
  simp

/-- **Taylor's formula with vanishing remainder**: if `u` is smooth and `D^{k+1} u ≡ 0`, then
`u(x) = Σ_{j ≤ k} (1/j!) D^j u(0)[x, …, x]`. -/
theorem eq_sum_iteratedFDeriv_of_eq_zero {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {k : ℕ}
    (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0) (x : E) :
    u x = ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹) * iteratedFDeriv ℝ j u 0 (fun _ ↦ x) := by
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ u (s • x)) := hu.comp (contDiff_id.smul contDiff_const)
  have hgk : ∀ t, iteratedDeriv (k + 1) (fun s : ℝ ↦ u (s • x)) t = 0 := by
    intro t
    rw [iteratedDeriv_comp_ray hu x, hk]
    rfl
  have h := eq_sum_iteratedDeriv_of_iteratedDeriv_eq_zero hg hgk
  simp only [one_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_comp_ray hu x, zero_smul]

/-! ### Multilinear forms on the diagonal are polynomials -/

variable {ι : Type*} [Fintype ι]

/-- The polynomial `Σ_{r : Fin j → ι} T(b_{r 0}, …, b_{r (j-1)}) · X_{r 0} ⋯ X_{r (j-1)}` associated
with a continuous multilinear form `T` and a family `b : ι → E`. -/
noncomputable def multilinearPoly {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ)
    (b : ι → E) : MvPolynomial ι ℝ :=
  ∑ r : Fin j → ι, MvPolynomial.C (T (fun l ↦ b (r l))) * ∏ l, MvPolynomial.X (r l)

/-- `multilinearPoly T b` has total degree at most `j`. -/
theorem totalDegree_multilinearPoly_le {j : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ) (b : ι → E) :
    (multilinearPoly T b).totalDegree ≤ j := by
  unfold multilinearPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

/-- `eval c (multilinearPoly T b) = T(Σᵢ cᵢ bᵢ, …, Σᵢ cᵢ bᵢ)`. -/
theorem eval_multilinearPoly {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) ℝ)
    (b : ι → E) (c : ι → ℝ) :
    MvPolynomial.eval c (multilinearPoly T b) = T (fun _ ↦ ∑ i, c i • b i) := by
  unfold multilinearPoly
  rw [map_sum, ContinuousMultilinearMap.map_sum (f := T) (g := fun _ i ↦ c i • b i)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod, ContinuousMultilinearMap.map_smul_univ]
  simp [MvPolynomial.eval_X, smul_eq_mul, mul_comm]

/-- **A smooth function with `D^{k+1} u ≡ 0` is a polynomial of degree at most `k`**, in the
coordinates of any basis `b` of `E`. -/
theorem exists_mvPolynomial_of_iteratedFDeriv_eq_zero (b : Module.Basis ι ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) {k : ℕ} (hk : ∀ x, iteratedFDeriv ℝ (k + 1) u x = 0) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧
      ∀ x, u x = MvPolynomial.eval (fun i ↦ b.repr x i) p := by
  refine ⟨∑ j ∈ Finset.range (k + 1),
    MvPolynomial.C ((j.factorial : ℝ)⁻¹) * multilinearPoly (iteratedFDeriv ℝ j u 0) b, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_multilinearPoly_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro x
    rw [eq_sum_iteratedFDeriv_of_eq_zero hu hk x, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, eval_multilinearPoly]
    congr 2
    ext l
    exact (b.sum_repr x).symm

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
      ∀ x, u x = MvPolynomial.eval (fun i ↦ ⟪b i, x⟫) p := by
  obtain ⟨p, hp, hpx⟩ := exists_mvPolynomial_of_iteratedFDeriv_eq_zero b.toBasis hu hk
  refine ⟨p, hp, fun x ↦ ?_⟩
  rw [hpx x]
  have h : (fun i ↦ b.toBasis.repr x i) = fun i ↦ ⟪b i, x⟫ := funext fun i ↦ by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [h]

end TaylorPolynomial

import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Calculus of the Laplacian

For Mathlib's Laplacian `Δ` on a finite-dimensional real inner product space `E`.

## Main results

* `PDEResLib.Laplace.laplacian_eq_sum_fderiv2`: `Δu(x) = Σᵢ D²u(x)[bᵢ, bᵢ]` for any orthonormal
  basis `b` (unconditionally; Mathlib's `laplacian_eq_iteratedFDeriv_orthonormalBasis` in `fderiv`
  form);
* `PDEResLib.Laplace.laplacian_eq_zero_of_notMem_tsupport`,
  `PDEResLib.Laplace.laplacian_finset_sum`, `ContDiff.continuous_laplacian`,
  `ContDiffOn.continuousOn_laplacian`: vanishing off the support, additivity over finite sums of
  functions `C²` at the point, continuity of `Δu` for `u ∈ C²`;
* symmetry of the third derivative `D³u(x)[a,b,c]` for `u` `C³` at `x` (`fderiv3_swap12`,
  `fderiv3_swap23`, `fderiv3_cycle`), from Mathlib's `ContDiffAt.isSymmSndFDerivAt`;
* `PDEResLib.Laplace.laplacian_fderiv_apply`: the Laplacian commutes with directional derivatives,
  `Δ(∂ᵥu)(x) = ∂ᵥ(Δu)(x)` for `u` `C³` at `x`;
* `PDEResLib.Laplace.laplacian_inner_gradient`: the Euler (scaling) operator identity
  `Δ(x·∇u) = 2Δu + x·∇(Δu)` for `u` `C³` at `x`;
* **product rule**: `PDEResLib.Laplace.sum_fderiv_mul_eq_inner_gradient`, the basis expansion
  `Σᵢ Df(x)[bᵢ] Dg(x)[bᵢ] = ⟪∇f(x), ∇g(x)⟫` for any orthonormal basis `b`, and
  `PDEResLib.Laplace.laplacian_mul`: `Δ(fg)(x) = f(x) Δg(x) + 2 ⟪∇f(x), ∇g(x)⟫ + g(x) Δf(x)` for
  `f`, `g` `C²` at `x`;
* **chain rule**: `PDEResLib.Laplace.laplacian_comp`:
  `Δ(φ ∘ u)(x) = φ''(u x) ‖∇u(x)‖² + φ'(u x) Δu(x)` for `φ : ℝ → ℝ` `C²` at `u x` and `u` `C²` at
  `x`; in particular `PDEResLib.Laplace.laplacian_comp_nonneg_of_convexOn`: if `u` is harmonic at
  `x` and `φ` is convex and `C²`, then `Δ(φ ∘ u)(x) ≥ 0`.
-/

namespace PDEResLib.Laplace

section DerivativeCommute

open InnerProductSpace Filter Topology
open scoped ContDiff RealInnerProductSpace Laplacian

section Basis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Basis expansion of the Laplacian** (unconditional): `Δu(x) = Σᵢ D²u(x)[bᵢ, bᵢ]` for any
orthonormal basis `b`. -/
theorem laplacian_eq_sum_fderiv2 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u : E → F) (x : E) :
    Δ u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- The Laplacian vanishes off the (closed) support. -/
theorem laplacian_eq_zero_of_notMem_tsupport {u : E → F} {x : E} (hx : x ∉ tsupport u) :
    Δ u x = 0 := by
  rw [laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E)]
  have h2 : fderiv ℝ (fderiv ℝ u) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  simp [h2]

/-- The Laplacian is additive over finite sums of functions `C²` at the point. -/
theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → E → F) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (∑ i ∈ s, f i) x = ∑ i ∈ s, Δ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congrFun (laplacian_const (E := E) (c := (0 : F))) x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ 2 (∑ i ∈ s, f i) x := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1.laplacian_add h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The Laplacian of a `C²` function is continuous. -/
theorem _root_.ContDiff.continuous_laplacian {u : E → F} (hu : ContDiff ℝ 2 u) :
    Continuous (Δ u) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).continuous.comp
    (hu.continuous_iteratedFDeriv le_rfl)

/-- The Laplacian of a function `C²` on an open set is continuous there. -/
theorem _root_.ContDiffOn.continuousOn_laplacian {u : E → F} {O : Set E} (hO : IsOpen O)
    (hu : ContDiffOn ℝ 2 u O) : ContinuousOn (Δ u) O := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u]
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
    ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).continuous.comp_continuousOn
    ((hu.continuousOn_iteratedFDerivWithin le_rfl hO.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen 2 hO).symm)

end Basis

section Linear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The gradient of the linear function `⟪ξ, ·⟫` is `ξ`. -/
theorem gradient_inner_left (ξ x : V) : gradient (fun y : V => ⟪ξ, y⟫) x = ξ := by
  have h : HasFDerivAt (fun y : V => ⟪ξ, y⟫) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
  have hξ : innerSL ℝ ξ = toDual ℝ V ξ := by
    ext y
    simp [toDual_apply_apply]
  show (toDual ℝ V).symm (fderiv ℝ (fun y : V => ⟪ξ, y⟫) x) = ξ
  rw [h.fderiv, hξ, LinearIsometryEquiv.symm_apply_apply]

end Linear

section Symmetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of `y ↦ G y b` for a `CLM`-valued `G` differentiable at `x`. -/
theorem fderiv_apply_const {F' W : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F → F' →L[ℝ] W} {x : F} (hG : DifferentiableAt ℝ G x) (a : F) (b : F') :
    fderiv ℝ (fun y => G y b) x a = fderiv ℝ G x a b := by
  have h := fderiv_clm_apply (c := G) (u := fun _ => b) hG (differentiableAt_const b)
  rw [h]
  simp

/-- Symmetry of the third derivative in the last two slots. -/
theorem fderiv3_swap23 {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) (a b c : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h2' : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ f) y b) x :=
    h2.clm_apply (differentiableAt_const b)
  have h2'' : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ f) y c) x :=
    h2.clm_apply (differentiableAt_const c)
  have hev : (fun y => fderiv ℝ (fderiv ℝ f) y b c) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ f) y c b) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact (hy.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)).eq b c
  have e1 : fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y b c) x a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c := by
    rw [fderiv_apply_const h2', fderiv_apply_const h2]
  have e2 : fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y c b) x a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
    rw [fderiv_apply_const h2'', fderiv_apply_const h2]
  rw [← e1, ← e2, hev.fderiv_eq]

/-- Second derivative of `y ↦ Df(y)[c]`: `D²(Df[c])(x)[a][b] = D³f(x)[a][b][c]` for `f` `C³` at
`x`. -/
theorem fderiv2_fderiv_apply {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) (a b c : F) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ f y c)) x a b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c := by
  set g : F → ℝ := fun y => fderiv ℝ f y c with hg_def
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hg : ContDiffAt ℝ 2 g x := hf1.clm_apply contDiffAt_const
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : (fun y => fderiv ℝ g y b) =ᶠ[𝓝 x] fun y => fderiv ℝ (fderiv ℝ f) y b c := by
    filter_upwards [hf1.eventually (by simp)] with y hy
    have hy' : DifferentiableAt ℝ (fderiv ℝ f) y := hy.differentiableAt (by norm_num)
    rw [hg_def, fderiv_clm_apply hy' (differentiableAt_const c)]
    simp
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [← fderiv_apply_const hDg_diff a b, hDg.fderiv_eq,
    fderiv_apply_const (h2.clm_apply (differentiableAt_const b)), fderiv_apply_const h2]

/-- Symmetry of the third derivative in the first two slots. -/
theorem fderiv3_swap12 {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) (a b c : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b a c := by
  have hg : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y c) x :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  rw [← fderiv2_fderiv_apply hf a b c, ← fderiv2_fderiv_apply hf b a c]
  exact (hg.isSymmSndFDerivAt (by simp)).eq a b

/-- Full symmetry: `D³f(x)[a][b][c] = D³f(x)[c][a][b]` (cyclic shift). -/
theorem fderiv3_cycle {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) (a b c : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x c a b := by
  rw [fderiv3_swap23 hf a b c, fderiv3_swap12 hf a c b]

end Symmetric

section Commute

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Σᵢ D³u(x)[bᵢ][bᵢ][v] = D(Δu)(x)[v]` for `u` `C³` at `x` and any orthonormal basis `b`. -/
theorem sum_fderiv3_eq_fderiv_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) (v : E) :
    ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (b i) (b i) v = fderiv ℝ (Δ u) x v := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hlap : Δ u = fun y => ∑ i, fderiv ℝ (fderiv ℝ u) y (b i) (b i) :=
    funext fun y => laplacian_eq_sum_fderiv2 b u y
  have hA : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (b i) (b i)) x :=
    fun i => (h2.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hA i).hasFDerivAt)
  rw [hlap, hsum.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_apply_const (h2.clm_apply (differentiableAt_const _)), fderiv_apply_const h2]
  exact fderiv3_cycle hu _ _ _

/-- **The Laplacian commutes with directional derivatives**: for `u` `C³` at `x` and any
direction `v`, `Δ(∂ᵥu)(x) = ∂ᵥ(Δu)(x)`. -/
theorem laplacian_fderiv_apply {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) (v : E) :
    Δ (fun y => fderiv ℝ u y v) x = fderiv ℝ (Δ u) x v := by
  rw [laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E),
    ← sum_fderiv3_eq_fderiv_laplacian (stdOrthonormalBasis ℝ E) hu v]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fderiv2_fderiv_apply hu _ _ v

/-- **Euler operator identity**: for `u` `C³` at `x`, `Δ(x·∇u)(x) = 2Δu(x) + x·∇(Δu)(x)`. -/
theorem laplacian_inner_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) :
    Δ (fun y => ⟪y, gradient u y⟫) x = 2 * Δ u x + ⟪x, gradient (Δ u) x⟫ := by
  have hinner : ∀ (f : E → ℝ) (y : E), ⟪y, gradient f y⟫ = fderiv ℝ f y y := by
    intro f y
    rw [real_inner_comm, inner_gradient_left]
  simp_rw [hinner]
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set g : E → ℝ := fun y => fderiv ℝ u y y with hg_def
  have hg : ContDiffAt ℝ 2 g x := hf1.clm_apply contDiffAt_id
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- D g(y)[a] = Du(y)[a] + D²u(y)[a][y] near x
  have hDg : ∀ a : E, (fun y => fderiv ℝ g y a) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y a + fderiv ℝ (fderiv ℝ u) y a y := by
    intro a
    filter_upwards [hf1.eventually (by simp)] with y hy
    have hy' : DifferentiableAt ℝ (fderiv ℝ u) y := hy.differentiableAt (by norm_num)
    rw [hg_def, fderiv_clm_apply hy' differentiableAt_fun_id]
    simp
  -- D²g(x)[b][a] = D²u(x)[b][a] + D²u(x)[a][b] + D³u(x)[b][a][x]
  have hD2g : ∀ a b : E, fderiv ℝ (fderiv ℝ g) x b a =
      fderiv ℝ (fderiv ℝ u) x b a + fderiv ℝ (fderiv ℝ u) x a b +
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x b a x := by
    intro a b
    rw [← fderiv_apply_const hDg_diff b a, (hDg a).fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ u y a) x :=
      (hf1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const a)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y a y) x :=
      (h2.clm_apply (differentiableAt_const a)).clm_apply differentiableAt_id
    rw [fderiv_fun_add hd1 hd2, _root_.add_apply,
      fderiv_apply_const (hf1.differentiableAt (by norm_num)),
      fderiv_clm_apply (h2.clm_apply (differentiableAt_const a)) differentiableAt_fun_id]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, fderiv_fun_id,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply]
    rw [fderiv_apply_const h2]
    ring
  rw [laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E),
    laplacian_eq_sum_fderiv2 (stdOrthonormalBasis ℝ E),
    ← sum_fderiv3_eq_fderiv_laplacian (stdOrthonormalBasis ℝ E) hu x]
  simp_rw [hD2g]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end Commute

end DerivativeCommute

section ProductRule

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Basis expansion of the inner product of two gradients:
`Σᵢ Df(x)[bᵢ] Dg(x)[bᵢ] = ⟪∇f(x), ∇g(x)⟫` for any orthonormal basis `b` (unconditional). -/
theorem sum_fderiv_mul_eq_inner_gradient {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f g : E → ℝ) (x : E) :
    ∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i) = ⟪gradient f x, gradient g x⟫ := by
  rw [← b.sum_inner_mul_inner (gradient f x) (gradient g x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left]

/-- **Product rule for the Laplacian**: for `f`, `g` `C²` at `x`,
`Δ(fg)(x) = f(x) Δg(x) + 2 ⟪∇f(x), ∇g(x)⟫ + g(x) Δf(x)`. -/
theorem laplacian_mul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y * g y) x =
      f x * Δ g x + 2 * ⟪gradient f x, gradient g x⟫ + g x * Δ f x := by
  have hfg : ContDiffAt ℝ 2 (fun y => f y * g y) x := hf.mul hg
  have hDfg : DifferentiableAt ℝ (fderiv ℝ (fun y => f y * g y)) x :=
    (hfg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  -- termwise second derivative
  have hterm : ∀ e : E, fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x e e =
      f x * fderiv ℝ (fderiv ℝ g) x e e + 2 * (fderiv ℝ f x e * fderiv ℝ g x e) +
        g x * fderiv ℝ (fderiv ℝ f) x e e := by
    intro e
    have hev : (fun y => fderiv ℝ (fun y => f y * g y) y e) =ᶠ[𝓝 x]
        fun y => f y * fderiv ℝ g y e + g y * fderiv ℝ f y e := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
      rw [fderiv_fun_mul (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hd1 : DifferentiableAt ℝ (fun y => f y * fderiv ℝ g y e) x :=
      hf1.mul (hDg.clm_apply (differentiableAt_const e))
    have hd2 : DifferentiableAt ℝ (fun y => g y * fderiv ℝ f y e) x :=
      hg1.mul (hDf.clm_apply (differentiableAt_const e))
    rw [← fderiv_apply_const hDfg e e, hev.fderiv_eq, fderiv_fun_add hd1 hd2,
      _root_.add_apply,
      fderiv_fun_mul hf1 (hDg.clm_apply (differentiableAt_const e)),
      fderiv_fun_mul hg1 (hDf.clm_apply (differentiableAt_const e))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [fderiv_apply_const hDg e e, fderiv_apply_const hDf e e]
    ring
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv2 b, laplacian_eq_sum_fderiv2 b, laplacian_eq_sum_fderiv2 b,
    ← sum_fderiv_mul_eq_inner_gradient b]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]

end ProductRule

section ChainRule

open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Chain rule for the Laplacian**: for `φ` `C²` at `u x` and `u` `C²` at `x`,
`Δ(φ ∘ u)(x) = φ''(u x) ‖∇u(x)‖² + φ'(u x) Δu(x)`. -/
theorem laplacian_comp {φ : ℝ → ℝ} {u : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ (u x))
    (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y => φ (u y)) x =
      deriv (deriv φ) (u x) * ‖gradient u x‖ ^ 2 + deriv φ (u x) * Δ u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ' : DifferentiableAt ℝ (deriv φ) (u x) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const 1)
  have ha : DifferentiableAt ℝ (fun y => deriv φ (u y)) x := hφ'.comp x hu1
  have hφu : ContDiffAt ℝ 2 (fun y => φ (u y)) x := hφ.comp x hu
  have hDφu : DifferentiableAt ℝ (fderiv ℝ (fun y => φ (u y))) x :=
    (hφu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- first derivatives near `x`: `D(φ ∘ u)(y)[e] = φ'(u y) Du(y)[e]`
  have hev : ∀ e : E, (fun y => fderiv ℝ (fun z => φ (u z)) y e) =ᶠ[𝓝 x]
      fun y => deriv φ (u y) * fderiv ℝ u y e := by
    intro e
    filter_upwards [hu1.continuousAt.tendsto.eventually (hφ.eventually (by simp)),
      hu.eventually (by simp)] with y hφy huy
    have h := ((hφy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (huy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [show (fun z => φ (u z)) = φ ∘ u from rfl, h]
    simp
  -- second derivatives at `x`
  have hterm : ∀ e : E, fderiv ℝ (fderiv ℝ (fun y => φ (u y))) x e e =
      deriv (deriv φ) (u x) * (fderiv ℝ u x e * fderiv ℝ u x e) +
        deriv φ (u x) * fderiv ℝ (fderiv ℝ u) x e e := by
    intro e
    have hchain : fderiv ℝ (fun y => deriv φ (u y)) x = deriv (deriv φ) (u x) • fderiv ℝ u x :=
      (hφ'.hasDerivAt.comp_hasFDerivAt x hu1.hasFDerivAt).fderiv
    rw [← fderiv_apply_const hDφu e e, (hev e).fderiv_eq,
      fderiv_fun_mul ha (hDu.clm_apply (differentiableAt_const e))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [fderiv_apply_const hDu e e, hchain]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv2 b, laplacian_eq_sum_fderiv2 b]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fderiv_mul_eq_inner_gradient b, real_inner_self_eq_norm_sq]

/-- A differentiable convex function on `ℝ` has nonnegative second derivative. -/
theorem deriv2_nonneg_of_convexOn {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hconv : ConvexOn ℝ univ φ) (s : ℝ) : 0 ≤ deriv (deriv φ) s :=
  (monotoneOn_univ.mp (hconv.monotoneOn_deriv fun x _ => hφ x)).deriv_nonneg

/-- **Convex functions of harmonic functions are subharmonic**: for `φ` convex and `C²` and `u`
`C²` at `x` with `Δu(x) = 0`, `Δ(φ ∘ u)(x) ≥ 0`. -/
theorem laplacian_comp_nonneg_of_convexOn {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hharm : Δ u x = 0) : 0 ≤ Δ (fun y => φ (u y)) x := by
  rw [laplacian_comp hφ.contDiffAt hu, hharm, mul_zero, add_zero]
  exact mul_nonneg (deriv2_nonneg_of_convexOn (hφ.differentiable (by norm_num)) hconv _)
    (sq_nonneg _)

end ChainRule

end PDEResLib.Laplace

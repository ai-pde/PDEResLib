import PDE.Basics.LaplacianBridge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Laplacian commutes with derivatives

For a `C³` function `u : ℝⁿ → ℝ` the Laplacian commutes with directional derivatives,
`Δ(∂ᵥu) = ∂ᵥ(Δu)` (`laplacian_fderiv_apply`), and the Euler (scaling) operator satisfies
`Δ(x·∇u) = 2Δu + x·∇(Δu)` (`laplacian_inner_gradient`). Both rest on the symmetry of the third
derivative `D³u(x)[a,b,c]` (`fderiv3_swap12`, `fderiv3_swap23`), obtained from Mathlib's
`ContDiffAt.isSymmSndFDerivAt`, and on the basis expansion
`Δu(x) = Σᵢ D²u(x)[eᵢ,eᵢ]` (`laplacian_eq_sum_fderiv2`, unconditional via the bridge to Mathlib's `Δ`).

The file also records the slice calculus of a jointly smooth `U : ℝⁿ × ℝ → ℝ`: the time slice
derivative `∂ₜU(x,t) = DU(x,t)[(0,1)]` (`deriv_slice_eq_fderiv`), the spatial Laplacian of a slice
`Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(eᵢ,0),(eᵢ,0)]` (`laplacian_slice_eq_sum_fderiv2`), and the resulting
commutation `∂ₜ(ΔₓU) = Δₓ(∂ₜU)` (`deriv_laplacian_slice_comm`) — the ingredients of the scaling
symmetry `v = x·∇u + 2t uₜ` of the heat equation.
-/

open InnerProductSpace Filter Topology
open scoped ContDiff

namespace Laplace

variable {n : ℕ}

/-- **Basis expansion of the Laplacian** (unconditional):
`Δu(x) = Σᵢ D²u(x)[eᵢ, eᵢ]` with `eᵢ = EuclideanSpace.single i 1`. -/
theorem laplacian_eq_sum_fderiv2 (u : Heat.E n → ℝ) (x : Heat.E n) :
    Heat.laplacian u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [Basics.laplacian_eq_mathlib, laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

section Symmetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of `y ↦ G y b` for a `CLM`-valued differentiable `G`. -/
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

/-- Second derivative of `y ↦ Df(y)[c]`: `D²(Df[c])(x)[a][b] = D³f(x)[a][b][c]` for `C³` `f`. -/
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

/-- Linearity: `Δ(f + g) = Δf + Δg` at `C²` points. -/
theorem laplacian_add' {f g : Heat.E n → ℝ} {x : Heat.E n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    Heat.laplacian (fun y => f y + g y) x = Heat.laplacian f x + Heat.laplacian g x := by
  rw [Basics.laplacian_eq_mathlib, Basics.laplacian_eq_mathlib, Basics.laplacian_eq_mathlib]
  exact hf.laplacian_add hg

/-- Linearity: `Δ(c f) = c Δf` at `C²` points. -/
theorem laplacian_const_mul' {f : Heat.E n → ℝ} {x : Heat.E n} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    Heat.laplacian (fun y => c * f y) x = c * Heat.laplacian f x := by
  rw [Basics.laplacian_eq_mathlib, Basics.laplacian_eq_mathlib]
  have h := laplacian_smul (𝕜 := ℝ) c hf
  rw [show (fun y => c * f y) = c • f from rfl]
  exact h

/-- The Laplacian only depends on the germ of the function. -/
theorem laplacian_congr' {f g : Heat.E n → ℝ} {x : Heat.E n} (h : f =ᶠ[𝓝 x] g) :
    Heat.laplacian f x = Heat.laplacian g x := by
  rw [Basics.laplacian_eq_mathlib, Basics.laplacian_eq_mathlib]
  exact (laplacian_congr_nhds h).eq_of_nhds

/-- `Σᵢ D³u(x)[eᵢ][eᵢ][v] = D(Δu)(x)[v]` for `C³` `u`. -/
theorem sum_fderiv3_eq_fderiv_laplacian {u : Heat.E n → ℝ} {x : Heat.E n}
    (hu : ContDiffAt ℝ 3 u x) (v : Heat.E n) :
    ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) v =
      fderiv ℝ (Heat.laplacian u) x v := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hlap : Heat.laplacian u = fun y => ∑ i, fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := funext fun y => laplacian_eq_sum_fderiv2 u y
  have hA : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) x :=
    fun i => (h2.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hA i).hasFDerivAt)
  rw [hlap, hsum.fderiv, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_apply_const (h2.clm_apply (differentiableAt_const _)), fderiv_apply_const h2]
  exact fderiv3_cycle hu _ _ _

/-- **The Laplacian commutes with directional derivatives**: for `C³` `u` and any direction `v`,
`Δ(∂ᵥu)(x) = ∂ᵥ(Δu)(x)`. -/
theorem laplacian_fderiv_apply {u : Heat.E n → ℝ} {x : Heat.E n} (hu : ContDiffAt ℝ 3 u x)
    (v : Heat.E n) :
    Heat.laplacian (fun y => fderiv ℝ u y v) x = fderiv ℝ (Heat.laplacian u) x v := by
  rw [laplacian_eq_sum_fderiv2, ← sum_fderiv3_eq_fderiv_laplacian hu v]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fderiv2_fderiv_apply hu _ _ v

/-- **Euler operator identity**: for `C³` `u`, `Δ(x·∇u)(x) = 2Δu(x) + x·∇(Δu)(x)`. -/
theorem laplacian_inner_gradient {u : Heat.E n → ℝ} {x : Heat.E n} (hu : ContDiffAt ℝ 3 u x) :
    Heat.laplacian (fun y => ⟪y, gradient u y⟫_ℝ) x =
      2 * Heat.laplacian u x + ⟪x, gradient (Heat.laplacian u) x⟫_ℝ := by
  have hinner : ∀ (f : Heat.E n → ℝ) (y : Heat.E n), ⟪y, gradient f y⟫_ℝ = fderiv ℝ f y y := by
    intro f y
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simp_rw [hinner]
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set g : Heat.E n → ℝ := fun y => fderiv ℝ u y y with hg_def
  have hg : ContDiffAt ℝ 2 g x := hf1.clm_apply contDiffAt_id
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- D g(y)[a] = Du(y)[a] + D²u(y)[a][y] near x
  have hDg : ∀ a : Heat.E n, (fun y => fderiv ℝ g y a) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y a + fderiv ℝ (fderiv ℝ u) y a y := by
    intro a
    filter_upwards [hf1.eventually (by simp)] with y hy
    have hy' : DifferentiableAt ℝ (fderiv ℝ u) y := hy.differentiableAt (by norm_num)
    rw [hg_def, fderiv_clm_apply hy' differentiableAt_fun_id]
    simp
  -- D²g(x)[b][a] = D²u(x)[b][a] + D²u(x)[a][b] + D³u(x)[b][a][x]
  have hD2g : ∀ a b : Heat.E n, fderiv ℝ (fderiv ℝ g) x b a =
      fderiv ℝ (fderiv ℝ u) x b a + fderiv ℝ (fderiv ℝ u) x a b +
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x b a x := by
    intro a b
    rw [← fderiv_apply_const hDg_diff b a, (hDg a).fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fun y => fderiv ℝ u y a) x :=
      (hf1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const a)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y a y) x :=
      (h2.clm_apply (differentiableAt_const a)).clm_apply differentiableAt_id
    rw [fderiv_fun_add hd1 hd2, ContinuousLinearMap.add_apply,
      fderiv_apply_const (hf1.differentiableAt (by norm_num)),
      fderiv_clm_apply (h2.clm_apply (differentiableAt_const a)) differentiableAt_fun_id]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, fderiv_id',
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply]
    rw [fderiv_apply_const h2]
    ring
  rw [laplacian_eq_sum_fderiv2, laplacian_eq_sum_fderiv2, ← sum_fderiv3_eq_fderiv_laplacian hu x]
  simp_rw [hD2g]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end Commute

section Slice

/-! ### Slice calculus for jointly smooth functions on `ℝⁿ × ℝ` -/

variable {U : Heat.E n × ℝ → ℝ} {x : Heat.E n} {t : ℝ}

/-- The slice `τ ↦ (x, τ)` has derivative `(0, 1)`. -/
theorem hasDerivAt_slice_map (x : Heat.E n) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => ((x, τ) : Heat.E n × ℝ)) ((0 : Heat.E n), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

/-- Time slice derivative: `∂ₜU(x,t) = DU(x,t)[(0,1)]`. -/
theorem hasDerivAt_slice_t (hU : DifferentiableAt ℝ U (x, t)) :
    HasDerivAt (fun τ => U (x, τ)) (fderiv ℝ U (x, t) (0, 1)) t :=
  hU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_map x t)

theorem deriv_slice_eq_fderiv (hU : DifferentiableAt ℝ U (x, t)) :
    deriv (fun τ => U (x, τ)) t = fderiv ℝ U (x, t) (0, 1) :=
  (hasDerivAt_slice_t hU).deriv

/-- Spatial slice derivative: `Dₓ G(·,t)(x) = DG(x,t) ∘ inl` (vector-valued `G`). -/
theorem fderiv_slice_x' {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Heat.E n × ℝ → W} (hG : DifferentiableAt ℝ G (x, t)) :
    fderiv ℝ (fun y => G (y, t)) x =
      (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ (Heat.E n) ℝ) := by
  have h : HasFDerivAt (fun y => G (y, t))
      ((fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ (Heat.E n) ℝ)) x :=
    hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  exact h.fderiv

/-- Spatial slice derivative: `Dₓ U(·,t)(x) = DU(x,t) ∘ inl`. -/
theorem fderiv_slice_x (hU : DifferentiableAt ℝ U (x, t)) :
    fderiv ℝ (fun y => U (y, t)) x =
      (fderiv ℝ U (x, t)).comp (ContinuousLinearMap.inl ℝ (Heat.E n) ℝ) :=
  fderiv_slice_x' hU

theorem fderiv_slice_x_apply (hU : DifferentiableAt ℝ U (x, t)) (v : Heat.E n) :
    fderiv ℝ (fun y => U (y, t)) x v = fderiv ℝ U (x, t) (v, 0) := by
  rw [fderiv_slice_x hU]; simp

/-- `C^k` regularity of the spatial slice. -/
theorem contDiffAt_slice_x {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun y => U (y, t)) x :=
  hU.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- `C^k` regularity of the time slice. -/
theorem contDiffAt_slice_t {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun τ => U (x, τ)) t :=
  hU.comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- Nearby points on the spatial slice inherit a local property. -/
theorem eventually_slice_x {P : Heat.E n × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ y in 𝓝 x, P (y, t) :=
  ((continuous_id.prodMk continuous_const).tendsto x).eventually h

/-- Nearby points on the time slice inherit a local property. -/
theorem eventually_slice_t {P : Heat.E n × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ τ in 𝓝 t, P (x, τ) :=
  ((continuous_const.prodMk continuous_id).tendsto t).eventually h

/-- Second spatial slice derivative: `D²ₓU(·,t)(x)[a][b] = D²U(x,t)[(a,0)][(b,0)]`. -/
theorem fderiv2_slice_x_apply (hU : ContDiffAt ℝ 2 U (x, t)) (a b : Heat.E n) :
    fderiv ℝ (fderiv ℝ (fun y => U (y, t))) x a b = fderiv ℝ (fderiv ℝ U) (x, t) (a, 0) (b, 0) := by
  have hs : ContDiffAt ℝ 2 (fun y => U (y, t)) x := contDiffAt_slice_x hU
  have hDs : DifferentiableAt ℝ (fderiv ℝ (fun y => U (y, t))) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hι : DifferentiableAt ℝ (fun y : Heat.E n => ((y, t) : Heat.E n × ℝ)) x :=
    (hasFDerivAt_prodMk_left x t).differentiableAt
  have hG : DifferentiableAt ℝ (fun y => fderiv ℝ U (y, t)) x := hDU.comp x hι
  have hev : (fun y => fderiv ℝ (fun y => U (y, t)) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ U (y, t) (b, 0) := by
    filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
    exact fderiv_slice_x_apply (hy.differentiableAt (by norm_num)) b
  rw [← fderiv_apply_const hDs a b, hev.fderiv_eq, fderiv_apply_const hG a (b, 0),
    fderiv_slice_x' hDU]
  simp

/-- **Spatial Laplacian of a slice**: `Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(eᵢ,0)][(eᵢ,0)]`. -/
theorem laplacian_slice_eq_sum_fderiv2 (hU : ContDiffAt ℝ 2 U (x, t)) :
    Heat.laplacian (fun y => U (y, t)) x =
      ∑ i, fderiv ℝ (fderiv ℝ U) (x, t) (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) := by
  rw [laplacian_eq_sum_fderiv2]
  exact Finset.sum_congr rfl fun i _ => fderiv2_slice_x_apply hU _ _

/-- **Mixed derivatives commute**: `∂ₜ(∂ᵥU(·,t))(x) = ∂ᵥ(∂ₜU)(x,t)` for `C²` `U`
(as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_fderiv_slice (hU : ContDiffAt ℝ 2 U (x, t)) (v : Heat.E n) :
    HasDerivAt (fun τ => fderiv ℝ (fun y => U (y, τ)) x v)
      (fderiv ℝ (fun y => deriv (fun τ => U (y, τ)) t) x v) t := by
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : (fun τ => fderiv ℝ (fun y => U (y, τ)) x v) =ᶠ[𝓝 t]
      fun τ => fderiv ℝ U (x, τ) (v, 0) := by
    filter_upwards [eventually_slice_t (hU.eventually (by simp))] with τ hτ
    exact fderiv_slice_x_apply (hτ.differentiableAt (by norm_num)) v
  have hF : HasFDerivAt (fun p => fderiv ℝ U p (v, 0))
      (fderiv ℝ (fun p => fderiv ℝ U p (v, 0)) (x, t)) (x, t) :=
    (hDU.clm_apply (differentiableAt_const _)).hasFDerivAt
  have h1 : HasDerivAt (fun τ => fderiv ℝ U (x, τ) (v, 0))
      (fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0)) t := by
    have := hF.comp_hasDerivAt t (hasDerivAt_slice_map x t)
    rw [fderiv_apply_const hDU] at this
    exact this
  -- identify the derivative value
  have hval : fderiv ℝ (fun y => deriv (fun τ => U (y, τ)) t) x v =
      fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0) := by
    have hev' : (fun y => deriv (fun τ => U (y, τ)) t) =ᶠ[𝓝 x]
        fun y => fderiv ℝ U (y, t) (0, 1) := by
      filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
      exact deriv_slice_eq_fderiv (hy.differentiableAt (by norm_num))
    have hι : DifferentiableAt ℝ (fun y : Heat.E n => ((y, t) : Heat.E n × ℝ)) x :=
      (hasFDerivAt_prodMk_left x t).differentiableAt
    have hG : DifferentiableAt ℝ (fun y => fderiv ℝ U (y, t)) x := hDU.comp x hι
    rw [hev'.fderiv_eq, fderiv_apply_const hG v (0, 1), fderiv_slice_x' hDU]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact (hU.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, 1)
  rw [hval]
  exact h1.congr_of_eventuallyEq hev

/-- **The time derivative commutes with the spatial Laplacian**: for `C³` `U`,
`∂ₜ(ΔₓU)(x,t) = Δₓ(∂ₜU)(x,t)` (as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_laplacian_slice (hU : ContDiffAt ℝ 3 U (x, t)) :
    HasDerivAt (fun τ => Heat.laplacian (fun y => U (y, τ)) x)
      (Heat.laplacian (fun y => deriv (fun τ => U (y, τ)) t) x) t := by
  have hU2 : ContDiffAt ℝ 2 U (x, t) := hU.of_le (by norm_num)
  have hD2U : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) :=
    ((hU.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hev : (fun τ => Heat.laplacian (fun y => U (y, τ)) x) =ᶠ[𝓝 t]
      fun τ => ∑ i, fderiv ℝ (fderiv ℝ U) (x, τ) (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) := by
    filter_upwards [eventually_slice_t (hU2.eventually (by simp))] with τ hτ
    exact laplacian_slice_eq_sum_fderiv2 hτ
  -- derivative of each summand
  have hterm : ∀ a : Heat.E n × ℝ, HasDerivAt (fun τ => fderiv ℝ (fderiv ℝ U) (x, τ) a a)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) a a) t := by
    intro a
    have hF : HasFDerivAt (fun p => fderiv ℝ (fderiv ℝ U) p a a)
        (fderiv ℝ (fun p => fderiv ℝ (fderiv ℝ U) p a a) (x, t)) (x, t) :=
      ((hD2U.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)).hasFDerivAt
    have := hF.comp_hasDerivAt t (hasDerivAt_slice_map x t)
    rw [fderiv_apply_const (hD2U.clm_apply (differentiableAt_const _)),
      fderiv_apply_const hD2U] at this
    exact this
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hterm ((EuclideanSpace.single i 1 : Heat.E n), (0 : ℝ)))
  -- identify the derivative value
  have hval : Heat.laplacian (fun y => deriv (fun τ => U (y, τ)) t) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) := by
    have hev' : (fun y => deriv (fun τ => U (y, τ)) t) =ᶠ[𝓝 x]
        fun y => fderiv ℝ U (y, t) (0, 1) := by
      filter_upwards [eventually_slice_x (hU2.eventually (by simp))] with y hy
      exact deriv_slice_eq_fderiv (hy.differentiableAt (by norm_num))
    have hV : ContDiffAt ℝ 2 (fun p => fderiv ℝ U p (0, 1)) (x, t) :=
      (hU.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    rw [laplacian_congr' hev', laplacian_slice_eq_sum_fderiv2 hV]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv2_fderiv_apply hU]
    exact fderiv3_cycle hU _ _ _
  rw [hval]
  exact hsum.congr_of_eventuallyEq hev

end Slice

end Laplace

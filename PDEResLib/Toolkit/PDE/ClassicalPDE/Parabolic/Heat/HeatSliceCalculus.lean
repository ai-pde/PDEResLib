import PDEResLib.Toolkit.Calculus.SpaceTime.ProductSliceSecondDerivatives
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Slice calculus for jointly smooth functions of space and time

For `U : V × ℝ → ℝ` on the product of a finite-dimensional real inner product space `V` with the
time line: the time slice derivative `∂ₜU(x,t) = DU(x,t)[(0,1)]` (`ProductSlice.deriv_timeSlice`),
the spatial derivatives of a slice (`ProductSlice.fderiv_spaceSlice`, `fderiv2_slice_x_apply`), the
spatial Laplacian of
a slice `Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(bᵢ,0),(bᵢ,0)]` (`laplacian_slice_eq_sum_fderiv2`), and the
commutation `∂ₜ(ΔₓU) = Δₓ(∂ₜU)` for `U` `C³` at `(x,t)` (`hasDerivAt_laplacian_slice`) — the
ingredients of the scaling symmetry `v = x·∇u + 2t uₜ` of the heat equation. `Δ` is Mathlib's
Laplacian.
-/

open InnerProductSpace Filter Topology PDEResLib.Laplace
open scoped Laplacian

namespace Heat

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : V × ℝ → ℝ} {x : V} {t : ℝ}

/-- The slice `τ ↦ (x, τ)` has derivative `(0, 1)`. -/
theorem hasDerivAt_slice_map (x : V) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ((x, τ) : V × ℝ)) ((0 : V), (1 : ℝ)) t :=
  (hasDerivAt_const t x).prodMk (hasDerivAt_id t)

/-- If `U` is differentiable at `(x, t)`, then `fderiv ℝ (fun y ↦ U (y, t)) x v` equals `fderiv ℝ
U (x, t) (v, 0)`. -/
theorem fderiv_slice_x_apply (hU : DifferentiableAt ℝ U (x, t)) (v : V) :
    fderiv ℝ (fun y ↦ U (y, t)) x v = fderiv ℝ U (x, t) (v, 0) := by
  rw [ProductSlice.fderiv_spaceSlice hU]; simp

/-- `C^k` regularity of the spatial slice. -/
theorem contDiffAt_slice_x {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun y ↦ U (y, t)) x :=
  hU.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- `C^k` regularity of the time slice. -/
theorem contDiffAt_slice_t {k : WithTop ℕ∞} (hU : ContDiffAt ℝ k U (x, t)) :
    ContDiffAt ℝ k (fun τ ↦ U (x, τ)) t :=
  hU.comp t (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ V] in
/-- Nearby points on the spatial slice inherit a local property. -/
theorem eventually_slice_x {P : V × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ y in 𝓝 x, P (y, t) :=
  ((continuous_id.prodMk continuous_const).tendsto x).eventually h

omit [NormedSpace ℝ V] in
/-- Nearby points on the time slice inherit a local property. -/
theorem eventually_slice_t {P : V × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (x, t), P p) :
    ∀ᶠ τ in 𝓝 t, P (x, τ) :=
  ((continuous_const.prodMk continuous_id).tendsto t).eventually h

/-- Second spatial slice derivative: `D²ₓU(·,t)(x)[a][b] = D²U(x,t)[(a,0)][(b,0)]`. -/
theorem fderiv2_slice_x_apply (hU : ContDiffAt ℝ 2 U (x, t)) (a b : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ U (y, t))) x a b = fderiv ℝ (fderiv ℝ U) (x, t) (a, 0) (b, 0) := by
  have hDs : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ U (y, t))) x :=
    ((contDiffAt_slice_x hU).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fun y ↦ fderiv ℝ U (y, t)) x :=
    hDU.comp x (f := fun y ↦ (y, t)) (hasFDerivAt_prodMk_left x t).differentiableAt
  have hev : (fun y ↦ fderiv ℝ (fun y ↦ U (y, t)) y b) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ U (y, t) (b, 0) := by
    filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
    exact fderiv_slice_x_apply (hy.differentiableAt (by norm_num)) b
  rw [← fderiv_apply_const hDs a b, hev.fderiv_eq, fderiv_apply_const hG a (b, 0),
    ProductSlice.fderiv_spaceSlice hDU]
  simp

/-- Near `x`, the time derivative of the slices of a `C²` function is the derivative of the
function in the direction `(0, 1)`. -/
private theorem deriv_slice_t_eventuallyEq (hU : ContDiffAt ℝ 2 U (x, t)) :
    (fun y ↦ deriv (fun τ ↦ U (y, τ)) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ U (y, t) (0, 1) := by
  filter_upwards [eventually_slice_x (hU.eventually (by simp))] with y hy
  exact ProductSlice.deriv_timeSlice (hy.differentiableAt (by norm_num))

/-- **Mixed derivatives commute**: `∂ₜ(∂ᵥU(·,t))(x) = ∂ᵥ(∂ₜU)(x,t)` for `C²` `U`
(as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_fderiv_slice (hU : ContDiffAt ℝ 2 U (x, t)) (v : V) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ U (y, τ)) x v)
      (fderiv ℝ (fun y ↦ deriv (fun τ ↦ U (y, τ)) t) x v) t := by
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) (x, t) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : (fun τ ↦ fderiv ℝ (fun y ↦ U (y, τ)) x v) =ᶠ[𝓝 t]
      fun τ ↦ fderiv ℝ U (x, τ) (v, 0) := by
    filter_upwards [eventually_slice_t (hU.eventually (by simp))] with τ hτ
    exact fderiv_slice_x_apply (hτ.differentiableAt (by norm_num)) v
  have h1 : HasDerivAt (fun τ ↦ fderiv ℝ U (x, τ) (v, 0))
      (fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0)) t := by
    simpa using (hDU.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_map x t)).clm_apply
      (hasDerivAt_const t ((v, 0) : V × ℝ))
  have hval : fderiv ℝ (fun y ↦ deriv (fun τ ↦ U (y, τ)) t) x v =
      fderiv ℝ (fderiv ℝ U) (x, t) (0, 1) (v, 0) := by
    have hG : DifferentiableAt ℝ (fun y ↦ fderiv ℝ U (y, t)) x :=
      hDU.comp x (f := fun y ↦ (y, t)) (hasFDerivAt_prodMk_left x t).differentiableAt
    rw [(deriv_slice_t_eventuallyEq hU).fderiv_eq, fderiv_apply_const hG v (0, 1),
      ProductSlice.fderiv_spaceSlice hDU]
    exact (hU.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, 1)
  simpa [hval] using h1.congr_of_eventuallyEq hev

end Normed

section Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : V × ℝ → ℝ} {x : V} {t : ℝ}

/-- **Spatial Laplacian of a slice**: `Δₓ U(·,t)(x) = Σᵢ D²U(x,t)[(bᵢ,0)][(bᵢ,0)]` for any
orthonormal basis `b`. -/
theorem laplacian_slice_eq_sum_fderiv2 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (hU : ContDiffAt ℝ 2 U (x, t)) :
    Δ (fun y ↦ U (y, t)) x = ∑ i, fderiv ℝ (fderiv ℝ U) (x, t) (b i, 0) (b i, 0) := by
  rw [laplacian_eq_sum_fderiv2 b]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv2_slice_x_apply hU _ _

/-- **The time derivative commutes with the spatial Laplacian**: for `C³` `U`,
`∂ₜ(ΔₓU)(x,t) = Δₓ(∂ₜU)(x,t)` (as a `HasDerivAt` statement in `t`). -/
theorem hasDerivAt_laplacian_slice (hU : ContDiffAt ℝ 3 U (x, t)) :
    HasDerivAt (fun τ ↦ Δ (fun y ↦ U (y, τ)) x)
      (Δ (fun y ↦ deriv (fun τ ↦ U (y, τ)) t) x) t := by
  have hU2 : ContDiffAt ℝ 2 U (x, t) := hU.of_le (by norm_num)
  have hD2U : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) :=
    ((hU.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  set b := stdOrthonormalBasis ℝ V
  have hev : (fun τ ↦ Δ (fun y ↦ U (y, τ)) x) =ᶠ[𝓝 t]
      fun τ ↦ ∑ i, fderiv ℝ (fderiv ℝ U) (x, τ) (b i, 0) (b i, 0) := by
    filter_upwards [eventually_slice_t (hU2.eventually (by simp))] with τ hτ
    exact laplacian_slice_eq_sum_fderiv2 b hτ
  have hterm (a : V × ℝ) : HasDerivAt (fun τ ↦ fderiv ℝ (fderiv ℝ U) (x, τ) a a)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) a a) t := by
    have hF : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ U) p a) (x, t) :=
      DifferentiableAt.clm_apply (c := fderiv ℝ (fderiv ℝ U)) hD2U (differentiableAt_const _)
    have h := HasFDerivAt.comp_hasDerivAt t
      (hF.clm_apply (differentiableAt_const a)).hasFDerivAt (hasDerivAt_slice_map x t)
    rwa [fderiv_apply_const hF, fderiv_apply_const hD2U] at h
  have hval : Δ (fun y ↦ deriv (fun τ ↦ U (y, τ)) t) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (x, t) (0, 1) (b i, 0) (b i, 0) := by
    have hV : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ U p (0, 1)) (x, t) :=
      (hU.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    rw [(laplacian_congr_nhds (deriv_slice_t_eventuallyEq hU2)).eq_of_nhds,
      laplacian_slice_eq_sum_fderiv2 b hV]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [fderiv2_fderiv_apply hU] using fderiv3_cycle hU _ _ _
  simpa [hval] using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hterm (b i, 0)).congr_of_eventuallyEq hev

end Laplacian


end Heat

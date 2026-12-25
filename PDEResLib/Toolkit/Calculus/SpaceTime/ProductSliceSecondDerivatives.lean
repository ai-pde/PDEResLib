import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Slice derivatives of a function on space–time versus its Fréchet derivatives

Classical PDE notation for a function `G : E × ℝ → F` on space–time works with the *time slice*
`s ↦ G (x, s)` (giving `∂ₜG`, `∂ₜₜG`) and the *space slice* `y ↦ G (y, t)` (giving `∇G`, `ΔG`).
Mathlib's regularity theory, on the other hand, speaks about the Fréchet derivative `fderiv ℝ G`
and the iterated derivatives `iteratedFDeriv ℝ n G` of `G` itself. This file bridges the two
languages under purely *local* hypotheses (`DifferentiableAt` / `ContDiffAt` at the single point
`(x, t)`):

* `ProductSlice.hasDerivAt_timeSlice`, `deriv_timeSlice`, `deriv_timeSlice_eq_iteratedFDeriv_one` —
  `∂ₜ G(x,t) = DG(x,t)(0,1)`;
* `ProductSlice.deriv_deriv_timeSlice` — `∂ₜₜ G(x,t) = D²G(x,t)[(0,1),(0,1)]` for `G ∈ C²` near
  `(x,t)`;
* `ProductSlice.hasFDerivAt_spaceSlice`, `fderiv_spaceSlice` — `D(G(·,t))(x) = DG(x,t) ∘ inl`;
* `ProductSlice.iteratedFDeriv_two_spaceSlice` — `D²(G(·,t))(x)[v,w] = D²G(x,t)[(v,0),(w,0)]`;
* `ProductSlice.laplacian_spaceSlice` — `Δ(G(·,t))(x) = ∑ᵢ D²G(x,t)[(eᵢ,0),(eᵢ,0)]` for any
  orthonormal basis `e` of the (finite-dimensional inner product) space `E`;
* `ProductSlice.deriv_uncurry`, `deriv_deriv_uncurry`, `laplacian_uncurry` — the same statements
  for a curried function `u : E → ℝ → F` through `Function.uncurry u`.
-/

open Filter Topology InnerProductSpace
open scoped Laplacian

namespace ProductSlice

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : E × ℝ → F} {x : E} {t : ℝ}

/-! ### Time slices -/

/-- The time slice `s ↦ G (x, s)` of a function differentiable at `(x, t)` has derivative
`DG(x,t)(0,1)` at `t`. -/
theorem hasDerivAt_timeSlice (hG : DifferentiableAt ℝ G (x, t)) :
    HasDerivAt (fun s => G (x, s)) (fderiv ℝ G (x, t) (0, 1)) t :=
  hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

/-- `∂ₜ G(x,t) = DG(x,t)(0,1)` for `G` differentiable at `(x, t)`. -/
theorem deriv_timeSlice (hG : DifferentiableAt ℝ G (x, t)) :
    deriv (fun s => G (x, s)) t = fderiv ℝ G (x, t) (0, 1) :=
  (hasDerivAt_timeSlice hG).deriv

/-- `∂ₜ G(x,t)` as the first iterated derivative of `G` evaluated at `(0,1)`. -/
theorem deriv_timeSlice_eq_iteratedFDeriv_one (hG : DifferentiableAt ℝ G (x, t)) :
    deriv (fun s => G (x, s)) t = iteratedFDeriv ℝ 1 G (x, t) ![(0, 1)] := by
  rw [deriv_timeSlice hG, iteratedFDeriv_one_apply]
  simp

/-- If `G` is `C²` at `(x, t)`, it is `C²` at `(x, s)` for all `s` near `t`. -/
theorem eventually_contDiffAt_timeSlice (hG : ContDiffAt ℝ 2 G (x, t)) :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 G (x, s) :=
  ((continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (x, s)).tendsto t).eventually
    (hG.eventually (by simp))

/-- If `G` is `C²` at `(x, t)`, it is `C²` at `(y, t)` for all `y` near `x`. -/
theorem eventually_contDiffAt_spaceSlice (hG : ContDiffAt ℝ 2 G (x, t)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (y, t) :=
  ((continuous_id.prodMk continuous_const : Continuous fun y : E => (y, t)).tendsto x).eventually
    (hG.eventually (by simp))

/-- The Fréchet derivative of a function which is `C²` at a point is differentiable there. -/
theorem differentiableAt_fderiv_of_contDiffAt_two (hG : ContDiffAt ℝ 2 G (x, t)) :
    DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
  (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

/-- Second time derivative of the time slice: `∂ₜₜ G(x,t) = D²G(x,t)[(0,1),(0,1)]` for `G` of class
`C²` at `(x, t)`. -/
theorem deriv_deriv_timeSlice (hG : ContDiffAt ℝ 2 G (x, t)) :
    deriv (deriv (fun s => G (x, s))) t = iteratedFDeriv ℝ 2 G (x, t) ![(0, 1), (0, 1)] := by
  have hev : deriv (fun s => G (x, s)) =ᶠ[𝓝 t] fun s => fderiv ℝ G (x, s) (0, 1) :=
    (eventually_contDiffAt_timeSlice hG).mono fun s hs =>
      deriv_timeSlice (hs.differentiableAt (by simp))
  have h1 : HasDerivAt (fun s => fderiv ℝ G (x, s)) (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1)) t :=
    hasDerivAt_timeSlice (differentiableAt_fderiv_of_contDiffAt_two hG)
  have h2 : HasDerivAt (fun s => fderiv ℝ G (x, s) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ F ((0 : E), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t h1
  rw [hev.deriv_eq, h2.deriv, iteratedFDeriv_two_apply]
  simp

/-! ### Space slices -/

/-- The space slice `y ↦ G (y, t)` of a function differentiable at `(x, t)` has Fréchet derivative
`DG(x,t) ∘ inl` at `x`. -/
theorem hasFDerivAt_spaceSlice (hG : DifferentiableAt ℝ G (x, t)) :
    HasFDerivAt (fun y => G (y, t))
      ((fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
  hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

/-- `D(G(·,t))(x) = DG(x,t) ∘ inl` for `G` differentiable at `(x, t)`. -/
theorem fderiv_spaceSlice (hG : DifferentiableAt ℝ G (x, t)) :
    fderiv ℝ (fun y => G (y, t)) x = (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (hasFDerivAt_spaceSlice hG).fderiv

/-- Second derivative of the space slice: `D²(G(·,t))(x)[v,w] = D²G(x,t)[(v,0),(w,0)]` for `G` of
class `C²` at `(x, t)`. -/
theorem iteratedFDeriv_two_spaceSlice (hG : ContDiffAt ℝ 2 G (x, t)) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => G (y, t)) x ![v, w] =
      iteratedFDeriv ℝ 2 G (x, t) ![(v, 0), (w, 0)] := by
  have hev : fderiv ℝ (fun y => G (y, t)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ G (y, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    (eventually_contDiffAt_spaceSlice hG).mono fun y hy =>
      fderiv_spaceSlice (hy.differentiableAt (by simp))
  have h1 : HasFDerivAt (fun y => fderiv ℝ G (y, t))
      ((fderiv ℝ (fderiv ℝ G) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    hasFDerivAt_spaceSlice (differentiableAt_fderiv_of_contDiffAt_two hG)
  have h2 : HasFDerivAt (fun y => (fderiv ℝ G (y, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)).comp
        ((fderiv ℝ (fderiv ℝ G) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))) x :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).hasFDerivAt.comp x h1
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev.fderiv_eq, h2.fderiv]
  simp [ContinuousLinearMap.compL_apply]

/-! ### Curried functions `u : E → ℝ → F` -/

variable {u : E → ℝ → F}

/-- `∂ₜ u(x,t) = D(uncurry u)(x,t)(0,1)` for `uncurry u` differentiable at `(x, t)`. -/
theorem deriv_uncurry (hu : DifferentiableAt ℝ (Function.uncurry u) (x, t)) :
    deriv (u x) t = fderiv ℝ (Function.uncurry u) (x, t) (0, 1) :=
  deriv_timeSlice hu

/-- `∂ₜₜ u(x,t) = D²(uncurry u)(x,t)[(0,1),(0,1)]` for `uncurry u` of class `C²` at `(x, t)`. -/
theorem deriv_deriv_uncurry (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    deriv (deriv (u x)) t = iteratedFDeriv ℝ 2 (Function.uncurry u) (x, t) ![(0, 1), (0, 1)] :=
  deriv_deriv_timeSlice hu

end NormedSpace

section InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {t : ℝ} {ι : Type*} [Fintype ι]

/-- Laplacian of the space slice via an orthonormal basis `b` of `E`:
`Δ(G(·,t))(x) = ∑ᵢ D²G(x,t)[(bᵢ,0),(bᵢ,0)]` for `G` of class `C²` at `(x, t)`. -/
theorem laplacian_spaceSlice {G : E × ℝ → F} (hG : ContDiffAt ℝ 2 G (x, t))
    (b : OrthonormalBasis ι ℝ E) :
    Δ (fun y => G (y, t)) x = ∑ i, iteratedFDeriv ℝ 2 G (x, t) ![(b i, 0), (b i, 0)] := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => G (y, t)) b]
  exact Finset.sum_congr rfl fun i _ => iteratedFDeriv_two_spaceSlice hG (b i) (b i)

/-- Laplacian in the space variable of a curried function `u : E → ℝ → F` via an orthonormal basis:
`Δ(u(·,t))(x) = ∑ᵢ D²(uncurry u)(x,t)[(bᵢ,0),(bᵢ,0)]` for `uncurry u` of class `C²` at `(x, t)`. -/
theorem laplacian_uncurry {u : E → ℝ → F} (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t))
    (b : OrthonormalBasis ι ℝ E) :
    Δ (fun y => u y t) x =
      ∑ i, iteratedFDeriv ℝ 2 (Function.uncurry u) (x, t) ![(b i, 0), (b i, 0)] :=
  laplacian_spaceSlice hu b

end InnerProductSpace

end ProductSlice

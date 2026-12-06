import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! ## L162: Slice derivatives of functions on space–time `E × ℝ` versus their Fréchet derivatives -/

namespace Library

/-! Ported from `PDE/Background/CalculusMeasureTheory/ProductSliceSecondDerivatives.lean` (reference snapshot). -/
section

/-!
# Slice derivatives of a function on space–time versus its Fréchet derivatives

Classical PDE notation for a function `G : E × ℝ → F` on space–time works with the *time slice*
`s ↦ G (x, s)` (giving `∂ₜG`, `∂ₜₜG`) and the *space slice* `y ↦ G (y, t)` (giving `∇G`, `ΔG`).
Mathlib's regularity theory, on the other hand, speaks about the Fréchet derivative `fderiv ℝ G`
and the iterated derivatives `iteratedFDeriv ℝ n G` of `G` itself. This file bridges the two
languages under purely *local* hypotheses (`DifferentiableAt` / `ContDiffAt` at the single point
`(x, t)`):

* `ProductSlice.hasDerivAt_timeSlice`, `deriv_timeSlice` —
  `∂ₜ G(x,t) = DG(x,t)(0,1)`;
* `ProductSlice.deriv_deriv_timeSlice` — `∂ₜₜ G(x,t) = D²G(x,t)[(0,1),(0,1)]` for `G ∈ C²` near
  `(x,t)`;
* `ProductSlice.hasFDerivAt_spaceSlice`, `fderiv_spaceSlice` — `D(G(·,t))(x) = DG(x,t) ∘ inl`;
* `ProductSlice.iteratedFDeriv_two_spaceSlice` — `D²(G(·,t))(x)[v,w] = D²G(x,t)[(v,0),(w,0)]`;
* `ProductSlice.laplacian_spaceSlice` — `Δ(G(·,t))(x) = ∑ᵢ D²G(x,t)[(eᵢ,0),(eᵢ,0)]` for any
  orthonormal basis `e` of the (finite-dimensional inner product) space `E`;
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

end InnerProductSpace

end ProductSlice

end

section
open Filter Topology

namespace ProductSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : E × ℝ → F} {x : E} {t : ℝ}

end ProductSlice

end

end Library

namespace Library

section
open Filter Topology Set

namespace ProductSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end ProductSlice

end

end Library

namespace Library

/-!
### One-sided time derivatives and spatial slice derivatives up to `t = 0`

Forward-in-time problems give a solution only for `t ≥ 0` (`u ∈ Cᵏ(Ω̄ × [0,T))`), so the time
derivative at `t = 0` is the one-sided `derivWithin (fun s => G (x, s)) (Ici 0) t`.
`contDiffOn_derivWithin_Ici_timeSlice` (`_Ici`) extend `contDiffOn_deriv_timeSlice` to the
half-closed cylinders `O ×ˢ Ico 0 T` and `O ×ˢ Ici 0`; `contDiffOn_fderiv_spaceSlice` gives the
slice gradient `p ↦ D(G(·,p.2))(p.1)` as `C^k` on `O ×ˢ J` for any `UniqueDiffOn` time set `J`.
Together they replace a bundled finite-horizon wave regularity package by a joint `ContDiffOn`
hypothesis.
-/
section
open Filter Topology Set

namespace ProductSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end ProductSlice

end

end Library

namespace Library

namespace ProductSlice

end ProductSlice

end Library

namespace Library

/-! ### Joint regularity of the Laplacian of the space slices -/

section
open Set Filter Topology InnerProductSpace
open scoped Laplacian

namespace ProductSlice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end ProductSlice

end

end Library

namespace Library

section
open Set
open scoped Laplacian

namespace ProductSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end ProductSlice

end

namespace ProductSlice

end ProductSlice

end Library

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Laplacian
import PDEResearchLib.Toolkit.Calculus.Library.SliceDerivatives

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

/-- Second time derivative of the time slice: `∂ₜₜ G(x,t) = D²G(x,t)[(0,1),(0,1)]` for `G` of class
`C²` at `(x, t)`. -/
theorem deriv_deriv_timeSlice (hG : ContDiffAt ℝ 2 G (x, t)) :
    deriv (deriv (fun s => G (x, s))) t = iteratedFDeriv ℝ 2 G (x, t) ![(0, 1), (0, 1)] :=
  _root_.Library.ProductSlice.deriv_deriv_timeSlice hG

/-! ### Space slices -/

/-! ### Curried functions `u : E → ℝ → F` -/

variable {u : E → ℝ → F}

end NormedSpace

section InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {t : ℝ} {ι : Type*} [Fintype ι]

/-- Laplacian of the space slice via an orthonormal basis `b` of `E`:
`Δ(G(·,t))(x) = ∑ᵢ D²G(x,t)[(bᵢ,0),(bᵢ,0)]` for `G` of class `C²` at `(x, t)`. -/
theorem laplacian_spaceSlice {G : E × ℝ → F} (hG : ContDiffAt ℝ 2 G (x, t))
    (b : OrthonormalBasis ι ℝ E) :
    Δ (fun y => G (y, t)) x = ∑ i, iteratedFDeriv ℝ 2 G (x, t) ![(b i, 0), (b i, 0)] :=
  _root_.Library.ProductSlice.laplacian_spaceSlice hG b

end InnerProductSpace

end ProductSlice

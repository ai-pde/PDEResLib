/-
# Bridging the project Laplacians to Mathlib's `Δ`

Blueprint chapter: `blueprint/src/chapters/PDE_Basics_LaplacianBridge.tex`.

The project carries three Laplacian definitions, all of the form "trace of
the Fréchet derivative of the gradient" (or its basis-sum expansion):

* `Heat.laplacian` (trace form, on `EuclideanSpace ℝ (Fin n)`), with a
  `Within` variant;
* `GeneralizedDivergenceStandalone.laplacian` (orthonormal-basis-sum form,
  on `EN m = WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`);
* the root-namespace `laplacian` (trace form fixed at `E = EuclideanSpace ℝ
  (Fin 3)`, defined in `PDE/Basics/Laplace/CalculusBasic.lean` — the copy
  consumed by `IsHarmonic` and the 3-D Laplace development).

Mathlib's `Δ` (`Mathlib/Analysis/InnerProductSpace/Laplacian.lean`) is the
second iterated derivative applied to the canonical covariant tensor.  This
file records the bridge lemmas identifying the project Laplacians with `Δ`,
so new developments can be stated in Mathlib's API (and consume its
`Harmonic/` shelf).  The two global identifications are *unconditional*: a
non-differentiable map has `fderiv = 0`, and both sides are images of the
same (possibly zero) total-derivative object.  The within-set form needs
`UniqueDiffOn ℝ s` and `x ∈ s` (forced by `comp_fderivWithin`).
-/
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernelExtensions
import PDEResearchLib.Toolkit.Calculus.Differentiation.EuclideanDifferentialOperators
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.GeneralizedDivergence
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

open Heat

namespace Basics

namespace GeneralizedDivergenceStandalone

/-- **Basis-sum form equals Mathlib's Laplacian** (`lem:laplacian-bridge-gds`).
For every `u : ℝᵐ⁺¹ → ℝ` (product model `ℝᵐ × ℝ` with the `ℓ²` norm) and
every `x`, unconditionally,
`Σᵢ ⟪D(∇u)(x) eᵢ, eᵢ⟫ = Δ u x`. -/
lemma laplacian_eq_mathlib {m : ℕ}
    (u : _root_.GeneralizedDivergenceStandalone.EN m → ℝ)
    (x : _root_.GeneralizedDivergenceStandalone.EN m) :
    _root_.GeneralizedDivergenceStandalone.laplacian u x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis u]
  unfold _root_.GeneralizedDivergenceStandalone.laplacian
    _root_.GeneralizedDivergenceStandalone.div
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hgrad : (fun y => gradient u y) =
      ⇑(toDual ℝ (_root_.GeneralizedDivergenceStandalone.EN m)).symm ∘ fderiv ℝ u := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv]
  exact toDual_symm_apply

end GeneralizedDivergenceStandalone

end Basics

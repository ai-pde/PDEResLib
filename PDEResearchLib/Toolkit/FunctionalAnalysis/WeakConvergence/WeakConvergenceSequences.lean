import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.FourierSeriesReal
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

/-!
# Weak convergence of sequences: strong ⇒ weak, and orthonormal sequences

`xₙ ⇀ x` in a normed space `X` means `ℓ(xₙ) → ℓ(x)` for every continuous linear functional `ℓ`.
Strong convergence implies weak convergence. In a Hilbert space an orthonormal sequence converges
weakly to `0` (Bessel's inequality) but not strongly (its terms have norm `1`). Examples:
`sin(nx)` in `L²(0,2π)` (orthogonal, `‖sin(n·)‖² = π`) and the standard basis of `ℓ²`.
-/

open Filter Topology MeasureTheory Real
open scoped InnerProductSpace

namespace WeakConv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Weak convergence** `xₙ ⇀ x`: `ℓ(xₙ) → ℓ(x)` for every `ℓ ∈ X*`. -/
def WeakTendsto (x : ℕ → X) (x₀ : X) : Prop :=
  toolkit_unfold% (_root_.Library.WeakConv.WeakTendsto x x₀)

/-- **Strong convergence implies weak convergence.** -/
theorem weakTendsto_of_tendsto {x : ℕ → X} {x₀ : X} (h : Tendsto x atTop (𝓝 x₀)) :
    WeakTendsto x x₀ :=
  _root_.Library.WeakConv.weakTendsto_of_tendsto h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### The example `sin(nx)` in `L²(0, 2π)` -/

/-- `sin(nx)` as an element of `L²(0,2π)` (the measure `volume.restrict (Ioc 0 (2π))`). -/
noncomputable def sinL2 (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
  toolkit_unfold% (_root_.Library.WeakConv.sinL2 n)

/-! ### Another example: the standard basis of `ℓ²` -/

end WeakConv

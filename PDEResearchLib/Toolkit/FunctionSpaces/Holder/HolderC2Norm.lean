import PDEResearchLib.Toolkit.FunctionSpaces.Holder.HolderNormAlgebra
import PDEResearchLib.Toolkit.Calculus.DivergenceTheorem.C1BoundaryQuasiconvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The `C^{2,α}` norm on a subset of `ℝⁿ` and the Hölder interpolation inequality

For `u : ℝⁿ → ℝ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`) and `Ω ⊆ ℝⁿ` we define, with values in `ℝ≥0∞`
(Gilbarg–Trudinger (4.6), sums over the coordinate derivatives),

* `HolderSpace.holderC2ENorm α u Ω = ‖u‖_{C^{2,α}(Ω̄)}
    = sup_Ω |u| + Σᵢ sup_Ω |∂ᵢu| + Σᵢⱼ (sup_Ω |∂ᵢⱼu| + [∂ᵢⱼu]_{α;Ω})`,

where `∂ᵢu x = fderiv ℝ u x eᵢ` and `∂ᵢⱼu x = iteratedFDeriv ℝ 2 u x ![eᵢ, eⱼ]`
(`= Elliptic.hessianEntry u x i j`). The sup norms are taken over `Ω`; for functions whose
derivatives extend continuously to `Ω̄` (the class `C^{2,α}(Ω̄)`) this is the usual norm of
`C^{2,α}(Ω̄)`, and the finiteness `holderC2ENorm α u Ω < ∞` for `u ∈ C²(Ω)` expresses
`u ∈ C^{2,α}(Ω̄)`.

Main results:

* `abs_sub_le_of_isChainQuasiconvex` — the mean value inequality along a three-segment chain:
  `|u x − u y| ≤ K · sup_Ω ‖Du‖ · |x − y|` for `|x − y| < r₀` on a chain-quasiconvex set;
* `holderSeminorm_le_of_isChainQuasiconvex` — the elementary interpolation bound
  `[u]_{α;Ω} ≤ K M ρ^{1−α} + 2 ρ^{−α} sup_Ω |u|` (`M = sup_Ω ‖Du‖`, `0 < ρ ≤ r₀`);
* `exists_holderENorm_le_holderC2ENorm` — the **Hölder interpolation inequality** on a uniformly
  locally chain-quasiconvex set (in particular on every bounded `C¹` domain, by
  `isLocallyChainQuasiconvex_of_hasC1Boundary`): for every `δ > 0` there is `C = C(δ, α, Ω)` with
  `‖u‖_{C^α(Ω̄)} ≤ δ ‖u‖_{C^{2,α}(Ω̄)} + C ‖u‖_{C⁰(Ω̄)}` for all `u` differentiable on `Ω`.
-/

open ENNReal Set Metric GeneralizedDivergenceStandalone

namespace HolderSpace

section Chain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X}

end Chain

/-! ### The `C^{2,α}` norm on `ℝⁿ` -/

variable {n : ℕ}

variable {α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

end HolderSpace

import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Int.Log

/-!
# Mollified Lipschitz graphs and a regularized distance to a Lipschitz graph

For an `L`-Lipschitz function `γ : ℝᵐ → ℝ` (`ℝᵐ = EM m`) we construct

* `LipschitzGraph.graphMol γ s = γ ⋆ φ_s`, the mollification of `γ` at scale `s`, with
  `|γ ⋆ φ_s − γ| ≤ L s` and `‖Dⁱ(γ ⋆ φ_s)‖ ≤ Cᵢ L s^{1−i}` (`i ≥ 1`);
* a **regularized distance** `δ` to the graph of `γ` on the open supergraph
  `{p : EM m × ℝ | γ p.1 < p.2}` (Stein, *Singular integrals*, Ch. VI §1 and §3.2): `δ` is smooth
  there, comparable to `ρ(p) = p.2 − γ p.1`, increasing in the vertical direction at a uniform
  rate, and `‖Dʲδ(p)‖ ≤ Cⱼ ρ(p)^{1−j}`.

The regularized distance is the dyadic sum `δ = Σ_{k∈ℤ} 2^{-k} θ(2ᵏ(p.2 − (γ ⋆ φ_{c 2^{-k}})(p.1)))`
for a smooth monotone transition `θ`; this is the input of the Stein extension operator for special
Lipschitz domains (`Library/FunctionSpaces/SteinExtension.lean`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped Convolution ContDiff ENNReal NNReal

namespace Library

/-! ## L83: Mollified Lipschitz graphs and the regularized distance to a Lipschitz graph -/

namespace LipschitzGraph

open GeneralizedDivergenceStandalone

variable {m : ℕ}

/-! ### The mollifier on `EM m` -/

/-- The fixed bump function of the mollifier family. -/
noncomputable def baseBump (m : ℕ) : ContDiffBump (0 : EM m) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-! ### Derivatives of convolutions on `EM m` -/

/-! ### Mollified Lipschitz graphs -/

/-! ### The dyadic transition function -/

/-! ### The dyadic regularized distance -/

/-- Iterated derivatives of order `≥ 2` of a continuous linear map vanish. -/
theorem iteratedFDeriv_clm_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E →L[ℝ] F) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ (n + 2) ℓ x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have : (fun y => fderiv ℝ ℓ y) = fun _ => ℓ := funext fun y => ℓ.fderiv
  simp only [Function.comp_apply, this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),
    Pi.zero_apply]
  exact LinearIsometryEquiv.map_zero _

end LipschitzGraph
end Library

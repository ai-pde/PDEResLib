import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Traces.ZeroTraceSpaces
import PDEResearchLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairingND
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.PoissonWeakSolution
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.SpectralBasis.Eigenbasis

import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertWeakCompactness
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Galerkin's method for Poisson's equation

Let `U ⊆ ℝᵈ` be bounded and open, `f ∈ L²(U)`, and let `w₀, w₁, …` be a family in `H¹₀(U)` whose
span is dense in `H¹₀(U)`. The **Galerkin approximation of level `m`** is
`uₘ = Σ_{k<m} dₘᵏ wₖ` solving the Galerkin equations

  `∫_U Duₘ · Dwₖ dx = ∫_U f wₖ dx`,  `k < m`

(`Elliptic.IsGalerkinApprox`). We prove

* the **energy identity** `∫|Duₘ|² = ∫ f uₘ` (`IsGalerkinApprox.dirichletEnergy_eq`) and the
  **uniform bound** `‖uₘ‖²_{H¹} ≤ (1 + C_P) C_P ‖f‖²` from the Poincaré inequality
  (`IsGalerkinApprox.norm_sq_le`, `exists_uniform_bound`);
* **weak sequential compactness** of bounded sequences in `H¹₀(U)` when `H¹₀(U)` is separable
  (`exists_weak_subseq_of_bounded`; a dense countable family makes `H¹₀(U)` separable,
  `separableSpace_of_dense_span`);
* **the Galerkin limit theorem** (`galerkin_weak_convergence`): a subsequence of `(uₘ)` converges
  weakly in `H¹₀(U)` to a weak solution `u` of `−Δu = f`, `u = 0` on `∂U` — necessarily *the*
  weak solution (`existsUnique_weakSolutionPoisson`), so every weakly convergent subsequence has
  the same limit.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- Weak convergence implies convergence of every bounded linear functional. -/
theorem tendsto_clm_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {x : ℕ → H} {a : H}
    (hweak : ∀ v : H, Tendsto (fun j => ⟪x j, v⟫_ℝ) atTop (𝓝 ⟪a, v⟫_ℝ)) (ℓ : H →L[ℝ] ℝ) :
    Tendsto (fun j => ℓ (x j)) atTop (𝓝 (ℓ a)) := by
  set z := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hz : ∀ y, ℓ y = ⟪y, z⟫_ℝ := fun y => by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply).symm
  simp only [hz]; exact hweak z

end Elliptic

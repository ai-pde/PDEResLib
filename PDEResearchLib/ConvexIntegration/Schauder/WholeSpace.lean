import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSecondDerivative
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.SingularIntegralHolderWholeSpace
import PDEResearchLib.ConvexIntegration.Schauder.WholeSpaceAux
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Schauder theory, IV: the Hölder estimate for the Laplacian on `ℝⁿ`

For `w ∈ C_c^∞(ℝⁿ)` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`, Euclidean metric), `n ≥ 1` and
`α ∈ (0, 1)`:

  `[∂ᵢ∂ⱼ w]_α ≤ C(n, α) [Δw]_α`     (`exists_wholeSpace_estimate`),

with `∂ᵢ∂ⱼ w = CZLaplacian.coordHessian w i j` and `Δw = CZLaplacian.laplacianCoord w` from
the Toolkit. The proof writes `∂ᵢ∂ⱼ w` as a limit of convolutions of `Δw` with truncated
Calderón–Zygmund kernels (the off-diagonal and trace-free parts of the Hessian of the Newtonian
potential, plus a multiple of an approximate identity for `i = j`) and applies the uniform Hölder
bound for singular integrals `norm_conv_sub_conv_le` of
`Toolkit/HarmonicAnalysis/CalderonZygmund/SingularIntegralHolderWholeSpace.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Schauder

/-- The Hölder norm of each coordinate Hessian of a smooth compactly supported function is
controlled by the Hölder norm of its Laplacian, with a constant uniform in the coordinate pair. -/
theorem exists_wholeSpace_estimate {n : ℕ} (hn : 1 ≤ n) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ i j : Fin n,
        eHolderNorm α (CZLaplacian.coordHessian w i j)
          ≤ C * eHolderNorm α (CZLaplacian.laplacianCoord w) := by
  classical
  have hall : ∀ ij : Fin n × Fin n, ∃ C : ℝ≥0, ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ w → HasCompactSupport w →
        eHolderNorm α (CZLaplacian.coordHessian w ij.1 ij.2)
          ≤ C * eHolderNorm α (CZLaplacian.laplacianCoord w) :=
    fun ij => WholeSpaceAux.exists_holder_pair hn hα0 hα1 ij.1 ij.2
  choose Cf hCf using hall
  refine ⟨∑ ij : Fin n × Fin n, Cf ij, fun w hw hwc i j => ?_⟩
  have hle : Cf (i, j) ≤ ∑ ij : Fin n × Fin n, Cf ij :=
    Finset.single_le_sum (f := Cf) (fun _ _ => bot_le) (Finset.mem_univ (i, j))
  calc eHolderNorm α (CZLaplacian.coordHessian w i j)
      ≤ Cf (i, j) * eHolderNorm α (CZLaplacian.laplacianCoord w) := hCf (i, j) w hw hwc
    _ ≤ _ := by gcongr

end Schauder

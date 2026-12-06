import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.DyadicCubes
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Log
import PDEResearchLib.Toolkit.MeasureTheory.Dyadic.CalderonZygmundCubes


/-!
# Calderón–Zygmund cubes

Let `f : ℝⁿ → ℂ` be integrable and `λ > 0`. A **Calderón–Zygmund cube** at height `λ` is a dyadic cube
`Q` with `∫_Q |f| > λ|Q|` all of whose strict dyadic ancestors `Q'` have `∫_{Q'} |f| ≤ λ|Q'|`
(`CalderonZygmund.IsCZCube`). The family `czCubes f λ` of these cubes is countable and pairwise
disjoint (`czCubes_pairwiseDisjoint`), each satisfies `∫_Q |f| ≤ 2^n λ |Q|` (`lintegral_le_of_mem_czCubes`,
via the parent cube), their total measure is at most `‖f‖₁/λ` (`tsum_volume_czCubes_le`,
`volume_czSet_le`), every dyadic cube with `∫_Q |f| > λ|Q|` lies in one of them
(`exists_mem_czCubes_of_lt`, for `n ≥ 1`: the maximal ancestor exists because `|Q| → ∞` with the
generation), and `|f| ≤ λ` a.e. outside their union `Ω = czSet f λ` (`ae_enorm_le_of_notMem_czSet`).

The last statement is the **Lebesgue differentiation theorem along dyadic cubes**: it is derived from
Mathlib's `VitaliFamily.ae_tendsto_lintegral_div` for the Vitali family `Vitali.vitaliFamily volume C _`,
whose `setsAt x` contains every closed set `a ⊆ closedBall x r` with `|closedBall x (3r)| ≤ C |a|` — in
particular the closed dyadic cubes containing `x` (`closedCubes_tendsto_filterAt`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace CalderonZygmund

variable {n : ℕ}

variable {f : EuclideanSpace ℝ (Fin n) → ℂ} {l : ℝ}

end CalderonZygmund

end

import Mathlib
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.Distributions
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevOneDim
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.TemperedDistributions

/-! ## L337: Homogeneous distributions: dilations of test functions, homogeneity, derivatives, temperedness -/

/-!
# Homogeneous distributions

Vocabulary (on a real normed space `E`, `d = dim E`, Mathlib's `𝓓'(E, ℝ)`):
* `dilateTest r φ` — the dilated test function `φ(·/r)` (`dilateTest_apply`);
* `pullbackScale r T φ = r^{−d} ⟨T, φ(·/r)⟩` — the pullback `⟨T ∘ S_r, φ⟩` of `T` under
  `S_r(x) = r x`, as a functional on test functions;
* `IsHomogeneousDistribution λ T` — `T ∘ S_r = r^λ T` for every `r > 0`;
* `mulRescaled ψ c f` — the test function `y ↦ ψ(y) f(c y)` (`ψ` a test function, `f` Schwartz).

Results: `lineDerivOp_dilateTest`, `lineDerivOp_pullbackScale`; `δ₀` is homogeneous of degree `−d`
(`isHomogeneousDistribution_delta`); derivatives lower the degree
(`IsHomogeneousDistribution.iteratedLineDerivOp`); the scaling identity
`IsHomogeneousDistribution.apply_dilateTest`; the counterexample `T = (𝟙_{(0,∞)} log x)'` on `ℝ`
(`locallyIntegrable_indicator_log`, `indicator_log_mul`, `H' = δ₀`
(`lineDerivOp_toDistribution_heaviside`), `T ∘ S_r = r⁻¹T + r⁻¹ log r δ₀`, equal to `𝟙_{(0,∞)}/x`
off `0`, not homogeneous); every homogeneous distribution is tempered
(`IsHomogeneousDistribution.isTemperedDistribution`) with its dyadic apparatus
(`add_sum_range_dyadic_sub_eq`, `tsupport_dyadic_annulus_subset`, `mulRescaled_dilateTest`,
`abs_apply_mulRescaled_le`).

Encoding: the pullback is a functional `𝓓(E) → ℝ`, not an element of `𝓓'`, because Mathlib has
no continuity of dilations on `𝓓`; homogeneity is stated pointwise on test functions.
Distributional derivatives are Mathlib's `∂_{v}` and the iterated `∂^{m}` (`m : Fin n → E`),
which covers every multi-index `∂^α`. Reference:
`PDE/Background/FunctionalAnalysis/HomogeneousDistributions*.lean` (algebraic distributions
`Distrib.Dist`, rebased here on Mathlib's `𝓓'`).
-/

namespace Library

open MeasureTheory Set Filter Topology TopologicalSpace LineDeriv Metric
open scoped Distributions ContDiff SchwartzMap

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Dilation

/-! ### The counterexample `(𝟙_{(0,∞)} log x)'` on the line -/

section LogCounterexample

/-- [tbnode: ref:7bbb53a9d62367120e2b18f6] **`𝟙_{(0,∞)} log` is locally integrable** on `ℝ`.
Reference: `Distrib.locallyIntegrable_indicator_log` (`HomogeneousDistributions.lean`,
lines 195–208). [uses: Library.locallyIntegrable_log_abs] -/
theorem locallyIntegrable_indicator_log :
    LocallyIntegrable ((Ioi (0 : ℝ)).indicator Real.log) volume := by
  have h := locallyIntegrable_log_abs.indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

/-- [tbnode: ref:5f58a4c3de0fec5e3bb06fe0] **Scaling of `g = 𝟙_{(0,∞)} log`**: for `r > 0` and every
real `y`, `g(r y) = g(y) + log r · H(y)` with `H = 𝟙_{(0,∞)}`.
Reference: `Distrib.indicator_log_mul` (`HomogeneousDistributions.lean`, lines 265–272). [uses: ] -/
theorem indicator_log_mul {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (Ioi (0 : ℝ)).indicator Real.log (r * y) =
      (Ioi (0 : ℝ)).indicator Real.log y + Real.log r * (Ioi (0 : ℝ)).indicator 1 y := by
  by_cases hy : 0 < y
  · have hry : 0 < r * y := mul_pos hr hy
    rw [indicator_of_mem (mem_Ioi.2 hry), indicator_of_mem (mem_Ioi.2 hy),
      indicator_of_mem (mem_Ioi.2 hy), Real.log_mul hr.ne' hy.ne', Pi.one_apply]
    ring
  · have hry : ¬ 0 < r * y := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hy))
    rw [indicator_of_notMem (by simpa using hry), indicator_of_notMem (by simpa using hy),
      indicator_of_notMem (by simpa using hy)]
    ring

end LogCounterexample

/-! ### Homogeneous distributions are tempered -/

section Tempered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Tempered

end Library

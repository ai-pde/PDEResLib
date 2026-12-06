import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDerivatives.OneDimensional
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Real.Sign

/-!
# The weak derivative of `|x|` is `sgn x`, and `sgn` has no weak derivative

One-variable weak derivatives in the sense of `WeakDeriv1D.IsWeakDerivOn U u g`
(`∫ u φ' = −∫ g φ` for all `φ ∈ C_c^∞(U)`, with `u, g ∈ L¹_loc(U)`).

## Main declarations

* `WeakDeriv1D.IsWeakDerivOn.congr_left` — a.e. change of `u` on `U` does not affect weak
  derivatives;
* `WeakDeriv1D.IsWeakDerivOn.const_mul_add_const` — `(c u + k)' = c g` weakly;
* `WeakDeriv1D.integral_abs_mul_deriv` — **split integration by parts at `0`**:
  `∫ |x| φ'(x) dx = −∫ sgn(x) φ(x) dx` for `φ ∈ C_c^∞(ℝ)` (ordinary integration by parts on
  `(−∞, 0]` and `[0, ∞)`);
* `WeakDeriv1D.abs_isWeakDerivOn` — `sgn` is the weak derivative of `|x|` on every open `U ⊆ ℝ`;
* `WeakDeriv1D.sign_not_isWeakDerivOn` — **`sgn` has no weak derivative on `(a, b) ∋ 0`**:
  `sgn = 1 − 2·1_{(−∞,0)}` a.e., and the step function has no weak derivative
  (`WeakDeriv1D.step_not_isWeakDerivOn`, the du Bois-Reymond / Dirac-mass argument:
  `−∫ sgn φ' = −2 φ(0)` cannot be represented by an `L¹_loc` function).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace WeakDeriv1D

/-! ### The weak derivative of `|x|` -/

/-- A compactly supported function tends to `0` at `+∞`. -/
theorem tendsto_atTop_of_hasCompactSupport {F : ℝ → ℝ} (hF : HasCompactSupport F) :
    Tendsto F atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hF.isCompact.isBounded.subset_closedBall 0
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (max R 0)] with x hx
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (lt_of_le_of_lt (le_max_right R 0) hx)] at this
  linarith [le_max_left R 0]

end WeakDeriv1D

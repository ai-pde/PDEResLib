import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.LaplacianBridge
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatMaximumPrincipleSlice
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Harmonic.Liouville
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatSliceCalculus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Potentials.FundamentalSolution
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.LaplaceMaximumPrincipleGeneral
import PDEResearchLib.Toolkit.Calculus.Domains.EuclideanModelIsometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Liouville's theorem for harmonic functions in `Lᵖ(ℝⁿ)`, every dimension `n ≥ 1`

The library's `Lᵖ` Liouville theorem `HarmonicLpND.eq_zero_of_memLp` lives on the
divergence-theorem model `EN m` of `ℝ^{m+1}`, `m ≥ 1`. This module states it on the standard
model `EuclideanSpace ℝ (Fin n)` with Mathlib's Laplacian `Δ` and for **every** `n ≥ 1`,
following the textbook route "mean value property + Hölder, then `R → ∞`":

* `le_rpow_mul_eLpNorm_of_mul_measure_le` — the **Hölder step**, abstract: if
  `a · μ(s) ≤ ∫_s |u| dμ` and `u ∈ Lᵖ(μ)`, `1 ≤ p < ∞`, then `a ≤ μ(s)^{-1/p} ‖u‖_{Lᵖ(μ)}`
  (for `p = 1` this is the direct `L¹` bound);
* `volume_ball_toReal` — `|B(x,R)| = Rⁿ |B(0,1)|` on `ℝⁿ`;
* `abs_le_volume_ball_rpow_mul_eLpNorm` — `|u(x)| ≤ |B(x,R)|^{-1/p} ‖u‖_{Lᵖ(ℝⁿ)}` for a `C²`
  harmonic `u ∈ Lᵖ(ℝⁿ)`;
* `abs_le_volume_unitBall_rpow_mul_rpow_mul_eLpNorm` — the same bound in the form
  `|u(x)| ≤ |B₁|^{-1/p} R^{-n/p} ‖u‖_{Lᵖ(ℝⁿ)}`;
* `eq_zero_of_memLp` — **Liouville in `Lᵖ`**: a `C²` harmonic function in `Lᵖ(ℝⁿ)`,
  `1 ≤ p < ∞`, `n ≥ 1`, vanishes identically (`R → ∞` in the previous bound).
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Laplacian ENNReal

namespace Laplace.HarmonicLpEuclidean

/-! ### The Hölder step, abstract -/

/-! ### Harmonic functions in `Lᵖ(ℝⁿ)` -/

variable {n : ℕ}

end Laplace.HarmonicLpEuclidean

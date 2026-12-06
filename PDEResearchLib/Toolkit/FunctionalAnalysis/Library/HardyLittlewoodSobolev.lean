import Mathlib

/-! ## L348: The Hardy–Littlewood–Sobolev inequality: the inequality as a hypothesis on test functions and the scaling exponent `p = 2n/(2n − λ)` -/

/-!
# The Hardy–Littlewood–Sobolev inequality and its scaling exponent

`HLSInequality μ λ p C` is the statement of the Hardy–Littlewood–Sobolev (HLS) inequality with
exponent `p`, kernel exponent `λ` and constant `C`, for smooth compactly supported functions:

  `∫∫ f(x) g(y) / |x − y|^λ dμ(y) dμ(x) ≤ C ‖f‖_{L^p} ‖g‖_{L^p}`   for all `f, g ∈ C_c^∞(E)`.

Mathlib does not prove HLS; textbook problems supply it as a hypothesis, and the Library uses it in
that form (`Library.Laplace.NewtonPot.eLpNorm_newton_le_of_hls`, …). `exponent_eq_of_hls` is the
scaling argument identifying `p`.

Reference: `PDE/Inequalities/HLSScalingExponent.lean`, `Laplace.NewtonianLp3D.HLS3`
(`PDE/Basics/Laplace/NewtonianPotentialLp3D.lean`).
-/

namespace Library

open MeasureTheory Module
open scoped ENNReal ContDiff

namespace Inequalities

/-- The exponent `6/5` of the HLS inequality in `ℝ³` is `≥ 1` (so `Lp ℝ (6/5) μ` is a normed
space). Reference: `LpSmoothTest.fact_one_le_six_div_five_ennreal`
(`PDE/Background/FunctionalAnalysis/LpSmoothTestFunctions.lean`, line 40). -/
instance fact_one_le_six_div_five_ennreal : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) :=
  ⟨by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num⟩

/-- The Sobolev exponent `6 = 2^*` in `ℝ³` is `≥ 1`. Reference:
`LpSmoothTest.fact_one_le_six_ennreal` (same file, line 45). -/
instance fact_one_le_six_ennreal : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

end Inequalities

end Library

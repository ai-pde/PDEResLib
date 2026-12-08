import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap

open Set
open scoped Pointwise


/-!
# The Maximum Principle for the Heat Equation on a Finite Interval

## Main Result

* `heat_maximum_principle_finite_interval`: The (weak) maximum principle states that the maximum
  value of a solution to the heat equation on a finite space-time domain agrees with either the maximum
  at the initial time or on the spatial boundary.

## References

This formalizes Theorem 7.7.
-/

open Set Filter Topology Real


namespace HeatEquation

variable (l T α : ℝ)
variable (hl : 0 < l) (hT : 0 < T) (hα : 0 < α)

------------------------------------------------------------------
  -- Theorem:
  --
  --Suppose u ∈ C²(Ω_T) and u satisfies the heat equation in the interior
  --of Ω_T. Then max_{S_boundary} u = max_{Ω_T} u.
  --
------------------------------------------------------------------

/-- Assume `0 < T`, `f` is continuously differentiable on `Icc 0 T`, and `IsLocalMaxOn f (Icc 0 T)
T`. Then `derivWithin f (Icc 0 T) T` is nonnegative. -/
lemma deriv_nonneg_of_isLocalMaxOn_Icc_right
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hC1 : ContDiffOn ℝ 1 f (Icc 0 T))
    (hmax : IsLocalMaxOn f (Icc 0 T) T) :
    0 ≤ derivWithin f (Icc 0 T) T := by

    have hdiff := (hC1 T ⟨hT.le, le_rfl⟩).differentiableWithinAt one_ne_zero

    have hy : (-T : ℝ) ∈ posTangentConeAt (Icc 0 T) T := by
      apply mem_posTangentConeAt_of_segment_subset
      rintro _ ⟨c, d, hc, hd, hsum, rfl⟩
      simp only [smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩

    have hnonpos := hmax.hasFDerivWithinAt_nonpos hdiff.hasFDerivWithinAt hy

    have hEq : fderivWithin ℝ f (Icc 0 T) T (-T) = derivWithin f (Icc 0 T) T * -T := by
      rw [show (-T : ℝ) = -T • 1 by simp, map_smul]
      simp [fderivWithin_derivWithin, mul_comm]

    rw [hEq] at hnonpos
    nlinarith


end HeatEquation

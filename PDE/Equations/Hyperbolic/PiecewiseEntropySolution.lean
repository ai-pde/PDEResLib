import PDE.Equations.Hyperbolic.RankineHugoniot

/-!
# Piecewise smooth entropy solutions of scalar conservation laws

A function that is a classical solution of `u_t + F(u)_x = 0` on each side of a `C¹` curve
`x = s(t)`, whose one-sided limits satisfy the Rankine–Hugoniot relation `s'[u] = [F(u)]`, and
which satisfies the Lax entropy condition `u_L ≥ u_R` (convex flux) along the curve, is a
*piecewise smooth entropy solution*.
-/

open Set Filter Topology

namespace Hyperbolic

/-- **Piecewise smooth entropy solution** of `u_t + F(u)_x = 0` for `t > 0`, with smooth pieces
`uL` (on `x < s(t)`) and `uR` (on `x > s(t)`) and a `C¹` shock curve `s`. -/
structure IsPiecewiseEntropySolution (F : ℝ → ℝ) (s : ℝ → ℝ) (uL uR : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Prop where
  eq_left : ∀ x t, 0 < t → x < s t → u x t = uL x t
  eq_right : ∀ x t, 0 < t → s t < x → u x t = uR x t
  pde_left : ∀ x t, 0 < t → x < s t →
    deriv (fun τ => uL x τ) t + deriv F (uL x t) * deriv (fun ξ => uL ξ t) x = 0
  pde_right : ∀ x t, 0 < t → s t < x →
    deriv (fun τ => uR x τ) t + deriv F (uR x t) * deriv (fun ξ => uR ξ t) x = 0
  rankineHugoniot : ∀ t, 0 < t →
    deriv s t * (uL (s t) t - uR (s t) t) = F (uL (s t) t) - F (uR (s t) t)
  entropy : ∀ t, 0 < t → uR (s t) t ≤ uL (s t) t

end Hyperbolic

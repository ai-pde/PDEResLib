import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits used to choose the parameters of a convex-integration step

The error terms of a step are of the form `C/λ`, `(C/λ)^s` or `C μ^e` with `e < 0`; they tend to `0`
and can be made smaller than any prescribed `ε > 0` by choosing the oscillation `λ ∈ ℕ` or the
concentration `μ` large (used in both formalized papers of Modena–Székelyhidi).
-/

open Filter Topology

namespace ConvexIntegration

/-- `(fun l : ℕ => C / (l : ℝ))` converges to `0` at infinity. -/
theorem tendsto_const_div_nat (C : ℝ) : Tendsto (fun l : ℕ => C / (l : ℝ)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat C

/-- If `0 < s`, then `(fun l : ℕ => (C / (l : ℝ)) ^ s)` converges to `0` at infinity. -/
theorem tendsto_const_div_nat_rpow (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun l : ℕ => (C / (l : ℝ)) ^ s) atTop (𝓝 0) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat C).rpow_const (Or.inr hs.le)
  rwa [Real.zero_rpow hs.ne'] at this

/-- If `e < 0`, then `(fun μ : ℝ => C * μ ^ e)` converges to `0` at infinity. -/
theorem tendsto_const_mul_rpow_atTop (C : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (fun μ : ℝ => C * μ ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (neg_pos.2 he)).const_mul C
  rwa [mul_zero, neg_neg] at this

/-- If `e < 0`, then `(fun μ : ℝ => μ ^ e)` converges to `0` at infinity. -/
theorem tendsto_rpow_atTop_of_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun μ : ℝ => μ ^ e) atTop (𝓝 0) := by
  have := tendsto_rpow_neg_atTop (neg_pos.2 he)
  rwa [neg_neg] at this

/-- A function tending to `0` is eventually `≤ c` for every `c > 0`. -/
theorem eventually_le_of_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) {c : ℝ} (hc : 0 < c) : ∀ᶠ a in l, f a ≤ c :=
  hf.eventually (eventually_le_nhds hc)

end ConvexIntegration

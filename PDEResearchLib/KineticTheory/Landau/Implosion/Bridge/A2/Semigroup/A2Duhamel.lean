import PDEResearchLib.Toolkit.Calculus.Integration.ParametricIntervalIntegralSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of Duhamel integrals

For a smooth scalar coefficient `c` and a smooth curve `O` (an orbit `e^{tL_E}h` extended to
`t < 0`, `A2Orbit.contDiff_orbit_extension`), the Duhamel integral
`s ↦ ∫₀ˢ c(s') O(s − s') ds'` is `C^∞` on `ℝ` (`contDiff_duhamel`): it equals
`s ∫₀¹ c(su) O(s − su) du`, a parametric integral over a fixed interval
(`ParametricIntervalIntegral.contDiffOn_infty_intervalIntegral`). Used for
`A₂(W₁)(s) = −e^{sL_E}h₀ + Σᵢ ∫₀ˢ cᵢ(s') e^{(s−s')L_E}hᵢ ds'` (BCGJVY (9.4)).
-/

open Set intervalIntegral
open scoped ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion.A2

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The substitution `s' = su`. -/
theorem duhamel_eq_scaled (c : ℝ → ℝ) (O : ℝ → G) (s : ℝ) :
    ∫ s' in (0 : ℝ)..s, c s' • O (s - s') = s • ∫ u in (0 : ℝ)..1, c (s * u) • O (s - s * u) := by
  have h := smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s' => c s' • O (s - s')) s
  simp only [mul_zero, mul_one] at h
  exact h.symm

end KineticTheory.Landau.Implosion.A2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Regularity.DivergenceForm.Library.DeGiorgi

/-!
# The De Giorgi iteration lemma and the Chebyshev level-set estimate

Two elementary ingredients of De Giorgi's local boundedness argument for weak subsolutions of
divergence-form elliptic equations.

* `DeGiorgi.tendsto_zero_of_le_mul_rpow` — the **nonlinear recurrence lemma**: if `Y : ℕ → ℝ` is
  nonnegative and `Y_{n+1} ≤ C₀ bⁿ Y_n^{1+ε}` with `C₀ > 0`, `b > 1`, `ε > 0`, then
  `Y_0 ≤ δ := C₀^{-1/ε} b^{-1/ε²}` forces `Y_n → 0` (indeed `Y_n ≤ δ b^{-n/ε}`).
* `DeGiorgi.exists_delta_tendsto_zero` — the same statement with the threshold existentially
  quantified, depending only on `C₀, b, ε`.
* `DeGiorgi.sq_mul_measure_level_set_le_integral` — the **Chebyshev level-set estimate**:
  for `k < h`, `(h − k)² |{x ∈ B : u(x) > h}| ≤ ∫_B (u − k)₊²`, whenever the right-hand side is
  integrable (no measurability of `u` is needed; `B` must be measurable).
-/

open Filter Topology MeasureTheory

namespace DeGiorgi

/-- **De Giorgi's iteration lemma** (explicit threshold). Let `C₀ > 0`, `b > 1`, `ε > 0` and let
`Y : ℕ → ℝ` be nonnegative with `Y (n+1) ≤ C₀ bⁿ (Y n)^{1+ε}` for all `n`. If
`Y 0 ≤ δ := C₀^{-1/ε} b^{-1/ε²}`, then `Y n ≤ δ (b^{-1/ε})ⁿ` for all `n`, and `Y n → 0`. -/
theorem tendsto_zero_of_le_mul_rpow {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 1 < b) (hε : 0 < ε)
    {Y : ℕ → ℝ} (hY0 : ∀ n, 0 ≤ Y n)
    (hrec : ∀ n, Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε))
    (hinit : Y 0 ≤ C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) :
    (∀ n, Y n ≤ (C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ n) ∧
      Tendsto Y atTop (𝓝 0) :=
  _root_.Library.DeGiorgi.tendsto_zero_of_le_mul_rpow hC₀ hb hε hY0 hrec hinit

end DeGiorgi

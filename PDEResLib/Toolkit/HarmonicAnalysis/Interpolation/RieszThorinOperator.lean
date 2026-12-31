import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The Riesz–Thorin interpolation theorem for operators on `L^{p₀} + L^{p₁}` (statement)

Textbook form of the Riesz–Thorin theorem (Folland, *Real Analysis*, 6.27; Grafakos, *Classical
Fourier Analysis*, 1.3.4): let `(X, μ)`, `(Y, ν)` be σ-finite measure spaces,
`1 ≤ p₀, q₀, p₁, q₁ ≤ ∞`, and let `T` be a linear operator defined on `L^{p₀}(μ) + L^{p₁}(μ)`
with values in measurable functions on `Y`, such that

  `‖T f‖_{L^{q₀}} ≤ C₀ ‖f‖_{L^{p₀}}` for `f ∈ L^{p₀}`,
  `‖T f‖_{L^{q₁}} ≤ C₁ ‖f‖_{L^{p₁}}` for `f ∈ L^{p₁}`.

Then for `0 ≤ θ ≤ 1` and `1/p = (1−θ)/p₀ + θ/p₁`, `1/q = (1−θ)/q₀ + θ/q₁`,

  `‖T f‖_{L^q} ≤ C₀^{1−θ} C₁^θ ‖f‖_{L^p}` for every `f ∈ L^p`

(every `f ∈ L^p` lies in `L^{p₀} + L^{p₁}`, so `T f` is defined).

* `Interpolation.MemLpSum f p₀ p₁ μ` — `f ∈ L^{p₀} + L^{p₁}`.
* `Interpolation.RieszThorinOperator μ ν T p₀ q₀ p₁ q₁ C₀ C₁` — the theorem for the operator `T`,
  stated as a predicate (hypotheses → conclusion) so that it can be hypothesised exactly as the
  sources do ("by the Riesz–Thorin interpolation theorem …").  The operator is given as a map on
  *functions* `(X → ℂ) → (Y → ℂ)`; linearity is required only a.e. and only on
  `L^{p₀} + L^{p₁}`, and `T f` is required to be a.e. strongly measurable there.

This differs from the variant that concludes only for `f ∈ L^{p₀} ∩ L^{p₁}` (enough, e.g., for
the Hausdorff–Young inequality); the present form is the one needed when the interpolated estimate
is asserted on all of `L^p` (Young's convolution inequality via interpolation,
`Toolkit/MeasureTheory/Convolution/YoungInterpolation.lean`).  The theorem itself (Thorin's
three-lines argument) is not proved in this module.
-/

open MeasureTheory
open scoped ENNReal

namespace Interpolation

variable {X : Type*} [MeasurableSpace X]

/-- `f ∈ L^{p₀}(μ) + L^{p₁}(μ)`: `f = f₀ + f₁` with `f₀ ∈ L^{p₀}`, `f₁ ∈ L^{p₁}`. -/
def MemLpSum (f : X → ℂ) (p₀ p₁ : ℝ≥0∞) (μ : Measure X) : Prop :=
  ∃ f₀ f₁ : X → ℂ, MemLp f₀ p₀ μ ∧ MemLp f₁ p₁ μ ∧ f = f₀ + f₁

/-- A function in `L^{p₀}` is in the sum space `L^{p₀} + L^{p₁}`. -/
theorem MemLpSum.of_memLp_left {f : X → ℂ} {p₀ p₁ : ℝ≥0∞} {μ : Measure X} (hf : MemLp f p₀ μ) :
    MemLpSum f p₀ p₁ μ :=
  ⟨f, 0, hf, MemLp.zero, (add_zero f).symm⟩

/-- A function in `L^{p₁}` is in the sum space `L^{p₀} + L^{p₁}`. -/
theorem MemLpSum.of_memLp_right {f : X → ℂ} {p₀ p₁ : ℝ≥0∞} {μ : Measure X} (hf : MemLp f p₁ μ) :
    MemLpSum f p₀ p₁ μ :=
  ⟨0, f, MemLp.zero, hf, (zero_add f).symm⟩

/-- A function in the sum space is almost everywhere strongly measurable. -/
theorem MemLpSum.aestronglyMeasurable {f : X → ℂ} {p₀ p₁ : ℝ≥0∞} {μ : Measure X}
    (hf : MemLpSum f p₀ p₁ μ) : AEStronglyMeasurable f μ := by
  obtain ⟨f₀, f₁, h₀, h₁, rfl⟩ := hf
  exact h₀.aestronglyMeasurable.add h₁.aestronglyMeasurable

/-- **Riesz–Thorin interpolation theorem** for the operator `T` on `L^{p₀}(μ) + L^{p₁}(μ)`, as a
predicate: if `1 ≤ p₀, q₀, p₁, q₁ ≤ ∞`, `T` is (a.e.) linear on `L^{p₀} + L^{p₁}` with a.e.
strongly measurable values, and `‖T f‖_{q₀} ≤ C₀ ‖f‖_{p₀}` on `L^{p₀}`, `‖T f‖_{q₁} ≤ C₁ ‖f‖_{p₁}`
on `L^{p₁}`, then for `θ ∈ [0, 1]`, `1/p = (1−θ)/p₀ + θ/p₁`, `1/q = (1−θ)/q₀ + θ/q₁` and every
`f ∈ L^p`: `‖T f‖_q ≤ C₀^{1−θ} C₁^θ ‖f‖_p`. -/
def RieszThorinOperator {Y : Type*} [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ) (p₀ q₀ p₁ q₁ C₀ C₁ : ℝ≥0∞) : Prop :=
  1 ≤ p₀ → 1 ≤ q₀ → 1 ≤ p₁ → 1 ≤ q₁ →
  (∀ f : X → ℂ, MemLpSum f p₀ p₁ μ → AEStronglyMeasurable (T f) ν) →
  (∀ f g : X → ℂ, MemLpSum f p₀ p₁ μ → MemLpSum g p₀ p₁ μ → T (f + g) =ᵐ[ν] T f + T g) →
  (∀ (c : ℂ) (f : X → ℂ), MemLpSum f p₀ p₁ μ → T (c • f) =ᵐ[ν] c • T f) →
  (∀ f : X → ℂ, MemLp f p₀ μ → eLpNorm (T f) q₀ ν ≤ C₀ * eLpNorm f p₀ μ) →
  (∀ f : X → ℂ, MemLp f p₁ μ → eLpNorm (T f) q₁ ν ≤ C₁ * eLpNorm f p₁ μ) →
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ p q : ℝ≥0∞,
    p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ →
    q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ →
    ∀ f : X → ℂ, MemLp f p μ → eLpNorm (T f) q ν ≤ C₀ ^ (1 - θ) * C₁ ^ θ * eLpNorm f p μ

end Interpolation

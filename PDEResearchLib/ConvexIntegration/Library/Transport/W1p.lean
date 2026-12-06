import PDEResearchLib.ConvexIntegration.Library.Transport.LpContinuity

/-!
# Continuity in time with values in `W^{1,p}(𝕋^ι)`

`ConvexIntegration.ContinuousW1p u p s` expresses `u ∈ C(s; W^{1,p}(𝕋^ι; ℝ^ι))` for a field
`u : ℝ → 𝕋^ι → ℝ^ι`: there is a weak gradient `Du : ℝ → 𝕋^ι → ι → ℝ^ι` (`Du t x i = ∂ᵢ u(t, x)`)
such that `u(t)` and every `∂ᵢ u(t)` lie in `L^p(𝕋^ι)` and depend continuously on `t ∈ s` in
`L^p`, and the integration-by-parts identity

  `∫ uⱼ(t) ∂ᵢψ = − ∫ (∂ᵢ u)ⱼ(t) ψ`   for all smooth periodic `ψ`

holds. This is how the membership `u ∈ C([0,1]; W^{1,p̃}(𝕋^d))` of Theorem 1.2 of
Modena–Székelyhidi is expressed.
-/

open MeasureTheory Set Torus
open scoped ContDiff ENNReal

namespace ConvexIntegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `u ∈ C(s; W^{1,p}(𝕋^ι; ℝ^ι))`: `u` has a weak gradient `Du`, with `u(t)`, `∂ᵢ u(t) ∈ L^p` for
`t ∈ s`, both continuous in time in `L^p`, and `∫ uⱼ ∂ᵢψ = − ∫ (∂ᵢ u)ⱼ ψ` for smooth periodic
`ψ`. -/
def ContinuousW1p (u : ℝ → (ι → ℝ) → ι → ℝ) (p : ℝ≥0∞) (s : Set ℝ) : Prop :=
  ∃ Du : ℝ → (ι → ℝ) → ι → ι → ℝ,
    (∀ t ∈ s, MemLp (u t) p (vol ι) ∧ ∀ i, MemLp (fun x => Du t x i) p (vol ι))
    ∧ ContinuousLp u p s ∧ (∀ i, ContinuousLp (fun t x => Du t x i) p s)
    ∧ ∀ t ∈ s, ∀ (i j : ι) (ψ : (ι → ℝ) → ℝ), ContDiff ℝ ∞ ψ → IsPeriodic ψ →
      ∫ x, u t x j * pd i ψ x ∂(vol ι) = - ∫ x, Du t x i j * ψ x ∂(vol ι)

end ConvexIntegration

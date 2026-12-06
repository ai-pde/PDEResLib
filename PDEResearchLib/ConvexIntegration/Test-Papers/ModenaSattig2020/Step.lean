import PDEResearchLib.ConvexIntegration.Library.Scheme.LpScheme
import PDEResearchLib.ConvexIntegration.Library.Transport.InitialData

/-!
# Convex integration with full dimensional concentration, I: the step (Proposition 2.1)

Formalization of Modena–Sattig, *Convex integration solutions to the transport equation with full
dimensional concentration*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 37 (2020) 1075–1108 (the
PDF in this folder), on top of the `ConvexIntegration` library.

This file records Proposition 2.1 as a step property, on the time interval `[0, 1]` and the torus
`𝕋^ι`:

* `ModenaSattig.StepEstimates`: the estimates (2.3a)–(2.3d) for one step `s₀ ↦ s₁` of classical
  solutions of the continuity-defect equation (2.1), with Lebesgue exponents `p, p'`, a Sobolev
  exponent `p̃`, the constant `M` and the parameters `η, δ`, together with the exact-preservation
  clause "`R₀(t) = 0 ⇒ (ρ₁, u₁, R₁)(t) = (ρ₀, u₀, R₀)(t)`";
* `ModenaSattig.HasStep`, `ModenaSattig.MainProposition`: Proposition 2.1 itself on
  `𝕋^d`, `d = n + 1`, for `p ∈ (1, ∞)` (the case proved in detail in Sections 3–6 of the paper).

The states are the library's `ClassicalDefect`, the Sobolev norm is the library's `w1pNorm`.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.ModenaSattig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The estimates (2.3a)–(2.3d) of Proposition 2.1 for one step `s₀ ↦ s₁` on `[0, 1]`, together
with the exact-preservation clause. -/
structure StepEstimates (p p' pt : ℝ≥0∞) (M η δ : ℝ) (s₀ s₁ : ClassicalDefect ι) : Prop where
  /-- (2.3a): `‖ρ₁(t) − ρ₀(t)‖_{L^p} ≤ M η ‖R₀(t)‖_{L¹}^{1/p}` -/
  ρ_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (fun x => s₁.ρ t x - s₀.ρ t x) p (vol ι)).toReal
    ≤ M * η * (eLpNorm (s₀.R t) 1 (vol ι)).toReal ^ p.toReal⁻¹
  /-- (2.3b): `‖u₁(t) − u₀(t)‖_{L^{p'}} ≤ M η⁻¹ ‖R₀(t)‖_{L¹}^{1/p'}` -/
  u_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (fun x => s₁.u t x - s₀.u t x) p' (vol ι)).toReal
    ≤ M * η⁻¹ * (eLpNorm (s₀.R t) 1 (vol ι)).toReal ^ p'.toReal⁻¹
  /-- (2.3c): `‖u₁(t) − u₀(t)‖_{W^{1,p̃}} ≤ δ` -/
  w_le : ∀ t ∈ Icc (0 : ℝ) 1, w1pNorm pt (fun x => s₁.u t x - s₀.u t x) ≤ δ
  /-- (2.3d): `‖R₁(t)‖_{L¹} ≤ δ` -/
  defect_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (s₁.R t) 1 (vol ι)).toReal ≤ δ
  /-- `R₀(t) = 0 ⇒ ρ₁(t) = ρ₀(t)` -/
  ρ_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.ρ t = s₀.ρ t
  /-- `R₀(t) = 0 ⇒ u₁(t) = u₀(t)` -/
  u_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.u t = s₀.u t
  /-- `R₀(t) = 0 ⇒ R₁(t) = 0` -/
  R_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.R t = 0

/-- Proposition 2.1 for fixed exponents `p, p', p̃` and constant `M`: every classical solution of
the continuity-defect equation can be improved with the estimates `StepEstimates`, for all
`η, δ > 0`. -/
def HasStep (ι : Type*) [Fintype ι] [DecidableEq ι] (p p' pt : ℝ≥0∞) (M : ℝ) : Prop :=
  ∀ ⦃η δ : ℝ⦄, 0 < η → 0 < δ → ∀ s₀ : ClassicalDefect ι, ∃ s₁ : ClassicalDefect ι,
    StepEstimates p p' pt M η δ s₀ s₁

/-- **Proposition 2.1** on `𝕋^{n+1}` (`d = n + 1`), for `p ∈ (1, ∞)`: there is a constant `M > 0`,
independent of the exponents, such that `HasStep` holds whenever `1/p + 1/p' = 1`, `p̃ ≥ 1` and
`1/p + 1/p̃ > 1 + 1/d` (condition (2.2)). -/
def MainProposition (n : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ p p' pt : ℝ, 1 < p → 1 / p + 1 / p' = 1 → 1 ≤ pt →
    1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 / p + 1 / pt →
    HasStep (Fin (n + 1)) (ENNReal.ofReal p) (ENNReal.ofReal p') (ENNReal.ofReal pt) M

end ConvexIntegration.ModenaSattig

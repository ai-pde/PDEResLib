import PDEResearchLib.ConvexIntegration.Library.Scheme.LpScheme
import PDEResearchLib.ConvexIntegration.Library.Transport.InitialData
import PDEResearchLib.ConvexIntegration.Library.Scheme.ExactPreservation

/-!
# Non-renormalized solutions to the continuity equation, I: the step (Proposition 4.1)

Formalization of Modena–Székelyhidi, *Non-renormalized solutions to the continuity equation*,
Calc. Var. (2019) 58:208 (the PDF in this folder), on top of the `ConvexIntegration` library built
for the companion paper (Ann. PDE 4:18, 2018).

This file records

* `NonRenormalized.StepEstimates`: the estimates (39a)–(39d) of **Proposition 4.1** for one step
  `(ρ₀, u₀, R₀) ↦ (ρ₁, u₁, R₁)` of the new scheme, with parameters `η, δ`, a Sobolev exponent `p`
  and the constant `M`, together with the exact-preservation property
  "`R₀(t) = 0 ⇒ ρ₁(t) = ρ₀(t), u₁(t) = u₀(t), R₁(t) = 0`";
* `NonRenormalized.HasStep`, `NonRenormalized.MainProposition`: Proposition 4.1 itself, as a
  property of the dimension `d = n + 1`;
* `initialState`: the initial state `(ρ₀, u₀, R₀)` of the iteration, with
  `R₀(t) = −∇Δ⁻¹(∂ₜρ₀(t) + div (ρ₀(t) u₀(t)))` the library's `residualDefect` (shared with the
  2018 scheme); the exceptional set `E` of (12) is characterized by the library lemma
  `residual_eq_zero_iff`.

Compared with Proposition 3.1 of the 2018 paper (`ConvexIntegration.StepEstimatesLp`), the density
increment is measured in `L¹` and is *linear* in `‖R₀(t)‖_{L¹}` (39a), the field increment is
measured in `C⁰` (39b), there is no time localization `I_σ`, and the endpoint behaviour is handled
through the exact-preservation clause instead. All the objects (`ClassicalDefect`, `w1pNorm`,
`antidiv`, `IsSmoothPeriodic`, …) are those of the existing library.
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Proposition 4.1 as a step property -/

/-- The estimates (39a)–(39d) of Proposition 4.1 for one step `s₀ ↦ s₁`, with parameters `η, δ`,
Sobolev exponent `p` and constant `M`, together with the exact-preservation clause. All estimates
are for `t ∈ [0, 1]`. -/
structure StepEstimates (p : ℝ≥0∞) (M η δ : ℝ) (s₀ s₁ : ClassicalDefect ι) : Prop where
  /-- (39a): `‖ρ₁(t) − ρ₀(t)‖_{L¹} ≤ M η ‖R₀(t)‖_{L¹}` -/
  ρ_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (fun x => s₁.ρ t x - s₀.ρ t x) 1 (vol ι)).toReal
    ≤ M * η * (eLpNorm (s₀.R t) 1 (vol ι)).toReal
  /-- (39b): `‖u₁(t) − u₀(t)‖_{C⁰} ≤ M η⁻¹` -/
  u_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖s₁.u t x - s₀.u t x‖ ≤ M * η⁻¹
  /-- (39c): `‖u₁(t) − u₀(t)‖_{W^{1,p}} ≤ δ` -/
  w_le : ∀ t ∈ Icc (0 : ℝ) 1, w1pNorm p (fun x => s₁.u t x - s₀.u t x) ≤ δ
  /-- (39d): `‖R₁(t)‖_{L¹} ≤ δ` -/
  defect_le : ∀ t ∈ Icc (0 : ℝ) 1, (eLpNorm (s₁.R t) 1 (vol ι)).toReal ≤ δ
  /-- `R₀(t) = 0 ⇒ ρ₁(t) = ρ₀(t)` -/
  ρ_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.ρ t = s₀.ρ t
  /-- `R₀(t) = 0 ⇒ u₁(t) = u₀(t)` -/
  u_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.u t = s₀.u t
  /-- `R₀(t) = 0 ⇒ R₁(t) = 0` -/
  R_eq : ∀ t ∈ Icc (0 : ℝ) 1, s₀.R t = 0 → s₁.R t = 0

/-- Proposition 4.1 for a fixed Sobolev exponent `p` and constant `M`: every classical solution of
the continuity-defect equation can be improved with the estimates `StepEstimates`. -/
def HasStep (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) (M : ℝ) : Prop :=
  ∀ ⦃η δ : ℝ⦄, 0 < η → 0 < δ → ∀ s₀ : ClassicalDefect ι, ∃ s₁ : ClassicalDefect ι,
    StepEstimates p M η δ s₀ s₁

/-- **Proposition 4.1** on `𝕋^{n+1}` (`d = n + 1`): there is a constant `M > 0`, independent of
`p`, such that `HasStep` holds for every `p ∈ [1, d − 1)`. -/
def MainProposition (n : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ p : ℝ, 1 ≤ p → p < n → HasStep (Fin (n + 1)) (ENNReal.ofReal p) M


end ConvexIntegration.NonRenormalized

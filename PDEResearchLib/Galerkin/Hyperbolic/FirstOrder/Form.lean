import PDEResearchLib.Galerkin.Setting

/-!
# First-order hyperbolic (transport-type) problems: the form and the weak formulation

* `HyperbolicForm G b M γ`: a form `b(t; h, v)` on `H × V`, measurable in `t`, bounded by
  `M ‖h‖_H ‖v‖_V`, with `b(t; ιv, v) ≥ −γ‖ιv‖²_H` (no coercivity: transport-type operators such as
  `U·∇ + (∇U)` with `div U = 0`);
* `IsWeakSolutionHyperbolic`: weak solutions of `u' + B(t)u = f`, `u(0) = u₀`, with values in `H`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A hyperbolic (transport-type) form: a bounded, measurable form `b(t; h, v)` on `H × V`, bounded
below on the diagonal, `b(t; ιv, v) ≥ −γ‖ιv‖²_H`. -/
structure HyperbolicForm (G : GelfandTriple V H) (b : ℝ → H →L[ℝ] V →L[ℝ] ℝ) (M γ : ℝ) : Prop where
  /-- Evaluating the form at fixed vectors gives a measurable function of time. -/
  meas : ∀ h v, Measurable fun t => b t h v
  /-- The bilinear bound with constant `M` holds uniformly in time. -/
  bound : ∀ t h v, |b t h v| ≤ M * ‖h‖ * ‖v‖
  /-- The diagonal of the form is bounded below by `-γ` times the squared pivot-space norm. -/
  lower : ∀ t v, -(γ * ‖G.ι v‖ ^ 2) ≤ b t (G.ι v) v

/-- Weak solution with `u(t) ∈ H` for a form `b(t; h, v)` on `H × V`. -/
def IsWeakSolutionHyperbolic (G : GelfandTriple V H) (b : ℝ → H →L[ℝ] V →L[ℝ] ℝ) (f : ℝ → H) (u₀ : H)
    (T : ℝ) (u : ℝ → H) : Prop :=
  ∀ v : V, ∀ φ : ℝ → ℝ, IsTimeTest T φ →
    -(∫ t in (0 : ℝ)..T, deriv φ t * ⟪u t, G.ι v⟫) + ∫ t in (0 : ℝ)..T, φ t * b t (u t) v
      = (∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι v⟫) + φ 0 * ⟪u₀, G.ι v⟫

end AbstractGalerkin

import PDEResearchLib.Galerkin.Setting

/-!
# Parabolic problems: the form and the weak formulation

* `ParabolicForm G a M θ γ`: a time-dependent bilinear form on `V`, measurable in `t`, bounded by
  `M`, satisfying the **Gårding inequality** `a(t; v, v) ≥ θ‖v‖²_V − γ‖ιv‖²_H`;
* `IsWeakSolution`: weak solutions of `u' + A(t)u = f`, `u(0) = u₀`, with values in `V`, the
  initial condition built into the time tests.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded, measurable, time-dependent bilinear form on `V` with the Gårding inequality. -/
structure ParabolicForm (G : GelfandTriple V H) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ γ : ℝ) :
    Prop where
  /-- Evaluating the parabolic form at fixed vectors gives a measurable function of time. -/
  meas : ∀ u v, Measurable fun t => a t u v
  /-- The bilinear bound with constant `M` holds uniformly in time. -/
  bound : ∀ t u v, |a t u v| ≤ M * ‖u‖ * ‖v‖
  /-- The parabolic form controls the squared energy norm up to a multiple of the squared
  pivot-space norm. -/
  garding : ∀ t v, θ * ‖v‖ ^ 2 - γ * ‖G.ι v‖ ^ 2 ≤ a t v v
  /-- The coefficient of the energy norm in the Gårding inequality is positive. -/
  θ_pos : 0 < θ

/-- Weak solution of `u' + A(t)u = f`, `u(0) = u₀`, with `u(t) ∈ V`: for all `v ∈ V` and time tests
`φ`, `−∫₀ᵀ φ' ⟪ιu, ιv⟫ + ∫₀ᵀ φ a(t; u, v) = ∫₀ᵀ φ ⟨f, v⟩ + φ(0) ⟪u₀, ιv⟫`. -/
def IsWeakSolution (G : GelfandTriple V H) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (f : ℝ → StrongDual ℝ V) (u₀ : H) (T : ℝ) (u : ℝ → V) : Prop :=
  ∀ v : V, ∀ φ : ℝ → ℝ, IsTimeTest T φ →
    -(∫ t in (0 : ℝ)..T, deriv φ t * ⟪G.ι (u t), G.ι v⟫) + ∫ t in (0 : ℝ)..T, φ t * a t (u t) v
      = (∫ t in (0 : ℝ)..T, φ t * f t v) + φ 0 * ⟪u₀, G.ι v⟫

end AbstractGalerkin

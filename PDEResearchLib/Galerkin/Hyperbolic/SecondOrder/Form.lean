import PDEResearchLib.Galerkin.Setting

/-!
# Second-order hyperbolic (wave-type) problems: the form and the weak formulation

The abstract problem `u'' + A(t)u = f`, `u(0) = u₀ ∈ V`, `u'(0) = u₁ ∈ H` (Evans §7.2 in abstract
form; `A(t) = −Δ` gives the wave equation). The form splits as `a = a₀ + a₁`:

* `a₀(t; u, v)` is the principal part: bounded on `V`, symmetric, Lipschitz in `t`, and satisfies
  the Gårding inequality `a₀(t; v, v) ≥ θ‖v‖²_V − γ‖ιv‖²_H`;
* `a₁(t; u, v)` is the lower-order part, bounded by `M ‖u‖_V ‖ιv‖_H` (first-order terms
  `bⁱ ∂ᵢu v + c u v` in the concrete case).

* `SecondOrderForm G a₀ a₁ M K θ γ` — the hypotheses;
* `IsTimeTest₂` — `C²` time test functions vanishing on `[T, ∞)`;
* `IsWeakSolutionSecondOrder` — the weak formulation (two integrations by parts in time).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

open PDEResLib (GelfandTriple)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hypotheses on the form `a = a₀ + a₁` of a second-order hyperbolic problem: `a₀` is bounded,
symmetric, Lipschitz in `t` and satisfies the Gårding inequality; `a₁` is measurable in `t` and
bounded by `M ‖u‖_V ‖ιv‖_H`. -/
structure SecondOrderForm (G : GelfandTriple V H) (a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (M K θ γ : ℝ) : Prop where
  /-- The principal bilinear form is uniformly bounded on the energy space. -/
  bound₀ : ∀ t u v, |a₀ t u v| ≤ M * ‖u‖ * ‖v‖
  /-- The principal bilinear form is symmetric at every time. -/
  symm₀ : ∀ t u v, a₀ t u v = a₀ t v u
  /-- The principal form is Lipschitz in time with constant `K` times the product of the input
  norms. -/
  lipschitz₀ : ∀ s t u v, |a₀ t u v - a₀ s u v| ≤ K * |t - s| * ‖u‖ * ‖v‖
  /-- The principal form controls the squared energy norm up to a multiple of the squared
  pivot-space norm. -/
  garding : ∀ t v, θ * ‖v‖ ^ 2 - γ * ‖G.ι v‖ ^ 2 ≤ a₀ t v v
  /-- The coefficient of the energy norm in the Gårding inequality is positive. -/
  θ_pos : 0 < θ
  /-- Evaluating the lower-order form at fixed vectors gives a measurable function of time. -/
  meas₁ : ∀ u v, Measurable fun t => a₁ t u v
  /-- The lower-order form is bounded by the energy norm of its first argument and the pivot norm
  of its second argument, with constant `M`. -/
  bound₁ : ∀ t u v, |a₁ t u v| ≤ M * ‖u‖ * ‖G.ι v‖

/-- `C²` time test functions vanishing on `[T, ∞)`. -/
def IsTimeTest₂ (T : ℝ) (φ : ℝ → ℝ) : Prop := ContDiff ℝ 2 φ ∧ ∀ t, T ≤ t → φ t = 0

/-- Weak solution of `u'' + A(t)u = f`, `u(0) = u₀`, `u'(0) = u₁`: for all `v ∈ V` and `C²` time
tests `φ`,
`∫₀ᵀ φ'' ⟪ιu, ιv⟫ + ∫₀ᵀ φ (a₀ + a₁)(t; u, v) = ∫₀ᵀ φ ⟪f, ιv⟫ + φ(0) ⟪u₁, ιv⟫ − φ'(0) ⟪ιu₀, ιv⟫`. -/
def IsWeakSolutionSecondOrder (G : GelfandTriple V H) (a₀ a₁ : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (f : ℝ → H) (u₀ : V) (u₁ : H) (T : ℝ) (u : ℝ → V) : Prop :=
  ∀ v : V, ∀ φ : ℝ → ℝ, IsTimeTest₂ T φ →
    (∫ t in (0 : ℝ)..T, deriv (deriv φ) t * ⟪G.ι (u t), G.ι v⟫)
        + ∫ t in (0 : ℝ)..T, φ t * (a₀ t (u t) v + a₁ t (u t) v)
      = (∫ t in (0 : ℝ)..T, φ t * ⟪f t, G.ι v⟫) + φ 0 * ⟪u₁, G.ι v⟫
          - deriv φ 0 * ⟪G.ι u₀, G.ι v⟫

end AbstractGalerkin

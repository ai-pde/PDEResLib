import PDEResLib.KineticTheory.Boltzmann.Operator.Basic

/-!
# The Boltzmann operator with Grad's angular cutoff

A collision kernel satisfies **Grad's angular cutoff** if its angular part is integrable on the
sphere. The operator then splits into gain and loss terms,

  `Q(f, g) = Q⁺(f, g) − g · L f`,   `Q⁺(f, g)(v) = ∫∫ B f(v⋆') g(v')`,
  `L f(v) = ∫∫ B(v − v⋆, σ) f(v⋆)` (the collision frequency).

## Main definitions

* `IsGradCutoff K`: `σ ↦ b(⟪e, σ⟫)` is integrable on the sphere for unit `e`;
* `gain K f g`, `collisionFreq K f`, `collision K f g`;
* `weakCollision K f g φ`: the weak form
  `⟨Q(f, g), φ⟩ = ∫∫∫ B(v − v⋆, σ) f(v⋆) g(v) (φ(v') − φ(v)) dσ dv⋆ dv` as an absolutely
  convergent integral, for `E`-valued test functions `φ`. For kernels without cutoff this
  integral need not converge; the general weak form is `Boltzmann.weakCollision`
  (`Boltzmann/Operator/WeakForm`), which agrees with this one under Grad's cutoff.
-/

open MeasureTheory Real Metric

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.Cutoff

variable {d : ℕ}

/-- **Grad's angular cutoff**: the angular part is integrable on the sphere. -/
def IsGradCutoff (K : CollisionKernel d) : Prop :=
  ∀ e : Vel d, ‖e‖ = 1 → Integrable (fun σ : sphere (0 : Vel d) 1 ↦ K.ang ⟪e, σ⟫) (sphereMeasure d)

/-- The gain term `Q⁺(f, g)(v) = ∫∫ B(v − v⋆, σ) f(v⋆') g(v')`. -/
def gain (K : CollisionKernel d) (f g : Vel d → ℝ) (v : Vel d) : ℝ :=
  ∫ vs, ∫ σ, K.B (v - vs) σ * f (postVelStar v vs σ) * g (postVel v vs σ) ∂(sphereMeasure d)

/-- The collision frequency `L f(v) = ∫∫ B(v − v⋆, σ) f(v⋆)`. -/
def collisionFreq (K : CollisionKernel d) (f : Vel d → ℝ) (v : Vel d) : ℝ :=
  ∫ vs, ∫ σ, K.B (v - vs) σ * f vs ∂(sphereMeasure d)

/-- The cutoff Boltzmann operator `Q(f, g) = Q⁺(f, g) − g · L f`. -/
def collision (K : CollisionKernel d) (f g : Vel d → ℝ) (v : Vel d) : ℝ :=
  gain K f g v - g v * collisionFreq K f v

/-- The weak form `⟨Q(f, g), φ⟩ = ∫∫∫ B(v − v⋆, σ) f(v⋆) g(v) (φ(v') − φ(v)) dσ dv⋆ dv`, for a
test function `φ` valued in a real normed space `E` (e.g. `E = ℂ` for the Fourier characters). -/
def weakCollision {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : CollisionKernel d)
    (f g : Vel d → ℝ) (φ : Vel d → E) : E :=
  ∫ v, ∫ vs, ∫ σ, (K.B (v - vs) σ * f vs * g v) • (φ (postVel v vs σ) - φ v) ∂(sphereMeasure d)

end KineticTheory.Boltzmann.Cutoff

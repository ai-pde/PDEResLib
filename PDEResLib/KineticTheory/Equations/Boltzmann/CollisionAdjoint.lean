import PDEResLib.KineticTheory.Equations.Boltzmann.WeakForm

/-!
# The formal adjoint of the Boltzmann operator in its second argument

For a fixed field `F`, the linear map `g ↦ Q(F, g)` has, on test functions, the formal adjoint

  `Q*_F φ (v) = ∫ F(v⋆) [∫_σ B (φ(v′) − φ(v) − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ
      + Dφ(v)(M(v − v⋆))] dv⋆`,

read off the cancellation form of the weak collision operator (`weakCollision`), so that
`⟨Q(F, g), φ⟩ = ∫ g Q*_F φ`. This is the collision part of the adjoint operator in the duality
existence method for the linearized Boltzmann equation (AMUXY 2011 CMP §4, the adjoint of
`g ↦ Q(μ^{1/2} + f, g)`).

## Main definitions

* `collisionAdjointRight K F φ`: the adjoint `Q*_F φ`, for `φ : ℝᵈ → E`.

## Main statements

* `weakCollision_eq_integral_smul_collisionAdjointRight`: `weakCollision K F g φ = ∫ g Q*_F φ`.
  No integrability is needed: the identity is the linearity of the inner integral.
-/

open MeasureTheory Metric

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The formal adjoint of `g ↦ Q(F, g)` on test functions, in cancellation form:
`Q*_F φ (v) = ∫ F(v⋆) [∫_σ B (φ′ − φ − Dφ(v)(v′ − v) 1_{|v′−v| ≤ 1}) dσ + Dφ(v) M(v − v⋆)] dv⋆`. -/
def collisionAdjointRight (K : CollisionKernel d) (F : Vel d → ℝ) (φ : Vel d → E) (v : Vel d) :
    E :=
  ∫ vs, F vs • ((∫ σ, angularRemainder K φ v vs σ ∂(sphereMeasure d)) +
    fderiv ℝ φ v (momentumTransfer K (v - vs)))

/-- `⟨Q(F, g), φ⟩ = ∫ g Q*_F φ`: the weak collision operator in cancellation form is the pairing
of `g` with the adjoint `Q*_F φ`. -/
theorem weakCollision_eq_integral_smul_collisionAdjointRight (K : CollisionKernel d)
    (F g : Vel d → ℝ) (φ : Vel d → E) :
    weakCollision K F g φ = ∫ v, g v • collisionAdjointRight K F φ v := by
  unfold weakCollision collisionAdjointRight
  congr 1; ext v
  rw [← integral_smul]
  congr 1; ext vs
  rw [smul_smul, mul_comm]

end KineticTheory.Boltzmann

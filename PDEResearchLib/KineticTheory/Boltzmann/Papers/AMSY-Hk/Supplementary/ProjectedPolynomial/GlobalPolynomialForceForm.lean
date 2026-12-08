import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator

/-! # Linearity of the mixed forcing on finite Fourier tests -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The finite collection of mixed collision moments is real trilinear in
the two polynomial phase fields and the smooth velocity coefficients. -/
theorem exists_polynomialMixedCoreForm {K : CollisionKernel 3} {s γ w k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin) (hs : s < 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < w)
    (A : Finset Modes) :
    let Y := PhaseL2 0 w
    let u (f : Y) (x : Position) (v : Vel 3) := (velocityRepresentative (f x) v).re
    ∃ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] (Modes → S) →ₗ[ℝ] ℝ,
      ∀ f g ψ, Q f g ψ = ∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        (u f) (u g)).re := by
  intro Y u
  obtain ⟨P, hP⟩ := Classical.skolem.mp
    (fun n : Modes => Classical.skolem.mp (fun φ : S =>
      exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ))
  let q (n : Modes) (φ : S) (f g : Y) : ℝ := (P n (weightedAdjointModeTest m₀ k n φ) f g).re
  have he (n : Modes) (φ : S) (f g : Y) :
      q n φ f g = (collisionMoment K n (weightedAdjointModeTest m₀ k n φ) (u f) (u g)).re :=
    congrArg Complex.re ((hP n (weightedAdjointModeTest m₀ k n φ) f g).2)
  let ℓ (f g : Y) (n : Modes) : S →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp
      (((collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n f g).restrictScalars ℝ).comp
        (weightedAdjointModeTestₗ m₀ k n))
  have hℓ (n : Modes) (φ : S) (f g : Y) :
      ℓ f g n φ = q n φ f g := by
    rw [he]
    exact congrArg Complex.re (collisionMomentPhaseTestₗ_apply hK hk hs hγ hγ₁ hkin hw
      n f g (weightedAdjointModeTest m₀ k n φ))
  let Q₀ (f g : Y) : (Modes → S) →ₗ[ℝ] ℝ :=
    ∑ n ∈ A, (ℓ f g n).comp (LinearMap.proj n)
  have hQ₀ (f g : Y) (ψ : Modes → S) : Q₀ f g ψ = ∑ n ∈ A, q n (ψ n) f g := by
    simp only [Q₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hℓ]
  let Q₁ (f : Y) : Y →ₗ[ℝ] (Modes → S) →ₗ[ℝ] ℝ :=
    { toFun := Q₀ f
      map_add' := fun g g' => by
        ext ψ
        simp only [LinearMap.add_apply, hQ₀, q, map_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        ext ψ
        simp only [RingHom.id_apply, LinearMap.smul_apply, hQ₀, q, map_smul, Complex.real_smul,
          Complex.re_ofReal_mul, ← Finset.mul_sum, smul_eq_mul] }
  refine ⟨{ toFun := Q₁, map_add' := ?_, map_smul' := ?_ }, fun f g ψ => ?_⟩
  · intro f f'
    apply LinearMap.ext fun g => LinearMap.ext fun ψ => ?_
    change Q₀ (f + f') g ψ = Q₀ f g ψ + Q₀ f' g ψ
    simp only [hQ₀, q, map_add, ContinuousLinearMap.add_apply, Complex.add_re,
      Finset.sum_add_distrib]
  · intro r f
    apply LinearMap.ext fun g => LinearMap.ext fun ψ => ?_
    change Q₀ (r • f) g ψ = r * Q₀ f g ψ
    simp only [hQ₀, q, map_smul, ContinuousLinearMap.smul_apply, Complex.real_smul,
      Complex.re_ofReal_mul, ← Finset.mul_sum]
  · change Q₀ f g ψ = _
    simp only [hQ₀, he]

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDensity

/-! # Collision forms for the forward equation in the viscous class -/

open MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "U[" m "," k "]" => WeightedJet 1 m (k + 3 * m)

open scoped PhaseReal

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Continuity in the viscous trial field identifies the projected
collision on every field in the Galerkin range. -/
theorem projectedFrozenCollision_eq_moments_of_viscous {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hs₀ : 0 < s) (hs : s < 1)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hw : 9 / 2 < k - 2 * (m₀ : ℝ))
    (A : Finset Λ) (hA : ∀ n ∈ A, -n ∈ A) (Q : ProjectedVelocityCollision K m₀ k)
    (g : J[m₀, k]) (hg : g.IsReal) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (u : realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A) (v : U[m₀, k]) (ψ : Λ → S),
      HasSchwartzTopCoeffs v ψ →
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) u.val.val v =
        (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          g.density (I u.val.val).perturbation).re := by
  intro I u v ψ hv
  let w := derivativeWeight m₀ k none
  let T (n : Λ) := weightedAdjointModeTest m₀ k n (ψ n)
  let L := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k)
  let R (f : U[m₀, k]) := (∑ n ∈ A, collisionMoment K n (T n)
    g.density (I f).perturbation).re
  have hcont (n : Λ) :
      Continuous fun f : U[m₀, k] => collisionMoment K n (T n) g.density (I f).perturbation := by
    obtain ⟨C, hC⟩ := exists_continuous_frozen_density_collisionMoment hK hk hs hγ.le hγ₁ hkin
      (hw.trans_le (commonWeight_le m₀ k none)) n (T n)
    let F := C (g.component none + maxwellianPhase w)
    exact (F.continuous.comp ((WeightedJet.component none).continuous.comp I.continuous)).congr
      (fun f => (hC (g.component none) ((I f).component none)).2)
  have hR : Continuous R := Complex.continuous_re.comp (continuous_finsetSum A fun n _ => hcont n)
  have hL : Continuous (fun f => L f v) := L.continuous.clm_apply continuous_const
  refine (closure_minimal ?_ (isClosed_eq hL hR))
    (mem_closure_real_finiteSchwartz_fields A hA u.val u.property)
  rintro f ⟨hf, φ, hφ, hf₀⟩
  exact projectedFrozenCollision_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hw Q
    g f v φ ψ hg hf hφ hf₀ hv

end KineticTheory.Boltzmann.AMSY

import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.LocalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.YSpace
import PDEResearchLib.Toolkit.FunctionalAnalysis.WeakConvergence.WeakLimitClosedConvex
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.Conjugation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.PhaseSobolevReal

/-! # The real solution space for the viscous transposition argument -/

open MeasureTheory PDEResLib Set
open scoped ENNReal NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The density cone is closed under convergence of the weighted
energy phase Sobolev field. -/
theorem PhaseSobolev.isClosed_hasNonnegativeDensity (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed {f : PhaseSobolev 0 m₀ k | f.HasNonnegativeDensity} := by
  let w := derivativeWeight m₀ k none
  let P := PhaseL2 0 w
  let M := maxwellianPhase w
  let A := {u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2 |
    ∀ᵐ v : Vel 3 ∂volume, 0 ≤ (velocityRepresentative u v).re}
  have hAeq (u : WeightedBesselPotentialSpace (Vel 3) ℂ 0 w 2) :
      u ∈ A ↔ ∀ᵐ v : Vel 3 ∂volume, 0 ≤ weightedVelocityReal w u v := by
    constructor
    · intro h
      filter_upwards [h, ae_weightedVelocityReal w u] with v hv he
      rw [he]
      exact mul_nonneg (bracket_rpow_nonneg _ _) hv
    · intro h
      filter_upwards [h, ae_weightedVelocityReal w u] with v hv he
      rw [he] at hv
      exact nonneg_of_mul_nonneg_right hv (Real.rpow_pos_of_pos (bracket_pos v) _)
  have hA : IsClosed A := by
    have he : A = (weightedVelocityReal w) ⁻¹' {b : Lp ℝ 2 (volume : Measure (Vel 3)) |
        ∀ᵐ v : Vel 3 ∂volume, b v ∈ Ici (0 : ℝ)} :=
      Set.ext hAeq
    rw [he]
    exact (isClosed_ae_mem_Lp isClosed_Ici).preimage (weightedVelocityReal w).continuous
  let J (f : PhaseSobolev 0 m₀ k) : P := f.derivative none + M
  have hJ : Continuous J := (PhaseSobolev.derivative (s := 0) (m₀ := m₀)
    (k := k) none).continuous.add continuous_const
  have he : {f : PhaseSobolev 0 m₀ k | f.HasNonnegativeDensity} =
      J ⁻¹' {f : P | ∀ᵐ x : Position ∂volume, f x ∈ A} := by
    ext f
    constructor
    · intro hf
      filter_upwards [hf, ae_velocityRepresentative_add_maxwellianPhase w (f.derivative none)]
        with x hx hrep
      filter_upwards [hx, hrep] with v hv he
      change 0 ≤ (velocityRepresentative ((f.derivative none + M) x) v).re
      rw [he]
      exact hv
    · intro hf
      filter_upwards [hf, ae_velocityRepresentative_add_maxwellianPhase w (f.derivative none)]
        with x hx hrep
      filter_upwards [hx, hrep] with v hv he
      change 0 ≤ stdMaxwellian 3 v + (velocityRepresentative (f.derivative none x) v).re
      rwa [← he]
  rw [he]
  exact (isClosed_ae_mem_Lp hA).preimage hJ

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.MaxwellianSourceModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionMomentIdentification
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.VelocityProfileNorms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.CollisionEnergyBound

/-! # Continuous collision form in the finite spatial projection of (7.4) -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

local notation "Λ" => (Fin 3 → ℤ)
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ


local notation "S" => 𝓢(Vel 3, ℂ)

private def maxwellianSchwartzMode : S :=
  (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM

/-- The Maxwellian as a spatially constant element of the phase Sobolev space. -/
def maxwellianState (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : PhaseSobolev s m₀ k :=
  PhaseSobolev.singleSpatialMode 0 (WeightedBesselPotentialSpace.ofSchwartz maxwellianSchwartzMode)

theorem maxwellianState_isReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (maxwellianState s m₀ k).IsReal := by
  rw [← PhaseSobolev.conjugation_eq_self_iff, maxwellianState,
    PhaseSobolev.conjugation_singleSpatialMode, neg_zero, weightedConjugation_ofSchwartz]
  have h : SchwartzMap.conjCLM maxwellianSchwartzMode = maxwellianSchwartzMode := by
    ext v
    simp [maxwellianSchwartzMode, SchwartzMap.conjCLM_apply, SchwartzMap.postcompCLM_apply]
  rw [h]

theorem hasSchwartzTopCoeffs_maxwellianState (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    HasSchwartzTopCoeffs (maxwellianState s m₀ k)
      (fun n => if n = 0 then maxwellianSchwartzMode else 0) := by
  intro n
  rw [maxwellianState, PhaseSobolev.phaseFourierCoeff_singleSpatialMode]
  by_cases hn : n = 0
  · subst n
    simp only [if_true, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  · simp [hn, Ne.symm hn, WeightedBesselPotentialSpace.toDistribution_zero]

private theorem mFourierModeLp_zero_const {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (u : U) : UnitAddTorus.mFourierModeLp (0 : Λ) u =
      (memLp_const (μ := (volume : Measure Position)) (p := 2) u).toLp _ := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ u
  rw [UnitAddTorus.mFourierModeLp_apply]
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (UnitAddTorus.mFourierLp 2 (0 : Λ)),
    UnitAddTorus.coeFn_mFourierLp 2 (0 : Λ),
    (memLp_const (μ := (volume : Measure Position)) (p := 2) u).coeFn_toLp] with x h₁ h₂ h₃
  change (L.compLp (UnitAddTorus.mFourierLp 2 (0 : Λ))) x = _
  rw [h₁, h₂, h₃, UnitAddTorus.mFourier_zero]
  exact one_smul ℂ u

theorem maxwellianState_derivative_none (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (maxwellianState s m₀ k).derivative none = maxwellianPhaseAt s (derivativeWeight m₀ k none) :=
        by
  let μ : H s (derivativeWeight m₀ k none) 2 :=
    WeightedBesselPotentialSpace.ofSchwartz maxwellianSchwartzMode
  have hμ : UnitAddTorus.mFourierModeLp (0 : Λ) μ = maxwellianPhaseAt s _ :=
    mFourierModeLp_zero_const μ
  have hI : WeightedBesselPotentialSpace.inclusionWeight ℂ
      (le_rfl : derivativeWeight m₀ k none ≤ derivativeWeight m₀ k none) μ = μ := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact WeightedBesselPotentialSpace.toDistribution_inclusionWeight _ _
  change UnitAddTorus.mFourierModeLp (0 : Λ) ((1 : ℂ) •
    WeightedBesselPotentialSpace.inclusionWeight ℂ le_rfl μ) = _
  rw [one_smul, hI, hμ]

theorem inclusion_maxwellianState {s t k l : ℝ} {m₀ : ℝ≥0} (hs : s ≤ t) (hk : k ≤ l) :
    PhaseSobolev.inclusion hs hk (maxwellianState t m₀ l) = maxwellianState s m₀ k := by
  apply PhaseSobolev.derivative_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  have h := PhaseSobolev.toDistribution_coeff_inclusion hs hk (maxwellianState t m₀ l) none n
  exact h.trans ((hasSchwartzTopCoeffs_maxwellianState t m₀ l n).trans
    (hasSchwartzTopCoeffs_maxwellianState s m₀ k n).symm)

/-- Continuous velocity forms for the derivative weights of the finite-mode equation. -/
structure ProjectedVelocityCollision (K : CollisionKernel 3) (m₀ : ℝ≥0) (k : ℝ) where
  /-- The continuous velocity collision form at each spatial derivative weight. -/
  form : ∀ a : SpatialDerivative, H 0 (derivativeWeight m₀ k a) 2
    →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
    →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ
  eq_schwartz : ∀ a (F f h : S), form a (WeightedBesselPotentialSpace.ofSchwartz F)
    (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
      weightedCollisionFourierTest K (derivativeWeight m₀ k a) F f h

theorem maxwellianState_add_isReal {s k : ℝ} {m₀ : ℝ≥0}
    {g : PhaseSobolev s m₀ k} (hg : g.IsReal) : (g + maxwellianState s m₀ k).IsReal := by
  rw [← PhaseSobolev.conjugation_eq_self_iff, map_add, PhaseSobolev.conjugation_eq_self_iff.2 hg,
    PhaseSobolev.conjugation_eq_self_iff.2 (maxwellianState_isReal s m₀ k)]

end KineticTheory.Boltzmann.AMSY

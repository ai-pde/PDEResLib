import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.GraphCore
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Separable

/-! # A countable core for the forward weak equation -/

open PDEResLib MeasureTheory TopologicalSpace
open scoped NNReal SchwartzMap ENNReal PDEResLib.TorusSobolev

namespace KineticTheory.Boltzmann.AMSY

set_option synthInstance.maxHeartbeats 150000

/-- `(2 : ℝ≥0∞)` is finite. -/
local instance finiteTwo : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- `WeightedBesselPotentialSpace (Vel 3) ℂ s w 2` has a countable base for its topology. -/
local instance velocitySecond (s w : ℝ) :
    SecondCountableTopology (WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) :=
  ((WeightedBesselPotentialSpace.toBesselₗᵢ (E := Vel 3) (F := ℂ) (m := s) (ℓ := w)
    (p := 2)).trans (BesselPotentialSpace.besselLpₗᵢ (E := Vel 3) (F := ℂ) (s := s)
      (p := 2))).isometry.isEmbedding.secondCountableTopology

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The forward trial space has a countable base for its topology. -/
private theorem trial_secondCountable (m₀ : ℝ≥0) (k : ℝ) :
    SecondCountableTopology (ForwardTrialSpace m₀ k) := by
  letI : ∀ a : SpatialDerivative,
      SecondCountableTopology (PhaseL2 1 (derivativeWeight m₀ (k + 3 * m₀) a)) :=
    fun _ => Lp.SecondCountableTopology
  letI : SecondCountableTopology (PhaseJet 1 m₀ (k + 3 * m₀)) := by
    unfold PhaseJet
    infer_instance
  letI : SecondCountableTopology (WeightedJet 1 m₀ (k + 3 * m₀)) :=
    (isometry_subtype_coe (s := (weightedJetSubmodule 1 m₀ (k + 3 * m₀) :
      Set (PhaseJet 1 m₀ (k + 3 * m₀))))).isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (ForwardTrialAmbient m₀ k) :=
    (WithLp.homeomorphProd 2 _ _).secondCountableTopology
  exact (isometry_subtype_coe (s := (forwardTrialSubmodule m₀ k :
    Set (ForwardTrialAmbient m₀ k)))).isEmbedding.secondCountableTopology

set_option maxHeartbeats 800000 in
/-- The forward graph space has a dense sequence of finite Fourier tests
with Schwartz coefficients. -/
theorem exists_dense_forward_trial_sequence (m₀ : ℝ≥0) (k : ℝ) :
    ∃ x : ℕ → ForwardTrialSpace m₀ k, DenseRange x ∧
      ∀ n, ∃ (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ)),
        HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k (x n)).val ψ ∧ ∀ j ∉ D, ψ j = 0 := by
  letI : SecondCountableTopology (ForwardTrialSpace m₀ k) := trial_secondCountable m₀ k
  obtain ⟨D, hD, hCount, hDense⟩ := (dense_forwardTrial_schwartz m₀ k).exists_countable_dense_subset
  obtain ⟨x, hx⟩ := hCount.exists_eq_range hDense.nonempty
  have hxDense : DenseRange x := by
    change Dense (Set.range x)
    rw [← hx]
    exact hDense
  refine ⟨x, hxDense, ?_⟩
  intro n
  have hmem : x n ∈ Set.range x := ⟨n, rfl⟩
  rw [← hx] at hmem
  exact hD hmem

end KineticTheory.Boltzmann.AMSY

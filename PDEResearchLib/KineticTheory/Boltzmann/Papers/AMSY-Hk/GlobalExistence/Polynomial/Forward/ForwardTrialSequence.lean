import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.GraphCore
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Basic.Separable

/-! # A countable core for the forward weak equation -/

open PDEResLib MeasureTheory TopologicalSpace
open scoped NNReal SchwartzMap ENNReal PDEResLib.TorusSobolev

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 1600000 in
private theorem trial_secondCountable (m₀ : ℝ≥0) (k : ℝ) :
    SecondCountableTopology (ForwardTrialSpace m₀ k) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI (s w : ℝ) : SecondCountableTopology (WeightedBesselPotentialSpace (Vel 3) ℂ s w 2) :=
    ((WeightedBesselPotentialSpace.toBesselₗᵢ (E := Vel 3) (F := ℂ) (m := s) (ℓ := w)
      (p := 2)).trans (BesselPotentialSpace.besselLpₗᵢ (E := Vel 3) (F := ℂ) (s := s)
        (p := 2))).isometry.isEmbedding.secondCountableTopology
  letI : ∀ a : SpatialDerivative,
      SecondCountableTopology (PhaseL2 1 (derivativeWeight m₀ (k + 3 * m₀) a)) :=
    fun _ => Lp.SecondCountableTopology
  letI : SecondCountableTopology (PhaseDerivativeProduct 1 m₀ (k + 3 * m₀)) :=
    (PiLp.homeomorph (2 : ℝ≥0∞)
      (fun a => PhaseL2 1 (derivativeWeight m₀ (k + 3 * m₀) a))).secondCountableTopology
  letI : SecondCountableTopology (PhaseSobolev 1 m₀ (k + 3 * m₀)) :=
    (isometry_subtype_coe (s := (phaseSobolevSubmodule 1 m₀ (k + 3 * m₀) :
      Set (PhaseDerivativeProduct 1 m₀ (k + 3 * m₀))))).isEmbedding.secondCountableTopology
  letI : ∀ _ : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2} × Fin 3,
      SecondCountableTopology (PhaseL2 1 (k + 3 * m₀ - m₀ * 2)) :=
    fun _ => Lp.SecondCountableTopology
  letI : SecondCountableTopology (ForwardSpatialDerivatives m₀ k) :=
    (PiLp.homeomorph (2 : ℝ≥0∞) (fun _ : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2} × Fin 3 =>
      PhaseL2 1 (k + 3 * m₀ - m₀ * 2))).secondCountableTopology
  letI : SecondCountableTopology
      (PhaseSobolev 1 m₀ (k + 3 * m₀) × ForwardSpatialDerivatives m₀ k) :=
    @instSecondCountableTopologyProd _ _ _ _ ‹_› ‹_›
  letI : SecondCountableTopology (ForwardTrialAmbient m₀ k) :=
    (WithLp.homeomorphProd 2 _ _).secondCountableTopology
  exact (isometry_subtype_coe (s := (forwardTrialSubmodule m₀ k :
    Set (ForwardTrialAmbient m₀ k)))).isEmbedding.secondCountableTopology

/-- The forward graph space has a dense sequence of finite Fourier tests
with Schwartz coefficients. -/
theorem exists_dense_forward_trial_sequence (m₀ : ℝ≥0) (k : ℝ) :
    ∃ x : ℕ → ForwardTrialSpace m₀ k, DenseRange x ∧
      ∀ n, ∃ (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ)),
        HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k (x n)).toComplex ψ ∧ ∀ j ∉ D, ψ j = 0 := by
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

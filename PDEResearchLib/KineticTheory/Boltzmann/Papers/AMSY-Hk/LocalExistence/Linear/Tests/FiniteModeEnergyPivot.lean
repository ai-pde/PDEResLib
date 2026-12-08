import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeSchwartzApprox
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # The energy pivot and its core for the finite spatial projection -/

open PDEResLib MeasureTheory Set
open scoped NNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "Λ" => (Fin 3 → ℤ)
local notation "S" => 𝓢(Vel 3, ℂ)
local notation "U[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A


namespace ProjectedSpace

instance (priority := 3000) instProjectedRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (PhaseSobolev.realSubmodule s m₀ k) :=
  (PhaseSobolev.realSubmodule s m₀ k).normedAddCommGroup

instance (priority := 3000) instProjectedFourierNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset Λ) :
    NormedAddCommGroup (realFiniteFourierSpace s m₀ k A) :=
  (realFiniteFourierSpace s m₀ k A).normedAddCommGroup

instance (priority := 4000) instProjectedRealSemiNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    SeminormedAddCommGroup (PhaseSobolev.realSubmodule s m₀ k) :=
  (instProjectedRealNorm s m₀ k).toSeminormedAddCommGroup

instance (priority := 3000) instProjectedRealScalar (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (PhaseSobolev.realSubmodule s m₀ k) :=
  (PhaseSobolev.realSubmoduleInnerProductSpace s m₀ k).toNormedSpace

instance (priority := 3000) instProjectedFourierScalar (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset Λ) :
    NormedSpace ℝ (realFiniteFourierSpace s m₀ k A) where
  toModule := Submodule.module (realFiniteFourierSpace s m₀ k A)
  norm_smul_le c x := (instProjectedRealScalar s m₀ k).norm_smul_le c x.val

instance (priority := 4000) instProjectedFourierTopology
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    TopologicalSpace (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierNorm s m₀ k A).toMetricSpace.toPseudoMetricSpace.toUniformSpace
    |>.toTopologicalSpace

end ProjectedSpace

open scoped ProjectedSpace

/-- A real test in the finite spatial range with Schwartz velocity coefficients. -/
abbrev ProjectedSchwartzTest (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :=
  {u : U[m₀, k, A] // ∃ ψ : Λ → S, HasSchwartzTopCoeffs u.val.val ψ ∧ ∀ n ∉ A, ψ n = 0}

/-- The real (6.3) pivot tests a field through the corresponding
finite family of physical Fourier moments. -/
theorem weightedEnergyToRange_inner_eq_moments {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset Λ) (h f : PhaseSobolev 0 m₀ k) (ψ : Λ → S)
    (hψ : HasSchwartzTopCoeffs h ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    ⟪weightedEnergyToRange 0 m₀ k h, weightedEnergyToRange 0 m₀ k f⟫_ℝ =
      ∑ n ∈ A, (f.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  have hv (n : Λ) : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (h.derivative none) =
      WeightedBesselPotentialSpace.ofSchwartz (ψ n) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact (hψ n).trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm
  rw [inner_weightedEnergyToRange, h.inner_energy_eq_sum_moment f A ψ hv hψ₀, Complex.re_sum]

theorem hasSchwartzTopCoeffs_inclusion {s t k l : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) {u : PhaseSobolev t m₀ l} {ψ : Λ → S}
    (hψ : HasSchwartzTopCoeffs u ψ) : HasSchwartzTopCoeffs (PhaseSobolev.inclusion hs hk u) ψ :=
  fun n => (PhaseSobolev.toDistribution_coeff_inclusion hs hk u none n).trans (hψ n)

end KineticTheory.Boltzmann.AMSY

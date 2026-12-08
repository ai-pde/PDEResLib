import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeEnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Spaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealPhaseCore

/-! # The inclusions of the forward real evolution problem -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap Topology PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY


local notation "Modes" => (Fin 3 → ℤ)

/-- Lowering velocity order and weight preserves reality of the velocity distributions. -/
theorem PhaseSobolev.IsReal.inclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l)
    {f : PhaseSobolev t m₀ l} (hf : f.IsReal) : (PhaseSobolev.inclusion hst hkl f).IsReal := by
  intro a
  filter_upwards [f.toDistribution_derivative_inclusion hst hkl a, hf a] with x hx hx'
  exact hx.symm ▸ hx'

/-- Lower velocity order and weight while keeping the underlying phase distribution. -/
def forwardRealInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    RealPhaseSobolev t m₀ l →L[ℝ] RealPhaseSobolev s m₀ k :=
  RealPhaseSobolev.restrictL (PhaseSobolev.inclusion hst hkl) fun _ hf => hf.inclusion hst hkl

@[simp]
theorem toComplex_forwardRealInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l)
    (f : RealPhaseSobolev t m₀ l) :
    (forwardRealInclusion hst hkl f).toComplex = PhaseSobolev.inclusion hst hkl f.toComplex :=
  rfl

theorem forwardRealInclusion_injective {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    Function.Injective (forwardRealInclusion (m₀ := m₀) hst hkl) := by
  intro u v huv
  apply RealPhaseSobolev.ext
  exact PhaseSobolev.inclusion_injective hst hkl (congrArg RealPhaseSobolev.toComplex huv)

private theorem inclusion_realPhasePart {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l)
    (f : PhaseSobolev t m₀ l) :
    PhaseSobolev.inclusion hst hkl (realPhasePart f) =
      realPhasePart (PhaseSobolev.inclusion hst hkl f) := by
  let A := PhaseSobolev.inclusion (m₀ := m₀) hst hkl
  have hconj : A (PhaseSobolev.conjugation t m₀ l f) =
      PhaseSobolev.conjugation s m₀ k (A f) := by
    apply PhaseSobolev.derivative_none_injective s m₀ k
    apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
    funext n
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (phaseFourierCoeff s _ n
      ((A (PhaseSobolev.conjugation t m₀ l f)).derivative none)).toDistribution =
      (phaseFourierCoeff s _ n
        ((PhaseSobolev.conjugation s m₀ k (A f)).derivative none)).toDistribution
    rw [PhaseSobolev.toDistribution_coeff_inclusion, PhaseSobolev.derivative_conjugation,
      PhaseSobolev.derivative_conjugation, phaseFourierCoeff_phaseConjugation,
      phaseFourierCoeff_phaseConjugation, toDistribution_weightedConjugation,
      toDistribution_weightedConjugation, PhaseSobolev.toDistribution_coeff_inclusion]
  change A (realPhasePart f) = realPhasePart (A f)
  rw [realPhasePart, map_smul, map_add, hconj, realPhasePart]

theorem denseRange_forwardRealInclusion {s t k l : ℝ} {m₀ : ℝ≥0} (hst : s ≤ t) (hkl : k ≤ l) :
    DenseRange (forwardRealInclusion (m₀ := m₀) hst hkl) := by
  let A := PhaseSobolev.inclusion (m₀ := m₀) hst hkl
  let I := forwardRealInclusion (m₀ := m₀) hst hkl
  let R (y : PhaseSobolev s m₀ k) : RealPhaseSobolev s m₀ k :=
    RealPhaseSobolev.ofReal (realPhasePart y) (realPhasePart_isReal y)
  have hR : Continuous R :=
    RealPhaseSobolev.continuous_iff.mpr (continuous_realPhasePart s m₀ k)
  intro y
  have hy : y.toComplex ∈ closure (Set.range A) :=
    PhaseSobolev.inclusion_denseRange hst hkl y.toComplex
  have hr : R y.toComplex ∈ closure (R '' Set.range A) := image_closure_subset_closure_image hR
    ⟨y.toComplex, hy, rfl⟩
  have he : R y.toComplex = y :=
    RealPhaseSobolev.ext (realPhasePart_eq_self y.isReal_toComplex)
  have hrange : R '' Set.range A ⊆ Set.range I := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨RealPhaseSobolev.ofReal (realPhasePart x) (realPhasePart_isReal x),
      RealPhaseSobolev.ext ?_⟩
    exact inclusion_realPhasePart hst hkl x
  exact he ▸ closure_mono hrange hr

theorem denseRange_forwardTrialToViscous (m₀ : ℝ≥0) (k : ℝ) :
    DenseRange (forwardTrialToViscous m₀ k) := by
  apply ((dense_realPhaseSchwartzCore 1 m₀ (k + 3 * m₀)).preimage
    RealPhaseSobolev.submoduleHomeomorph.isOpenMap).mono
  rintro v ⟨A, ψ, hψ, hA⟩
  rw [RealPhaseSobolev.coe_submoduleHomeomorph] at hψ
  apply exists_forwardTrial_of_finite_support v A
  intro n hn
  apply WeightedBesselPotentialSpace.toDistribution_injective
  rw [hψ n, hA n hn, map_zero, WeightedBesselPotentialSpace.toDistribution_zero]

/-- Trial inclusion into the velocity dissipation space of (1.9). -/
def forwardTrialToDissipation {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : s ≤ 1) (hγ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    ForwardTrialSpace m₀ k →L[ℝ] RealPhaseSobolev s m₀ (k + γ / 2) :=
  (forwardRealInclusion hs (add_le_add (le_refl k) hγ)).comp (forwardTrialToViscous m₀ k)

end KineticTheory.Boltzmann.AMSY

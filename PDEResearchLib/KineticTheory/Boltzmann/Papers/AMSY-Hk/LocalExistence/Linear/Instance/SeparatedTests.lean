import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Garding
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Localization
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.InitialTraceSourceData
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.EnergySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Spaces
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.TimeTestEnergy
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealAdjointModes

/-! # Separated physical tests in the forward trial space -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- A separated physical test and its conjugate lift together to a real trial vector. -/
theorem exists_forwardTrial_of_separated_test (m₀ : ℝ≥0) (k : ℝ) (n : Modes) (φ : S) :
    ∃ (v : ForwardTrialSpace m₀ k) (ψ : S) (ψs : Modes → S),
      weightedAdjointModeTest m₀ k n ψ = φ ∧
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψs ∧
      ψs = adjointTimeCoeffs (Finset.univ : Finset Bool) (fun b => if b then n else -n)
        (fun _ _ => 1) (fun b => if b then ψ else SchwartzMap.conjCLM ψ) 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_weightedAdjointModeTest_eq m₀ k n φ
  let B : Finset Bool := Finset.univ
  let N (b : Bool) := if b then n else -n
  let F (b : Bool) := if b then ψ else SchwartzMap.conjCLM ψ
  let η (_ : Bool) (_ : ℝ) : ℝ := 1
  let A := B.image N
  let ψs := adjointTimeCoeffs B N η F 0
  let f := adjointTimeTest 1 m₀ (k + 3 * m₀) B N η F 0
  have hReal : f.IsReal := by
    simpa only [f, adjointTimeTest, B, Fintype.sum_bool, N, F, η, Bool.false_eq_true,
      ite_false, if_true, Complex.ofReal_one, one_smul, add_comm] using
      (PhaseSobolev.isReal_add_conjugate_mode (s := 1) (k := k + 3 * m₀) (m₀ := m₀) n ψ)
  let v₀ : RealPhaseSobolev 1 m₀ (k + 3 * m₀) := RealPhaseSobolev.ofReal f hReal
  have hTop : HasSchwartzTopCoeffs f ψs :=
    hasSchwartzTopCoeffs_adjointTimeTest 1 m₀ (k + 3 * m₀) B N η F 0
  have hSupp (j : Modes) (hj : j ∉ A) :
      phaseFourierCoeff 1 (derivativeWeight m₀ (k + 3 * m₀) none) j (f.derivative none) = 0 := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    have he := hTop j
    have hz : ψs j = 0 := adjointTimeCoeffs_eq_zero B N η F 0 j hj
    rw [hz, map_zero] at he
    exact he.trans WeightedBesselPotentialSpace.toDistribution_zero.symm
  obtain ⟨v, hv⟩ := exists_forwardTrial_of_finite_support v₀ A hSupp
  exact ⟨v, ψ, ψs, hψ, hv.symm ▸ hTop, rfl⟩

/-- The same real trial lift represents a separated test for every real-linear
moment family with the Fourier conjugation symmetry. -/
theorem exists_forwardTrial_represents_separated_moments (m₀ : ℝ≥0) (k : ℝ) (n : Modes)
    (φ : S) :
    ∃ (v : ForwardTrialSpace m₀ k) (D : Finset Modes) (ψ : Modes → S),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ ∧
      (∀ j ∉ D, ψ j = 0) ∧
      ∀ L : Modes → S →ₗ[ℝ] ℂ,
        (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
        (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re = 2 * (L n φ).re := by
  classical
  obtain ⟨v, z, ψ, hz, hψ, hrep⟩ := exists_forwardTrial_of_separated_test m₀ k n φ
  let N (b : Bool) := if b then n else -n
  let F (b : Bool) := if b then z else SchwartzMap.conjCLM z
  let η (_ : Bool) (_ : ℝ) : ℝ := 1
  let B : Finset Bool := Finset.univ
  refine ⟨v, B.image N, ψ, hψ, ?_, ?_⟩
  · intro j hj
    rw [hrep]
    exact adjointTimeCoeffs_eq_zero B N η F 0 j hj
  · intro L hL
    change ψ = adjointTimeCoeffs B N η F 0 at hrep
    rw [hrep, sum_weightedAdjointMode_linear]
    simp only [B, Fintype.sum_bool, N, F, η, Bool.false_eq_true, ite_false, if_true,
      Complex.ofReal_one, one_mul, weightedAdjointModeTest_neg_conj, hz, hL,
      Complex.add_re, Complex.star_def, Complex.conj_re, two_mul]

/-- The forward framework's pivot pairs a smooth trial vector by its physical moments. -/
theorem forwardEnergy_inner_eq_moments {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (u : RealPhaseSobolev s m₀ (k + γ / 2)) (v : ForwardTrialSpace m₀ k)
    (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let f := (forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith) u).toComplex
    ⟪L u, L (I v)⟫_ℝ = ∑ n ∈ D, (f.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  intro L I f
  let i := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  have hz : HasSchwartzTopCoeffs (i (I v)).toComplex ψ :=
    hasSchwartzTopCoeffs_inclusion hs (show k ≤ k + γ / 2 by linarith)
      (hasSchwartzTopCoeffs_inclusion hs₁ (add_le_add (le_refl k) hγ₁) hψ)
  calc
    _ = ⟪L (I v), L u⟫_ℝ := real_inner_comm _ _
    _ = ⟪weightedEnergyToRange 0 m₀ k (i (I v)).toComplex,
        weightedEnergyToRange 0 m₀ k f⟫_ℝ := rfl
    _ = _ := weightedEnergyToRange_inner_eq_moments D (i (I v)).toComplex f ψ hz hD

/-- On a smooth trial test the forward localization is the physical cutoff moment. -/
theorem forwardLocalization_inner_eq_moments {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * (m₀ : ℝ))
    (u : RealPhaseSobolev s m₀ (k + γ / 2)) (v : ForwardTrialSpace m₀ k)
    (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let f := (forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith) u).toComplex
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)
    ⟪forwardLocalization R hk (L u), L (I v)⟫_ℝ =
      ∑ n ∈ D, (z.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  intro L I f z
  let i := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  have htest : HasSchwartzTopCoeffs (i (I v)).toComplex ψ :=
    hasSchwartzTopCoeffs_inclusion hs (show k ≤ k + γ / 2 by linarith)
      (hasSchwartzTopCoeffs_inclusion hs₁ (add_le_add (le_refl k) hγ₁) hψ)
  have hloc := forwardLocalization_apply_energy R hk (i u)
  let J := realForwardEnergyEquiv 0 m₀ k
  have he : forwardLocalization R hk (L u) = J (RealPhaseSobolev.ofReal z
      (gaussianEmbeddedCutoff_isReal R hk (i u).isReal_toComplex)) := hloc
  calc
    _ = ⟪L (I v), forwardLocalization R hk (L u)⟫_ℝ := real_inner_comm _ _
    _ = ⟪weightedEnergyToRange 0 m₀ k (i (I v)).toComplex, weightedEnergyToRange 0 m₀ k z⟫_ℝ := by
      rw [he]
      rfl
    _ = _ := weightedEnergyToRange_inner_eq_moments D (i (I v)).toComplex z ψ htest hD

/-- Localization and the exponential shift act by their physical moments
on each smooth forward test. -/
theorem forwardLocalizedForm_eq_moments {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (R : ℕ) (hk : 0 ≤ k - 2 * (m₀ : ℝ)) (M rate : ℝ)
    (u : RealPhaseSobolev s m₀ (k + γ / 2)) (v : ForwardTrialSpace m₀ k)
    (D : Finset Modes) (ψ : Modes → S)
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ)
    (hD : ∀ n ∉ D, ψ n = 0) :
    let f := (forwardRealInclusion (m₀ := m₀) hs
      (show k ≤ k + γ / 2 by linarith) u).toComplex
    let z := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)
    forwardLocalizedForm hs hs₁ hγ hγ₁ R hk M rate u v =
      M * (∑ n ∈ D, (z.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re) -
        rate * (∑ n ∈ D, (f.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re) := by
  intro f z
  have h₀ := forwardEnergy_inner_eq_moments hs hs₁ hγ hγ₁ u v D ψ hψ hD
  have hχ := forwardLocalization_inner_eq_moments hs hs₁ hγ hγ₁ R hk u v D ψ hψ hD
  exact (forwardLocalizedForm_apply hs hs₁ hγ hγ₁ R hk M rate u v).trans
    (congrArg₂ (fun x y : ℝ => M * x - rate * y) hχ h₀)

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Inclusions
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # The real energy pivot for the forward problem -/

open PDEResLib Set
open scoped NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY


local notation "H[" s "," m "," k "]" => RealPhaseSobolev s m k

private def forwardRealEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    H[s, m₀, k] →L[ℝ] WeightedEnergySpace s m₀ k :=
  RealPhaseSobolev.compL (weightedEnergyToRange s m₀ k)

/-- The real fields inside the energy space (6.3), as a real submodule. -/
def forwardEnergySubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Submodule ℝ (WeightedEnergySpace s m₀ k) :=
  LinearMap.range (forwardRealEnergyEmbedding s m₀ k).toLinearMap

private theorem antilipschitz_forwardRealEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, AntilipschitzWith C (forwardRealEnergyEmbedding s m₀ k) := by
  obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
  refine ⟨C, fun x y => ?_⟩
  exact hC x.toComplex y.toComplex

private theorem isClosed_forwardEnergySubmodule (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (forwardEnergySubmodule s m₀ k : Set (WeightedEnergySpace s m₀ k)) := by
  obtain ⟨C, hC⟩ := antilipschitz_forwardRealEnergyEmbedding s m₀ k
  exact hC.isClosed_range (forwardRealEnergyEmbedding s m₀ k).uniformContinuous

/-- The real energy space of the forward problem: real fields with the energy (6.3) as their
squared norm. -/
def ForwardEnergySpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Type :=
  ↥(forwardEnergySubmodule s m₀ k)

/-! The instances of the real energy space are declared once, by name, so that instance search
never rebuilds them through the two submodule layers. -/

namespace ForwardEnergySpace

variable (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)

instance instNormedAddCommGroup : NormedAddCommGroup (ForwardEnergySpace s m₀ k) :=
  inferInstanceAs (NormedAddCommGroup ↥(forwardEnergySubmodule s m₀ k))

instance instInnerProductSpace : InnerProductSpace ℝ (ForwardEnergySpace s m₀ k) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(forwardEnergySubmodule s m₀ k))

instance instNormedSpace : NormedSpace ℝ (ForwardEnergySpace s m₀ k) :=
  (instInnerProductSpace s m₀ k).toNormedSpace

instance instModule : Module ℝ (ForwardEnergySpace s m₀ k) :=
  (instNormedSpace s m₀ k).toModule

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (ForwardEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toSeminormedAddCommGroup

instance instAddCommGroup : AddCommGroup (ForwardEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toAddCommGroup

instance instNorm : Norm (ForwardEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toNorm

instance instTopologicalSpace : TopologicalSpace (ForwardEnergySpace s m₀ k) :=
  (instSeminormedAddCommGroup s m₀ k).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

instance instCompleteSpace : CompleteSpace (ForwardEnergySpace s m₀ k) :=
  have : CompleteSpace ↥(forwardEnergySubmodule s m₀ k) :=
    (isClosed_forwardEnergySubmodule s m₀ k).completeSpace_coe
  inferInstanceAs (CompleteSpace ↥(forwardEnergySubmodule s m₀ k))

variable {s m₀ k}

/-- The underlying element of the complex energy space. -/
def val (z : ForwardEnergySpace s m₀ k) : WeightedEnergySpace s m₀ k :=
  Subtype.val (p := fun x => x ∈ forwardEnergySubmodule s m₀ k) z

theorem property (z : ForwardEnergySpace s m₀ k) : z.val ∈ forwardEnergySubmodule s m₀ k :=
  Subtype.property (p := fun x => x ∈ forwardEnergySubmodule s m₀ k) z

@[ext]
theorem ext {z w : ForwardEnergySpace s m₀ k} (h : z.val = w.val) : z = w :=
  Subtype.ext h

variable (s m₀ k) in
/-- The isometric inclusion of the real energy space into the complex one. -/
def valₗᵢ : ForwardEnergySpace s m₀ k →ₗᵢ[ℝ] WeightedEnergySpace s m₀ k :=
  (forwardEnergySubmodule s m₀ k).subtypeₗᵢ

@[simp]
theorem valₗᵢ_apply (z : ForwardEnergySpace s m₀ k) : valₗᵢ s m₀ k z = z.val :=
  rfl

end ForwardEnergySpace

private def forwardEquivOfBijective {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (hi : Function.Injective L) (hs : Function.Surjective L) : X ≃L[ℝ] Y :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)

/-- The real energy coordinates are equivalent to the full phase norm.
Their norm gives (6.3) exactly. -/
def realForwardEnergyEquiv (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    H[s, m₀, k] ≃L[ℝ] ForwardEnergySpace s m₀ k := by
  let A := forwardRealEnergyEmbedding s m₀ k
  let B : H[s, m₀, k] →L[ℝ] ForwardEnergySpace s m₀ k :=
    A.codRestrict (forwardEnergySubmodule s m₀ k) fun u => ⟨u, rfl⟩
  have hinj : Function.Injective B := by
    obtain ⟨C, hC⟩ := antilipschitz_forwardRealEnergyEmbedding s m₀ k
    exact fun u v h => hC.injective (congrArg ForwardEnergySpace.val h)
  have hsurj : Function.Surjective B := by
    intro z
    obtain ⟨u, hu⟩ := z.property
    exact ⟨u, ForwardEnergySpace.ext hu⟩
  exact forwardEquivOfBijective B hinj hsurj

theorem norm_sq_realForwardEnergyEquiv {s k : ℝ} {m₀ : ℝ≥0} (u : H[s, m₀, k]) :
    ‖realForwardEnergyEquiv s m₀ k u‖ ^ 2 = u.toComplex.energy := by
  simp only [realForwardEnergyEquiv, forwardEquivOfBijective]
  exact norm_sq_weightedEnergyToRange u.toComplex

theorem inner_realForwardEnergyEquiv {s k : ℝ} {m₀ : ℝ≥0} (u v : H[s, m₀, k]) :
    ⟪realForwardEnergyEquiv s m₀ k u, realForwardEnergyEquiv s m₀ k v⟫_ℝ =
      (⟪u.toComplex.derivative none, v.toComplex.derivative none⟫_ℂ +
        ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪u.toComplex.derivative (some (.inr a)), v.toComplex.derivative (some (.inr a))⟫_ℂ).re :=
              by
  simp only [realForwardEnergyEquiv, forwardEquivOfBijective]
  exact inner_weightedEnergyToRange u.toComplex v.toComplex

/-- Map the forward dissipation space (1.9) into the real energy pivot. -/
def forwardDissipationToEnergy {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) : H[s, m₀, k + γ / 2] →L[ℝ] ForwardEnergySpace 0 m₀ k :=
  (realForwardEnergyEquiv 0 m₀ k).toContinuousLinearMap.comp
    (forwardRealInclusion hs (le_add_of_nonneg_right (by positivity)))

theorem forwardTrial_energy_inclusion {s γ : ℝ} (m₀ : ℝ≥0) (k : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ)) :
    let I := (forwardDissipationToEnergy m₀ k hs hγ).comp
      (forwardTrialToDissipation m₀ k hs₁ hγ₁)
    Function.Injective I ∧ DenseRange I := by
  intro I
  let h₁ : k ≤ k + γ / 2 := le_add_of_nonneg_right (by positivity)
  let h₂ : k + γ / 2 ≤ k + 3 * m₀ := add_le_add (le_refl k) hγ₁
  let E := realForwardEnergyEquiv 0 m₀ k
  let A := forwardRealInclusion (m₀ := m₀) hs h₁
  let B := forwardRealInclusion (m₀ := m₀) hs₁ h₂
  let C := forwardTrialToViscous m₀ k
  have hA : DenseRange A := denseRange_forwardRealInclusion hs h₁
  have hB : DenseRange B := denseRange_forwardRealInclusion hs₁ h₂
  have hC : DenseRange C := denseRange_forwardTrialToViscous m₀ k
  have hI : Function.Injective (fun v => E (A (B (C v)))) := E.injective.comp
    ((forwardRealInclusion_injective hs h₁).comp
      ((forwardRealInclusion_injective hs₁ h₂).comp (forwardTrialToViscous_injective m₀ k)))
  have hD : DenseRange (fun v => E (A (B (C v)))) :=
    E.surjective.denseRange.comp (hA.comp (hB.comp hC B.continuous) A.continuous) E.continuous
  exact ⟨hI, hD⟩

end KineticTheory.Boltzmann.AMSY

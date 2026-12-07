import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDensity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot

/-! # The energy pivot and its core for the finite spatial projection -/

open PDEResLib MeasureTheory Set
open scoped NNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "U[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

open scoped PhaseReal

namespace ProjectedSpace

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `WeightedJet.realSubmodule s m₀ k`. -/
scoped instance (priority := 3000) instProjectedRealNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedAddCommGroup (WeightedJet.realSubmodule s m₀ k) :=
  (WeightedJet.realSubmodule s m₀ k).normedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed additive group structure on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 3000) instProjectedFourierNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset Λ) :
    NormedAddCommGroup (realFiniteFourierSpace s m₀ k A) :=
  (realFiniteFourierSpace s m₀ k A).normedAddCommGroup

/-- The seminormed additive group structure on `WeightedJet.realSubmodule s m₀ k`. -/
scoped instance (priority := 4000) instProjectedRealSemiNorm (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    SeminormedAddCommGroup (WeightedJet.realSubmodule s m₀ k) :=
  (instProjectedRealNorm s m₀ k).toSeminormedAddCommGroup

/-- The seminormed additive group structure on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 4000) instProjectedFourierSemiNorm
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    SeminormedAddCommGroup (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierNorm s m₀ k A).toSeminormedAddCommGroup

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `WeightedJet.realSubmodule s m₀ k`. -/
scoped instance (priority := 3000) instProjectedRealScalar (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (WeightedJet.realSubmodule s m₀ k) :=
  (WeightedJet.realSubmoduleInnerProductSpace s m₀ k).toNormedSpace

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 3000) instProjectedFourierScalar (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)
    (A : Finset Λ) :
    NormedSpace ℝ (realFiniteFourierSpace s m₀ k A) where
  toModule := Submodule.module (realFiniteFourierSpace s m₀ k A)
  norm_smul_le c x := (instProjectedRealScalar s m₀ k).norm_smul_le c x.val

/-- The topology on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 4000) instProjectedFourierTopology
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    TopologicalSpace (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierNorm s m₀ k A).toMetricSpace.toPseudoMetricSpace.toUniformSpace
    |>.toTopologicalSpace

/-- The real finite Fourier space is an additive commutative monoid under the inherited addition.
-/
scoped instance (priority := 4000) instProjectedFourierAdd
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    AddCommMonoid (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierNorm s m₀ k A).toAddCommGroup.toAddCommMonoid

/-- The additive commutative group structure on `WeightedJet.realSubmodule s m₀ k`. -/
scoped instance (priority := 4000) instProjectedRealGroup (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    AddCommGroup (WeightedJet.realSubmodule s m₀ k) :=
  (instProjectedRealNorm s m₀ k).toAddCommGroup

/-- The additive commutative group structure on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 4000) instProjectedFourierGroup
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    AddCommGroup (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierNorm s m₀ k A).toAddCommGroup

/-- The module structure over `ℝ` on `realFiniteFourierSpace s m₀ k A`. -/
scoped instance (priority := 4000) instProjectedFourierModule
    (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    Module ℝ (realFiniteFourierSpace s m₀ k A) :=
  (instProjectedFourierScalar s m₀ k A).toModule

end ProjectedSpace

open scoped ProjectedSpace

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Include a real projected field in the ambient viscous space. -/
def projectedViscousVal (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    U[m₀, k, A] →L[ℝ] WeightedJet 1 m₀ (k + 3 * m₀) :=
  { toFun := fun u => u.val.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_subtype_val.comp continuous_subtype_val }

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The map from the projected viscous space into the ambient (6.3) pivot. -/
def projectedEnergyInjection (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    U[m₀, k, A] →L[ℝ] weightedEnergyRange 0 m₀ k :=
  (weightedEnergyGelfand m₀ (show (0 : ℝ) ≤ 1 by norm_num)
    (show k ≤ k + 3 * m₀ by exact le_add_of_nonneg_right (by positivity))).ι.comp
      (projectedViscousVal m₀ k A)

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `projectedEnergyInjection m₀ k A` is injective. -/
theorem projectedEnergyInjection_injective (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :
    Function.Injective (projectedEnergyInjection m₀ k A) := by
  intro u v h
  let G := weightedEnergyGelfand m₀ (show (0 : ℝ) ≤ 1 by norm_num)
    (show k ≤ k + 3 * m₀ by exact le_add_of_nonneg_right (by positivity))
  change G.ι u.val.val = G.ι v.val.val at h
  exact Subtype.ext (Subtype.ext (G.injective h))

set_option synthInstance.maxHeartbeats 150000 in
/-- A real test in the finite spatial range with Schwartz velocity coefficients. -/
abbrev ProjectedSchwartzTest (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ) :=
  {u : U[m₀, k, A] // ∃ ψ : Λ → S, HasSchwartzTopCoeffs u.val.val ψ ∧ ∀ n ∉ A, ψ n = 0}

/-- Assume `Topology.IsEmbedding F`, `C ⊆ Set.range (F ∘ j)`, and `∀ x, F x ∈ closure C`. Then `j`
has dense range. -/
private theorem denseRange_of_ambient_mem_closure {X E J : Type*}
    [TopologicalSpace X] [TopologicalSpace E] {F : X → E}
    (hf : Topology.IsEmbedding F) (j : J → X) (C : Set E)
    (hS : C ⊆ Set.range (F ∘ j)) (hX : ∀ x, F x ∈ closure C) :
    DenseRange j := by
  intro x
  rw [hf.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact closure_mono hS (hX x)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `∀ n ∈ A, -n ∈ A`, then `(Subtype.val : ProjectedSchwartzTest m₀ k A → U[m₀, k, A])` has
dense range. -/
theorem denseRange_projectedSchwartzTest (m₀ : ℝ≥0) (k : ℝ) (A : Finset Λ)
    (hA : ∀ n ∈ A, -n ∈ A) :
    DenseRange (Subtype.val : ProjectedSchwartzTest m₀ k A → U[m₀, k, A]) := by
  let F (u : U[m₀, k, A]) := u.val.val
  let j : ProjectedSchwartzTest m₀ k A → U[m₀, k, A] := Subtype.val
  let C : Set (WeightedJet 1 m₀ (k + 3 * m₀)) := {f | f.IsReal ∧
    ∃ ψ : Λ → S, HasSchwartzTopCoeffs f ψ ∧ ∀ n ∉ A, ψ n = 0}
  have hF : Topology.IsEmbedding F := Topology.IsEmbedding.subtypeVal.comp
    Topology.IsEmbedding.subtypeVal
  have hC (u : U[m₀, k, A]) : F u ∈ closure C :=
    mem_closure_real_finiteSchwartz_fields A hA u.val u.property
  change DenseRange j
  refine denseRange_of_ambient_mem_closure hF j C ?_ hC
  rintro f ⟨hf, ψ, hψ, hψ₀⟩
  let fᵣ : WeightedJet.realSubmodule 1 m₀ (k + 3 * m₀) := ⟨f, hf⟩
  have hmem : fᵣ ∈ U[m₀, k, A] := by
    refine (mem_realFiniteFourierSpace_iff fᵣ).2 fun n hn => ?_
    apply WeightedBesselPotentialSpace.toDistribution_injective
    rw [show fᵣ.val = f from rfl, hψ n, hψ₀ n hn,
      WeightedBesselPotentialSpace.toDistribution_zero, map_zero]
  let fₐ : U[m₀, k, A] := ⟨fᵣ, hmem⟩
  have hcore : ∃ ψ : Λ → S, HasSchwartzTopCoeffs fₐ.val.val ψ ∧ ∀ n ∉ A, ψ n = 0 :=
    ⟨ψ, hψ, hψ₀⟩
  exact ⟨(⟨fₐ, hcore⟩ : ProjectedSchwartzTest m₀ k A), rfl⟩

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real (6.3) pivot tests a field through the corresponding
finite family of physical Fourier moments. -/
theorem weightedEnergyToRange_inner_eq_moments {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset Λ) (h f : WeightedJet 0 m₀ k) (ψ : Λ → S)
    (hψ : HasSchwartzTopCoeffs h ψ) (hψ₀ : ∀ n ∉ A, ψ n = 0) :
    ⟪weightedEnergyToRange 0 m₀ k h, weightedEnergyToRange 0 m₀ k f⟫_ℝ =
      ∑ n ∈ A, (f.moment n (weightedAdjointModeTest m₀ k n (ψ n))).re := by
  have hv (n : Λ) : phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (h.component none) =
      WeightedBesselPotentialSpace.ofSchwartz (ψ n) := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact (hψ n).trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz _).symm
  rw [inner_weightedEnergyToRange, h.inner_energy_eq_sum_moment f A ψ hv hψ₀, Complex.re_sum]

set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `s ≤ t`, `k ≤ l`, and `ψ` represents the top spatial Fourier coefficients of `u` by
Schwartz functions. Then `ψ` represents the top spatial Fourier coefficients of
`WeightedJet.inclusion hs hk u` by Schwartz functions. -/
theorem hasSchwartzTopCoeffs_inclusion {s t k l : ℝ} {m₀ : ℝ≥0}
    (hs : s ≤ t) (hk : k ≤ l) {u : WeightedJet t m₀ l} {ψ : Λ → S}
    (hψ : HasSchwartzTopCoeffs u ψ) : HasSchwartzTopCoeffs (WeightedJet.inclusion hs hk u) ψ :=
  fun n => (WeightedJet.toDistribution_coeff_inclusion hs hk u none n).trans (hψ n)

end KineticTheory.Boltzmann.AMSY

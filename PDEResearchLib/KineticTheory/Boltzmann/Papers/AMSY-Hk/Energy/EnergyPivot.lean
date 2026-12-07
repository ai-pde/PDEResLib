import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.JetEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes
import Mathlib.Analysis.Normed.Group.Hom

/-! # Hilbert realization of the energy in (6.3) -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- The spatial derivative index associated to an optional second-order index. -/
private def energyDerivative (a : Option Second) : SpatialDerivative := a.map Sum.inr

/-- The Hilbert product of phase spaces for the undifferentiated and second-order energy
components. -/
private abbrev EnergyComponents (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :=
  PiLp 2 (fun a : Option Second => PhaseL2 s (derivativeWeight m₀ k (energyDerivative a)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Keep the undifferentiated component and all second derivatives in the
equivalent energy of (6.3). -/
def weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    WeightedJet s m₀ k →L[ℂ] EnergyComponents s m₀ k :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Option Second => WeightedJet.component (energyDerivative a))

set_option synthInstance.maxHeartbeats 150000 in
/-- The squared norm of `weightedEnergyEmbedding s m₀ k u` equals `u.energy`. -/
theorem norm_sq_weightedEnergyEmbedding {s k : ℝ} {m₀ : ℝ≥0} (u : WeightedJet s m₀ k) :
    ‖weightedEnergyEmbedding s m₀ k u‖ ^ 2 = u.energy := by
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ a : Option Second, ‖u.component (energyDerivative a)‖ ^ 2 = _
  rw [Fintype.sum_option]
  rfl

set_option maxHeartbeats 420000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- If `f` belongs to $L^2$ with respect to `ν`, then `fun t => (f t).energy` is integrable with
respect to `ν`. -/
theorem WeightedJet.integrable_energy {s k : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    {f : ℝ → WeightedJet s m₀ k} (hf : MemLp f 2 ν) :
    Integrable (fun t => (f t).energy) ν := by
  have h := ((weightedEnergyEmbedding s m₀ k).comp_memLp' hf).integrable_norm_rpow
    (by norm_num) (by norm_num)
  simpa only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_ofNat,
    norm_sq_weightedEnergyEmbedding] using h

/-- Assume `0 ≤ a`, `0 ≤ b`, `0 ≤ C`, and `a ^ 2 ≤ C * b ^ 2`. Then `a` is bounded above by `√C *
b`. -/
private theorem norm_le_sqrt_mul_of_sq_le {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (h : a ^ 2 ≤ C * b ^ 2) : a ≤ √C * b := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_mul hC, Real.sqrt_sq hb] using Real.sqrt_le_sqrt h

set_option synthInstance.maxHeartbeats 150000 in
/-- There exists `C : ℝ≥0` such that for every `u : WeightedJet s m₀ k`, the norm of `u` is
bounded above by `C * ‖weightedEnergyEmbedding s m₀ k u‖`. -/
private theorem exists_norm_le_weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, ∀ u : WeightedJet s m₀ k, ‖u‖ ≤ C * ‖weightedEnergyEmbedding s m₀ k u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_le_energy (s := s) (m₀ := m₀) (k := k)
  refine ⟨⟨√C, Real.sqrt_nonneg _⟩, fun u => ?_⟩
  have hsq := (h u).2
  rw [← norm_sq_weightedEnergyEmbedding u] at hsq
  exact norm_le_sqrt_mul_of_sq_le (norm_nonneg u) (norm_nonneg _) (zero_le_one.trans hC) hsq

/-- If `∀ u, ‖u‖ ≤ C * ‖A u‖`, then `A` is antilipschitz with constant `C`. -/
private theorem antilipschitz_of_le_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    (A : E →L[ℂ] F) {C : ℝ≥0} (hC : ∀ u, ‖u‖ ≤ C * ‖A u‖) : AntilipschitzWith C A :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    simpa only [dist_eq_norm, map_sub] using hC (x - y)

set_option synthInstance.maxHeartbeats 150000 in
/-- There exists `C : ℝ≥0` such that `weightedEnergyEmbedding s m₀ k` is antilipschitz with
constant `C`. -/
theorem exists_antilipschitz_weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, AntilipschitzWith C (weightedEnergyEmbedding s m₀ k) := by
  obtain ⟨C, hC⟩ := exists_norm_le_weightedEnergyEmbedding s m₀ k
  exact ⟨C, antilipschitz_of_le_norm (weightedEnergyEmbedding s m₀ k) hC⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The pivot Hilbert space uses the norm of the energy (6.3). -/
def weightedEnergyRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Submodule ℂ (EnergyComponents s m₀ k) :=
  (weightedEnergyEmbedding s m₀ k).toLinearMap.range

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(weightedEnergyRange s m₀ k : Set (EnergyComponents s m₀ k))` is closed. -/
theorem isClosed_weightedEnergyRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (weightedEnergyRange s m₀ k : Set (EnergyComponents s m₀ k)) := by
  obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
  exact hC.isClosed_range (weightedEnergyEmbedding s m₀ k).lipschitz.uniformContinuous

set_option synthInstance.maxHeartbeats 150000 in
/-- `weightedEnergyRange s m₀ k` is complete. -/
instance weightedEnergyRange_complete (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    CompleteSpace (weightedEnergyRange s m₀ k) :=
  (isClosed_weightedEnergyRange s m₀ k).completeSpace_coe

set_option synthInstance.maxHeartbeats 150000 in
/-- The energy-space realization with a surjective continuous map from
the full weighted Sobolev space. -/
def weightedEnergyToRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    WeightedJet s m₀ k →L[ℂ] weightedEnergyRange s m₀ k :=
  (weightedEnergyEmbedding s m₀ k).codRestrict _ (fun u => ⟨u, rfl⟩)

set_option synthInstance.maxHeartbeats 150000 in
/-- `weightedEnergyToRange s m₀ k` is surjective. -/
theorem weightedEnergyToRange_surjective (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Function.Surjective (weightedEnergyToRange s m₀ k) := by
  rintro ⟨y, u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The squared norm of `weightedEnergyToRange s m₀ k u` equals `u.energy`. -/
theorem norm_sq_weightedEnergyToRange {s k : ℝ} {m₀ : ℝ≥0} (u : WeightedJet s m₀ k) :
    ‖weightedEnergyToRange s m₀ k u‖ ^ 2 = u.energy :=
  norm_sq_weightedEnergyEmbedding u

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℂ` on `weightedEnergyRange s m₀ k`. -/
instance weightedEnergyRange_complex_inner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℂ (weightedEnergyRange s m₀ k) := by
  letI (a : Option Second) : InnerProductSpace ℂ
      (PhaseL2 s (derivativeWeight m₀ k (energyDerivative a))) := MeasureTheory.L2.innerProductSpace
  letI : InnerProductSpace ℂ (EnergyComponents s m₀ k) := PiLp.innerProductSpace _
  exact Submodule.innerProductSpace _

set_option synthInstance.maxHeartbeats 150000 in
/-- The inner product space structure over `ℝ` on `weightedEnergyRange s m₀ k`. -/
instance weightedEnergyRange_real_inner (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (weightedEnergyRange s m₀ k) := InnerProductSpace.complexToReal

set_option synthInstance.maxHeartbeats 150000 in
/-- The real pivot pairs the zeroth and second spatial derivatives in
exactly the inner product of (6.3). -/
theorem inner_weightedEnergyToRange {s k : ℝ} {m₀ : ℝ≥0} (f g : WeightedJet s m₀ k) :
    ⟪weightedEnergyToRange s m₀ k f, weightedEnergyToRange s m₀ k g⟫_ℝ =
      (⟪f.component none, g.component none⟫_ℂ +
        ∑ a : Second, ⟪f.component (some (.inr a)), g.component (some (.inr a))⟫_ℂ).re := by
  letI (a : Option Second) : InnerProductSpace ℂ
      (PhaseL2 s (derivativeWeight m₀ k (energyDerivative a))) := MeasureTheory.L2.innerProductSpace
  letI : InnerProductSpace ℂ (EnergyComponents s m₀ k) := PiLp.innerProductSpace _
  change (⟪weightedEnergyEmbedding s m₀ k f, weightedEnergyEmbedding s m₀ k g⟫_ℂ).re = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

namespace PhaseReal

set_option synthInstance.maxHeartbeats 150000 in
/-- The normed vector space structure over `ℝ` on `WeightedJet s m₀ k`. -/
scoped instance phaseNormedSpaceReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    NormedSpace ℝ (WeightedJet s m₀ k) :=
  NormedSpace.restrictScalars ℝ ℂ (WeightedJet s m₀ k)

end PhaseReal

open scoped PhaseReal

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Gelfand triple whose Hilbert pivot has the norm in (6.3). -/
def weightedEnergyGelfand {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    @GelfandTriple (WeightedJet t m₀ l) (weightedEnergyRange s m₀ k)
      (weightedJetSubmodule t m₀ l).normedAddCommGroup inferInstance
      (instCompleteWeightedJet t m₀ l) (weightedEnergyRange s m₀ k).normedAddCommGroup
      (weightedEnergyRange_real_inner s m₀ k) (weightedEnergyRange_complete s m₀ k) := by
  let A : WeightedJet t m₀ l →L[ℂ] weightedEnergyRange s m₀ k :=
    (weightedEnergyToRange s m₀ k).comp (WeightedJet.inclusion (m₀ := m₀) hs hk)
  let J : WeightedJet t m₀ l →L[ℝ] weightedEnergyRange s m₀ k :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun c u => by
        change A ((c : ℂ) • u) = (c : ℂ) • A u
        exact A.map_smul _ _
      cont := A.continuous }
  have hI : Function.Injective (weightedEnergyToRange s m₀ k) := by
    obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
    exact fun x y h => hC.injective (congrArg Subtype.val h)
  exact ⟨J, hI.comp (WeightedJet.inclusion_injective hs hk),
    (weightedEnergyToRange_surjective s m₀ k).denseRange.comp
      (WeightedJet.inclusion_denseRange hs hk) (weightedEnergyToRange s m₀ k).continuous⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The pivot injection has exactly the forward energy of (6.3). -/
theorem norm_sq_weightedEnergyGelfand_ι {s t k l : ℝ} (m₀ : ℝ≥0)
    (hs : s ≤ t) (hk : k ≤ l) (u : WeightedJet t m₀ l) :
    ‖(weightedEnergyGelfand m₀ hs hk).ι u‖ ^ 2 = (WeightedJet.inclusion hs hk u).energy :=
  norm_sq_weightedEnergyToRange (WeightedJet.inclusion hs hk u)

section Projected

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The pivot of the Galerkin subspace is its closure in the energy norm. -/
def projectedEnergyRange (J : V →L[ℝ] H) : Submodule ℝ H :=
  J.toLinearMap.range.topologicalClosure

/-- `projectedEnergyRange J` is complete. -/
instance projectedEnergyRange_complete (J : V →L[ℝ] H) :
    CompleteSpace (projectedEnergyRange J) :=
  J.toLinearMap.range.isClosed_topologicalClosure.completeSpace_coe

/-- The Gelfand triple of a spatial Galerkin subspace inherits the
inner product of the ambient energy space. -/
def projectedEnergyGelfand (J : V →L[ℝ] H) (hJ : Function.Injective J) :
    GelfandTriple V (projectedEnergyRange J) := by
  let L : V →L[ℝ] projectedEnergyRange J :=
    J.codRestrict _ fun u => J.toLinearMap.range.le_topologicalClosure ⟨u, rfl⟩
  refine ⟨L, fun x y h => hJ (congrArg Subtype.val h), ?_⟩
  intro y
  have hy : y.val ∈ closure (Set.range J) := y.property
  rw [closure_subtype]
  exact (Set.mem_preimage.mpr (closure_mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L x, ⟨x, rfl⟩, rfl⟩) hy))

end Projected

end KineticTheory.Boltzmann.AMSY

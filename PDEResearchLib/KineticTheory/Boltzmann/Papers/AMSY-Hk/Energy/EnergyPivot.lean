import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.PhaseSobolevEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.LionsMagenes
import Mathlib.Analysis.Normed.Group.Hom

/-! # Hilbert realization of the energy in (6.3) -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

set_option synthInstance.maxHeartbeats 160000

namespace KineticTheory.Boltzmann.AMSY

/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- The spatial derivative index associated to an optional second-order index. -/
private def energyDerivative (a : Option Second) : SpatialDerivative := a.map Sum.inr

/-- The Hilbert product of phase spaces for the undifferentiated and second-order energy
components. -/
private abbrev EnergyComponents (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :=
  PiLp 2 (fun a : Option Second => PhaseL2 s (derivativeWeight m₀ k (energyDerivative a)))

/-- Keep the undifferentiated component and all second derivatives in the
equivalent energy of (6.3). -/
def weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    PhaseSobolev s m₀ k →L[ℂ] EnergyComponents s m₀ k :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Option Second => PhaseSobolev.derivative (energyDerivative a))

theorem norm_sq_weightedEnergyEmbedding {s k : ℝ} {m₀ : ℝ≥0} (u : PhaseSobolev s m₀ k) :
    ‖weightedEnergyEmbedding s m₀ k u‖ ^ 2 = u.energy := by
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ a : Option Second, ‖u.derivative (energyDerivative a)‖ ^ 2 = _
  rw [Fintype.sum_option]
  rfl

theorem PhaseSobolev.integrable_energy {s k : ℝ} {m₀ : ℝ≥0} {ν : Measure ℝ}
    {f : ℝ → PhaseSobolev s m₀ k} (hf : MemLp f 2 ν) :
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

private theorem exists_norm_le_weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, ∀ u : PhaseSobolev s m₀ k, ‖u‖ ≤ C * ‖weightedEnergyEmbedding s m₀ k u‖ := by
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

theorem exists_antilipschitz_weightedEnergyEmbedding (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    ∃ C : ℝ≥0, AntilipschitzWith C (weightedEnergyEmbedding s m₀ k) := by
  obtain ⟨C, hC⟩ := exists_norm_le_weightedEnergyEmbedding s m₀ k
  exact ⟨C, antilipschitz_of_le_norm (weightedEnergyEmbedding s m₀ k) hC⟩

/-- The range of the energy embedding, as a submodule of the derivative components. -/
def weightedEnergyRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Submodule ℂ (EnergyComponents s m₀ k) :=
  (weightedEnergyEmbedding s m₀ k).toLinearMap.range

theorem isClosed_weightedEnergyRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    IsClosed (weightedEnergyRange s m₀ k : Set (EnergyComponents s m₀ k)) := by
  obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
  exact hC.isClosed_range (weightedEnergyEmbedding s m₀ k).lipschitz.uniformContinuous

/-- The complex energy space of (6.3): the range of the energy embedding, whose squared norm
is the energy. -/
def WeightedEnergySpace (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : Type :=
  ↥(weightedEnergyRange s m₀ k)

/-! The instances of the energy space are declared once, by name, so that instance search
never rebuilds them through the submodule and `PiLp` structure. -/

namespace WeightedEnergySpace

variable (s : ℝ) (m₀ : ℝ≥0) (k : ℝ)

instance instNormedAddCommGroup : NormedAddCommGroup (WeightedEnergySpace s m₀ k) :=
  inferInstanceAs (NormedAddCommGroup ↥(weightedEnergyRange s m₀ k))

instance instInnerProductSpace : InnerProductSpace ℂ (WeightedEnergySpace s m₀ k) := by
  letI (a : Option Second) : InnerProductSpace ℂ
      (PhaseL2 s (derivativeWeight m₀ k (energyDerivative a))) := MeasureTheory.L2.innerProductSpace
  letI : InnerProductSpace ℂ (EnergyComponents s m₀ k) := PiLp.innerProductSpace _
  exact Submodule.innerProductSpace (weightedEnergyRange s m₀ k)

instance instNormedSpace : NormedSpace ℂ (WeightedEnergySpace s m₀ k) :=
  (instInnerProductSpace s m₀ k).toNormedSpace

instance instModule : Module ℂ (WeightedEnergySpace s m₀ k) :=
  (instNormedSpace s m₀ k).toModule

/-- The real inner product, by restriction of scalars. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (WeightedEnergySpace s m₀ k) :=
  InnerProductSpace.complexToReal

instance instNormedSpaceReal : NormedSpace ℝ (WeightedEnergySpace s m₀ k) :=
  (instInnerProductSpaceReal s m₀ k).toNormedSpace

instance instModuleReal : Module ℝ (WeightedEnergySpace s m₀ k) :=
  (instNormedSpaceReal s m₀ k).toModule

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (WeightedEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toSeminormedAddCommGroup

instance instAddCommGroup : AddCommGroup (WeightedEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toAddCommGroup

instance instNorm : Norm (WeightedEnergySpace s m₀ k) :=
  (instNormedAddCommGroup s m₀ k).toNorm

instance instTopologicalSpace : TopologicalSpace (WeightedEnergySpace s m₀ k) :=
  (instSeminormedAddCommGroup s m₀ k).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

instance instCompleteSpace : CompleteSpace (WeightedEnergySpace s m₀ k) :=
  have : CompleteSpace ↥(weightedEnergyRange s m₀ k) :=
    (isClosed_weightedEnergyRange s m₀ k).completeSpace_coe
  inferInstanceAs (CompleteSpace ↥(weightedEnergyRange s m₀ k))

variable {s m₀ k}

/-- The derivative components of an element of the energy space. -/
def val (f : WeightedEnergySpace s m₀ k) : EnergyComponents s m₀ k :=
  Subtype.val (p := fun x => x ∈ weightedEnergyRange s m₀ k) f

/-- An element of the range of the energy embedding. -/
def mk (x : EnergyComponents s m₀ k) (hx : x ∈ weightedEnergyRange s m₀ k) :
    WeightedEnergySpace s m₀ k :=
  ⟨x, hx⟩

theorem property (f : WeightedEnergySpace s m₀ k) : f.val ∈ weightedEnergyRange s m₀ k :=
  Subtype.property (p := fun x => x ∈ weightedEnergyRange s m₀ k) f

@[ext]
theorem ext {f g : WeightedEnergySpace s m₀ k} (h : f.val = g.val) : f = g :=
  Subtype.ext h

theorem val_injective : Function.Injective (val : WeightedEnergySpace s m₀ k → _) :=
  fun _ _ => ext

variable (s m₀ k) in
/-- The isometric inclusion of the energy space into its derivative components. -/
def valₗᵢ : WeightedEnergySpace s m₀ k →ₗᵢ[ℂ] EnergyComponents s m₀ k :=
  (weightedEnergyRange s m₀ k).subtypeₗᵢ

@[simp]
theorem valₗᵢ_apply (f : WeightedEnergySpace s m₀ k) : valₗᵢ s m₀ k f = f.val :=
  rfl

end WeightedEnergySpace

/-- The energy-space realization with a surjective continuous map from
the full weighted Sobolev space. -/
def weightedEnergyToRange (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    PhaseSobolev s m₀ k →L[ℂ] WeightedEnergySpace s m₀ k :=
  (weightedEnergyEmbedding s m₀ k).codRestrict (weightedEnergyRange s m₀ k) (fun u => ⟨u, rfl⟩)

@[simp]
theorem val_weightedEnergyToRange {s k : ℝ} {m₀ : ℝ≥0} (u : PhaseSobolev s m₀ k) :
    (weightedEnergyToRange s m₀ k u).val = weightedEnergyEmbedding s m₀ k u :=
  rfl

theorem weightedEnergyToRange_surjective (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Function.Surjective (weightedEnergyToRange s m₀ k) := by
  intro y
  obtain ⟨u, hu⟩ := y.property
  exact ⟨u, WeightedEnergySpace.ext hu⟩

theorem weightedEnergyToRange_injective (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    Function.Injective (weightedEnergyToRange s m₀ k) := by
  obtain ⟨C, hC⟩ := exists_antilipschitz_weightedEnergyEmbedding s m₀ k
  exact fun x y h => hC.injective (congrArg WeightedEnergySpace.val h)

theorem norm_sq_weightedEnergyToRange {s k : ℝ} {m₀ : ℝ≥0} (u : PhaseSobolev s m₀ k) :
    ‖weightedEnergyToRange s m₀ k u‖ ^ 2 = u.energy :=
  norm_sq_weightedEnergyEmbedding u

/-- The real pivot pairs the zeroth and second spatial derivatives in
exactly the inner product of (6.3). -/
theorem inner_weightedEnergyToRange {s k : ℝ} {m₀ : ℝ≥0} (f g : PhaseSobolev s m₀ k) :
    ⟪weightedEnergyToRange s m₀ k f, weightedEnergyToRange s m₀ k g⟫_ℝ =
      (⟪f.derivative none, g.derivative none⟫_ℂ +
        ∑ a : Second, ⟪f.derivative (some (.inr a)), g.derivative (some (.inr a))⟫_ℂ).re := by
  letI (a : Option Second) : InnerProductSpace ℂ
      (PhaseL2 s (derivativeWeight m₀ k (energyDerivative a))) := MeasureTheory.L2.innerProductSpace
  letI : InnerProductSpace ℂ (EnergyComponents s m₀ k) := PiLp.innerProductSpace _
  change (⟪weightedEnergyEmbedding s m₀ k f, weightedEnergyEmbedding s m₀ k g⟫_ℂ).re = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

section RealInclusion

/-- The inclusion of `PhaseSobolev t m₀ l` into the energy pivot, as a real map. -/
private def weightedEnergyRealInclusion {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    PhaseSobolev t m₀ l →L[ℝ] WeightedEnergySpace s m₀ k :=
  let A : PhaseSobolev t m₀ l →L[ℂ] WeightedEnergySpace s m₀ k :=
    (weightedEnergyToRange s m₀ k).comp (PhaseSobolev.inclusion (m₀ := m₀) hs hk)
  { toFun := A
    map_add' := A.map_add
    map_smul' := fun c u => A.map_smul (c : ℂ) u
    cont := A.continuous }

/-- The real inclusion into the energy pivot is injective. -/
private theorem weightedEnergyRealInclusion_injective {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t)
    (hk : k ≤ l) :
    Function.Injective (weightedEnergyRealInclusion (s := s) (k := k) m₀ hs hk) :=
  (weightedEnergyToRange_injective s m₀ k).comp (PhaseSobolev.inclusion_injective hs hk)

/-- The real inclusion into the energy pivot has dense range. -/
private theorem weightedEnergyRealInclusion_denseRange {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t)
    (hk : k ≤ l) : DenseRange (weightedEnergyRealInclusion (s := s) (k := k) m₀ hs hk) :=
  (weightedEnergyToRange_surjective s m₀ k).denseRange.comp
    (PhaseSobolev.inclusion_denseRange hs hk) (weightedEnergyToRange s m₀ k).continuous

end RealInclusion

/-- The Gelfand triple whose Hilbert pivot has the norm in (6.3). -/
def weightedEnergyGelfand {s t k l : ℝ} (m₀ : ℝ≥0) (hs : s ≤ t) (hk : k ≤ l) :
    GelfandTriple (PhaseSobolev t m₀ l) (WeightedEnergySpace s m₀ k) :=
  ⟨weightedEnergyRealInclusion m₀ hs hk, weightedEnergyRealInclusion_injective m₀ hs hk,
    weightedEnergyRealInclusion_denseRange m₀ hs hk⟩

/-- The pivot injection has exactly the forward energy of (6.3). -/
theorem norm_sq_weightedEnergyGelfand_ι {s t k l : ℝ} (m₀ : ℝ≥0)
    (hs : s ≤ t) (hk : k ≤ l) (u : PhaseSobolev t m₀ l) :
    ‖(weightedEnergyGelfand m₀ hs hk).ι u‖ ^ 2 = (PhaseSobolev.inclusion hs hk u).energy :=
  norm_sq_weightedEnergyToRange (PhaseSobolev.inclusion hs hk u)

section Projected

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The pivot of the finite-mode subspace is its closure in the energy norm. -/
def projectedEnergyRange (J : V →L[ℝ] H) : Submodule ℝ H :=
  J.toLinearMap.range.topologicalClosure

/-- `projectedEnergyRange J` is complete. -/
instance projectedEnergyRange_complete (J : V →L[ℝ] H) :
    CompleteSpace (projectedEnergyRange J) :=
  J.toLinearMap.range.isClosed_topologicalClosure.completeSpace_coe

/-- The Gelfand triple of a finite spatial-mode subspace inherits the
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

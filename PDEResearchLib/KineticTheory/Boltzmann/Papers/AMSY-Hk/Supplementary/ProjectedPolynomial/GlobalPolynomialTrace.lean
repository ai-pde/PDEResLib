import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedEvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # Initial trace for the projected polynomial equation -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal Interval InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

set_option maxHeartbeats 600000 in
/-- A square-integrable dual right-hand side and its projected separated identities
suffice for the energy identity and initial trace of the polynomial approximations. -/
theorem projected_memW_of_separated_inner_tests {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : V →L[ℝ] H) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 < T) (U : ℝ → V) (F : ℝ → StrongDual ℝ V) (z : H)
    (hU : MemLp U 2 (volume.restrict (Ioo 0 T)))
    (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    {X : Type*} (ι : X → V) (hι : DenseRange ι) :
    let G := projectedEnergyGelfand L hL
    letI : CompleteSpace (projectedEnergyRange L) := projectedEnergyRange_complete L
    (∀ x (η : SchwartzMap ℝ ℝ), HasCompactSupport η → tsupport η ⊆ Iio T →
      (∫ t in Ioo 0 T, deriv η t * ⟪L (ι x), L (U t)⟫_ℝ) +
        (∫ t in Ioo 0 T, η t * F t (ι x)) = -(η 0) * ⟪L (ι x), z⟫_ℝ) →
    G.MemW 0 T 2 2 U F ∧ ‖G.continuousRep 0 T U 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  intro G hWeak
  letI : CompleteSpace (projectedEnergyRange L) := projectedEnergyRange_complete L
  haveI : (projectedEnergyRange L).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let z₀ := (projectedEnergyRange L).orthogonalProjectionOnto z
  have hi (x : V) (t : ℝ) : G.jι (U t) x = ⟪L x, L (U t)⟫_ℝ :=
    (GelfandTriple.jι_apply G (U t) x).trans (real_inner_comm _ _)
  have hz (x : V) : G.j z₀ x = ⟪L x, z⟫_ℝ := by
    rw [GelfandTriple.j_apply, real_inner_comm]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  have hTests x (η : SchwartzMap ℝ ℝ) (hη : HasCompactSupport η) (hηT : tsupport η ⊆ Iio T) :
      (∫ t in Ioo 0 T, deriv η t * G.jι (U t) (ι x)) +
        (∫ t in Ioo 0 T, η t * F t (ι x)) = -(η 0) * G.j z₀ (ι x) := by
    simpa only [hi, hz] using hWeak x η hη hηT
  obtain ⟨hW, hTrace⟩ := memW_and_trace_of_separated_tests G hT z₀ hU hF ι hι hTests
  refine ⟨hW, ?_⟩
  rw [hTrace]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Submodule.norm_orthogonalProjectionOnto_apply_le (projectedEnergyRange L) z) 2

set_option maxHeartbeats 350000 in
/-- A trajectory that lies in the real projected submodule almost everywhere
can be regarded as a trajectory in that submodule with the same time norm. -/
theorem exists_memLp_projected_representative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Submodule ℝ V)
    {ν : Measure ℝ} {p : ℝ≥0∞} {u : ℝ → V} (hu : MemLp u p ν)
    (hU : ∀ᵐ t ∂ν, u t ∈ U) :
    ∃ v : ℝ → U, MemLp v p ν ∧ (fun t => (v t).val) =ᵐ[ν] u := by
  classical
  let v (t : ℝ) : U := if h : u t ∈ U then ⟨u t, h⟩ else 0
  have he : (fun t => (v t).val) =ᵐ[ν] u := hU.mono fun t ht => by simp [v, ht]
  have hEmb : Topology.IsEmbedding (Subtype.val : U → V) := Topology.IsEmbedding.subtypeVal
  have hMeas : AEStronglyMeasurable v ν :=
    hEmb.aestronglyMeasurable_comp_iff.1 (hu.aestronglyMeasurable.congr he.symm)
  refine ⟨v, hu.of_le hMeas ?_, he⟩
  exact he.mono fun _ ht => le_of_eq (congrArg norm ht)

end KineticTheory.Boltzmann.AMSY

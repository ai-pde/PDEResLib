import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ClassSlices
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.JointLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurable velocity Sobolev representatives -/

open Filter MeasureTheory PDEResLib TemperedDistribution Set Topology
open PDEResLib.TimeDependent
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "H" => WeightedBesselPotentialSpace V ℂ
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

/-- A canonical measurable Sobolev section agrees with every compatible velocity
representative. Defining it through the weighted L² embedding allows applications in which
the available representatives were first constructed slice by slice. -/
theorem exists_aestronglyMeasurable_weightedVelocityField
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X × V → ℝ} (hf : Measurable f) {a w : ℝ} (ha : 0 ≤ a) :
    ∃ U : X → Hᵣ a w, AEStronglyMeasurable U μ ∧ ∀ x : X, ∀ Y : Hᵣ a w,
      (JFA.weightedSobolevToL2 ha Y.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w * f (x, v) : ℝ) : ℂ)) → U x = Y := by
  let I := (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a w 2).trans
    (BesselPotentialSpace.besselLpₗᵢ V ℂ a 2)
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : MeasurableSpace (Lp ℂ 2 (volume : Measure V)) := borel _
  letI : BorelSpace (Lp ℂ 2 (volume : Measure V)) := ⟨rfl⟩
  letI : SecondCountableTopology (H a w 2) :=
    I.isometry.isEmbedding.secondCountableTopology
  letI : CompleteSpace (Hᵣ a w) :=
    (WeightedBesselPotentialSpace.isClosed_realSubmodule a w).isComplete.completeSpace_coe
  letI : MeasurableSpace (Hᵣ a w) := borel _
  letI : BorelSpace (Hᵣ a w) := ⟨rfl⟩
  let L := JFA.weightedSobolevToL2 (ℓ := w) ha
  let m (u : Hᵣ a w) := L u.1
  have hm : Continuous m := L.continuous.comp continuous_subtype_val
  have hmi : Function.Injective m := by
    intro u v he
    apply Subtype.ext
    apply (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a w 2).injective
    exact BesselPotentialSpace.toL2_injective ha he
  let F (p : X × V) : ℂ := (bracket p.2 ^ w * f p : ℝ)
  have hFm : Measurable F :=
    Complex.continuous_ofReal.measurable.comp
      (((continuous_bracket_rpow w).measurable.comp measurable_snd).mul hf)
  let q := sectionLp 2 volume F
  have hq : AEStronglyMeasurable q μ :=
    aestronglyMeasurable_sectionLp (by norm_num) hFm.aestronglyMeasurable
  obtain ⟨M, hM, hMm⟩ := (hm.measurableEmbedding hmi).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  refine ⟨M ∘ q, (hM.comp_aemeasurable hq.aemeasurable).aestronglyMeasurable, ?_⟩
  intro x Y hY
  have h₂ : MemLp (fun v => F (x, v)) 2 volume := (Lp.memLp _).ae_eq hY
  have hq' : q x = m Y := by
    change sectionLp 2 volume F x = m Y
    rw [sectionLp_of_memLp h₂]
    exact Lp.ext (h₂.coeFn_toLp.trans hY.symm)
  change M (q x) = Y
  rw [hq']
  exact congrFun hMm Y

/-- For jointly measurable input, compatible real Sobolev representatives of its velocity
slices form a strongly measurable family. The statement retains any pointwise norm majorant. -/
theorem exists_aestronglyMeasurable_velocitySobolev
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X × V → ℝ} (hf : Measurable f) {a w : ℝ} (ha : 0 ≤ a) {B : X → ℝ}
    (hF : ∀ᵐ x ∂μ, ∃ (u : L²) (U : Hᵣ a w),
      (u : V → ℝ) =ᵐ[volume] (fun v => f (x, v)) ∧
      U.1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      ‖U‖ ≤ B x) :
    ∃ U : X → Hᵣ a w, AEStronglyMeasurable U μ ∧ ∀ᵐ x ∂μ, ∃ u : L²,
      (u : V → ℝ) =ᵐ[volume] (fun v => f (x, v)) ∧
      (U x).1.toDistribution = ((LpComplexification.ofRealLp u : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) ∧
      ‖U x‖ ≤ B x := by
  obtain ⟨U, hU, he⟩ := exists_aestronglyMeasurable_weightedVelocityField hf ha (w := w) (μ := μ)
  refine ⟨U, hU, hF.mono fun x ⟨u, Y, hu, hY, hB⟩ => ?_⟩
  have hUY := he x Y ((weightedSobolevToL2_ae_of_real_repr ha hY).trans
    (hu.mono fun v hv => by simp only [hv]))
  rw [hUY]
  exact ⟨u, hu, hY, hB⟩

end KineticTheory.Boltzmann.AMUXY.ARMA

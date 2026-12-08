import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphEnergy
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Extending a measurable tested source to the graph dual -/

open Filter MeasureTheory TopologicalSpace
open scoped Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA

private theorem aestronglyMeasurable_dual_of_eval
    {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] (F : X → StrongDual ℝ H)
    (hF : ∀ v : H, AEMeasurable (fun x => F x v) μ) :
    AEStronglyMeasurable F μ := by
  let I := InnerProductSpace.toDual ℝ H
  letI : SecondCountableTopology (StrongDual ℝ H) :=
    I.symm.isometry.isEmbedding.secondCountableTopology
  letI : CompleteSpace (StrongDual ℝ H) := inferInstance
  letI : MeasurableSpace (StrongDual ℝ H) := borel _
  letI : BorelSpace (StrongDual ℝ H) := ⟨rfl⟩
  let L (u : StrongDual ℝ H) (n : ℕ) := u (denseSeq H n)
  have hc : Continuous L := continuous_pi fun n => (ContinuousLinearMap.apply ℝ ℝ
    (denseSeq H n)).continuous
  have hi : Function.Injective L := by
    intro u v h
    ext z
    refine (denseRange_denseSeq H).induction_on z (isClosed_eq u.continuous v.continuous)
      (fun n => congrFun h n)
  have hm : AEMeasurable (L ∘ F) μ := aemeasurable_pi_lambda _ fun n => hF (denseSeq H n)
  exact ((hc.measurableEmbedding hi).aemeasurable_comp_iff.mp hm).aestronglyMeasurable

/-- A scalar source linear on a dense test core, with a square-integrable norm bound,
has a Bochner L² representative in the dual. -/
theorem exists_memLp_dual_of_core
    {X V H : Type*} [MeasurableSpace X] {μ : Measure X}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] (j : V →ₗ[ℝ] H) (hj : DenseRange j)
    {q : X → V →ₗ[ℝ] ℝ} (hq : ∀ v : V, AEMeasurable (fun x => q x v) μ)
    {b : X → ℝ} (hb : MemLp b 2 μ)
    (h : ∀ᵐ x ∂μ, ∀ v, ‖q x v‖ ≤ ‖b x‖ * ‖j v‖) :
    ∃ F : X → StrongDual ℝ H, MemLp F 2 μ ∧
      ∀ᵐ x ∂μ, ∀ v, F x (j v) = q x v := by
  let F (x : X) : StrongDual ℝ H := (q x).extendOfNorm j
  have he : ∀ᵐ x ∂μ, ∀ v, F x (j v) = q x v :=
    h.mono fun x hx v => LinearMap.extendOfNorm_eq hj ⟨‖b x‖, hx⟩ v
  have hm (z : H) : AEMeasurable (fun x => F x z) μ := by
    obtain ⟨g, hg, hl⟩ := mem_closure_iff_seq_limit.mp (hj z)
    choose v hv using hg
    have hlim := hl.congr fun n => (hv n).symm
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n x => q x (v n))
      (fun n => hq (v n)) ?_
    filter_upwards [he] with x hx
    exact ((F x).continuous.continuousAt.tendsto.comp hlim).congr fun n => hx (v n)
  refine ⟨F, hb.of_le (aestronglyMeasurable_dual_of_eval F hm) ?_, he⟩
  filter_upwards [h] with x hx
  exact LinearMap.opNorm_extendOfNorm_le hj (norm_nonneg _) hx

end KineticTheory.Boltzmann.AMUXY.ARMA

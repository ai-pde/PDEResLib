import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# `Lᵖ` seminorms of functions with the same norm

`eLpNorm f p μ` is `∞` when `f` is not a.e. strongly measurable, so `eLpNorm_congr_norm_ae` asks for
the measurability of both functions. It is enough that the two functions are measurable
simultaneously:

* `PDEResLib.eLpNorm_congr_norm_ae_of_iff`: `‖f‖ = ‖g‖` a.e. gives `‖f‖_{Lᵖ} = ‖g‖_{Lᵖ}` when `f` is
  a.e. strongly measurable iff `g` is;
* `PDEResLib.eLpNorm_linearIsometryEquiv_comp`: `‖e ∘ f‖_{Lᵖ} = ‖f‖_{Lᵖ}` for a linear isometric
  equivalence `e` and every `f`;
* `PDEResLib.MemLp.linearIsometryEquiv_comp`: `e ∘ f ∈ Lᵖ` for `f ∈ Lᵖ`;
* `ContinuousOn.aestronglyMeasurable_of_ae_mem`: a function continuous on `V` is a.e. strongly
  measurable for every measure carried by `V`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace PDEResLib

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Functions with the same norm a.e. have the same `Lᵖ` seminorm, if one of them is a.e. strongly
measurable exactly when the other is. -/
theorem eLpNorm_congr_norm_ae_of_iff {f : α → F} {g : α → G}
    (hfg : AEStronglyMeasurable f μ ↔ AEStronglyMeasurable g μ) (h : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eLpNorm f p μ = eLpNorm g p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_congr_norm_ae hf (hfg.1 hf) h
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      eLpNorm_of_not_aestronglyMeasurable fun hg => hf (hfg.2 hg)]

/-- Composition with a linear isometric equivalence preserves `Lᵖ` seminorms. -/
theorem eLpNorm_linearIsometryEquiv_comp {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [NormedSpace 𝕜 G] (e : F ≃ₗᵢ[𝕜] G) (f : α → F) :
    eLpNorm (fun x => e (f x)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae_of_iff e.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff
    (Eventually.of_forall fun x => e.norm_map (f x))

/-- Composition with a linear isometric equivalence preserves `Lᵖ`. -/
theorem MemLp.linearIsometryEquiv_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [NormedSpace 𝕜 G] (e : F ≃ₗᵢ[𝕜] G) {f : α → F} (hf : MemLp f p μ) :
    MemLp (fun x => e (f x)) p μ :=
  hf.congr_norm (e.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (e.norm_map (f x)).symm)

/-- A function continuous on a set which contains almost every point is a.e. strongly
measurable; the set need not be measurable. -/
theorem _root_.ContinuousOn.aestronglyMeasurable_of_ae_mem {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopologyEither X Y]
    {ν : Measure X} {f : X → Y} {V : Set X} (hf : ContinuousOn f V) (hV : ∀ᵐ x ∂ν, x ∈ V) :
    AEStronglyMeasurable f ν := by
  obtain ⟨W, hVW, hWm, hW⟩ := exists_measurable_superset_of_null (show ν Vᶜ = 0 from hV)
  have h := (hf.mono (Set.compl_subset_comm.1 hVW)).aestronglyMeasurable (μ := ν) hWm.compl
  rwa [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂ν, x ∈ Wᶜ from by
    simpa [ae_iff] using hW)] at h

end PDEResLib

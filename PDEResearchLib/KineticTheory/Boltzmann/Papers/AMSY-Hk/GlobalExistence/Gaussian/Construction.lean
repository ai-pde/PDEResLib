import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Semigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.BoundedFeedback
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Cutoff

/-! # Constructing the Gaussian summand of a given polynomial trajectory -/

open MeasureTheory Set
open scoped NNReal Interval

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option synthInstance.maxHeartbeats 160000 in
/-- Construct the Gaussian trajectory of (S2) from the original
polynomial trajectory, with the actual localization feedback. -/
theorem exists_gaussianSpatialVolterra {m₀ : ℝ≥0} {k T M : ℝ}
    (S : C0Semigroup ℂ GaussianSpatialSpace) (hS : S.IsBound 1 0)
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (hT : 0 ≤ T)
    (f : ℝ → PhaseSobolev 0 m₀ k) (hf : IntegrableOn f (Ioo 0 T)) :
    let L := (M : ℂ) • gaussianSpatialCutoff R hk
    let E := gaussianSpatialEmbedding m₀ k
    ∃ u : ℝ → GaussianSpatialSpace, ContinuousOn u (Icc 0 T) ∧
      let H (t : ℝ) := L (f t - E (u t))
      IntegrableOn H (Ioo 0 T) ∧
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => S (t - r) (H r)) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (H r) := by
  intro L E
  let F (t : ℝ) := L (f t)
  let B := L.comp E
  have hF : IntegrableOn F (Ioo 0 T) := L.integrable_comp hf
  have hF' : IntegrableOn F (Icc 0 T) := by
    change Integrable F (volume.restrict (Icc 0 T))
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hF
  let hV := C0Semigroup.exists_feedbackVolterra (X := GaussianSpatialSpace) S hS B hT (F := F) hF'
  let u := Classical.choose hV
  have hu := (Classical.choose_spec hV).1
  have hEq := (Classical.choose_spec hV).2
  have he (t : ℝ) : F t - B (u t) = L (f t - E (u t)) :=
    (L.map_sub (f t) (E (u t))).symm
  have hI : IntegrableOn u (Ioo 0 T) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨u, hu, ?_, fun t ht => ?_⟩
  · exact (hF.sub (B.integrable_comp hI)).congr (ae_of_all _ he)
  · simpa only [← he] using hEq t ht

end KineticTheory.Boltzmann.AMSY

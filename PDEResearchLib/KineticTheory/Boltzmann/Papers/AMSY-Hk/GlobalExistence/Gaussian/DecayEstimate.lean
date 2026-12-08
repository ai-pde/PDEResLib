import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Semigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.BoundedFeedback
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Cutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Macro

/-! # Time-weighted estimate of the Gaussian Duhamel term -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The decay estimate of the Gaussian summand in the splitting proof.
The macroscopic part is recovered from the zero hydrodynamic moments of the total solution. -/
theorem exp_mul_norm_gaussianPart_le {m₀ : ℝ≥0} {k t rate lam B : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (S : C0Semigroup ℂ GaussianSpatialSpace) (ht : 0 ≤ t) (hlam : lam < rate)
    (A : PhaseSobolev 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (hS : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
        gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (f₁ : ℝ → PhaseSobolev 0 m₀ k) (f₂ : GaussianSpatialSpace)
    (hZero : (f₁ t + gaussianSpatialEmbedding m₀ k f₂).HasZeroHydroMoments)
    (hB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖f₁ r‖ ≤ B)
    (htB : Real.exp (lam * t) * ‖f₁ t‖ ≤ B)
    (hi : IntervalIntegrable (fun r => S (t - r) (A (f₁ r))) volume 0 t)
    (he : f₂ = ∫ r in (0 : ℝ)..t, S (t - r) (A (f₁ r))) :
    Real.exp (lam * t) * ‖f₂‖ ≤
      (2 * ‖A‖ / (rate - lam) + ‖weightedMacroPart hk‖) * max 0 B := by
  let P := gaussianSpatialMacroProj
  let Q : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace := 1 - P
  have hQ := C0Semigroup.exp_mul_norm_projected_duhamel_le S Q A ht hlam hS f₁ hB hi
  have hQ' : Real.exp (lam * t) * ‖Q f₂‖ ≤ 2 * ‖A‖ * max 0 B / (rate - lam) :=
    (congrArg (fun z => Real.exp (lam * t) * ‖Q z‖) he).le.trans hQ
  have hP : Real.exp (lam * t) * ‖P f₂‖ ≤ ‖weightedMacroPart hk‖ * max 0 B := by
    calc
      _ ≤ Real.exp (lam * t) * (‖weightedMacroPart hk‖ * ‖f₁ t‖) :=
        mul_le_mul_of_nonneg_left (norm_gaussianSpatialMacroProj_le_polynomial hk
          (f₁ t) f₂ hZero) (Real.exp_pos _).le
      _ = ‖weightedMacroPart hk‖ * (Real.exp (lam * t) * ‖f₁ t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (htB.trans (le_max_right _ _)) (norm_nonneg _)
  have hdecomp : f₂ = Q f₂ + P f₂ := by
    simp only [Q, sub_apply, ContinuousLinearMap.one_apply, sub_add_cancel]
  calc
    _ ≤ Real.exp (lam * t) * (‖Q f₂‖ + ‖P f₂‖) :=
      mul_le_mul_of_nonneg_left ((congrArg norm hdecomp).le.trans (norm_add_le _ _))
        (Real.exp_pos _).le
    _ = Real.exp (lam * t) * ‖Q f₂‖ + Real.exp (lam * t) * ‖P f₂‖ := mul_add _ _ _
    _ ≤ _ := (add_le_add hQ' hP).trans_eq (by ring)

end KineticTheory.Boltzmann.AMSY

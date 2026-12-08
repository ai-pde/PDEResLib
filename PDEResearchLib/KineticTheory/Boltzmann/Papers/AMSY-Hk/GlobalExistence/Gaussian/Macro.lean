import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Embedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Semigroup
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Main.GlobalStatement

/-! # Macroscopic compensation for the polynomial–Gaussian splitting -/

open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

local notation "G₂" => GaussianSpatialSpace
local notation "V" => GaussianVelocitySpace 3

/-- The zero moments in (1.7) annihilate the weighted macroscopic projection. -/
theorem weightedMacroPart_eq_zero_of_hasZeroHydroMoments {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    {f : PhaseSobolev 0 m₀ k} (hf : f.HasZeroHydroMoments) :
    weightedMacroPart hk (f.derivative none) = 0 := by
  obtain ⟨_, h⟩ := hf
  rw [weightedMacroPart_apply]
  simp [h]

private theorem gaussianSpatialMacroProj_derivative_eq_zero (u : G₂)
    {a : SpatialDerivative} (ha : a ≠ none) : (gaussianSpatialMacroProj u).derivative a = 0 := by
  have hs : a.symbol 0 = 0 := by
    rcases a with _ | (i | ij)
    · exact (ha rfl).elim
    · simp [SpatialDerivative.symbol]
    · simp [SpatialDerivative.symbol]
  have h0 : torusModeCoeff V 0 (u.derivative a) = 0 :=
    (GaussianSpatialSpace.coeff_derivative u a 0).trans
      ((congrArg (fun c => c • torusModeCoeff V 0 (u.derivative none)) hs).trans (zero_smul _ _))
  apply torusModeCoeff_injective (H := V)
  funext n
  change torusModeCoeff V n ((gaussianSpatialMacroProj u).derivative a) =
    torusModeCoeff V n 0
  calc
    _ = torusModeCoeff V n (phaseMacroProj 3 (u.derivative a)) :=
      congrArg (torusModeCoeff V n) (gaussianSpatialMacroProj_derivative u a)
    _ = (if n = 0 then macroProjL2 (torusModeCoeff V 0 (u.derivative a)) else 0) :=
      torusModeCoeff_phaseMacroProj n (u.derivative a)
    _ = 0 := by
      by_cases hn : n = 0
      · exact (if_pos hn).trans ((congrArg macroProjL2 h0).trans (map_zero macroProjL2))
      · exact if_neg hn
    _ = torusModeCoeff V n 0 := (map_zero (torusModeCoeff V n)).symm

private theorem norm_gaussianSpatialMacroProj_eq (u : G₂) :
    ‖gaussianSpatialMacroProj u‖ = ‖(gaussianSpatialMacroProj u).derivative none‖ := by
  let x := gaussianSpatialMacroProj u
  have hzero (a : SpatialDerivative) (ha : a ≠ none) : ‖x.derivative a‖ ^ 2 = 0 :=
    (congrArg (fun y : GaussianPhaseSpace 3 => ‖y‖ ^ 2)
      (gaussianSpatialMacroProj_derivative_eq_zero u ha)).trans (by simp)
  have hsum : (∑ a : SpatialDerivative, ‖x.derivative a‖ ^ 2) = ‖x.derivative none‖ ^ 2 :=
    Finset.sum_eq_single none (fun a _ ha => hzero a ha) (by simp)
  have he := (GaussianSpatialSpace.norm_sq_eq x).trans hsum
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 he

/-- If the sum of the two components has zero moments, the Gaussian macroscopic
part is controlled by the polynomial component alone, as in Step 4(a) of the splitting proof. -/
theorem norm_gaussianSpatialMacroProj_le_polynomial {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (f₁ : PhaseSobolev 0 m₀ k) (f₂ : G₂)
    (h : (f₁ + gaussianSpatialEmbedding m₀ k f₂).HasZeroHydroMoments) :
    ‖gaussianSpatialMacroProj f₂‖ ≤ ‖weightedMacroPart hk‖ * ‖f₁‖ := by
  have he₀ := weightedMacroPart_eq_zero_of_hasZeroHydroMoments hk h
  have hR : weightedMacroPart hk (gaussianPhaseEmbedding 3 _ (f₂.derivative none)) =
      phaseMacroProj 3 (f₂.derivative none) :=
    congrArg (fun L => L (f₂.derivative none)) (weightedMacroPart_comp_gaussianPhaseEmbedding hk)
  have hd : (f₁ + gaussianSpatialEmbedding m₀ k f₂).derivative none =
      f₁.derivative none + gaussianPhaseEmbedding 3 _ (f₂.derivative none) :=
    (map_add _ _ _).trans (congrArg (_ + ·) (gaussianSpatialEmbedding_derivative m₀ k f₂ none))
  have he : weightedMacroPart hk (f₁.derivative none) + phaseMacroProj 3 (f₂.derivative none) =
      0 :=
    (congrArg (_ + ·) hR.symm).trans (((map_add _ _ _).symm.trans (congrArg _ hd.symm)).trans he₀)
  have hproj : phaseMacroProj 3 (f₂.derivative none) =
      - weightedMacroPart hk (f₁.derivative none) := eq_neg_of_add_eq_zero_right he
  calc
    ‖gaussianSpatialMacroProj f₂‖ = ‖phaseMacroProj 3 (f₂.derivative none)‖ :=
      (norm_gaussianSpatialMacroProj_eq f₂).trans
        (congrArg norm (gaussianSpatialMacroProj_derivative f₂ none))
    _ = ‖weightedMacroPart hk (f₁.derivative none)‖ := (congrArg norm hproj).trans (norm_neg _)
    _ ≤ ‖weightedMacroPart hk‖ * ‖f₁.derivative none‖ := (weightedMacroPart hk).le_opNorm _
    _ ≤ ‖weightedMacroPart hk‖ * ‖f₁‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f₁.val none) (norm_nonneg _)

end KineticTheory.Boltzmann.AMSY

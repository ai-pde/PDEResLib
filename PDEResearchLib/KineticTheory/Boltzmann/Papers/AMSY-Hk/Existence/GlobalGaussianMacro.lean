import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSemigroup
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalStatement

/-! # Macroscopic compensation for the polynomial–Gaussian splitting -/

open scoped NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace
/-- The Gaussian velocity space in dimension three. -/
local notation "V" => GaussianVelocitySpace 3

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- The zero moments in (1.7) annihilate the weighted macroscopic projection. -/
theorem weightedMacroPart_eq_zero_of_hasZeroHydroMoments {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    {f : WeightedJet 0 m₀ k} (hf : f.HasZeroHydroMoments) :
    weightedMacroPart hk (f.component none) = 0 := by
  obtain ⟨_, h⟩ := hf
  rw [weightedMacroPart_apply]
  simp [h]

/-- If `a ≠ none`, then `(gaussianSpatialMacroProj u).component a` vanishes. -/
private theorem gaussianSpatialMacroProj_component_eq_zero (u : G₂)
    {a : SpatialDerivative} (ha : a ≠ none) : (gaussianSpatialMacroProj u).component a = 0 := by
  have hs : a.symbol 0 = 0 := by
    rcases a with _ | (i | ij)
    · exact (ha rfl).elim
    · simp [SpatialDerivative.symbol]
    · simp [SpatialDerivative.symbol]
  have h0 : torusModeCoeff V 0 (u.component a) = 0 := by
    rw [GaussianSpatialSpace.coeff_component, hs, zero_smul]
  apply torusModeCoeff_injective (H := V)
  funext n
  change torusModeCoeff V n ((gaussianSpatialMacroProj u).component a) =
    torusModeCoeff V n 0
  calc
    _ = torusModeCoeff V n (phaseMacroProj 3 (u.component a)) :=
      congrArg (torusModeCoeff V n) (gaussianSpatialMacroProj_component u a)
    _ = (if n = 0 then macroProjL2 (torusModeCoeff V 0 (u.component a)) else 0) :=
      torusModeCoeff_phaseMacroProj n (u.component a)
    _ = 0 := by
      by_cases hn : n = 0
      · exact (if_pos hn).trans ((congrArg macroProjL2 h0).trans (map_zero macroProjL2))
      · exact if_neg hn
    _ = torusModeCoeff V n 0 := (map_zero (torusModeCoeff V n)).symm

/-- The norm of `gaussianSpatialMacroProj u` equals the norm of `(gaussianSpatialMacroProj
u).component none`. -/
private theorem norm_gaussianSpatialMacroProj_eq (u : G₂) :
    ‖gaussianSpatialMacroProj u‖ = ‖(gaussianSpatialMacroProj u).component none‖ := by
  let x := gaussianSpatialMacroProj u
  have hzero (a : SpatialDerivative) (ha : a ≠ none) : ‖x.component a‖ ^ 2 = 0 :=
    (congrArg (fun y : GaussianPhaseSpace 3 => ‖y‖ ^ 2)
      (gaussianSpatialMacroProj_component_eq_zero u ha)).trans (by simp)
  have hsum : (∑ a : SpatialDerivative, ‖x.component a‖ ^ 2) = ‖x.component none‖ ^ 2 :=
    Finset.sum_eq_single none (fun a _ ha => hzero a ha) (by simp)
  have he := (GaussianSpatialSpace.norm_sq_eq x).trans hsum
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 he

/-- If the sum of the two components has zero moments, the Gaussian macroscopic
part is controlled by the polynomial component alone, as in Step 4(a) of the splitting proof. -/
theorem norm_gaussianSpatialMacroProj_le_polynomial {m₀ : ℝ≥0} {k : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (f₁ : WeightedJet 0 m₀ k) (f₂ : G₂)
    (h : (f₁ + gaussianSpatialEmbedding m₀ k f₂).HasZeroHydroMoments) :
    ‖gaussianSpatialMacroProj f₂‖ ≤ ‖weightedMacroPart hk‖ * ‖f₁‖ := by
  have he := weightedMacroPart_eq_zero_of_hasZeroHydroMoments hk h
  rw [map_add, gaussianSpatialEmbedding_component, map_add] at he
  have hR := congrArg (fun L => L (f₂.component none))
    (weightedMacroPart_comp_gaussianPhaseEmbedding hk)
  change weightedMacroPart hk (gaussianPhaseEmbedding 3 _ (f₂.component none)) =
    phaseMacroProj 3 (f₂.component none) at hR
  rw [hR] at he
  have hproj : phaseMacroProj 3 (f₂.component none) =
      - weightedMacroPart hk (f₁.component none) := eq_neg_of_add_eq_zero_right he
  calc
    ‖gaussianSpatialMacroProj f₂‖ = ‖phaseMacroProj 3 (f₂.component none)‖ :=
      (norm_gaussianSpatialMacroProj_eq f₂).trans
        (congrArg norm (gaussianSpatialMacroProj_component f₂ none))
    _ = ‖weightedMacroPart hk (f₁.component none)‖ := (congrArg norm hproj).trans (norm_neg _)
    _ ≤ ‖weightedMacroPart hk‖ * ‖f₁.component none‖ := (weightedMacroPart hk).le_opNorm _
    _ ≤ ‖weightedMacroPart hk‖ * ‖f₁‖ :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f₁.val none) (norm_nonneg _)

end KineticTheory.Boltzmann.AMSY

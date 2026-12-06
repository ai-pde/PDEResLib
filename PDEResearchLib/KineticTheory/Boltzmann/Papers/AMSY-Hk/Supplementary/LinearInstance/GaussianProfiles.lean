import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalSplittingGaussianBound

/-! # Higher polynomial weights in the Gaussian supremum bound -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal Interval

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The microscopic Gaussian comparison controls every fixed polynomial output weight.
The conservation identity and the polynomial summand use the original pivot weight. -/
theorem ae_norm_gaussianEmbedding_at_weight_le {m₀ : ℝ≥0} {k l lam rate T : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none) (hlam : lam < rate)
    (S : C0Semigroup ℂ GaussianSpatialSpace)
    (hMicro : ∀ r ≥ 0, ‖((1 : GaussianSpatialSpace →L[ℂ] GaussianSpatialSpace) -
        gaussianSpatialMacroProj).comp (S r)‖ ≤ 2 * Real.exp (-rate * r))
    (L : WeightedJet 0 m₀ k →L[ℂ] GaussianSpatialSpace)
    (p : ℝ → WeightedJet 0 m₀ k) (u : ℝ → GaussianSpatialSpace)
    (hZero : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (p t + gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments)
    (hDuh : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (L (p r))) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, S (t - r) (L (p r))) :
    let D := 2 * ‖L‖ / (rate - lam) + ‖weightedMacroPart hk‖
    ∀ A ≥ 0, (∀ᵐ t ∂volume.restrict (Ioo 0 T), Real.exp (lam * t) * ‖p t‖ ≤ A) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Real.exp (lam * t) * ‖gaussianSpatialEmbedding m₀ l (u t)‖ ≤
          (‖gaussianSpatialEmbedding m₀ l‖ * D) * A := by
  intro D A hA hp
  let E := gaussianSpatialEmbedding m₀ l
  filter_upwards [hp, hZero, ae_restrict_mem measurableSet_Ioo] with t ht hzero htT
  have hBt : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖p r‖ ≤ A := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hp.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right htT.2.le) le_rfl))
  have h := hDuh t (Ioo_subset_Icc_self htT)
  have hU : Real.exp (lam * t) * ‖u t‖ ≤ D * A :=
    (exp_mul_norm_gaussianPart_le hk S htT.1.le hlam L hMicro p (u t) hzero hBt ht h.1 h.2).trans_eq
      (by rw [max_eq_right hA])
  calc
    _ ≤ Real.exp (lam * t) * (‖E‖ * ‖u t‖) :=
      mul_le_mul_of_nonneg_left (E.le_opNorm (u t)) (Real.exp_nonneg _)
    _ = ‖E‖ * (Real.exp (lam * t) * ‖u t‖) := by ring
    _ ≤ ‖E‖ * (D * A) := mul_le_mul_of_nonneg_left hU (norm_nonneg E)
    _ = _ := (mul_assoc _ _ _).symm

end KineticTheory.Boltzmann.AMSY

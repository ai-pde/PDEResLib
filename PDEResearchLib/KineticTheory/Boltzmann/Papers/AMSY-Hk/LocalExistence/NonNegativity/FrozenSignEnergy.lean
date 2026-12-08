import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.NonNegativity.SignTestTimeEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.IntegratedEnergyInequality

/-! # Nonnegativity from the negative-part test in Lemma 7.1 -/

open Filter MeasureTheory Set PDEResLib
open scoped Interval ENNReal InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The sign energy estimate in (7.15) propagates nonnegativity from
the initial trace in the spatially integrated velocity pivot. -/
theorem ae_nonnegative_of_negative_part_energy {X Y V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {G : GelfandTriple V (Lp (Lp ℝ 2 ν) 2 μ)} {T : ℝ} {u : ℝ → V} {w : ℝ → StrongDual ℝ V}
    (hT : 0 < T) (h : G.MemW 0 T 2 2 u w) (P : V → V)
    (hP : Continuous P) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖P x‖ ≤ C * ‖x‖)
    (hι : ∀ v, G.ι (P v) = fiberNegativePartL2 (G.ι v))
    (hinit : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ G.continuousRep 0 T u 0 x y)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (hb₀ : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (henergy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      w t (P (u t)) ≤ b t * fiberNegativePartEnergy (G.ι (u t))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ G.ι (u t) x y := by
  let e (t : ℝ) := fiberNegativePartEnergy (G.continuousRep 0 T u t)
  have he := energy_eq_integral_of_memW_of_gradient hT h fiberNegativePartEnergy fiberNegativePartL2
    lipschitzWith_fiberNegativePartL2.continuous hasFDerivAt_fiberNegativePartEnergy
    P hP hC hbound hι
  have he₀ : e 0 = 0 := (fiberNegativePartEnergy_eq_zero_iff _).mpr hinit
  have hec : ContinuousOn e (Icc 0 T) := by
    have hcont : Continuous (fiberNegativePartEnergy (μ := μ) (ν := ν)) :=
      continuous_iff_continuousAt.mpr fun v => (hasFDerivAt_fiberNegativePartEnergy v).continuousAt
    exact hcont.comp_continuousOn (h.continuousOn_continuousRep hT)
  have hbE := hb.mul_continuousOn (uIcc_of_le hT.le ▸ hec)
  have hid : IntervalIntegrable (fun t => w t (P (u t))) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
    let ρ := volume.restrict (Ioo (0 : ℝ) T)
    have hp : MemLp (fun t => P (u t)) 2 ρ :=
      (h.memLp.norm.const_mul C).of_le (hP.comp_aestronglyMeasurable h.memLp.1)
        (ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact hbound _)
    exact (integrable_bilin_of_memLp (ContinuousLinearMap.apply ℝ ℝ) hp h.memLp_deriv).1
  have hle : ∀ᵐ t ∂volume.restrict (Icc 0 T), w t (P (u t)) ≤ b t * e t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [henergy, h.continuousRep_ae_eq hT] with t ht hr
    simpa only [e, hr] using ht
  have hineq (t : ℝ) (ht : t ∈ Icc 0 T) : e t ≤ 0 + ∫ τ in 0..t, b τ * e τ := by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    have hr := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) hle
    have hint := intervalIntegral.integral_mono_ae_restrict ht.1 (hid.mono_set hsub)
      (hbE.mono_set hsub) hr
    have he' := he t ht
    change e t - e 0 = _ at he'
    rw [he₀, sub_zero] at he'
    exact (he'.le.trans hint).trans_eq (zero_add _).symm
  have hzero (t : ℝ) (ht : t ∈ Icc 0 T) : e t = 0 := by
    have hB := le_mul_exp_of_le_add_integral_mul_const hb
      ((ae_restrict_mem measurableSet_Icc).mono hb₀) hbE hineq ht
    exact le_antisymm (by simpa only [zero_mul] using hB) (fiberNegativePartEnergy_nonneg _)
  filter_upwards [h.continuousRep_ae_eq hT, ae_restrict_mem measurableSet_Ioo]
    with t ht ht'
  rw [← ht]
  exact (fiberNegativePartEnergy_eq_zero_iff _).mp (hzero t (Ioo_subset_Icc_self ht'))

end KineticTheory.Boltzmann.AMSY

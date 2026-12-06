import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedMoment

/-! # Angular coefficient absorption in AMSY (6.10) -/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Increasing the bracket weight gains powers of one half in the source
angular moment because the kernel is supported in the forward hemisphere. -/
theorem partnerAngularMoment_le_geometric_angularCosineLoss {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1)
    (n : ℕ) (hw : (2 : ℝ) * n + 2 ≤ w - (3 + γ) / 2) :
    (partnerAngularMoment K γ w).toReal ≤ (1 / 2 : ℝ) ^ n * angularCosineLoss K 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)
  let q (t : ℝ) := Real.sqrt ((1 - t) / 2)
  let A (t : ℝ) := K.ang t * (1 - commutatorCosine 2 t)
  let B (t : ℝ) := K.ang t * q t ^ (w - (3 + γ) / 2)
  have hq₂ (t : ℝ) (ht : t ≤ 1) : q t ^ 2 = (1 - t) / 2 :=
    Real.sq_sqrt (by linarith)
  have ha (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : A t = K.ang t * q t ^ (2 : ℝ) := by
    have hc := Real.cos_two_mul (Real.arccos t / 2)
    rw [show 2 * (Real.arccos t / 2) = Real.arccos t by ring,
      Real.cos_arccos ht.1.le ht.2.le] at hc
    unfold A commutatorCosine
    rw [Real.rpow_two, Real.rpow_two, hq₂ t ht.2.le]
    congr 1
    linarith
  have hA₀ : ∀ᵐ t ∂μ, 0 ≤ A t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [ha t ht]
    exact mul_nonneg (K.ang_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hAfin : (∫⁻ t, ENNReal.ofReal (A t) ∂μ) ≠ ⊤ := by
    have h := partnerAngularMoment_ne_top hK hfwd hs₀
      (show (3 + γ) / 2 + 2 * s < (3 + γ) / 2 + 2 by linarith)
    change ENNReal.ofReal (2 * Real.pi) * (∫⁻ t, ENNReal.ofReal
      (K.ang t * q t ^ ((3 + γ) / 2 + 2 - (3 + γ) / 2)) ∂μ) ≠ ⊤ at h
    rw [show (3 + γ) / 2 + 2 - (3 + γ) / 2 = 2 by ring] at h
    have he : (∫⁻ t, ENNReal.ofReal (A t) ∂μ) =
        ∫⁻ t, ENNReal.ofReal (K.ang t * q t ^ (2 : ℝ)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [ha t ht]
    intro htop
    rw [he] at htop
    exact h (by rw [htop, ENNReal.mul_top (by positivity)])
  have hAi : Integrable A μ := by
    refine ⟨(hK.measurable_ang.mul
      (measurable_const.sub (measurable_commutatorCosine 2))).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr ?_⟩
    apply lt_of_eq_of_lt _ hAfin.lt_top
    apply lintegral_congr_ae
    filter_upwards [hA₀] with t ht
    rw [← ofReal_norm, Real.norm_of_nonneg ht]
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : B t ≤ (1 / 2 : ℝ) ^ n * A t := by
    by_cases ht₀ : 0 ≤ t
    · have hq : 0 ≤ q t := Real.sqrt_nonneg _
      have hq₁ : q t ≤ 1 := by nlinarith [hq₂ t ht.2.le]
      have hp := Real.rpow_le_rpow_of_exponent_ge' hq hq₁
        (show 0 ≤ (2 : ℝ) * n + 2 by positivity) hw
      rw [show (2 : ℝ) * n + 2 = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast] at hp
      have hqn : q t ^ (2 * n) ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_mul, hq₂ t ht.2.le]
        exact pow_le_pow_left₀ (by linarith [ht.2]) (by linarith) _
      have hpower : q t ^ (w - (3 + γ) / 2) ≤ (1 / 2 : ℝ) ^ n * q t ^ 2 := by
        refine hp.trans ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right hqn (sq_nonneg _)
      rw [ha t ht, Real.rpow_two]
      unfold B
      calc
        _ ≤ K.ang t * ((1 / 2 : ℝ) ^ n * q t ^ 2) :=
          mul_le_mul_of_nonneg_left hpower (K.ang_nonneg _)
        _ = _ := by ring
    · have hθ : Real.arccos t ∈ Ioc (Real.pi / 2) Real.pi := by
        refine ⟨?_, Real.arccos_le_pi _⟩
        rw [← Real.arccos_zero]
        exact Real.arccos_lt_arccos ht.1.le (lt_of_not_ge ht₀) (by norm_num)
      have hz := hfwd _ hθ
      rw [Real.cos_arccos ht.1.le ht.2.le] at hz
      simp [A, B, hz]
  have hmass : (∫⁻ t, ENNReal.ofReal (B t) ∂μ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n * ∫ t, A t ∂μ) := by
    rw [← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal (hAi.const_mul ((1 / 2 : ℝ) ^ n))
      (hA₀.mono fun t ht => mul_nonneg (by positivity) ht)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact ENNReal.ofReal_le_ofReal (hpoint t ht)
  change (ENNReal.ofReal (2 * Real.pi) *
    (∫⁻ t, ENNReal.ofReal (B t) ∂μ)).toReal ≤ (1 / 2 : ℝ) ^ n * (2 * Real.pi * (∫ t, A t ∂μ))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg_of_ae hA₀))] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

/-- At the weight threshold for (6.10), the coefficient in (6.8) is
at most one 256th of the angular loss in (6.5). -/
theorem partnerAngularMoment_le_angularCosineLoss {K : CollisionKernel 3}
    {s γ w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1)
    (hw : (1 / 2 : ℝ) * (w - (3 + γ) / 2 - 2) ≥ 2 * 2 ^ (2 : ℕ)) :
    (partnerAngularMoment K γ w).toReal ≤ angularCosineLoss K 2 / 256 := by
  have h := partnerAngularMoment_le_geometric_angularCosineLoss (w := w) (γ := γ)
    hK hfwd hs₀ hs 8 (by norm_num at hw ⊢; linarith)
  exact h.trans_eq (by ring)

end KineticTheory.Boltzmann.AMSY

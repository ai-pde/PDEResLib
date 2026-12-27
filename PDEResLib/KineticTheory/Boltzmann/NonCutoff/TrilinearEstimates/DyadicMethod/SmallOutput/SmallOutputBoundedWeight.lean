import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.FirstOrderCutoffBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.WeakForm.SchwartzTruncation
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputBoundedRemainder
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputCutoffAssembly
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.DifferentiatedBernstein

/-!
# The separated low test estimate for a bounded kinetic weight
-/

open MeasureTheory Filter Metric
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- A frequency-localized test has an $L^2$ derivative bound controlled by the prescribed scale
and its $L^2$ norm. -/
private theorem exists_scaled_gradient_pairing_le :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (L : ℝ), 0 < L → ∀ T : 𝓢(Vel 3, ℂ),
      (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      let Tᵣ := T.postcompCLM Complex.reCLM
      (ENNReal.ofReal (3 * L⁻¹) * volume (ball (0 : Vel 3) 1)) ^ (1 / 2 : ℝ) *
        eLpNorm (fderiv ℝ Tᵣ) ∞ volume +
        ENNReal.ofReal L * eLpNorm (fderiv ℝ Tᵣ) 2 volume ≤
        B * ENNReal.ofReal (L ^ 2) * eLpNorm T 2 volume := by
  let V := volume (ball (0 : Vel 3) 1) ^ (1 / 2 : ℝ)
  let D := (3 : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi)
  let E := (3 : ℝ≥0∞) * V * ENNReal.ofReal (4 * Real.pi * (2 : ℝ) ^ (3 / 2 : ℝ))
  let Q := ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ)) * V
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hB : Q * E + D ≠ ⊤ := by dsimp only [Q, E, D]; finiteness
  refine ⟨Q * E + D, hB, ?_⟩
  intro L hL T hTs Tᵣ
  have htwo : eLpNorm (fderiv ℝ Tᵣ) 2 volume ≤
      D * ENNReal.ofReal L * eLpNorm T 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_re_two_le_of_fourier_support_ball T
      (R := 2 * L) (by positivity) (fun ξ hξ => (hTs ξ hξ).le)
    refine hb.trans_eq ?_
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, show 2 * Real.pi * (2 * L) = 4 * Real.pi * L by
      ring, ENNReal.ofReal_mul (by positivity)]
    dsimp only [D]
    exact (mul_assoc (3 : ℝ≥0∞) (ENNReal.ofReal (4 * Real.pi)) (ENNReal.ofReal L)).symm
      ▸ rfl
  have htop : eLpNorm (fderiv ℝ Tᵣ) ∞ volume ≤
      E * ENNReal.ofReal (L ^ (5 / 2 : ℝ)) * eLpNorm T 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_re_top_le_of_fourier_support_ball T
      (R := 2 * L) (by positivity) hTs
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, Nat.cast_ofNat] at hb
    refine hb.trans_eq ?_
    have he : 2 * Real.pi * (2 * L) * (2 * L) ^ (3 / 2 : ℝ) =
        (4 * Real.pi * (2 : ℝ) ^ (3 / 2 : ℝ)) * L ^ (5 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hL.le,
        show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one]
      ring
    rw [he, ENNReal.ofReal_mul (by positivity)]
    change (3 : ℝ≥0∞) * V *
      (ENNReal.ofReal (4 * Real.pi * (2 : ℝ) ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (L ^ (5 / 2 : ℝ))) * eLpNorm T 2 volume = _
    dsimp only [E]
    simp only [mul_assoc]
  have hrad : (ENNReal.ofReal (3 * L⁻¹) * volume (ball (0 : Vel 3) 1)) ^ (1 / 2 : ℝ) =
      Q * ENNReal.ofReal (L ^ (-1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hL.le) (by norm_num),
      Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, neg_div]
    dsimp only [Q, V]
    ac_rfl
  have hpow : ENNReal.ofReal (L ^ (-1 / 2 : ℝ)) * ENNReal.ofReal (L ^ (5 / 2 : ℝ)) =
      ENNReal.ofReal (L ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hL, ← Real.rpow_natCast]
    norm_num
  rw [hrad]
  refine (add_le_add (mul_le_mul_right htop _) (mul_le_mul_right htwo _)).trans_eq ?_
  have hquad : ENNReal.ofReal L * ENNReal.ofReal L = ENNReal.ofReal (L ^ 2) := by
    rw [pow_two, ENNReal.ofReal_mul hL.le]
  rw [add_mul, add_mul]
  congr 1
  · conv_rhs => rw [← hpow]
    ac_rfl
  · conv_rhs => rw [← hquad]
    ac_rfl

/-- The test-frequency bound with an L¹ partner and a bounded weighted kinetic profile.
The angular limit can be established separately, including for a locally singular profile. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_le_of_bounded_kinetic_weight
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ u > 0, |φ u| ≤ M * u ^ (-2 * s)) →
      ∀ {g : Vel 3 → ℝ}, Measurable g → Integrable g →
      ∀ H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
      Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T)
        (𝓝[>] 0) (𝓝 (signedWeakCollision K φ g H T)) →
      ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      ‖signedWeakCollision K φ g H T‖ₑ ≤
        B * ENNReal.ofReal (M * L ^ (2 * s)) *
          (eLpNorm g 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B₁, hB₁, hGrad⟩ := exists_scaled_gradient_pairing_le
  let D := (2 : ℝ≥0∞) ^ (3 : ℕ) * (C * ENNReal.ofReal
    ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst 3 s))
  let E := ENNReal.ofReal (9 * (4 * Real.pi) ^ 2)
  let F := ENNReal.ofReal ((C : ℝ) * angularMomentConst 3 s)
  let B₂ := D * (E + 2)
  have hB₂ : F * B₁ + B₂ ≠ ⊤ := by dsimp only [F, B₂, D, E]; finiteness
  refine ⟨F * B₁ + B₂, hB₂, ?_⟩
  intro φ hφ hφi M hM hweighted g hg hgi H T hTr hlim L hL hTs
  have hψ : Measurable smallDisplacementIndicator :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hψ₁ (a : ℝ) : |smallDisplacementIndicator a| ≤ 1 := by
    unfold smallDisplacementIndicator
    split_ifs <;> norm_num
  have hψ₀ (a : ℝ) (ha : 1 < a) : smallDisplacementIndicator a = 0 :=
    if_neg (not_le_of_gt ha)
  have ha (z : Vel 3) : ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ ≤ ENNReal.ofReal M := by
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow (by positivity : 2 * s ≠ 0)]
    have hp := norm_pos_iff.mpr hz
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖z‖ ^ (2 * s) * (M * ‖z‖ ^ (-2 * s)) :=
        mul_le_mul_of_nonneg_left (hweighted _ hp) (by positivity)
      _ = M := by
        rw [mul_left_comm, ← Real.rpow_add hp, show 2 * s + -2 * s = 0 by ring]
        simp
  let Tᵣ := T.postcompCLM Complex.reCLM
  have hT (v : Vel 3) : ((Tᵣ v : ℝ) : ℂ) = T v :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hTr v).symm)
  have hnT : eLpNorm Tᵣ 2 volume = eLpNorm T 2 volume :=
    eLpNorm_congr_norm_ae Tᵣ.continuous.aestronglyMeasurable
      T.continuous.aestronglyMeasurable (ae_of_all _ fun v => by
        change ‖Tᵣ v‖ = ‖T v‖
        rw [← hT v, Complex.norm_real])
  have hHess : eLpNorm (fderiv ℝ (fderiv ℝ Tᵣ)) 2 volume ≤
      E * ENNReal.ofReal (L ^ 2) * eLpNorm T 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_fderiv_re_le_of_fourier_support_ball T
      (R := 2 * L) (by positivity) (fun ξ hξ => (hTs ξ hξ).le)
    rw [finrank_euclideanSpace_fin] at hb
    norm_num only [Nat.cast_ofNat, show (3 : ℝ≥0∞) ^ 2 = 9 by norm_num] at hb
    refine hb.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 9), ← ENNReal.ofReal_mul (by positivity)]
    rw [show 9 * (2 * Real.pi * (2 * L)) ^ 2 = (9 * (4 * Real.pi) ^ 2) * L ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity)]
  have hpow (a b : ℝ) (hab : a + b = 2 * s) :
      ENNReal.ofReal (L ^ a) * ENNReal.ofReal (L ^ b) = ENNReal.ofReal (L ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hL, hab]
  have hp : ENNReal.ofReal ((L⁻¹) ^ (-2 * s)) = ENNReal.ofReal (L ^ (2 * s)) := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]
    congr 2
    ring
  have hr : ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) * ENNReal.ofReal (L ^ 2) =
      ENNReal.ofReal (L ^ (2 * s)) := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, ← Real.rpow_natCast]
    exact hpow _ _ (by norm_num)
  refine le_of_tendsto hlim.enorm ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let U (z : Vel 3) := ∫ σ : sphere (0 : Vel 3) 1,
    ((K.angularTruncation ε).ang (⟪z, (σ : Vel 3)⟫ / ‖z‖) *
      smallDisplacementIndicator (L * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure 3
  let I := ∫ v, ∫ vs, φ ‖v - vs‖ * g vs * H v * fderiv ℝ Tᵣ v (U (v - vs))
  let W := Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H Tᵣ
  have hcast : Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T = (W : ℂ) := by
    simp only [W, Cutoff.signedWeakCollision]
    simp_rw [← integral_complex_ofReal, ← hT, ← Complex.ofReal_sub, Complex.real_smul,
      ← Complex.ofReal_mul, smul_eq_mul]
  rw [hcast, ← ofReal_norm, Complex.norm_real, ofReal_norm, add_mul, add_mul]
  calc
    ‖W‖ₑ = ‖(W + I) - I‖ₑ := by rw [add_sub_cancel_right]
    _ ≤ ‖I‖ₑ + ‖W + I‖ₑ := by rw [add_comm ‖I‖ₑ ‖W + I‖ₑ]; exact enorm_sub_le
    _ ≤ _ := by
      apply add_le_add
      · have hI := h.enorm_integral_cutoff_firstOrder_le_one hs hε' hL hψ
          (by norm_num : (0 : ℝ) < 1) hψ₁ hψ₀ hg H.continuous.measurable Tᵣ ha (inv_pos.mpr hL)
        dsimp only at hI
        simp only [Real.one_rpow, one_mul, mul_one] at hI
        refine hI.trans ?_
        change F * ENNReal.ofReal (L ^ (2 * s - 2)) *
          (ENNReal.ofReal M * eLpNorm g 1 volume * eLpNorm H 2 volume *
            ((ENNReal.ofReal (3 * L⁻¹) * volume (ball (0 : Vel 3) 1)) ^ (1 / 2 : ℝ) *
              eLpNorm (fderiv ℝ Tᵣ) ∞ volume +
              ENNReal.ofReal (L⁻¹)⁻¹ * eLpNorm (fderiv ℝ Tᵣ) 2 volume)) ≤ _
        rw [inv_inv]
        refine (mul_le_mul_right (mul_le_mul_right (hGrad L hL T hTs) _) _).trans_eq ?_
        rw [ENNReal.ofReal_mul hM, ← hpow (2 * s - 2) 2 (by ring), Real.rpow_two]
        ac_rfl
      · refine (h.enorm_cutoff_signedWeakCollision_add_firstOrder_le
          (by decide) hs hε' hL hφ hφi hgi H Tᵣ).trans ?_
        refine ((h.angularTruncation ε).lintegral_physical_cutoffTestRemainder_le_of_weighted_bound
          (hf.angularTruncation ε) (by decide) hs₀.le hs (inv_pos.mpr hL)
          hM hweighted hg H.continuous (Tᵣ.smooth 2)).trans ?_
        change ENNReal.ofReal M * D * (eLpNorm g 1 volume * eLpNorm H 2 volume) *
          (ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ Tᵣ)) 2 volume +
            2 * ENNReal.ofReal ((L⁻¹) ^ (-2 * s)) * eLpNorm Tᵣ 2 volume) ≤ _
        rw [hnT, hp]
        refine (mul_le_mul_right (add_le_add (mul_le_mul_right hHess _) le_rfl) _).trans_eq ?_
        rw [show ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) *
          (E * ENNReal.ofReal (L ^ 2) * eLpNorm T 2 volume) =
          E * ENNReal.ofReal (L ^ (2 * s)) * eLpNorm T 2 volume by rw [← hr]; ac_rfl,
          ← add_mul, ← add_mul, ENNReal.ofReal_mul hM]
        dsimp only [B₂]
        ac_rfl


/-- The (L^1) partner estimate for a bounded weighted Schwartz kinetic
profile in He, Lemma 2.2. It only uses Fourier support of the low test. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_le_of_weighted_bound
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ P : 𝓢(Vel 3, ℂ), (∀ z, (φ ‖z‖ : ℂ) = P z) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ u > 0, |φ u| ≤ M * u ^ (-2 * s)) →
      ∀ {g : Vel 3 → ℝ}, Measurable g → Integrable g →
      ∀ H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
      ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      ‖signedWeakCollision K φ g H T‖ₑ ≤
        B * ENNReal.ofReal (M * L ^ (2 * s)) *
          (eLpNorm g 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_le_of_bounded_kinetic_weight
    hf hs₀ hs
  refine ⟨B, hB, ?_⟩
  intro φ hφ P hP M hM hweighted g hg hgi H T hTr L hL hTs
  have hφi : Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) :=
    P.integrable.congr (ae_of_all _ fun z => (hP z).symm)
  exact hbound hφ hφi hM hweighted hg hgi H T hTr
    (h.tendsto_signedWeakCollision_angularTruncation_of_schwartz
      (by decide) hs₀.le hs hφ P hP hgi H.integrable T) L hL hTs

end KineticTheory.Boltzmann.NonCutoff

import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedLowBlocks
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.FirstOrderCutoffBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputCutoffAssembly

/-!
# The singular low kinetic block in the small-output interaction
-/

open MeasureTheory Filter Metric
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The test-frequency bound with an L² partner and an L² weighted kinetic profile. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_le_of_l2_kinetic_weight
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) →
      ∀ {g : Vel 3 → ℝ}, Measurable g → Integrable g →
      ∀ H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
      Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T)
        (𝓝[>] 0) (𝓝 (signedWeakCollision K φ g H T)) →
      ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
      let A (z : Vel 3) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ
      ‖signedWeakCollision K φ g H T‖ₑ ≤
        B * (ENNReal.ofReal (L ^ (2 * s)) * eLpNorm A 2 volume) *
          (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  have hψ : Measurable smallDisplacementIndicator :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hψ₁ (a : ℝ) : |smallDisplacementIndicator a| ≤ 1 := by
    unfold smallDisplacementIndicator
    split_ifs <;> norm_num
  have hψ₀ (a : ℝ) (ha : 1 < a) : smallDisplacementIndicator a = 0 :=
    if_neg (not_le_of_gt ha)
  let D := (C * ENNReal.ofReal (angularMomentConst 3 s)) ^ (1 / 2 : ℝ) *
    ((2 : ℝ≥0∞) ^ (3 : ℕ) * (C * ENNReal.ofReal
      ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst 3 s))) ^ (1 / 2 : ℝ)
  let E := ENNReal.ofReal (9 * (4 * Real.pi) ^ 2)
  let F := ENNReal.ofReal ((C : ℝ) * angularMomentConst 3 s)
  let P := (PDEResLib.rieszPotentialConst (volume : Measure (Vel 3)) 1 2) ^ (1 / 2 : ℝ)
  let Q := (3 : ℝ≥0∞) * (volume (ball (0 : Vel 3) 1)) ^ (1 / 3 : ℝ) *
    ENNReal.ofReal (8 * Real.pi)
  have hP : P ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    apply ne_of_lt
    exact PDEResLib.rieszPotentialConst_lt_top (μ := (volume : Measure (Vel 3)))
      (by norm_num) (by norm_num) (by norm_num [finrank_euclideanSpace_fin])
  have hQ : Q ≠ ⊤ := by
    dsimp only [Q]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)) ENNReal.ofReal_ne_top
  have hB : F * P * Q + D * (E + 2) ≠ ⊤ := by dsimp only [F, D, E]; finiteness
  refine ⟨F * P * Q + D * (E + 2), hB, ?_⟩
  intro φ hφ hφi g hg hgi H T hTr hlim L hL hTs A
  let Tᵣ := T.postcompCLM Complex.reCLM
  have hT (v : Vel 3) : ((Tᵣ v : ℝ) : ℂ) = T v :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hTr v).symm)
  have hnT : eLpNorm Tᵣ 2 volume = eLpNorm T 2 volume :=
    PDEResLib.eLpNorm_postcompCLM_re_eq hTr 2 volume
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
  have hp : ENNReal.ofReal ((L⁻¹) ^ (-2 * s)) = ENNReal.ofReal (L ^ (2 * s)) := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]
    congr 2
    ring
  have hscale : ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) * ENNReal.ofReal (L ^ 2) =
      ENNReal.ofReal (L ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hL.le, ← Real.rpow_neg hL.le,
      ← Real.rpow_natCast, ← Real.rpow_add hL]
    congr 2
    ring
  have hGrad : eLpNorm (fderiv ℝ Tᵣ) 6 volume ≤
      Q * ENNReal.ofReal (L ^ 2) * eLpNorm T 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_re_six_le_of_fourier_support_ball T
      (R := 2 * L) (by positivity) hTs
    rw [finrank_euclideanSpace_fin] at hb
    norm_num only [Nat.cast_ofNat, div_self (show (3 : ℝ) ≠ 0 by norm_num),
      Real.rpow_one] at hb
    refine hb.trans_eq ?_
    rw [show 2 * Real.pi * (2 * L) * (2 * L) = (8 * Real.pi) * L ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity)]
    dsimp only [Q]
    ac_rfl
  refine le_of_tendsto hlim.enorm ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  let U (z : Vel 3) := ∫ σ : Metric.sphere (0 : Vel 3) 1,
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
      · have hb := h.enorm_integral_cutoff_firstOrder_le hs hε' hL hψ
          (by norm_num : (0 : ℝ) < 1) hψ₁ hψ₀
          (hφ.comp measurable_norm) hg H.continuous.measurable Tᵣ
        simp only [Real.one_rpow, one_mul, mul_one] at hb
        refine hb.trans ?_
        change F * ENNReal.ofReal (L ^ (2 * s - 2)) *
          (P * eLpNorm A 2 volume * eLpNorm g 2 volume * eLpNorm H 2 volume *
            eLpNorm (fderiv ℝ Tᵣ) 6 volume) ≤ _
        refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hGrad)).trans_eq ?_
        have he : ENNReal.ofReal (L ^ (2 * s - 2)) * ENNReal.ofReal (L ^ 2) =
            ENNReal.ofReal (L ^ (2 * s)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hL]
          congr 2
          ring
        rw [← he]
        ac_rfl
      · refine (h.enorm_cutoff_signedWeakCollision_add_firstOrder_le
          (by decide) hs hε' hL hφ hφi hgi H Tᵣ).trans ?_
        refine ((h.angularTruncation ε).lintegral_physical_cutoffTestRemainder_le
          (hf.angularTruncation ε) (by decide) hs₀.le hs (inv_pos.mpr hL)
          (hφ.comp measurable_norm) hg H.continuous.measurable (Tᵣ.smooth 2)).trans ?_
        change D * (eLpNorm A 2 volume * eLpNorm H 2 volume * eLpNorm g 2 volume) *
          (ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ Tᵣ)) 2 volume +
            2 * ENNReal.ofReal ((L⁻¹) ^ (-2 * s)) * eLpNorm Tᵣ 2 volume) ≤ _
        rw [hnT, hp]
        refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul_right hHess _) le_rfl)).trans_eq ?_
        rw [show ENNReal.ofReal ((L⁻¹) ^ (2 - 2 * s)) *
          (E * ENNReal.ofReal (L ^ 2) * eLpNorm T 2 volume) =
          E * ENNReal.ofReal (L ^ (2 * s)) * eLpNorm T 2 volume by rw [← hscale]; ac_rfl,
          ← add_mul, ← add_mul]
        ac_rfl

/-- The low kinetic block estimate with explicitly assigned annular decay. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_low_le_of_rate
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hrb : r ≤ γ + 2 * s + 3 / 2) (hr : r < 1)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
        ∀ (l : ℕ) {g : Vel 3 → ℝ}, Measurable g → Integrable g →
        ∀ H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
        (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ g H T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-r)) *
            (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨M, hM, hWeight⟩ :=
    exists_eLpNorm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le_dyadic_of_lt_one
      χ hρ hγ hs₀ hs hγs hrb hr
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_le_of_l2_kinetic_weight hf hs₀ hs
  refine ⟨B * M, ENNReal.mul_ne_top hB hM, fun j => ?_⟩
  obtain ⟨φ, hφ, hφi, hRep, _⟩ :=
    exists_real_profile_fourier_annular_low_kineticPower χ hχ hρ hγ j
  change (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
    (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) at hRep
  refine ⟨φ, hφ, hφi, hRep, ?_⟩
  intro l g hg hgi H T hTr hTs L N
  let A (z : Vel 3) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ
  have hA : eLpNorm A 2 volume ≤ M * ENNReal.ofReal (N ^ (-r)) := by
    let G (v : Vel 3) : ℂ := ((‖v‖ ^ (2 * s) : ℝ) : ℂ) *
      𝓕⁻ (separatedKineticSymbol ρ j
        (𝓕 (fun y : Vel 3 => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y))) v
    have hm : AEStronglyMeasurable G (volume : Measure (Vel 3)) := by
      have hcont : Continuous (fun v : Vel 3 => (φ ‖v‖ : ℂ)) :=
        Complex.continuous_ofReal.comp (hφ.comp continuous_norm)
      change AEStronglyMeasurable (fun v : Vel 3 => ((‖v‖ ^ (2 * s) : ℝ) : ℂ) *
        𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun y : Vel 3 => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y))) v) _
      simp_rw [← hRep]
      exact (((continuous_norm.measurable.pow_const _).complex_ofReal).mul
        hcont.measurable).aestronglyMeasurable
    have he : A = fun v => ‖G v‖ₑ := by
      funext v
      dsimp only [G]
      rw [← hRep, enorm_mul]
      simp only [A, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [he, eLpNorm_eNorm G hm]
    exact hWeight j
  have hlim := h.tendsto_signedWeakCollision_of_separated_low_kineticPower (by decide)
    hs₀.le hs χ hρ (by simpa using hγ) j hφ.measurable hRep hgi H.integrable T
  refine (hbound hφ.measurable hφi hg hgi H T hTr hlim L (by positivity) hTs).trans ?_
  refine (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hA)) le_rfl).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  ac_rfl

/-- He, Lemma 2.2(3), after the angular cutoff is removed.
The only frequency condition used in the estimate is the ball supporting
the Fourier transform of the test function. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_low_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
        ∀ (l : ℕ) {g : Vel 3 → ℝ}, Measurable g → Integrable g →
        ∀ H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
        (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ g H T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-(1 / 2 + η))) *
            (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  let η := r - 1 / 2
  have hη : 0 < η := by
    dsimp [η, r]
    exact sub_pos.mpr (lt_min (by linarith) (by norm_num))
  have hr : 1 / 2 + η ≤ min (γ + 2 * s + 3 / 2) (3 / 4) := by
    dsimp only [η]
    linarith [show r = min (γ + 2 * s + 3 / 2) (3 / 4) from rfl]
  exact ⟨η, hη, h.exists_enorm_signedWeakCollision_small_output_low_le_of_rate
    hf hs₀ hs (by linarith) (by linarith) (hr.trans (min_le_left _ _))
    (hr.trans_lt ((min_le_right _ _).trans_lt (by norm_num))) χ hχ hρ⟩

/-- The low kinetic block estimate with explicitly assigned annular decay. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_low_blocks_le_of_rate
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hrb : r ≤ γ + 2 * s + 3 / 2) (hr : r < 1)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-r)) *
            (eLpNorm G 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hBound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_low_le_of_rate hf hs₀ hs hγ hγs hrb hr χ hχ hρ
  refine ⟨B, hB, fun j => ?_⟩
  obtain ⟨φ, hφ, hi, hRep, hEst⟩ := hBound j
  refine ⟨φ, hφ, hi, hRep, ?_⟩
  intro l hgap g h f hg hh hf G H T L N
  obtain ⟨hG, hT, hH, _, hTs⟩ :=
    separated_schwartz_blocks_im_eq_zero_and_support χ hχ (l := l)
      (show 1 ≤ j by omega) g f h hg hf hh
  let Gᵣ := G.postcompCLM Complex.reCLM
  let Hᵣ := H.postcompCLM Complex.reCLM
  have hnorm (P : 𝓢(Vel 3, ℂ)) (hP : ∀ v, (P v).im = 0) :
      eLpNorm (P.postcompCLM Complex.reCLM) 2 volume = eLpNorm P 2 volume :=
    PDEResLib.eLpNorm_postcompCLM_re_eq hP 2 volume
  have hsigned := hEst l Gᵣ.continuous.measurable Gᵣ.integrable Hᵣ T hT hTs
  rw [hnorm G hG, hnorm H hH] at hsigned
  exact hsigned

/-- He, Lemma 2.2(3), on the actual small-output blocks in (2.3).
The wide projection acts on the second input and the ordinary low block
acts on the test function. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_low_blocks_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-(1 / 2 + η))) *
            (eLpNorm G 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  let η := r - 1 / 2
  have hη : 0 < η := by
    dsimp [η, r]
    exact sub_pos.mpr (lt_min (by linarith) (by norm_num))
  have hr : 1 / 2 + η ≤ min (γ + 2 * s + 3 / 2) (3 / 4) := by
    dsimp only [η]
    linarith [show r = min (γ + 2 * s + 3 / 2) (3 / 4) from rfl]
  exact ⟨η, hη, h.exists_enorm_signedWeakCollision_small_output_low_blocks_le_of_rate
    hf hs₀ hs (by linarith) (by linarith) (hr.trans (min_le_left _ _))
    (hr.trans_lt ((min_le_right _ _).trans_lt (by norm_num))) χ hχ hρ⟩

end KineticTheory.Boltzmann.NonCutoff

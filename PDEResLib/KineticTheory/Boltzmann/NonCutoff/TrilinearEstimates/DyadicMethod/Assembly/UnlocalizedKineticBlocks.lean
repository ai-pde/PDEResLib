import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputBoundedWeight
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputLowBound

/-!
# Physical kinetic blocks without an additional frequency cutoff

The \(W_2\) and \(W_3\) interactions in He, Lemma 2.3, retain the full kinetic
factor. We use the physical dyadic block directly, including its singular low block.
-/

open MeasureTheory Metric Filter
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- If `-(d : ℝ) < β`, then `fun v : Vel d => ((‖v‖ ^ β * χ.block k v : ℝ) : ℂ)` is integrable. -/
private theorem integrable_rpow_mul_physical_block {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (k : ℕ) {β : ℝ} (hβ : -(d : ℝ) < β) :
    Integrable fun v : Vel d => ((‖v‖ ^ β * χ.block k v : ℝ) : ℂ) := by
  simpa only [← Complex.ofReal_mul, Besov.Cutoff.blockSchwartz_apply] using
    (PDEResLib.integrable_norm_rpow_mul_of_support_subset_ball
      (R := 2 ^ (k + 1)) (by simpa only [finrank_euclideanSpace_fin] using hβ)
      (χ.blockSchwartz k).continuous.measurable
      (SchwartzMap.norm_le_seminorm ℝ (χ.blockSchwartz k)) (by
        intro v hv
        apply mem_ball_zero_iff.mpr
        apply χ.norm_lt_of_block_ne_zero
        intro hz
        apply hv
        rw [Besov.Cutoff.blockSchwartz_apply, hz, Complex.ofReal_zero]))

/-- The velocity moment for the angular limit of an unlocalized physical kinetic block.
The same local integrability range as for the kinetic factor suffices. -/
theorem integrable_physical_block_kinetic_moment {d : ℕ} [NeZero d]
    (χ : Besov.Cutoff (Vel d)) (k : ℕ) {γ s : ℝ} (hγ : -(d : ℝ) < γ) (hs : 0 ≤ s)
    {g : Vel d → ℝ} (hg : Integrable g) (H : 𝓢(Vel d, ℝ)) :
    Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      ((‖p.1 - p.2‖ ^ γ * χ.block k (p.1 - p.2)) *
        (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
  let J (z : Vel d) := (‖z‖ ^ γ * χ.block k z) * (‖z‖ + ‖z‖ ^ (2 * s))
  have hJ : Integrable J := by
    have hAdd := (integrable_rpow_mul_physical_block χ k (β := γ + 1) (by linarith)).re.add
      (integrable_rpow_mul_physical_block χ k (β := γ + 2 * s) (by linarith)).re
    refine hAdd.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : Vel d)] with z hz
    have hp := norm_pos_iff.mpr hz
    change ‖z‖ ^ (γ + 1) * χ.block k z + ‖z‖ ^ (γ + 2 * s) * χ.block k z = J z
    dsimp only [J]
    rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
    ring
  have hshift := measurePreserving_prod_sub_swap (volume : Measure (Vel d)) volume
  have hprod := hshift.integrable_comp_of_integrable (hg.mul_prod hJ)
  refine (hprod.mul_bdd (H.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => SchwartzMap.norm_le_seminorm ℝ H p.1)).congr (ae_of_all _ ?_)
  intro p
  change g p.2 * J (p.1 - p.2) * H p.1 = g p.2 * H p.1 * J (p.1 - p.2)
  ring

/-- There exists `M : ℝ` such that `M` is nonnegative and for every `(k : ℕ) (z : Vel d)`, the
absolute value of `‖z‖ ^ β * χ.block (k + 1) z` is bounded above by `M * ((2 : ℝ) ^ k) ^ β`. -/
private theorem exists_abs_rpow_mul_block_succ_le {d : ℕ} (χ : Besov.Cutoff (Vel d))
    (β : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : ℕ) (z : Vel d),
      |‖z‖ ^ β * χ.block (k + 1) z| ≤ M * ((2 : ℝ) ^ k) ^ β := by
  let A := SchwartzMap.seminorm ℝ 0 0 (χ.blockSchwartz 1)
  have hA : 0 ≤ A := apply_nonneg _ _
  refine ⟨4 ^ max β 0 * A, by positivity, fun k z => ?_⟩
  let L := (2 : ℝ) ^ k
  let y := L⁻¹ • z
  have hL : 0 < L := by dsimp [L]; positivity
  rw [χ.block_succ_eq]
  change |‖z‖ ^ β * χ.block 1 y| ≤ _
  by_cases hy : χ.block 1 y = 0
  · rw [hy, mul_zero, abs_zero]
    positivity
  have hy₁ : 1 ≤ ‖y‖ := by simpa using (χ.lt_norm_of_block_ne_zero (by decide) hy).le
  have hy₄ : ‖y‖ ≤ 4 := by
    exact (χ.norm_lt_of_block_ne_zero hy).le.trans (by norm_num)
  have hn : ‖z‖ = L * ‖y‖ := by
    rw [show z = L • y by simp [y, smul_smul, hL.ne'], norm_smul, Real.norm_of_nonneg hL.le]
  have hpow : ‖y‖ ^ β ≤ (4 : ℝ) ^ max β 0 :=
    (Real.rpow_le_rpow_of_exponent_le hy₁ (le_max_left _ _)).trans
      (Real.rpow_le_rpow (norm_nonneg _) hy₄ (le_max_right _ _))
  have hcut : |χ.block 1 y| ≤ A := by
    simpa only [Besov.Cutoff.blockSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
      using SchwartzMap.norm_le_seminorm ℝ (χ.blockSchwartz 1) y
  rw [hn, Real.mul_rpow hL.le (norm_nonneg _), abs_mul, mul_assoc,
    abs_of_nonneg (by positivity), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hpow hcut (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ L ^ β)).trans_eq ?_
  change L ^ β * (4 ^ max β 0 * A) = 4 ^ max β 0 * (A * L ^ β)
  ac_rfl

/-- A radial physical-space block with the prescribed support and pointwise bound gives a scalar
radial profile with decay of order $2s$. -/
private theorem exists_radial_physical_block
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) (γ : ℝ) (k : ℕ) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block k z) ∧
      ∀ {s u M : ℝ}, 0 < u → (∀ z : Vel 3, |‖z‖ ^ (γ + 2 * s) * χ.block k z| ≤ M) →
        |φ u| ≤ M * u ^ (-2 * s) := by
  let e : Vel 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let φ (r : ℝ) := r ^ γ * χ.block (k) (r • e)
  have hφ : Measurable φ := (measurable_id.pow_const _).mul
    ((χ.contDiff_block _).continuous.measurable.comp (measurable_id.smul_const _))
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro z
    have hz : ‖‖z‖ • e‖ = ‖z‖ := by simp [norm_smul, he]
    have hlow (i : ℕ) : χ.low i (‖z‖ • e) = χ.low i z := by
      unfold Besov.Cutoff.low
      apply RadialFourier.apply_eq_of_norm_eq _ hχ
      simp only [norm_smul, hz]
    cases k with
    | zero => simp [φ, Besov.Cutoff.block_zero, hlow]
    | succ k => simp [φ, Besov.Cutoff.block_succ, hlow]
  · intro s u M hu hweight
    have hz : ‖u • e‖ = u := by simp [norm_smul, abs_of_pos hu, he]
    have hb := hweight (u • e)
    rw [hz, Real.rpow_add hu, mul_right_comm, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu.le _)] at hb
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hu.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).2 (by simpa only [φ] using hb)

/-- The physical-space block satisfies the hypotheses for passage from angular truncations to the
signed weak collision pairing. -/
private theorem physical_block_inputs {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (χ : Besov.Cutoff (Vel 3)) (k : ℕ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hrad : ∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block k z)
    (g H : 𝓢(Vel 3, ℝ)) (T : 𝓢(Vel 3, ℂ)) :
    Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
      Tendsto (fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) φ g H T)
        (𝓝[>] 0) (𝓝 (signedWeakCollision K φ g H T)) := by
  refine ⟨?_, h.tendsto_signedWeakCollision_angularTruncation_schwartz_test (by decide) hs hφ
    g.continuous.measurable.aemeasurable H.continuous.measurable.aemeasurable T ?_⟩
  · simpa only [hrad] using integrable_rpow_mul_physical_block χ k (by simpa using hγ)
  · simpa only [hrad] using integrable_physical_block_kinetic_moment χ k (by simpa using hγ)
      hs₀ g.integrable H

/-- He, Lemma 2.3, for a high physical kinetic block and an arbitrary
band-limited test. Both frequency configurations use this estimate. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_high_kinetic_block_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ k : ℕ,
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block (k + 1) z) ∧
        ∀ g H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
        ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
        ‖signedWeakCollision K φ g H T‖ₑ ≤
          B * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (γ + 2 * s) * L ^ (2 * s)) *
            (eLpNorm g 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_le_of_bounded_kinetic_weight
    hf hs₀ hs
  obtain ⟨M, hM, hweight⟩ := exists_abs_rpow_mul_block_succ_le χ (γ + 2 * s)
  refine ⟨B * ENNReal.ofReal M, ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, fun k => ?_⟩
  obtain ⟨φ, hφ, hrad, hw⟩ := exists_radial_physical_block χ hχ γ (k + 1)
  refine ⟨φ, hφ, hrad, fun g H T hT L hL hTs => ?_⟩
  obtain ⟨hφi, hlim⟩ := physical_block_inputs h hs₀.le hs hγ χ (k + 1) hφ hrad g H T
  have hm : 0 ≤ M * ((2 : ℝ) ^ k) ^ (γ + 2 * s) := by positivity
  have hb (u : ℝ) (hu : 0 < u) :
      |φ u| ≤ (M * ((2 : ℝ) ^ k) ^ (γ + 2 * s)) * u ^ (-2 * s) :=
    hw hu (hweight k)
  refine (hbound hφ hφi hm hb g.continuous.measurable g.integrable H T hT hlim L hL hTs).trans_eq ?_
  rw [mul_assoc M, ENNReal.ofReal_mul hM]
  ac_rfl

/-- He, Lemma 2.3, for the low physical block with nonnegative shifted power. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_nonnegative_low_kinetic_block_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : 0 ≤ γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
        ∀ g H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
        ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
        ‖signedWeakCollision K φ g H T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s)) *
            (eLpNorm g 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_le_of_bounded_kinetic_weight
    hf hs₀ hs
  obtain ⟨φ, hφ, hrad, hw⟩ := exists_radial_physical_block χ hχ γ 0
  let A := SchwartzMap.seminorm ℝ 0 0 (χ.blockSchwartz 0)
  have hA : 0 ≤ A := apply_nonneg _ _
  let M := (2 : ℝ) ^ (γ + 2 * s) * A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hweight (z : Vel 3) : |‖z‖ ^ (γ + 2 * s) * χ.block 0 z| ≤ M := by
    by_cases hz : χ.block 0 z = 0
    · simpa [hz] using hM
    have hcut : |χ.block 0 z| ≤ A := by
      simpa only [Besov.Cutoff.blockSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
        using SchwartzMap.norm_le_seminorm ℝ (χ.blockSchwartz 0) z
    have hr : ‖z‖ ≤ 2 := by simpa using (χ.norm_lt_of_block_ne_zero hz).le
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hr hβ) hcut (abs_nonneg _) (by positivity)
  refine ⟨B * ENNReal.ofReal M, ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top,
    φ, hφ, hrad, fun g H T hT L hL hTs => ?_⟩
  obtain ⟨hφi, hlim⟩ := physical_block_inputs h hs₀.le hs (by linarith) χ 0 hφ hrad g H T
  refine (hbound hφ hφi hM (fun _ hu => hw hu hweight) g.continuous.measurable
    g.integrable H T hT hlim L hL hTs).trans_eq ?_
  rw [ENNReal.ofReal_mul hM]
  ac_rfl

/-- He, Lemma 2.3, for the low physical block with an L² first input.
The weighted kinetic block is square integrable when the shifted power exceeds -3/2. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_singular_low_kinetic_block_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ z : Vel 3, φ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z) ∧
        ∀ g H : 𝓢(Vel 3, ℝ), ∀ T : 𝓢(Vel 3, ℂ), (∀ v, (T v).im = 0) →
        ∀ L : ℝ, 0 < L → (∀ ξ, 𝓕 (T : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * L) →
        ‖signedWeakCollision K φ g H T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s)) *
            (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_le_of_l2_kinetic_weight hf hs₀ hs
  obtain ⟨φ, hφ, hrad, _⟩ := exists_radial_physical_block χ hχ γ 0
  let β := γ + 2 * s
  let U (z : Vel 3) := ‖z‖ ^ β * χ.block 0 z
  have hχm := (χ.contDiff_block 0).continuous.measurable
  have hUm : Measurable U := (measurable_norm.pow_const _).mul hχm
  have hUi : MemLp U 2 volume := by
    refine (memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr ?_
    have hi := (integrable_rpow_mul_physical_block χ 0 (β := β + β) (by
      change -(3 : ℝ) < β + β
      dsimp [β]
      linarith)).re
    refine (hi.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 (χ.blockSchwartz 0))
      hχm.aestronglyMeasurable (ae_of_all _ fun z => ?_)).congr ?_
    · simpa only [Besov.Cutoff.blockSchwartz_apply, Complex.norm_real] using
        SchwartzMap.norm_le_seminorm ℝ (χ.blockSchwartz 0) z
    · filter_upwards [Measure.ae_ne volume (0 : Vel 3)] with z hz
      change ‖z‖ ^ (β + β) * χ.block 0 z * χ.block 0 z = U z ^ 2
      rw [Real.rpow_add (norm_pos_iff.mpr hz)]
      dsimp only [U]
      ring
  let A (z : Vel 3) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ
  have hAeq : eLpNorm A 2 volume = eLpNorm U 2 volume := by
    rw [← eLpNorm_eNorm U hUi.aestronglyMeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : Vel 3)] with z hz
    dsimp only [A, U, β]
    rw [hrad, enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_add (norm_pos_iff.mpr hz), enorm_mul,
      Real.enorm_eq_ofReal (by positivity : 0 ≤ ‖z‖ ^ γ * ‖z‖ ^ (2 * s)),
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  have hA : eLpNorm A 2 volume ≠ ⊤ := by
    rw [hAeq]
    exact hUi.eLpNorm_ne_top
  refine ⟨B * eLpNorm A 2 volume, ENNReal.mul_ne_top hB hA, φ, hφ, hrad,
    fun g H T hT L hL hTs => ?_⟩
  obtain ⟨hφi, hlim⟩ := physical_block_inputs h hs₀.le hs hγ χ 0 hφ hrad g H T
  refine (hbound hφ hφi g.continuous.measurable g.integrable H T hT hlim L hL hTs).trans_eq ?_
  change B * (ENNReal.ofReal (L ^ (2 * s)) * eLpNorm A 2 volume) * _ = _
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff

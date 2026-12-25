import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedLowBlocks
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputBoundedWeight

/-!
# The bounded kinetic blocks in the small-output interaction
-/

open MeasureTheory Metric Filter
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The bounded kinetic-weight estimate on the small-output frequency projections
of He, (2.3). The kinetic profile can be chosen for each physical and frequency block. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_blocks_weighted_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hs₀ : 0 < s) (hs : s < 1)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → ∀ W : 𝓢(Vel 3, ℂ), (∀ z, (φ ‖z‖ : ℂ) = W z) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ z, ‖z‖ ^ (2 * s) * ‖W z‖ ≤ M) →
      ∀ l j : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
      (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      let G := χ.schwartzBlockOp j g
      let H := separatedOutputOp χ j h
      let T := χ.schwartzBlockOp l f
      let L := (2 : ℝ) ^ l
      ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ ≤
        B * ENNReal.ofReal (M * L ^ (2 * s)) *
          (eLpNorm G 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨B, hB, hbound⟩ := h.exists_enorm_signedWeakCollision_small_output_le_of_weighted_bound
    hf hs₀ hs
  refine ⟨B, hB, ?_⟩
  intro φ hφ W hW M hM hMW l j hgap g h f hg hh hf G H T L
  obtain ⟨hG, hT, hH, _, hTs⟩ :=
    separated_schwartz_blocks_im_eq_zero_and_support χ hχ (l := l)
      (show 1 ≤ j by omega) g f h hg hf hh
  let Gᵣ := G.postcompCLM Complex.reCLM
  let Hᵣ := H.postcompCLM Complex.reCLM
  have hnorm (P : 𝓢(Vel 3, ℂ)) (hP : ∀ v, (P v).im = 0) (p : ℝ≥0∞) :
      eLpNorm (P.postcompCLM Complex.reCLM) p volume = eLpNorm P p volume := by
    apply eLpNorm_congr_norm_ae
    exact ae_of_all _ fun v => by
      have he : ((P v).re : ℂ) = P v :=
        Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hP v).symm)
      rw [← he, Complex.norm_real]
      rfl
  have hw (u : ℝ) (hu : 0 < u) : |φ u| ≤ M * u ^ (-2 * s) := by
    let e : Vel 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hu' : ‖u • e‖ = u := by rw [norm_smul, Real.norm_of_nonneg hu.le, he, mul_one]
    have hb := hMW (u • e)
    rw [← hW, hu', Complex.norm_real, Real.norm_eq_abs] at hb
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hu.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).2 (by simpa only [mul_comm] using hb)
  have hb := hbound hφ W hW hM hw Gᵣ.continuous.measurable Gᵣ.integrable
    Hᵣ T hT L (pow_pos two_pos _) hTs
  rw [hnorm G hG 1, hnorm H hH 2] at hb
  exact hb

/-- He, Lemma 2.2(2), for the positive shifted kinetic power. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_positive_low_blocks_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : 0 < γ + 2 * s)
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
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-η)) *
            (eLpNorm G 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  have hγ : -3 < γ := by linarith
  obtain ⟨M, hM, hKin⟩ := exists_norm_rpow_mul_norm_fourierInv_cutoff_low_kineticPower_le
    χ hρ hγ (by linarith : 0 < 2 * s) (by linarith) hβ
  obtain ⟨B, hB, hBound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_blocks_weighted_le hf hs₀ hs χ hχ
  let η := min (γ + 2 * s) 1
  refine ⟨η, lt_min hβ zero_lt_one, B * ENNReal.ofReal M,
    ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, fun j => ?_⟩
  obtain ⟨φ, hφ, hi, hRep, _⟩ :=
    exists_real_profile_fourier_annular_low_kineticPower χ hχ hρ hγ j
  obtain ⟨W, hW⟩ := exists_schwartz_fourierInv_cutoff_low_kineticPower χ hρ hγ j
  have hWφ (v : Vel 3) : (φ ‖v‖ : ℂ) = W v := (hRep v).trans (hW v).symm
  refine ⟨φ, hφ, hi, hRep, ?_⟩
  intro l hgap g h f hg hh hf G H T L N
  have hQ : 0 ≤ M * N ^ (-η) := by positivity
  have hWt (v : Vel 3) : ‖v‖ ^ (2 * s) * ‖W v‖ ≤ M * N ^ (-η) := by
    rw [hW]
    exact hKin j v
  have hb := hBound hφ.measurable W hWφ hQ hWt l j hgap g h f hg hh hf
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hM (by positivity)), ENNReal.ofReal_mul hM,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ (2 * s))]
  dsimp only [L, G, H, T]
  ac_rfl

/-- He, Lemma 2.2(1), with rapid decay for the fixed Maxwell cutoff profile. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_maxwell_blocks_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (n : ℕ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (χ.lowSchwartz 0 : Vel 3 → ℂ))) z) ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ ≤
          B * ENNReal.ofReal (L ^ (2 * s) * N ^ (-(n : ℝ))) *
            (eLpNorm G 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨M, hM, hKin⟩ := exists_rpow_mul_norm_fourierInv_cutoff_schwartz_le
    hρ (χ.lowSchwartz 0) n
  obtain ⟨B, hB, hBound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_blocks_weighted_le hf hs₀ hs χ hχ
  refine ⟨B * ENNReal.ofReal M, ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, fun j => ?_⟩
  obtain ⟨φ, hφ, hi, hRep, _⟩ :=
    exists_real_profile_fourier_annular_low_kineticPower χ hχ hρ
      (γ := 0) (by norm_num : -(3 : ℝ) < 0) j
  obtain ⟨W, hW⟩ := exists_schwartz_fourierInv_cutoff_low_kineticPower χ hρ
    (γ := 0) (by norm_num : -(3 : ℝ) < 0) j
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul] at hRep hW
  have hWφ (v : Vel 3) : (φ ‖v‖ : ℂ) = W v := (hRep v).trans (hW v).symm
  refine ⟨φ, hφ, hi, hRep, ?_⟩
  intro l hgap g h f hg hh hf G H T L N
  have hQ : 0 ≤ M * N ^ (-(n : ℝ)) := by positivity
  have hWt (v : Vel 3) : ‖v‖ ^ (2 * s) * ‖W v‖ ≤ M * N ^ (-(n : ℝ)) := by
    rw [hW]
    exact hKin j (2 * s) (by linarith) (by linarith) v
  have hb := hBound hφ.measurable W hWφ hQ hWt l j hgap g h f hg hh hf
  refine hb.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hM (by positivity)), ENNReal.ofReal_mul hM,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ (2 * s))]
  dsimp only [L, G, H, T]
  ac_rfl

/-- The high physical blocks in He, Lemma 2.2. The index (k+1) is
He's (k), and both scales retain rapid decay with the cutoffs fixed. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_small_output_high_blocks_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (n : ℕ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ k j : ℕ, ∃ φ : ℝ → ℝ, Continuous φ ∧
        Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) ∧
        (∀ z : Vel 3, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (k + 1) v))) z) ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        let R := (2 : ℝ) ^ k
        let L := (2 : ℝ) ^ l
        let N := (2 : ℝ) ^ j
        ‖signedWeakCollision K φ (fun v => (G v).re) (fun v => (H v).re) T‖ₑ ≤
          B * ENNReal.ofReal (R ^ (γ - n) * (L ^ (2 * s) * N ^ (-(n : ℝ)))) *
            (eLpNorm G 1 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  let P := χ.blockSchwartz 1
  have hPc : HasCompactSupport (P : Vel 3 → ℂ) := χ.hasCompactSupport_block 1
  have hP₀ : (P : Vel 3 → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : Vel 3) (show 0 < (1 : ℝ) by norm_num)] with v hv
    have hn : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
    change P v = 0
    rw [show P v = (χ.block 1 v : ℂ) by rfl]
    exact_mod_cast χ.block_succ_eq_zero_of_le (j := 0) (by simpa using hn)
  obtain ⟨M, hM, hKin⟩ := exists_rpow_mul_norm_fourierInv_dyadic_annular_high_kineticPower_le
    hρ P hPc hP₀ γ n
  obtain ⟨B, hB, hBound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_blocks_weighted_le hf hs₀ hs χ hχ
  refine ⟨B * ENNReal.ofReal M, ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top, fun k j => ?_⟩
  let R := (2 : ℝ) ^ k
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨Q, hQ⟩ := exists_schwartz_norm_rpow_mul_dilate P hPc hP₀ γ hR₀
  have hPscale (v : Vel 3) : P (R⁻¹ • v) = χ.blockSchwartz (k + 1) v := by
    simp only [P, R, Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.block_succ, Besov.Cutoff.low,
      pow_zero, inv_one, smul_smul, pow_succ, mul_inv, one_mul]
    rw [mul_comm ((2 : ℝ)⁻¹) ((2 : ℝ) ^ k)⁻¹]
  have hχlow (i : ℕ) (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) :
      χ.low i (A v) = χ.low i v := by
    unfold Besov.Cutoff.low
    rw [← map_smul A, hχ]
  have hQi (v : Vel 3) : (Q v).im = 0 := by
    rw [hQ, hPscale, Besov.Cutoff.blockSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hQr (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) : Q (A v) = Q v := by
    simp only [hQ, hPscale, A.norm_map, Besov.Cutoff.blockSchwartz_apply,
      Besov.Cutoff.block_succ, hχlow]
  obtain ⟨φ, hφ, W, hWφ, hRep, _⟩ :=
    exists_real_profile_fourierInv_cutoff_schwartz hρ j Q hQi hQr
  have hi : Integrable (fun z : Vel 3 => (φ ‖z‖ : ℂ)) :=
    W.integrable.congr (ae_of_all _ fun z => (hWφ z).symm)
  have hQfun : (Q : Vel 3 → ℂ) = fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * P (R⁻¹ • v) := funext hQ
  have hRep' (v : Vel 3) :
      (φ ‖v‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j (𝓕 (Q : Vel 3 → ℂ))) v := hRep v
  refine ⟨φ, hφ, hi, fun v => ?_, ?_⟩
  · simpa only [hQfun, hPscale] using hRep' v
  intro l hgap g h f hg hh hf G H T R' L N
  have hM' : 0 ≤ M * R ^ (γ - n) * N ^ (-(n : ℝ)) := by positivity
  have hWt (v : Vel 3) :
      ‖v‖ ^ (2 * s) * ‖W v‖ ≤ M * R ^ (γ - n) * N ^ (-(n : ℝ)) := by
    rw [← hWφ, hRep]
    simpa only [hQfun, zpow_natCast] using
      hKin R hR (j : ℤ) (by positivity) (2 * s) (by linarith) (by linarith) v
  have hb := hBound hφ.measurable W hWφ hM' hWt l j hgap g h f hg hh hf
  refine hb.trans_eq ?_
  rw [show R' = R from rfl, ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ (γ - n)),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM (by positivity)) (by positivity)),
    ENNReal.ofReal_mul (mul_nonneg hM (by positivity)), ENNReal.ofReal_mul hM,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ (2 * s))]
  dsimp only [L, G, H, T]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff

import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedCancellationBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SeparatedCutoffAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SingularCutoffInputBound
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.DifferentiatedBernstein

/-!
# The singular separated low block

He, Lemma 2.1(4), with the integrated angular tail bound. The kinetic
profile is localized on the independent annulus of the separated block.
-/

open MeasureTheory Filter
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- He, Lemma 2.1(4) for a low kinetic block with an explicitly assigned annular decay rate
`r`. The first term is the input difference `D₁` (Taylor remainder near the diagonal and
endpoint difference far from it), the second the cancellation term `D₂`. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_low_le_of_rate
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hr : r ≤ min (γ + 2 * s + 3 / 2) (3 / 4))
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ,
        IsSeparatedKineticProfile ρ j
          (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) φ ∧
        ∀ l : ℕ, ∀ {g : Vel 3 → ℝ}, Measurable g → Integrable g →
        Function.support (𝓕 (fun v => (g v : ℂ))) ⊆ separatedInputShell j →
        ∀ H T : 𝓢(Vel 3, ℂ), (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
        (∀ ξ, 𝓕 (H : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
        ‖signedWeakCollision K φ g (fun v => (H v).re) T‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-r)) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(3 + γ)))) *
          (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  obtain ⟨M, hM, hweight⟩ :=
    exists_eLpNorm_norm_rpow_mul_fourierInv_cutoff_low_kineticPower_le_dyadic_of_lt_one
      χ hρ hγ hs₀ hs hγs (hr.trans (min_le_left _ _))
      ((hr.trans (min_le_right _ _)).trans_lt (by norm_num))
  obtain ⟨C₂, hC₂, hProd⟩ := h.exists_enorm_partnerProductDifference_low_dyadic_le
    hforward hs χ hχ hρ hγ
  -- `B` is the Bernstein constant for the Hessian of a block with Fourier support in `|ξ| < 2L`.
  let B := ENNReal.ofReal (9 * (4 * Real.pi) ^ 2)
  let C₁ := relativePairingConst 3 s C * M * (B + 2)
  have hC₁ : C₁ ≠ ⊤ := by
    have := relativePairingConst_ne_top 3 s C
    dsimp [C₁, B]
    finiteness
  refine ⟨C₁, C₂, hC₁, hC₂, fun j => ?_⟩
  obtain ⟨φ, hφ, hprod⟩ := hProd j
  refine ⟨φ, hφ, ?_⟩
  intro l g hg hgi hgs H T hHr hTr hHs
  set L := (2 : ℝ) ^ l
  set N := (2 : ℝ) ^ j
  let Hᵣ := H.postcompCLM Complex.reCLM
  have hnH : eLpNorm Hᵣ 2 volume = eLpNorm H 2 volume := by
    refine eLpNorm_congr_norm_ae Hᵣ.continuous.aestronglyMeasurable
      H.continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun v => by
      have hv : ((H v).re : ℂ) = H v := Complex.ext (by simp) (by simp [hHr v])
      rw [← hv, Complex.norm_real]
      rfl
  -- The weighted kinetic norm `‖|z|^{2s} φ(|z|)‖_{L²} ≤ M N^{-r}`.
  let A (z : Vel 3) := ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖φ ‖z‖‖ₑ
  have hA : eLpNorm A 2 volume ≤ M * ENNReal.ofReal (N ^ (-r)) := by
    let G (v : Vel 3) : ℂ := ((‖v‖ ^ (2 * s) : ℝ) : ℂ) *
      𝓕⁻ (separatedKineticSymbol ρ j
        (𝓕 (fun y : Vel 3 => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y))) v
    have hm : AEStronglyMeasurable G (volume : Measure (Vel 3)) := by
      have hcont : Continuous (fun v : Vel 3 => (φ ‖v‖ : ℂ)) :=
        Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_norm)
      change AEStronglyMeasurable (fun v : Vel 3 => ((‖v‖ ^ (2 * s) : ℝ) : ℂ) *
        𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun y : Vel 3 => ((‖y‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 y))) v) _
      simp_rw [← hφ.fourierInv_eq]
      exact (((continuous_norm.measurable.pow_const _).complex_ofReal).mul
        hcont.measurable).aestronglyMeasurable
    have he : A = fun v => ‖G v‖ₑ := by
      funext v
      dsimp only [G]
      rw [← hφ.fourierInv_eq, enorm_mul]
      simp only [A, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [he, eLpNorm_eNorm G hm]
    exact hweight j
  -- The Taylor split happens at displacement `L⁻¹`, the scale of the low input `H`.
  have hL : 0 < L := by positivity
  have hpow : ENNReal.ofReal (L⁻¹ ^ (-2 * s)) = ENNReal.ofReal (L ^ (2 * s)) := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le]
    congr 2
    ring
  have hscale : ENNReal.ofReal (L⁻¹ ^ (2 - 2 * s)) * ENNReal.ofReal (L ^ 2) =
      ENNReal.ofReal (L ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.inv_rpow hL.le,
      ← Real.rpow_neg hL.le, ← Real.rpow_natCast, ← Real.rpow_add hL]
    congr 2
    ring
  have hHess : eLpNorm (fderiv ℝ (fderiv ℝ Hᵣ)) 2 volume ≤
      B * ENNReal.ofReal (L ^ 2) * eLpNorm H 2 volume := by
    have hb := FourierL2.eLpNorm_fderiv_fderiv_re_le_of_fourier_support_ball H
      (R := 2 * L) (by positivity) (fun ξ hξ => (hHs ξ hξ).le)
    have he : (Module.finrank ℝ (Vel 3) : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal ((2 * Real.pi * (2 * L)) ^ 2) = B * ENNReal.ofReal (L ^ 2) := by
      rw [finrank_euclideanSpace_fin]
      norm_num only [Nat.cast_ofNat, show (3 : ℝ≥0∞) ^ 2 = 9 by norm_num]
      rw [← ENNReal.ofReal_ofNat (n := 9), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      change ENNReal.ofReal (9 * (2 * Real.pi * (2 * L)) ^ 2) =
        ENNReal.ofReal ((9 * (4 * Real.pi) ^ 2) * L ^ 2)
      congr 1
      ring
    rw [he] at hb
    exact hb
  -- Remove the angular cutoff, then split the cutoff weak form into `D₁ + D₂`.
  have hlim := h.tendsto_signedWeakCollision_of_separated_low_kineticPower (by decide)
    hs₀.le hs χ hρ (by simpa using hγ) j hφ.continuous.measurable hφ.fourierInv_eq hgi
    Hᵣ.integrable T
  refine le_of_tendsto hlim.enorm ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi / 2 by positivity)] with ε hε
  rw [h.signedWeakCollision_angularTruncation_eq_partner_first (by decide)
    hε.1 hφ.continuous.measurable hφ.integrable hgi Hᵣ T]
  refine (enorm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · -- `D₁`: near Hessian and far endpoint terms.
    refine (h.enorm_partnerInputDifference_le hforward (by decide) hs₀.le hs
      (inv_pos.mpr hL) hε.1 hφ.continuous.measurable hφ.integrable hg Hᵣ T).trans ?_
    change relativePairingConst 3 s C *
      (eLpNorm A 2 volume * eLpNorm T 2 volume * eLpNorm g 2 volume) *
       (ENNReal.ofReal (L⁻¹ ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ Hᵣ)) 2 volume +
        2 * ENNReal.ofReal (L⁻¹ ^ (-2 * s)) * eLpNorm Hᵣ 2 volume) ≤ _
    rw [hnH, hpow]
    refine (mul_le_mul' (mul_le_mul' (le_refl _)
      (mul_le_mul' (mul_le_mul' hA (le_refl _)) (le_refl _)))
      (add_le_add (mul_le_mul' (le_refl _) hHess) (le_refl _))).trans_eq ?_
    rw [show ENNReal.ofReal (L⁻¹ ^ (2 - 2 * s)) *
      (B * ENNReal.ofReal (L ^ 2) * eLpNorm H 2 volume) =
      B * ENNReal.ofReal (L ^ (2 * s)) * eLpNorm H 2 volume by
        rw [← hscale]; ac_rfl, ← add_mul, ← add_mul, ENNReal.ofReal_mul (by positivity)]
    dsimp only [C₁]
    ac_rfl
  · -- `D₂`: the cancellation term.
    refine (hprod hε.1 hε.2 l hgi hgs H T hHr hTr hHs).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    dsimp only [L, N]
    ac_rfl

/-- The singular low \(W_1\) estimate for the signed weak form under the
two block support conditions. The angular limit is taken at fixed indices. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_low_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ,
        IsSeparatedKineticProfile ρ j
          (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) φ ∧
        ∀ l : ℕ, ∀ {g : Vel 3 → ℝ}, Measurable g → Integrable g →
        Function.support (𝓕 (fun v => (g v : ℂ))) ⊆ separatedInputShell j →
        ∀ H T : 𝓢(Vel 3, ℂ), (∀ v, (H v).im = 0) → (∀ v, (T v).im = 0) →
        (∀ ξ, 𝓕 (H : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) →
        ‖signedWeakCollision K φ g (fun v => (H v).re) T‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-(1 / 2 + η))) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(3 + γ)))) *
          (eLpNorm g 2 volume * eLpNorm H 2 volume * eLpNorm T 2 volume) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  let η := r - 1 / 2
  have hη : 0 < η := by
    dsimp [η, r]
    exact sub_pos.mpr (lt_min (by linarith) (by norm_num))
  have hr : 1 / 2 + η ≤ min (γ + 2 * s + 3 / 2) (3 / 4) := by
    dsimp only [η]
    linarith [show r = min (γ + 2 * s + 3 / 2) (3 / 4) from rfl]
  exact ⟨η, hη, h.exists_enorm_signedWeakCollision_separated_low_le_of_rate
    hforward hs₀ hs (by linarith) (by linarith) hr χ hχ hρ⟩

end KineticTheory.Boltzmann.NonCutoff

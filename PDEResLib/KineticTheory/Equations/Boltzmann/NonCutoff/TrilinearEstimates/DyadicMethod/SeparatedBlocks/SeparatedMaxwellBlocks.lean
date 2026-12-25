import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedBoundedWeight
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedRegularCancellationBound

/-!
# The Maxwell separated low block

The smooth low velocity cutoff has rapid decay after localization
to the incoming shell.
-/

open MeasureTheory Metric
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- He, Lemma 2.1(1), with the physical and frequency cutoffs fixed. The
implicit constant may depend on the fixed profiles. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_maxwell_blocks_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (n : ℕ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ, IsSeparatedKineticProfile ρ j (χ.lowSchwartz 0 : Vel 3 → ℂ) φ ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-(n : ℝ))) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 - (n : ℝ)))) *
          (eLpNorm (χ.schwartzBlockOp j g) 1 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  let P := χ.lowSchwartz 0
  obtain ⟨M, hM, hKin⟩ := exists_rpow_mul_norm_fourierInv_cutoff_schwartz_le hρ P n
  obtain ⟨Q, hQ, hCan⟩ := h.exists_enorm_integral_smooth_cancellationKernel_convolution_mul_le
    hs P hρ (n + 2)
  obtain ⟨A, B, hA, hB, hBlocks⟩ :=
    h.exists_enorm_signedWeakCollision_separated_blocks_le_of_bounds hforward hs₀.le hs χ hχ
  refine ⟨A * ENNReal.ofReal M, B * Q, ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hB hQ, fun j => ?_⟩
  -- The real radial profile of the localized Maxwell factor `χ₀`.
  obtain ⟨φ, hφ, hφi, hRep, hF⟩ := exists_real_profile_fourier_annular_low_kineticPower
    χ hχ hρ (γ := 0) (by norm_num : -(3 : ℝ) < 0) j
  obtain ⟨W, hW⟩ := exists_schwartz_fourierInv_cutoff_low_kineticPower
    χ hρ (γ := 0) (by norm_num : -(3 : ℝ) < 0) j
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul] at hRep hF hW
  refine ⟨φ, ⟨hφ, hφi, hRep⟩, ?_⟩
  intro l hgap g h f hg hh hf
  have hWφ (v : Vel 3) : (φ ‖v‖ : ℂ) = W v := (hRep v).trans (hW v).symm
  have hN : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < (2 : ℝ) ^ j := zero_lt_one.trans_le hN
  have hRep' (v : Vel 3) :
      (φ ‖v‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j (𝓕 (P : Vel 3 → ℂ))) v := hRep v
  -- Pointwise kinetic bound `|φ(u)| ≤ M N^{-n} u^{-2s}`.
  have hw := abs_le_mul_rpow_neg_of_norm_rpow_mul_abs_le (φ := φ)
    (a := M * ((2 : ℝ) ^ j) ^ (-(n : ℝ))) fun v => by
      have hb := hKin j (2 * s) (by linarith) (by linarith) v
      change ‖v‖ ^ (2 * s) *
        ‖𝓕⁻ (separatedKineticSymbol ρ j (𝓕 (P : Vel 3 → ℂ))) v‖ ≤ _ at hb
      rwa [← hRep', Complex.norm_real, Real.norm_eq_abs] at hb
  refine (hBlocks hφ.measurable W hWφ (by positivity) hw
    (Q := Q * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-((n + 2 : ℕ) : ℝ))))
    (fun ε hε hεπ G hG hGs F => hCan j hε hεπ φ hφ.measurable hφi hF hG hGs F)
    l hgap g h f hg hh hf).trans (mul_le_mul_left (add_le_add (le_of_eq ?_) ?_) _)
  · rw [mul_assoc A, ← ENNReal.ofReal_mul hM]
    congr 2
    ring
  · -- `N^{-(n+2)} N^{3/2} ≤ N^{1-n}`.
    have hn : ((2 : ℝ) ^ j) ^ (-((n + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) ≤
        ((2 : ℝ) ^ j) ^ (1 - (n : ℝ)) := by
      rw [← Real.rpow_add hN₀]
      apply Real.rpow_le_rpow_of_exponent_le hN
      push_cast
      linarith
    calc
      _ = B * Q * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) *
          (((2 : ℝ) ^ j) ^ (-((n + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ))) := by
        rw [mul_assoc B, mul_assoc Q, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      _ ≤ _ := by gcongr

end KineticTheory.Boltzmann.NonCutoff

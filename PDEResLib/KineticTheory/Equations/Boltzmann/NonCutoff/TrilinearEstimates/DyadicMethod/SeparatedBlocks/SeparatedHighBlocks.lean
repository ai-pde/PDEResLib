import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedBoundedWeight
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedRegularCancellationBound

/-!
# The separated estimate for high physical blocks

A smooth physical profile vanishing near zero has rapid decay
after localization to the incoming shell.
-/

open MeasureTheory Metric
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The high physical block estimate of He, Lemma 2.1, with fixed cutoff
profiles and physical scale `R ≥ 1`. The two terms retain their separate
physical-scale decay. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_high_blocks_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (n : ℕ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (P : 𝓢(Vel 3, ℂ)) (hPc : HasCompactSupport (P : Vel 3 → ℂ))
    (hP₀ : (P : Vel 3 → ℂ) =ᶠ[𝓝 0] fun _ => 0) (hPi : ∀ v, (P v).im = 0)
    (hPr : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, P (A v) = P v) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      ∀ R : ℝ, 1 ≤ R → ∀ j : ℕ, ∃ φ : ℝ → ℝ,
        IsSeparatedKineticProfile ρ j
          (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * P (R⁻¹ • v)) φ ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (C₁ * ENNReal.ofReal (R ^ (γ - n) *
              (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-(n : ℝ)))) +
            C₂ * ENNReal.ofReal (R ^ (γ + 1 - n) *
              (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 - (n : ℝ))))) *
          (eLpNorm (χ.schwartzBlockOp j g) 1 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  obtain ⟨M, hM, hKin⟩ := exists_rpow_mul_norm_fourierInv_dyadic_annular_high_kineticPower_le
    hρ P hPc hP₀ γ n
  obtain ⟨Q, hQ, hCan⟩ := h.exists_enorm_integral_high_cancellationKernel_convolution_mul_le
    hs P hPc hP₀ hρ γ (n + 2)
  obtain ⟨A, B, hA, hB, hBlocks⟩ :=
    h.exists_enorm_signedWeakCollision_separated_blocks_le_of_bounds hforward hs₀.le hs χ hχ
  refine ⟨A * ENNReal.ofReal M, B * Q, ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hB hQ, fun R hR j => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  -- The real radial profile `φ` of the localized kinetic factor `|v|^γ P(v / R)`.
  obtain ⟨P', hP'⟩ := exists_schwartz_norm_rpow_mul_dilate P hPc hP₀ γ hR₀
  have hPi' (v : Vel 3) : (P' v).im = 0 := by
    rw [hP', Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hPi]
    ring
  have hPr' (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) : P' (A v) = P' v := by
    rw [hP', hP', A.norm_map, ← map_smul A, hPr]
  obtain ⟨φ, hφ, W, hWφ, hRep, hF⟩ :=
    exists_real_profile_fourierInv_cutoff_schwartz hρ j P' hPi' hPr'
  have hΦi : Integrable (fun v : Vel 3 => (φ ‖v‖ : ℂ)) :=
    W.integrable.congr (ae_of_all _ fun v => (hWφ v).symm)
  have hPfun : (P' : Vel 3 → ℂ) = fun v => ((‖v‖ ^ γ : ℝ) : ℂ) * P (R⁻¹ • v) := funext hP'
  have hRep' (v : Vel 3) :
      (φ ‖v‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j (𝓕 (P' : Vel 3 → ℂ))) v := hRep v
  refine ⟨φ, ⟨hφ, hΦi, fun v => by rw [← hPfun]; exact hRep' v⟩, ?_⟩
  intro l hgap g h f hg hh hf
  have hN : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hN₀ : 0 < (2 : ℝ) ^ j := zero_lt_one.trans_le hN
  -- Pointwise kinetic bound `|φ(u)| ≤ M R^{γ-n} N^{-n} u^{-2s}`.
  have hw := abs_le_mul_rpow_neg_of_norm_rpow_mul_abs_le (φ := φ)
    (a := M * R ^ (γ - n) * ((2 : ℝ) ^ j) ^ (-(n : ℝ))) fun v => by
      have hb := hKin R hR (j : ℤ) (by positivity) (2 * s) (by linarith) (by linarith) v
      simp only [zpow_natCast, ← hPfun] at hb
      change ‖v‖ ^ (2 * s) *
        ‖𝓕⁻ (separatedKineticSymbol ρ j (𝓕 (P' : Vel 3 → ℂ))) v‖ ≤ _ at hb
      rwa [← hRep', Complex.norm_real, Real.norm_eq_abs] at hb
  -- Cancellation at the rate `R^{γ+1-n} N^{-(n+2)}`.
  let b := R ^ (γ + 1 - n)
  have hCut (ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi / 2) {G : Vel 3 → ℂ}
      (hG : Integrable G) (hGs : Function.support (𝓕 G) ⊆ separatedInputShell j)
      (F : 𝓢(Vel 3, ℂ)) :
      let S : Vel 3 → ℂ := fun z =>
        (cancellationKernel 3 (fun u t => φ u * K.ang t) ε ‖z‖ : ℂ)
      ‖∫ v, (S ⋆[ContinuousLinearMap.mul ℂ ℂ] G) v * F v‖ₑ ≤
        (Q * ENNReal.ofReal (b * ((2 : ℝ) ^ j) ^ (-((n + 2 : ℕ) : ℝ)))) *
          (eLpNorm G 2 volume * eLpNorm F 2 volume) := by
    have hc := hCan j hR₀ hε hεπ φ hφ.measurable hΦi
      (by simpa only [hPfun, separatedKineticSymbol] using hF) hG hGs F
    have he : γ + (3 : ℝ) - ((n + 2 : ℕ) : ℝ) = γ + 1 - n := by push_cast; ring
    dsimp only at hc ⊢
    norm_num only [Nat.cast_ofNat] at hc
    rw [he] at hc
    exact hc.trans_eq (by ac_rfl)
  refine (hBlocks hφ.measurable W hWφ (by positivity) hw hCut l hgap g h f hg hh hf).trans
    (mul_le_mul_left (add_le_add (le_of_eq ?_) ?_) _)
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
      _ = B * Q * ENNReal.ofReal (b * (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) *
          (((2 : ℝ) ^ j) ^ (-((n + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ)))) := by
        rw [mul_assoc B, mul_assoc Q, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      _ ≤ _ := by gcongr

/-- He, Lemma 2.1, on the actual high physical dyadic blocks and the
separated frequency projections. Physical index `k` in the paper is
the library block `k + 1`. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_high_dyadic_blocks_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (n : ℕ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ C₁ C₂ : ℝ≥0∞, C₁ ≠ ⊤ ∧ C₂ ≠ ⊤ ∧
      ∀ k j : ℕ, ∃ φ : ℝ → ℝ,
        IsSeparatedKineticProfile ρ j
          (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (k + 1) v) φ ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (γ - n) *
              (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-(n : ℝ)))) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (γ + 1 - n) *
              (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 - (n : ℝ))))) *
          (eLpNorm (χ.schwartzBlockOp j g) 1 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  -- The first physical block, a smooth radial profile vanishing near zero.
  let P := χ.blockSchwartz 1
  have hPc : HasCompactSupport (P : Vel 3 → ℂ) := χ.hasCompactSupport_block 1
  have hP₀ : (P : Vel 3 → ℂ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : Vel 3) (show 0 < (1 : ℝ) by norm_num)] with v hv
    have hn : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
    change P v = 0
    rw [show P v = (χ.block 1 v : ℂ) by rfl]
    exact_mod_cast χ.block_succ_eq_zero_of_le (j := 0) (by simpa using hn)
  have hPi (v : Vel 3) : (P v).im = 0 := Complex.ofReal_im _
  have hχlow (i : ℕ) (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) :
      χ.low i (A v) = χ.low i v := by
    unfold Besov.Cutoff.low
    rw [← map_smul A, hχ]
  have hPr (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) : P (A v) = P v := by
    simp only [P, Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.block_succ, hχlow]
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ :=
    h.exists_enorm_signedWeakCollision_separated_high_blocks_le
      hforward hs₀ hs n χ hχ hρ P hPc hP₀ hPi hPr
  refine ⟨C₁, C₂, hC₁, hC₂, fun k j => ?_⟩
  obtain ⟨φ, hφ, hB⟩ := hb ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num)) j
  -- The `(k + 1)`-th block is the first block dilated by `2^k`.
  have he (v : Vel 3) : P (((2 : ℝ) ^ k)⁻¹ • v) = χ.blockSchwartz (k + 1) v := by
    simp only [P, Besov.Cutoff.blockSchwartz_apply, Besov.Cutoff.block_succ, Besov.Cutoff.low,
      pow_zero, inv_one, smul_smul, pow_succ, mul_inv, one_mul]
    rw [mul_comm ((2 : ℝ)⁻¹) ((2 : ℝ) ^ k)⁻¹]
  exact ⟨φ, ⟨hφ.continuous, hφ.integrable, by simpa only [he] using hφ.fourierInv_eq⟩, hB⟩

end KineticTheory.Boltzmann.NonCutoff

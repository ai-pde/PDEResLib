import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedLowBound

/-!
# The singular \(W_1\) bound on Littlewood–Paley blocks

The incoming and low input use the ordinary dyadic blocks. The test uses
the wide separated projection from the frequency decomposition.
-/

open MeasureTheory
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Real separated Littlewood–Paley blocks retain their incoming shell and
low input ball, and their wide test projection is real. -/
theorem separated_schwartz_blocks_im_eq_zero_and_support
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {l j : ℕ} (hj : 1 ≤ j) (g h f : 𝓢(Vel 3, ℂ))
    (hg : ∀ v, (g v).im = 0) (hh : ∀ v, (h v).im = 0) (hf : ∀ v, (f v).im = 0) :
    (∀ v, (χ.schwartzBlockOp j g v).im = 0) ∧ (∀ v, (χ.schwartzBlockOp l h v).im = 0) ∧
      (∀ v, (separatedOutputOp χ j f v).im = 0) ∧
      Function.support (𝓕 (χ.schwartzBlockOp j g : Vel 3 → ℂ)) ⊆ separatedInputShell j ∧
      (∀ ξ, 𝓕 (χ.schwartzBlockOp l h : Vel 3 → ℂ) ξ ≠ 0 → ‖ξ‖ < 2 * (2 : ℝ) ^ l) := by
  -- Realness: the radial symbols are even, hence Hermitian symmetric.
  have heven (ξ : Vel 3) : χ (-ξ) = χ ξ :=
    hχ (LinearIsometryEquiv.neg ℝ : Vel 3 ≃ₗᵢ[ℝ] Vel 3) ξ
  have hlo (k : ℕ) (ξ : Vel 3) : χ.low k (-ξ) = χ.low k ξ := by
    unfold Besov.Cutoff.low
    rw [smul_neg, heven]
  have hblock (k : ℕ) (ξ : Vel 3) : χ.blockSchwartz k (-ξ) = star (χ.blockSchwartz k ξ) := by
    simp only [Besov.Cutoff.blockSchwartz_apply, Complex.star_def, Complex.conj_ofReal]
    congr 1
    cases k with
    | zero => exact hlo 0 ξ
    | succ k => simp only [Besov.Cutoff.block_succ, hlo]
  let m : 𝓢(Vel 3, ℂ) := χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4)
  have hm (ξ : Vel 3) : m (-ξ) = star (m ξ) := by
    simp only [m, sub_apply, Besov.Cutoff.lowSchwartz_apply, hlo, map_sub,
      Complex.star_def, Complex.conj_ofReal]
  have hGr := PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj
    (χ.blockSchwartz j).hasTemperateGrowth (hblock j) g hg
  have hHr := PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj
    (χ.blockSchwartz l).hasTemperateGrowth (hblock l) h hh
  have hTr := PDEResLib.im_fourierMultiplierCLM_eq_zero_of_conj m.hasTemperateGrowth hm f hf
  -- Supports: `𝓕 (Δ_k u) = θ_k 𝓕 u` vanishes off the support of the block symbol `θ_k`.
  have hblock_ne (k : ℕ) (u : 𝓢(Vel 3, ℂ)) (ξ : Vel 3)
      (hn : 𝓕 (χ.schwartzBlockOp k u : Vel 3 → ℂ) ξ ≠ 0) : χ.block k ξ ≠ 0 := by
    rw [Besov.Cutoff.fourier_schwartzBlockOp_apply] at hn
    exact_mod_cast left_ne_zero_of_mul hn
  refine ⟨hGr, hHr, hTr, fun ξ hn => ?_, fun ξ hn => ?_⟩
  · have hb := hblock_ne j g ξ hn
    have hl := χ.lt_norm_of_block_ne_zero hj hb
    have hu := χ.norm_lt_of_block_ne_zero hb
    have he : (2 : ℝ) ^ j / 2 = (2 : ℝ) ^ (j - 1) := by
      rw [show j = (j - 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
      congr
      omega
    rw [pow_succ] at hu
    exact ⟨he ▸ hl.le, by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]⟩
  · simpa only [pow_succ, mul_comm] using χ.norm_lt_of_block_ne_zero (hblock_ne l h ξ hn)

/-- He, Lemma 2.1(4) on the separated Littlewood–Paley blocks `Δ_j g`, `Δ_l h` (`l + 5 ≤ j`) and
the wide output projection of `f`, with an explicitly assigned annular decay rate `r`. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_low_blocks_le_of_rate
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
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-r)) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(3 + γ)))) *
          (eLpNorm (χ.schwartzBlockOp j g) 2 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hB⟩ :=
    h.exists_enorm_signedWeakCollision_separated_low_le_of_rate hforward hs₀ hs hγ hγs hr χ hχ hρ
  refine ⟨C₁, C₂, hC₁, hC₂, fun j => ?_⟩
  obtain ⟨φ, hφ, hBound⟩ := hB j
  refine ⟨φ, hφ, ?_⟩
  intro l hgap g h f hg hh hf
  obtain ⟨hGr, hHr, hTr, hGs, hHs⟩ :=
    separated_schwartz_blocks_im_eq_zero_and_support χ hχ (show 1 ≤ j by omega) g h f hg hh hf
  let G := χ.schwartzBlockOp j g
  let gᵣ := G.postcompCLM Complex.reCLM
  have hGe : (fun v => ((gᵣ v : ℝ) : ℂ)) = (G : Vel 3 → ℂ) :=
    funext (PDEResLib.ofReal_postcompCLM_re_apply hGr)
  have hgs : Function.support (𝓕 (fun v => ((gᵣ v : ℝ) : ℂ))) ⊆ separatedInputShell j := by
    rw [hGe]
    exact hGs
  have hb := hBound l gᵣ.continuous.measurable gᵣ.integrable hgs _ _ hHr hTr hHs
  rwa [PDEResLib.eLpNorm_postcompCLM_re_eq hGr] at hb

/-- He, Lemma 2.1(4), on the actual separated Littlewood–Paley blocks,
with the wide output projection and independently localized kinetic factor. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_low_blocks_le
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
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          (C₁ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-(1 / 2 + η))) +
            C₂ * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(3 + γ)))) *
          (eLpNorm (χ.schwartzBlockOp j g) 2 volume * eLpNorm (χ.schwartzBlockOp l h) 2 volume *
            eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  let η := r - 1 / 2
  have hη : 0 < η := by
    dsimp [η, r]
    exact sub_pos.mpr (lt_min (by linarith) (by norm_num))
  have hr : 1 / 2 + η ≤ min (γ + 2 * s + 3 / 2) (3 / 4) := by
    dsimp only [η]
    linarith [show r = min (γ + 2 * s + 3 / 2) (3 / 4) from rfl]
  exact ⟨η, hη, h.exists_enorm_signedWeakCollision_separated_low_blocks_le_of_rate
    hforward hs₀ hs (by linarith) (by linarith) hr χ hχ hρ⟩

/-- He, Lemma 2.1(3). Bernstein on the incoming block converts the singular
bound to an `L^(3/2)` estimate while retaining positive dyadic decay. -/
theorem HasAngularTailBound.exists_enorm_signedWeakCollision_separated_low_blocks_le_three_halves
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s) (hγ : -(5 / 2) < γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j : ℕ, ∃ φ : ℝ → ℝ,
        IsSeparatedKineticProfile ρ j
          (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v) φ ∧
        ∀ l : ℕ, l + 5 ≤ j → ∀ g h f : 𝓢(Vel 3, ℂ),
        (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
        ‖signedWeakCollision K φ (fun v => (χ.schwartzBlockOp j g v).re)
            (fun v => (χ.schwartzBlockOp l h v).re) (separatedOutputOp χ j f)‖ₑ ≤
          B * ENNReal.ofReal (((2 : ℝ) ^ l) ^ (2 * s) * ((2 : ℝ) ^ j) ^ (-η)) *
            (eLpNorm (χ.schwartzBlockOp j g) (3 / 2) volume *
              eLpNorm (χ.schwartzBlockOp l h) 2 volume *
              eLpNorm (separatedOutputOp χ j f) 2 volume) := by
  obtain ⟨η, hη, C₁, C₂, hC₁, hC₂, hB⟩ :=
    h.exists_enorm_signedWeakCollision_separated_low_blocks_le hforward hs₀ hs hγs χ hχ hρ
  let b := max (3 / 2 - 2 * s) 0
  let δ := min η (γ + 5 / 2 - b)
  have hδ : 0 < δ := by
    apply lt_min hη
    dsimp [b]
    rw [sub_pos, max_lt_iff]
    constructor <;> linarith
  let D := ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) * χ.lowConst
    (1 + (2 : ℝ≥0∞)⁻¹ - ((3 / 2 : ℝ≥0∞))⁻¹)⁻¹
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (χ.lowConst_ne_top _)
  refine ⟨δ, hδ, (C₁ + C₂) * D, ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩)
    hD, fun j => ?_⟩
  obtain ⟨φ, hφ, hBound⟩ := hB j
  refine ⟨φ, hφ, ?_⟩
  intro l hgap g h f hg hh hf
  set G := χ.schwartzBlockOp j g
  set L := (2 : ℝ) ^ l
  set N := (2 : ℝ) ^ j
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hLN : L ≤ N := pow_le_pow_right₀ (by norm_num) (by omega)
  have hN : 1 ≤ N := hL.trans hLN
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  letI : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) := ⟨by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).2
    norm_num⟩
  have hBern := χ.eLpNorm_schwartzBlockOp_le_of_le
    (show (3 / 2 : ℝ≥0∞) ≤ 2 by
      apply ENNReal.div_le_of_le_mul
      norm_num) j g
  have hE : (Module.finrank ℝ (Vel 3) : ℝ) *
      ((((3 / 2 : ℝ≥0∞))⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal) = 1 / 2 := by
    norm_num [finrank_euclideanSpace_fin, ENNReal.toReal_inv]
  rw [hE, pow_succ, Real.mul_rpow (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity)] at hBern
  have hG : eLpNorm G 2 volume ≤ ENNReal.ofReal (N ^ (1 / 2 : ℝ)) *
      (D * eLpNorm G (3 / 2) volume) :=
    hBern.trans_eq (by dsimp only [D, N]; ac_rfl)
  have h₁ : (L ^ (2 * s) * N ^ (-(1 / 2 + η))) * N ^ (1 / 2 : ℝ) ≤
      L ^ (2 * s) * N ^ (-δ) := by
    rw [mul_assoc, ← Real.rpow_add hN₀, show -(1 / 2 + η) + 1 / 2 = -η by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) (by positivity)
  have h₂ : (L ^ (3 / 2 : ℝ) * N ^ (-(3 + γ))) * N ^ (1 / 2 : ℝ) ≤
      L ^ (2 * s) * N ^ (-δ) := by
    have hb : L ^ (3 / 2 - 2 * s) ≤ N ^ b :=
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)).trans
        (Real.rpow_le_rpow hL₀.le hLN (le_max_right _ _))
    rw [mul_assoc, ← Real.rpow_add hN₀, show -(3 + γ) + 1 / 2 = -(γ + 5 / 2) by ring,
      show (3 / 2 : ℝ) = 2 * s + (3 / 2 - 2 * s) by ring, Real.rpow_add hL₀, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity))
      (by positivity)).trans ?_
    rw [← Real.rpow_add hN₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right η (γ + 5 / 2 - b)]))
      (by positivity)
  have hcoeff :
      (C₁ * ENNReal.ofReal (L ^ (2 * s) * N ^ (-(1 / 2 + η))) +
        C₂ * ENNReal.ofReal (L ^ (3 / 2 : ℝ) * N ^ (-(3 + γ)))) *
        ENNReal.ofReal (N ^ (1 / 2 : ℝ)) ≤
      (C₁ + C₂) * ENNReal.ofReal (L ^ (2 * s) * N ^ (-δ)) := by
    rw [add_mul, add_mul, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₁) _)
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₂) _)
  refine (hBound l hgap g h f hg hh hf).trans ?_
  refine (mul_le_mul_right (mul_le_mul' (mul_le_mul' hG (le_refl _)) (le_refl _)) _).trans ?_
  rw [show ∀ (a c d x y z : ℝ≥0∞), a * (c * (d * x) * y * z) =
    (a * c) * (d * (x * y * z)) by intros; ac_rfl]
  exact (mul_le_mul_left hcoeff _).trans_eq (by ac_rfl)

end KineticTheory.Boltzmann.NonCutoff

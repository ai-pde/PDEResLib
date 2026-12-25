import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedHighBlocks
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedBlocks.SeparatedMaxwellBlocks
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputBoundedBlocks
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.SeparatedFrequencySum

/-!
# Regular kinetic blocks in the two separated frequency sectors
-/

open MeasureTheory Besov.Cutoff
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- Absolute frequency summation for the separated-input high physical kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_separated_high_collision_sq_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1)
    (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℕ → ℝ → ℝ,
      (∀ t j, Continuous (φ t j) ∧ Integrable (fun z : Vel 3 => (φ t j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ t j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (t + 1) v))) z) ∧
      ∀ (t : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := χ.schwartzBlockOp l h
        let T := separatedOutputOp χ j f
        ‖signedWeakCollision K (φ t j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * (weight (γ + 2 * s) t * eLpNorm g 1 volume) ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 + |b|)
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_separated_high_dyadic_blocks_le hf hs₀ hs n χ hχ hρ
  have hB' : C₁ + C₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩
  choose φ hφ hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ a b 1 zero_lt_one
  have hfin : ((C₁ + C₂) * χ.blockConst) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB' χ.blockConst_ne_top)
  refine ⟨D * ((C₁ + C₂) * χ.blockConst) ^ 2, ENNReal.mul_ne_top hD hfin,
    φ, fun t j =>
      ⟨(hφ t j).continuous, (hφ t j).integrable, (hφ t j).fourierInv_eq⟩, ?_⟩
  intro t g h f hg hh hreal
  let Z (l k : ℕ) : ℂ := if 5 ≤ k then
    let j := l + k
    let G := χ.schwartzBlockOp j g
    let H := χ.schwartzBlockOp l h
    let T := separatedOutputOp χ j f
    signedWeakCollision K (φ t j) (fun v => (G v).re) (fun v => (H v).re) T
    else 0
  have hsum' := hsum h f Z
    ((C₁ + C₂) * (χ.blockConst * (weight (γ + 2 * s) t * eLpNorm g 1 volume))) ?_
  · simp only [Z, apply_ite (fun z : ℂ => ‖z‖ₑ), enorm_zero] at hsum'
    refine hsum'.trans_eq ?_
    simp only [mul_pow]
    ring
  · intro k l j U V
    unfold Z
    split_ifs with hk
    swap
    · simp
    have he := hBnd t j l (by dsimp [j]; omega) g h f hg hh hreal
    let L := (2 : ℝ) ^ l
    let N := (2 : ℝ) ^ j
    have hL : 1 ≤ L := one_le_pow₀ one_le_two
    have hLN : L ≤ N := pow_le_pow_right₀ one_le_two (by dsimp [j]; omega)
    let R := (2 : ℝ) ^ t
    have hR : 1 ≤ R := one_le_pow₀ one_le_two
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hr₁ : L ^ (2 * s) * N ^ (-(n : ℝ)) ≤ L ^ a * N ^ b * (L / N) ^ (1 : ℝ) :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le b]) (by linarith [abs_nonneg b])
    have hk₁ : R ^ (γ - n) ≤ R ^ (γ + 2 * s) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    let Q := R ^ (γ + 2 * s) * (L ^ a * N ^ b * (L / N) ^ (1 : ℝ))
    have h₁ : R ^ (γ - n) * (L ^ (2 * s) * N ^ (-(n : ℝ))) ≤ Q :=
      mul_le_mul hk₁ hr₁ (by positivity) (by positivity)
    have hr₂ : L ^ (3 / 2 : ℝ) * N ^ (1 - (n : ℝ)) ≤
        L ^ a * N ^ b * (L / N) ^ (1 : ℝ) := by
      rw [show 1 - (n : ℝ) = -((n : ℝ) - 1) by ring]
      exact rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le b]) (by linarith [abs_nonneg b])
    have hk₂ : R ^ (γ + 1 - n) ≤ R ^ (γ + 2 * s) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith [abs_nonneg b])
    have h₂ : R ^ (γ + 1 - n) * (L ^ (3 / 2 : ℝ) * N ^ (1 - (n : ℝ))) ≤ Q :=
      mul_le_mul hk₂ hr₂ (by positivity) (by positivity)
    have hmajor := add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₁) C₁)
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₂) C₂)
    rw [← add_mul] at hmajor
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    dsimp only [Q]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ (γ + 2 * s)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a * N ^ b),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a)]
    dsimp only [R, L, N, j]
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc, hsc]
    dsimp only [U, V, j]
    ring

/-- Absolute frequency summation for the small-output high physical kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_small_output_high_collision_sq_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1)
    (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℕ → ℝ → ℝ,
      (∀ t j, Continuous (φ t j) ∧ Integrable (fun z : Vel 3 => (φ t j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ t j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.blockSchwartz (t + 1) v))) z) ∧
      ∀ (t : ℕ) (g h f : 𝓢(Vel 3, ℂ)), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        ‖signedWeakCollision K (φ t j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * (weight (γ + 2 * s) t * eLpNorm g 1 volume) ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 + |a|)
  obtain ⟨B, hB, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_high_blocks_le hf hs₀ hs n χ hχ hρ
  have hB' : B ≠ ⊤ := hB
  choose φ hc hi hrep hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ b a 1 zero_lt_one
  have hfin : ((B) * χ.blockConst) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB' χ.blockConst_ne_top)
  refine ⟨D * ((B) * χ.blockConst) ^ 2, ENNReal.mul_ne_top hD hfin,
    φ, fun t j => ⟨hc t j, hi t j, hrep t j⟩, ?_⟩
  intro t g h f hg hh hreal
  let Z (l k : ℕ) : ℂ := if 5 ≤ k then
    let j := l + k
    let G := χ.schwartzBlockOp j g
    let H := separatedOutputOp χ j h
    let T := χ.schwartzBlockOp l f
    signedWeakCollision K (φ t j) (fun v => (G v).re) (fun v => (H v).re) T
    else 0
  have hsum' := hsum f h Z ((B) * (χ.blockConst * (weight (γ + 2 * s) t * eLpNorm g 1 volume))) ?_
  · simp only [Z, apply_ite (fun z : ℂ => ‖z‖ₑ), enorm_zero] at hsum'
    refine hsum'.trans_eq ?_
    simp only [mul_pow]
    ring
  · intro k l j U V
    unfold Z
    split_ifs with hk
    swap
    · simp
    have he := hBnd t j l (by dsimp [j]; omega) g h f hg hh hreal
    dsimp only at he
    let L := (2 : ℝ) ^ l
    let N := (2 : ℝ) ^ j
    have hL : 1 ≤ L := one_le_pow₀ one_le_two
    have hLN : L ≤ N := pow_le_pow_right₀ one_le_two (by dsimp [j]; omega)
    let R := (2 : ℝ) ^ t
    have hR : 1 ≤ R := one_le_pow₀ one_le_two
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hr₁ : L ^ (2 * s) * N ^ (-(n : ℝ)) ≤ L ^ b * N ^ a * (L / N) ^ (1 : ℝ) :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le a]) (by linarith)
    have hk₁ : R ^ (γ - n) ≤ R ^ (γ + 2 * s) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    let Q := R ^ (γ + 2 * s) * (L ^ b * N ^ a * (L / N) ^ (1 : ℝ))
    have h₁ : R ^ (γ - n) * (L ^ (2 * s) * N ^ (-(n : ℝ))) ≤ Q :=
      mul_le_mul hk₁ hr₁ (by positivity) (by positivity)
    have hmajor := mul_le_mul_right (ENNReal.ofReal_le_ofReal h₁) B
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    dsimp only [Q]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ (γ + 2 * s)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b * N ^ a),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b)]
    dsimp only [R, L, N, j]
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc, hsc]
    dsimp only [U, V, j]
    ring

/-- Absolute frequency summation for the separated-input Maxwellian low kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_separated_maxwell_collision_sq_le
    {K : CollisionKernel 3} {s a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1)
    (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (χ.lowSchwartz 0 : Vel 3 → ℂ))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := χ.schwartzBlockOp l h
        let T := separatedOutputOp χ j f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 1 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 + |b|)
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_separated_maxwell_blocks_le hf hs₀ hs n χ hχ hρ
  have hB' : C₁ + C₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩
  choose φ hφ hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ a b 1 zero_lt_one
  have hfin : ((C₁ + C₂) * χ.blockConst) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB' χ.blockConst_ne_top)
  refine ⟨D * ((C₁ + C₂) * χ.blockConst) ^ 2, ENNReal.mul_ne_top hD hfin,
    φ, fun j =>
      ⟨(hφ j).continuous, (hφ j).integrable, (hφ j).fourierInv_eq⟩, ?_⟩
  intro g h f hg hh hreal
  let Z (l k : ℕ) : ℂ := if 5 ≤ k then
    let j := l + k
    let G := χ.schwartzBlockOp j g
    let H := χ.schwartzBlockOp l h
    let T := separatedOutputOp χ j f
    signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T
    else 0
  have hsum' := hsum h f Z ((C₁ + C₂) * (χ.blockConst * eLpNorm g 1 volume)) ?_
  · simp only [Z, apply_ite (fun z : ℂ => ‖z‖ₑ), enorm_zero] at hsum'
    refine hsum'.trans_eq ?_
    simp only [mul_pow]
    ring
  · intro k l j U V
    unfold Z
    split_ifs with hk
    swap
    · simp
    have he := hBnd j l (by dsimp [j]; omega) g h f hg hh hreal
    let L := (2 : ℝ) ^ l
    let N := (2 : ℝ) ^ j
    have hL : 1 ≤ L := one_le_pow₀ one_le_two
    have hLN : L ≤ N := pow_le_pow_right₀ one_le_two (by dsimp [j]; omega)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hr₁ : L ^ (2 * s) * N ^ (-(n : ℝ)) ≤ L ^ a * N ^ b * (L / N) ^ (1 : ℝ) :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le b]) (by linarith [abs_nonneg b])
    have hr₂ : L ^ (3 / 2 : ℝ) * N ^ (1 - (n : ℝ)) ≤
        L ^ a * N ^ b * (L / N) ^ (1 : ℝ) := by
      rw [show 1 - (n : ℝ) = -((n : ℝ) - 1) by ring]
      exact rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le b]) (by linarith [abs_nonneg b])
    have hmajor := add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₁) C₁)
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₂) C₂)
    rw [← add_mul] at hmajor
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a * N ^ b),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a)]
    dsimp only [L, N, j]
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc]
    dsimp only [U, V, j]
    ring

/-- Absolute frequency summation for the small-output Maxwellian low kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_small_output_maxwell_collision_sq_le
    {K : CollisionKernel 3} {s a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1)
    (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (χ.lowSchwartz 0 : Vel 3 → ℂ))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 1 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 + |a|)
  obtain ⟨B, hB, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_maxwell_blocks_le hf hs₀ hs n χ hχ hρ
  have hB' : B ≠ ⊤ := hB
  choose φ hc hi hrep hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ b a 1 zero_lt_one
  have hfin : ((B) * χ.blockConst) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hB' χ.blockConst_ne_top)
  refine ⟨D * ((B) * χ.blockConst) ^ 2, ENNReal.mul_ne_top hD hfin,
    φ, fun j => ⟨hc j, hi j, hrep j⟩, ?_⟩
  intro g h f hg hh hreal
  let Z (l k : ℕ) : ℂ := if 5 ≤ k then
    let j := l + k
    let G := χ.schwartzBlockOp j g
    let H := separatedOutputOp χ j h
    let T := χ.schwartzBlockOp l f
    signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T
    else 0
  have hsum' := hsum f h Z ((B) * (χ.blockConst * eLpNorm g 1 volume)) ?_
  · simp only [Z, apply_ite (fun z : ℂ => ‖z‖ₑ), enorm_zero] at hsum'
    refine hsum'.trans_eq ?_
    simp only [mul_pow]
    ring
  · intro k l j U V
    unfold Z
    split_ifs with hk
    swap
    · simp
    have he := hBnd j l (by dsimp [j]; omega) g h f hg hh hreal
    dsimp only at he
    let L := (2 : ℝ) ^ l
    let N := (2 : ℝ) ^ j
    have hL : 1 ≤ L := one_le_pow₀ one_le_two
    have hLN : L ≤ N := pow_le_pow_right₀ one_le_two (by dsimp [j]; omega)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hr₁ : L ^ (2 * s) * N ^ (-(n : ℝ)) ≤ L ^ b * N ^ a * (L / N) ^ (1 : ℝ) :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by linarith [neg_abs_le a]) (by linarith)
    have hmajor := mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₁) B
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b * N ^ a),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b)]
    dsimp only [L, N, j]
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc]
    dsimp only [U, V, j]
    ring

end KineticTheory.Boltzmann.NonCutoff

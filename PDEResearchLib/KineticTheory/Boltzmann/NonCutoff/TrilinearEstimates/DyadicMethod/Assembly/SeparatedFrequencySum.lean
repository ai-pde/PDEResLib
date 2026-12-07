import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputLowBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.FrequencyRates
import PDEResearchLib.Toolkit.FunctionSpaces.Besov.Space.SchwartzFrequencyNorm

/-!
# Frequency-gap summation for the separated interactions

The Sobolev square profiles and the geometric gap bound give an absolutely
summable series, including the two endpoint allocations of derivatives.
-/

open MeasureTheory Besov.Cutoff
open scoped ENNReal FourierTransform NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- If `∀ k l, ‖V l k‖ₑ ≤ D * q ^ k * (X l * Y (l + k))`, then `(∑' k, ∑' l, ‖V l k‖ₑ) ^ 2` is
bounded above by `(D * (1 - q)⁻¹) ^ 2 * ((∑' l, X l ^ 2) * ∑' j, Y j ^ 2)`. -/
private theorem tsum_shifted_enorm_sq_le (V : ℕ → ℕ → ℂ) (X Y : ℕ → ℝ≥0∞)
    (D q : ℝ≥0∞)
    (hV : ∀ k l, ‖V l k‖ₑ ≤ D * q ^ k * (X l * Y (l + k))) :
    (∑' k, ∑' l, ‖V l k‖ₑ) ^ 2 ≤
      (D * (1 - q)⁻¹) ^ 2 * ((∑' l, X l ^ 2) * ∑' j, Y j ^ 2) := by
  calc
    _ ≤ (∑' k, ∑' l, D * q ^ k * (X l * Y (l + k))) ^ 2 :=
      ENNReal.pow_le_pow_left (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hV k))
    _ = D ^ 2 * (∑' k, q ^ k * ∑' l, X l * Y (l + k)) ^ 2 := by
      simp_rw [ENNReal.tsum_mul_left, mul_assoc]
      rw [ENNReal.tsum_mul_left, mul_pow]
    _ ≤ _ := by
      rw [mul_pow, ← ENNReal.tsum_geometric]
      exact (mul_le_mul_right (ENNReal.tsum_weighted_shift_mul_sq_le X Y
        (fun k => q ^ k)) (D ^ 2)).trans_eq (by ac_rfl)

/-- A pointwise geometric gap bound with one low and one wide frequency
projection sums to the corresponding pair of unweighted Sobolev norms. -/
theorem exists_tsum_enorm_low_wide_collision_sq_le
    (χ : Besov.Cutoff (Vel 3)) (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (u v : 𝓢(Vel 3, ℂ)) (Z : ℕ → ℕ → ℂ) (D : ℝ≥0∞),
      (∀ k l,
        let j := l + k
        let U := χ.schwartzBlockOp l u
        let V := separatedOutputOp χ j v
        ‖Z l k‖ₑ ≤ D * ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ k) *
          ((weight a l * eLpNorm U 2 volume) * (weight b j * eLpNorm V 2 volume))) →
      (∑' k, ∑' l, ‖Z l k‖ₑ) ^ 2 ≤ C * D ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz u :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz v :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨A, hA, hAb⟩ := χ.exists_tsum_weight_mul_eLpNorm_fourierBlock_sq_le a
  obtain ⟨B, hB, hBb⟩ := χ.exists_tsum_weight_mul_eLpNorm_fourierLow_sub_sq_le b 4 2
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-δ))
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ))
  have hfin : (1 - q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  refine ⟨(1 - q)⁻¹ ^ 2 * A ^ 2 * B, by finiteness, ?_⟩
  intro u v Z D hZ
  let X (l : ℕ) := weight a l * eLpNorm (χ.schwartzBlockOp l u) 2 volume
  let Y (j : ℕ) := weight b j * eLpNorm (separatedOutputOp χ j v) 2 volume
  have hY : ∑' j, Y j ^ 2 ≤ B * ‖(PDEResLib.BesselPotentialSpace.ofSchwartz v :
      PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2 := by
    simpa only [Y, separatedOutputOp] using hBb v
  have hb (k l : ℕ) : ‖Z l k‖ₑ ≤ D * q ^ k * (X l * Y (l + k)) := by
    have hh := hZ k l
    dsimp only at hh
    simpa only [X, Y, q, ENNReal.ofReal_pow (by positivity : 0 ≤ (2 : ℝ) ^ (-δ))] using hh
  refine (tsum_shifted_enorm_sq_le Z X Y D q hb).trans ?_
  refine (mul_le_mul_right (mul_le_mul' (hAb u) hY) _).trans_eq ?_
  simp only [mul_pow]
  ring

/-- Summation of the separated-input estimate for the locally singular kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_separated_low_collision_sq_le_of_rate
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hr : r ≤ min (γ + 2 * s + 3 / 2) (3 / 4)) (hr₀ : 0 < r)
    (hb : 0 ≤ b) (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := χ.schwartzBlockOp l h
        let T := separatedOutputOp χ j f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 2 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_separated_low_blocks_le_of_rate hf hs₀ hs hγ hγs hr χ hχ hρ
  let δ := min r (γ + 3)
  have hδ : 0 < δ := lt_min hr₀ (by linarith)
  have hB' : C₁ + C₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩
  choose φ hφ hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ a b δ hδ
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
  have hsum' := hsum h f Z ((C₁ + C₂) * (χ.blockConst * eLpNorm g 2 volume)) ?_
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
    have hr₁ : L ^ (2 * s) * N ^ (-r) ≤ L ^ a * N ^ b * (L / N) ^ δ :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        ((min_le_left _ _).trans (le_add_of_nonneg_right hb)) (by linarith)
    have hr₂ : L ^ (3 / 2 : ℝ) * N ^ (-(3 + γ)) ≤ L ^ a * N ^ b * (L / N) ^ δ :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        ((min_le_right _ _).trans (by linarith)) (by linarith)
    have hmajor := add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₁) C₁)
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₂) C₂)
    rw [← add_mul] at hmajor
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a * N ^ b),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ a)]
    dsimp only [L, N, j] at *
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc]
    dsimp only [U, V, δ, j]
    ring

/-- Absolute frequency summation for the separated-input singular low kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_separated_low_collision_sq_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s)
    (hb : 0 ≤ b) (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := χ.schwartzBlockOp l h
        let T := separatedOutputOp χ j f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 2 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  exact h.exists_tsum_enorm_separated_low_collision_sq_le_of_rate hf hs₀ hs (by linarith)
    (by linarith) le_rfl hr hb hab χ hχ hρ

/-- Summation of the small-output estimate when annular decay absorbs the input order. -/
theorem HasAngularTailBound.exists_tsum_enorm_small_output_low_collision_sq_le_of_rate
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ) (hγs : -(3 / 2 : ℝ) < γ + 2 * s)
    {r : ℝ} (hrb : r ≤ γ + 2 * s + 3 / 2) (hr : r < 1)
    (hra : 0 < r + a) (horder : 2 * s - r ≤ a + b) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 2 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  obtain ⟨B, hB, hbound⟩ :=
    h.exists_enorm_signedWeakCollision_small_output_low_blocks_le_of_rate
      hf hs₀ hs hγ hγs hrb hr χ hχ hρ
  let δ := r + a
  have hδ : 0 < δ := hra
  have hB' : B ≠ ⊤ := hB
  choose φ hc hi hrep hBnd using hbound
  obtain ⟨D, hD, hsum⟩ := exists_tsum_enorm_low_wide_collision_sq_le χ b a δ hδ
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
  have hsum' := hsum f h Z ((B) * (χ.blockConst * eLpNorm g 2 volume)) ?_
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
    have hr₁ : L ^ (2 * s) * N ^ (-r) ≤
        L ^ b * N ^ a * (L / N) ^ δ :=
      rpow_mul_rpow_neg_le_sobolev_weights_mul_gap hL hLN
        (by dsimp [δ]; linarith) (by simpa only [add_comm b a] using horder)
    have hmajor := mul_le_mul_right (ENNReal.ofReal_le_ofReal hr₁) B
    refine he.trans ((mul_le_mul' hmajor (mul_le_mul' (mul_le_mul'
      (χ.eLpNorm_schwartz_fourierBlock_le j g) le_rfl) le_rfl)).trans_eq ?_)
    have hsc (c : ℝ) (i : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ i) ^ c) = weight c i := by
      rw [weight, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b * N ^ a),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ b)]
    dsimp only [L, N, j] at *
    rw [dyadic_ratio_rpow_eq_pow_gap, hsc, hsc]
    dsimp only [U, V, δ, j]
    ring

/-- Absolute frequency summation for the small-output singular low kinetic block. -/
theorem HasAngularTailBound.exists_tsum_enorm_small_output_low_collision_sq_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγs : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hab : a + b = 2 * s) (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∃ φ : ℕ → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ Integrable (fun z : Vel 3 => (φ j ‖z‖ : ℂ)) ∧
        ∀ z : Vel 3, (φ j ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ j
          (𝓕 (fun v : Vel 3 => ((‖v‖ ^ γ : ℝ) : ℂ) * χ.lowSchwartz 0 v))) z) ∧
      ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) →
      (∀ v, (f v).im = 0) →
      (∑' k, ∑' l, if 5 ≤ k then
        let j := l + k
        let G := χ.schwartzBlockOp j g
        let H := separatedOutputOp χ j h
        let T := χ.schwartzBlockOp l f
        ‖signedWeakCollision K (φ j) (fun v => (G v).re) (fun v => (H v).re) T‖ₑ
        else 0) ^ 2 ≤
      A * eLpNorm g 2 volume ^ 2 *
        (‖(PDEResLib.BesselPotentialSpace.ofSchwartz h :
          PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ ^ 2 *
          ‖(PDEResLib.BesselPotentialSpace.ofSchwartz f :
            PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ ^ 2) := by
  let r := min (γ + 2 * s + 3 / 2) (3 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  exact h.exists_tsum_enorm_small_output_low_collision_sq_le_of_rate (r := r) hf hs₀ hs
    (by linarith)
    (by linarith) (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num))
    (by linarith) (by linarith) χ hχ hρ

end KineticTheory.Boltzmann.NonCutoff

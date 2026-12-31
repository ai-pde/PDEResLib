import PDEResLib.KineticTheory.Boltzmann.NonCutoff.BobylevFormula.FrequencyLocalization
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.VelocityLocalization

/-!
# Four frequency interactions of the weak collision form

The block indices are those of `Besov.Cutoff`, with zero the inhomogeneous low
block. A gap of five separates the input frequencies. The near-output sector
of comparable inputs uses a window of radius ten. The kinetic multiplier in
the separated first-input and small-output terms is the independent annular
cutoff justified in `FrequencyLocalization.lean`.
-/

open ComplexConjugate Filter MeasureTheory Metric Set
open scoped FourierTransform RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Index of `W₁`, `W₂`, `W₃`, or `W₄` in (2.3), respectively. An output
index above the comparable window is assigned to `W₃` and has zero density. -/
def frequencyInteraction (p l m : ℕ) : Fin 4 :=
  if l + 5 ≤ p then 0 else if p + 5 ≤ l then 1 else if p ≤ m + 10 then 2 else 3

/-- The wide output-frequency multiplier for separated inputs. -/
def separatedOutputCutoff (χ : Besov.Cutoff (Vel d)) (p : ℕ) (ξ : Vel d) : ℝ :=
  χ.low (p + 2) ξ - χ.low (p - 4) ξ

/-- If `a + 5 ≤ b`, then `(2 : ℝ) ^ (a + 1)` is bounded above by `(2 : ℝ) ^ b / 16`. -/
private theorem pow_lt_or_le_of_gap {a b : ℕ} (hab : a + 5 ≤ b) :
    (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b / 16 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16), show (16 : ℝ) = 2 ^ 4 by norm_num,
    ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- If `1 ≤ p` and `χ.block p z ≠ 0`, then `(2 : ℝ) ^ p / 2` is bounded above by the norm of `z`.
-/
private theorem half_pow_le_norm_of_block {χ : Besov.Cutoff (Vel d)} {p : ℕ}
    (hp : 1 ≤ p) {z : Vel d} (hz : χ.block p z ≠ 0) :
    (2 : ℝ) ^ p / 2 ≤ ‖z‖ := by
  have h := (χ.lt_norm_of_block_ne_zero hp hz).le
  have he : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  linarith

/-- Separated input blocks allow an annular projection on the output. -/
theorem separatedOutputCutoff_eq_one (χ : Besov.Cutoff (Vel d)) {p l : ℕ}
    (hgap : l + 5 ≤ p) {η τ : Vel d} (hη : χ.block p η ≠ 0) (hτ : χ.block l τ ≠ 0) :
    separatedOutputCutoff χ p (η + τ) = 1 := by
  have hp : 5 ≤ p := by omega
  have hlower := half_pow_le_norm_of_block (show 1 ≤ p by omega) hη
  have hupper := (χ.norm_lt_of_block_ne_zero hη).le
  rw [pow_succ] at hupper
  have hsmall := (χ.norm_lt_of_block_ne_zero hτ).le.trans (pow_lt_or_le_of_gap hgap)
  have hlow : ‖η‖ ≤ ‖η + τ‖ + ‖τ‖ := by
    simpa using norm_sub_le (η + τ) τ
  have hhi := norm_add_le η τ
  have he : (2 : ℝ) ^ (p - 4 + 1) * 8 = (2 : ℝ) ^ p := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add, show p - 4 + 1 + 3 = p by omega]
  unfold separatedOutputCutoff
  rw [χ.low_eq_zero (N := p - 4) (by linarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) p])]
  rw [χ.low_eq_one (N := p + 2) (by
    rw [pow_add]
    norm_num
    linarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) p]), sub_zero]

/-- Above the comparable-output window the product of all three blocks vanishes. -/
theorem output_block_eq_zero_of_above_comparable (χ : Besov.Cutoff (Vel d)) {p l m : ℕ}
    (hgap : l < p + 5) (hm : p + 10 < m) {η τ : Vel d}
    (hη : χ.block p η ≠ 0) (hτ : χ.block l τ ≠ 0) :
    χ.block m (η + τ) = 0 := by
  have hη' := (χ.norm_lt_of_block_ne_zero hη).le
  rw [pow_succ] at hη'
  have hτ' := (χ.norm_lt_of_block_ne_zero hτ).le.trans
    (show (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ (p + 5) from
      pow_le_pow_right₀ one_le_two (by omega))
  rw [pow_add (2 : ℝ) p 5] at hτ'
  norm_num at hτ'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  apply χ.block_succ_eq_zero_of_le
  refine (norm_add_le η τ).trans ((show ‖η‖ + ‖τ‖ ≤ (2 : ℝ) ^ (p + 6) by
    rw [pow_add]
    norm_num
    linarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) p]).trans
      (pow_le_pow_right₀ one_le_two (by omega)))

/-- Product-space density of the Fourier expression in (2.2). The coordinates
are output frequency, angular direction, and incoming frequency. -/
def fourierCollisionDensity (K : CollisionKernel d) (F G H T : Vel d → ℂ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) : ℂ :=
  let ξ := x.1
  let σ := x.2.1
  let η := x.2.2
  conj (T ξ) * (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) •
    ((F (η - postVelStar ξ 0 σ) - F η) * G η * H (ξ - η)))

/-- Real Fourier multipliers on the inputs and test act by a scalar product
on the Fourier collision density. -/
theorem fourierCollisionDensity_mul_real_symbols (K : CollisionKernel d)
    (F G H T : Vel d → ℂ) (a b c : Vel d → ℝ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    fourierCollisionDensity K F (fun v ↦ (a v : ℂ) * G v) (fun v ↦ (b v : ℂ) * H v)
      (fun v ↦ (c v : ℂ) * T v) x =
        (a x.2.2 * b (x.1 - x.2.2) * c x.1) • fourierCollisionDensity K F G H T x := by
  simp only [fourierCollisionDensity, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

/-- The common radial multiplier on the kinetic symbol in `W₁` and `W₄`. -/
def separatedKineticSymbol (ρ : ℝ → ℝ) (p : ℕ) (F : Vel d → ℂ) (z : Vel d) : ℂ :=
  (AnnularCutoff.cutoff ρ (1 / 16) (((2 : ℝ) ^ p)⁻¹ • z) : ℂ) * F z

/-- A localized kinetic profile in the separated sector: `φ` is continuous, and its radial
extension `z ↦ φ ‖z‖` is integrable and is the inverse Fourier transform of the separated
kinetic symbol of `k` at frequency index `p`. -/
structure IsSeparatedKineticProfile (ρ : ℝ → ℝ) (p : ℕ) (k : Vel d → ℂ) (φ : ℝ → ℝ) :
    Prop where
  /-- `φ` is continuous. -/
  continuous : Continuous φ
  /-- `(fun z : Vel d ↦ (φ ‖z‖ : ℂ))` is integrable. -/
  integrable : Integrable (fun z : Vel d ↦ (φ ‖z‖ : ℂ))
  /-- For every `z : Vel d`, `(φ ‖z‖ : ℂ)` equals `𝓕⁻ (separatedKineticSymbol ρ p (𝓕 k)) z`. -/
  fourierInv_eq : ∀ z : Vel d, (φ ‖z‖ : ℂ) = 𝓕⁻ (separatedKineticSymbol ρ p (𝓕 k)) z

/-- The frequency shell `2^p / 2 ≤ ‖ξ‖ ≤ 3 · 2^p`. It contains the Fourier support of the
`p`-th input block, on which the separated kinetic symbol is analysed. -/
def separatedInputShell (p : ℕ) : Set (Vel d) :=
  {ξ | (2 : ℝ) ^ p / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 * (2 : ℝ) ^ p}

/-- The wide output projection `separatedOutputCutoff χ p (D)` on Schwartz functions. -/
def separatedOutputOp (χ : Besov.Cutoff (Vel d)) (p : ℕ) : 𝓢(Vel d, ℂ) →L[ℂ] 𝓢(Vel d, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    ((χ.lowSchwartz (p + 2) - χ.lowSchwartz (p - 4) : 𝓢(Vel d, ℂ)) : Vel d → ℂ)

/-- A blocked Fourier integrand in (2.3), with the sector-specific projections
on the kinetic factor or the test function. -/
def localizedFourierCollisionDensity (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ) (p l m : ℕ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) : ℂ :=
  (χ.block p x.2.2 * χ.block l (x.1 - x.2.2) * χ.block m x.1) •
    (if l + 5 ≤ p then separatedOutputCutoff χ p x.1 •
        fourierCollisionDensity K (separatedKineticSymbol ρ p F) G H T x
      else if p + 5 ≤ l then separatedOutputCutoff χ l x.1 •
        fourierCollisionDensity K F G H T x
      else if p ≤ m + 10 then
        if m ≤ p + 10 then fourierCollisionDensity K F G H T x else 0
      else fourierCollisionDensity K (separatedKineticSymbol ρ p F) G H T x)

/-- The four projected densities agree with the unprojected blocked density.
The support of the angular factor supplies the forward-direction condition. -/
theorem localizedFourierCollisionDensity_eq (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (F G H T : Vel d → ℂ) (p l m : ℕ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    localizedFourierCollisionDensity χ K ρ F G H T p l m x =
      (χ.block p x.2.2 * χ.block l (x.1 - x.2.2) * χ.block m x.1) •
        fourierCollisionDensity K F G H T x := by
  rcases x with ⟨ξ, σ, η⟩
  unfold localizedFourierCollisionDensity
  dsimp only
  by_cases hη : χ.block p η = 0
  · simp [hη]
  by_cases hτ : χ.block l (ξ - η) = 0
  · simp [hτ]
  by_cases hξ : χ.block m ξ = 0
  · simp [hξ]
  have hσ := norm_eq_of_mem_sphere σ
  by_cases hf : 0 ≤ ⟪ξ, (σ : Vel d)⟫
  swap
  · have hz := hforward.ang_div_norm_eq_zero_of_inner_neg hσ (lt_of_not_ge hf)
    simp [fourierCollisionDensity, hz]
  have hξeq : η + (ξ - η) = ξ := by abel
  have hξeq' : (ξ - η) + η = ξ := sub_add_cancel _ _
  have hkin (hp : 1 ≤ p)
      (hsep : (‖ξ - η‖ ≤ (2 : ℝ) ^ p / 16 ∧ 0 ≤ ⟪ξ, (σ : Vel d)⟫) ∨
        ‖ξ‖ ≤ (2 : ℝ) ^ p / 4) :
      fourierCollisionDensity K (separatedKineticSymbol ρ p F) G H T (ξ, σ, η) =
        fourierCollisionDensity K F G H T (ξ, σ, η) := by
    have ha := half_pow_le_norm_of_block hp hη
    have hb := (χ.norm_lt_of_block_ne_zero hη).le
    rw [pow_succ, mul_comm] at hb
    have hs : (‖ξ - η‖ ≤ (1 / 2 : ℝ) * 2 ^ p / 8 ∧ 0 ≤ ⟪ξ, (σ : Vel d)⟫) ∨
        ‖ξ‖ ≤ (1 / 2 : ℝ) * 2 ^ p / 2 := by
      rcases hsep with ⟨h, h'⟩ | h
      · exact Or.inl ⟨by linarith, h'⟩
      · exact Or.inr (by linarith)
    have he := sub_kineticSymbol_eq_of_scaled_annular_cutoff (σ := (σ : Vel d))
      (a := 1 / 2) (b := 2) (R := (2 : ℝ) ^ p) (ε := 1 / 16)
      hρ (by norm_num) (by positivity) (by norm_num) (by norm_num)
      (by linarith) hb hσ hs F
    dsimp only [fourierCollisionDensity, separatedKineticSymbol] at *
    rw [he]
  split_ifs with hpl hlp hpm hmp
  · have hcut := separatedOutputCutoff_eq_one χ hpl hη hτ
    rw [hξeq] at hcut
    rw [hcut, one_smul, hkin (by omega) (Or.inl ⟨
      (χ.norm_lt_of_block_ne_zero hτ).le.trans (pow_lt_or_le_of_gap hpl), hf⟩)]
  · have hcut := separatedOutputCutoff_eq_one χ hlp hτ hη
    rw [hξeq'] at hcut
    rw [hcut, one_smul]
  · rfl
  · have hz := output_block_eq_zero_of_above_comparable χ (by omega)
      (lt_of_not_ge hmp) hη hτ
    rw [hξeq] at hz
    exact (hξ hz).elim
  · have hbound := (χ.norm_lt_of_block_ne_zero hξ).le.trans
      (pow_lt_or_le_of_gap (show m + 5 ≤ p by omega))
    rw [hkin (by omega) (Or.inr (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]))]

/-- The low incoming blocks in `W₂` combine into one low multiplier. -/
theorem sum_localizedFourierCollisionDensity_W2_eq_low (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ)
    {J l : ℕ} (hgap : J + 5 ≤ l) (m : ℕ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ p ∈ Finset.range (J + 1), localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      (χ.block l (x.1 - x.2.2) * χ.block m x.1 * separatedOutputCutoff χ l x.1) •
        fourierCollisionDensity K F (fun η ↦ (χ.low J η : ℂ) * G η) H T x := by
  have hp (p : ℕ) (hp : p ∈ Finset.range (J + 1)) : p + 5 ≤ l := by
    have := Finset.mem_range.mp hp
    omega
  calc
    _ = ∑ p ∈ Finset.range (J + 1), χ.block p x.2.2 •
        ((χ.block l (x.1 - x.2.2) * χ.block m x.1 * separatedOutputCutoff χ l x.1) •
          fourierCollisionDensity K F G H T x) := by
      apply Finset.sum_congr rfl
      intro p hmem
      simp only [localizedFourierCollisionDensity, ite_eq_right (show ¬l + 5 ≤ p by
        have := hp p hmem
        omega), ite_eq_left (hp p hmem), smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [← Finset.sum_smul, χ.sum_range_block]
      simp only [fourierCollisionDensity, Complex.real_smul]
      ring

/-- The output blocks of either separated sector combine into a low
projection times the wide output multiplier. The wide multiplier remains
on the projected test when taking the angular limit at a finite truncation. -/
theorem sum_localizedFourierCollisionDensity_separated_eq_low_test
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ) (N : ℕ) {p l : ℕ}
    (hgap : l + 5 ≤ p ∨ p + 5 ≤ l)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ m ∈ Finset.range (N + 1), localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      (χ.block p x.2.2 * χ.block l (x.1 - x.2.2) * χ.low N x.1 *
        separatedOutputCutoff χ (max p l) x.1) •
        fourierCollisionDensity K (if l + 5 ≤ p then separatedKineticSymbol ρ p F else F)
          G H T x := by
  let A := if l + 5 ≤ p then separatedKineticSymbol ρ p F else F
  calc
    _ = ∑ m ∈ Finset.range (N + 1), χ.block m x.1 •
        ((χ.block p x.2.2 * χ.block l (x.1 - x.2.2) *
          separatedOutputCutoff χ (max p l) x.1) • fourierCollisionDensity K A G H T x) := by
      apply Finset.sum_congr rfl
      intro m _
      rcases hgap with hp | hl
      · simp only [localizedFourierCollisionDensity, ite_eq_left hp, A,
          max_eq_left (show l ≤ p by omega), smul_smul]
        congr 1
        ring
      · have hp : ¬l + 5 ≤ p := by omega
        simp only [localizedFourierCollisionDensity, ite_eq_right hp, ite_eq_left hl, A,
          max_eq_right (show p ≤ l by omega), smul_smul]
        congr 1
        ring
    _ = _ := by
      rw [← Finset.sum_smul, χ.sum_range_block, smul_smul]
      congr 1
      ring

/-- When the incoming and test blocks are separated, the wide
second-input cutoff is one on the frequency forced by their difference. -/
theorem separatedOutputCutoff_eq_one_of_small_test (χ : Besov.Cutoff (Vel d))
    (heven : ∀ x, χ (-x) = χ x) {p m : ℕ} (hgap : m + 5 ≤ p)
    {η ξ : Vel d} (hη : χ.block p η ≠ 0) (hξ : χ.block m ξ ≠ 0) :
    separatedOutputCutoff χ p (ξ - η) = 1 := by
  have he (n : ℕ) (x : Vel d) : χ.low n (-x) = χ.low n x := by
    unfold Besov.Cutoff.low
    rw [smul_neg, heven]
  have hb : χ.block p (-η) = χ.block p η := by
    cases p with
    | zero => exact he 0 η
    | succ p => simp only [Besov.Cutoff.block_succ, he]
  have h := separatedOutputCutoff_eq_one χ hgap (hb.symm ▸ hη) hξ
  simpa only [sub_eq_add_neg, add_comm] using h

/-- When the test is much lower in frequency than the first input,
every contributing second-input block lies in the comparable window. -/
theorem comparable_of_small_test (χ : Besov.Cutoff (Vel d)) {p l m : ℕ} (hgap : m + 5 ≤ p)
    {η ξ : Vel d} (hη : χ.block p η ≠ 0) (hξ : χ.block m ξ ≠ 0)
    (hτ : χ.block l (ξ - η) ≠ 0) : l < p + 5 ∧ p < l + 5 := by
  have hx := (χ.norm_lt_of_block_ne_zero hξ).le.trans (pow_lt_or_le_of_gap hgap)
  have hη₁ := half_pow_le_norm_of_block (show 1 ≤ p by omega) hη
  have hη₂ := (χ.norm_lt_of_block_ne_zero hη).le
  rw [pow_succ] at hη₂
  have hsum : (2 : ℝ) ^ p / 2 ≤ ‖ξ‖ + ‖ξ - η‖ := by
    have hu := norm_sub_le ξ (ξ - η)
    rw [show ξ - (ξ - η) = η by abel] at hu
    exact hη₁.trans hu
  have hdiff := norm_sub_le ξ η
  have hp : 0 < (2 : ℝ) ^ p := by positivity
  constructor
  · by_contra! hl
    have hl₁ := half_pow_le_norm_of_block (show 1 ≤ l by omega) hτ
    have hpow := pow_lt_or_le_of_gap hl
    rw [pow_succ] at hpow
    linarith
  · by_contra! hl
    have hsmall := (χ.norm_lt_of_block_ne_zero hτ).le.trans (pow_lt_or_le_of_gap hl)
    linarith

/-- The comparable second-input blocks combine into a single multiplier in
both `W₃` and `W₄`. The latter retains the annular kinetic cutoff. -/
theorem sum_localizedFourierCollisionDensity_comparable (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ)
    (p m : ℕ) (hm : m ≤ p + 10) (s : Finset ℕ)
    (hs : ∀ l ∈ s, l < p + 5 ∧ p < l + 5)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ l ∈ s, localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      (χ.block p x.2.2 * χ.block m x.1) •
        fourierCollisionDensity K (if p ≤ m + 10 then F else separatedKineticSymbol ρ p F) G
          (fun ζ ↦ ((∑ l ∈ s, χ.block l ζ : ℝ) : ℂ) * H ζ) T x := by
  let Φ := if p ≤ m + 10 then F else separatedKineticSymbol ρ p F
  calc
    _ = ∑ l ∈ s, χ.block l (x.1 - x.2.2) •
        ((χ.block p x.2.2 * χ.block m x.1) • fourierCollisionDensity K Φ G H T x) := by
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨hlp, hpl⟩ := hs l hl
      simp only [localizedFourierCollisionDensity, ite_eq_right (not_le.mpr hpl),
        ite_eq_right (not_le.mpr hlp), ite_eq_left hm, smul_smul]
      by_cases h : p ≤ m + 10
      · simp only [Φ, ite_eq_left h]
        congr 1
        ring
      · simp only [Φ, ite_eq_right h]
        congr 1
        ring
    _ = _ := by
      rw [← Finset.sum_smul]
      simp only [fourierCollisionDensity, Complex.real_smul, Φ]
      ring

/-- In the small-output sector the truncated second-input sum is the
wide projection of the low-pass second input. The comparable restriction
already follows from frequency support on every contributing summand. -/
theorem sum_localizedFourierCollisionDensity_W4_eq_low_wide
    (χ : Besov.Cutoff (Vel d)) (heven : ∀ x, χ (-x) = χ x)
    (K : CollisionKernel d) (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ)
    {p m : ℕ} (hgap : m + 10 < p) (N : ℕ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ l ∈ (Finset.range (N + 1)).filter (fun l ↦ l < p + 5 ∧ p < l + 5),
      localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      (χ.block p x.2.2 * χ.block m x.1 * χ.low N (x.1 - x.2.2) *
        separatedOutputCutoff χ p (x.1 - x.2.2)) •
          fourierCollisionDensity K (separatedKineticSymbol ρ p F) G H T x := by
  rw [sum_localizedFourierCollisionDensity_comparable χ K ρ F G H T p m (by omega) _
    (fun l hl ↦ (Finset.mem_filter.mp hl).2), ite_eq_right (by omega : ¬p ≤ m + 10)]
  by_cases hη : χ.block p x.2.2 = 0
  · simp [hη]
  by_cases hξ : χ.block m x.1 = 0
  · simp [hξ]
  have he : separatedOutputCutoff χ p (x.1 - x.2.2) = 1 :=
    separatedOutputCutoff_eq_one_of_small_test χ heven (by omega : m + 5 ≤ p) hη hξ
  have hsum : (∑ l ∈ (Finset.range (N + 1)).filter (fun l ↦ l < p + 5 ∧ p < l + 5),
        χ.block l (x.1 - x.2.2)) = χ.low N (x.1 - x.2.2) := by
    rw [← χ.sum_range_block N]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
    by_contra hh
    exact hnot (Finset.mem_filter.2 ⟨hl,
      comparable_of_small_test χ (by omega : m + 5 ≤ p) hη hξ hh⟩)
  simp only [he, hsum, mul_one, fourierCollisionDensity, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Group both low frequencies in the second separated sector. -/
theorem sum_sum_localizedFourierCollisionDensity_W2_eq_low
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d) (ρ : ℝ → ℝ)
    (F G H T : Vel d → ℂ) {J l : ℕ} (hgap : J + 5 ≤ l) (N : ℕ)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ p ∈ Finset.range (J + 1), ∑ m ∈ Finset.range (N + 1),
      localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      (χ.block l (x.1 - x.2.2) * χ.low N x.1 * separatedOutputCutoff χ l x.1) •
        fourierCollisionDensity K F (fun η ↦ (χ.low J η : ℂ) * G η) H T x := by
  rw [Finset.sum_comm]
  simp_rw [sum_localizedFourierCollisionDensity_W2_eq_low χ K ρ F G H T hgap]
  let Q := fourierCollisionDensity K F (fun η ↦ (χ.low J η : ℂ) * G η) H T x
  change (∑ m ∈ Finset.range (N + 1),
    (χ.block l (x.1 - x.2.2) * χ.block m x.1 * separatedOutputCutoff χ l x.1) • Q) = _
  simp_rw [mul_right_comm (χ.block l (x.1 - x.2.2))]
  rw [← Finset.sum_smul, ← Finset.mul_sum, χ.sum_range_block]

/-- Group the second-input and test windows in the comparable-frequency
sector, retaining the full kinetic factor. -/
theorem sum_sum_localizedFourierCollisionDensity_W3_eq_windows
    (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d) (ρ : ℝ → ℝ)
    (F G H T : Vel d → ℂ) (p : ℕ) (S U : Finset ℕ)
    (hS : ∀ l ∈ S, l < p + 5 ∧ p < l + 5)
    (hU : ∀ m ∈ U, m ≤ p + 10 ∧ p ≤ m + 10)
    (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
    (∑ l ∈ S, ∑ m ∈ U, localizedFourierCollisionDensity χ K ρ F G H T p l m x) =
      χ.block p x.2.2 • fourierCollisionDensity K F G
        (fun ζ ↦ ((∑ l ∈ S, χ.block l ζ : ℝ) : ℂ) * H ζ)
        (fun ξ ↦ ((∑ m ∈ U, χ.block m ξ : ℝ) : ℂ) * T ξ) x := by
  rw [Finset.sum_comm]
  let H' (ζ : Vel d) := ((∑ l ∈ S, χ.block l ζ : ℝ) : ℂ) * H ζ
  calc
    _ = ∑ m ∈ U, (χ.block p x.2.2 * χ.block m x.1) •
        fourierCollisionDensity K F G H' T x := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [sum_localizedFourierCollisionDensity_comparable χ K ρ F G H T p m
        (hU m hm).1 S hS, ite_eq_left (hU m hm).2]
    _ = _ := by
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      simp only [fourierCollisionDensity, Complex.real_smul, map_mul, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring

/-- The four frequency sums truncated at the same block index. -/
def fourierInteractionPartialSum (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (ρ : ℝ → ℝ) (F G H T : Vel d → ℂ) (N : ℕ) : ℂ :=
  ∑ i : Fin 4,
      ∑ a ∈ ((Finset.range (N + 1)).product
        ((Finset.range (N + 1)).product (Finset.range (N + 1)))).filter
          (fun a ↦ frequencyInteraction a.1 a.2.1 a.2.2 = i),
      ∫ x, localizedFourierCollisionDensity χ K ρ F G H T a.1 a.2.1 a.2.2 x
        ∂(volume.prod ((sphereMeasure d).prod volume))

/-- At each finite rectangular truncation, the four sectors sum to the
Fourier density with a low-frequency cutoff on each of the three inputs. -/
theorem integral_low_mul_eq_fourierInteractionPartialSum (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (F G H T : Vel d → ℂ)
    (hi : Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume))) (N : ℕ) :
    (∫ x, (χ.low N x.2.2 * χ.low N (x.1 - x.2.2) * χ.low N x.1) •
        fourierCollisionDensity K F G H T x
      ∂(volume.prod ((sphereMeasure d).prod volume))) =
      fourierInteractionPartialSum χ K ρ F G H T N := by
  let μ := (volume : Measure (Vel d)).prod ((sphereMeasure d).prod (volume : Measure (Vel d)))
  let z : Fin 3 → (Vel d × (sphere (0 : Vel d) 1 × Vel d)) → Vel d :=
    ![fun x ↦ x.2.2, fun x ↦ x.1 - x.2.2, fun x ↦ x.1]
  have hz (i : Fin 3) : Measurable (z i) := by
    fin_cases i <;> dsimp [z] <;> fun_prop
  dsimp only [fourierInteractionPartialSum]
  rw [Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ
    (frequencyInteraction a.1 a.2.1 a.2.2))]
  simp only [Finset.product_eq_sprod, Finset.sum_product]
  have hz₂ (x) : z 2 x = x.1 := rfl
  have hpartition (x : Vel d × (sphere (0 : Vel d) 1 × Vel d)) :
      (χ.low N x.2.2 * χ.low N (x.1 - x.2.2) * χ.low N x.1) •
        fourierCollisionDensity K F G H T x =
        ∑ p ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          (χ.block p x.2.2 * χ.block l (x.1 - x.2.2) * χ.block m x.1) •
            fourierCollisionDensity K F G H T x := by
    simp_rw [← χ.sum_range_block N]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro p _
    have he : χ.block p x.2.2 * (∑ l ∈ Finset.range (N + 1), χ.block l (x.1 - x.2.2)) =
        ∑ l ∈ Finset.range (N + 1), χ.block p x.2.2 * χ.block l (x.1 - x.2.2) :=
      Finset.mul_sum _ _ _
    rw [he, Finset.sum_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum, Finset.sum_smul]
  simp_rw [hpartition]
  have hI (p l m : ℕ) : Integrable (fun x ↦
      (χ.block p x.2.2 * χ.block l (x.1 - x.2.2) * χ.block m x.1) •
        fourierCollisionDensity K F G H T x) μ := by
    simpa only [hz₂, z, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, mul_assoc] using
      χ.integrable_block_smul (hz 0)
        (χ.integrable_block_smul (hz 1) (χ.integrable_block_smul (hz 2) hi m) l) p
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro l _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro m _
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          simpa only [mul_assoc] using
            (localizedFourierCollisionDensity_eq χ K hforward hρ F G H T p l m x).symm)
      · exact fun m _ ↦ hI p l m
    · exact fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hI p l m
  · exact fun p _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun m _ ↦ hI p l m

/-- Limit of the four frequency sums in (2.3) on the Fourier side. The
rectangular partial sums contain the two incoming blocks and the test block.
For the separated-input sectors the test block is additionally restricted
by the wide output multiplier, which is one on every contributing frequency. -/
theorem tendsto_sum_localizedFourierCollisionDensity (χ : Besov.Cutoff (Vel d))
    (K : CollisionKernel d) (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ) (F G H T : Vel d → ℂ)
    (hi : Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume))) :
    Tendsto (fourierInteractionPartialSum χ K ρ F G H T) atTop
      (𝓝 (∫ x, fourierCollisionDensity K F G H T x
        ∂(volume.prod ((sphereMeasure d).prod volume)))) := by
  let μ := (volume : Measure (Vel d)).prod ((sphereMeasure d).prod (volume : Measure (Vel d)))
  let z : Fin 3 → (Vel d × (sphere (0 : Vel d) 1 × Vel d)) → Vel d :=
    ![fun x ↦ x.2.2, fun x ↦ x.1 - x.2.2, fun x ↦ x.1]
  have hz (i : Fin 3) : Measurable (z i) := by
    fin_cases i <;> dsimp [z] <;> fun_prop
  have hbase := χ.tendsto_integral_prod_low_smul hz hi
  refine hbase.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [Fin.prod_univ_three]
  exact integral_low_mul_eq_fourierInteractionPartialSum χ K hforward hρ F G H T hi N

/-- The Fourier density is integrable for a cutoff angular kernel, bounded
kinetic symbol and first input, and integrable second input and test symbol. -/
theorem integrable_fourierCollisionDensity {K : CollisionKernel d}
    (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    {F G H T : Vel d → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (hT : Measurable T) (hHi : Integrable H) (hTi : Integrable T)
    {A B : ℝ} (hA : 0 ≤ A) (hnF : ∀ z, ‖F z‖ ≤ A) (hnG : ∀ z, ‖G z‖ ≤ B) :
    Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume)) := by
  let Ω := sphere (0 : Vel d) 1
  let μ : Measure (Vel d) := volume
  let ν := sphereMeasure d
  let ang (ξ : Vel d) (σ : Ω) : ℝ := K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖)
  let M (x : Vel d × (Ω × Vel d)) : ℝ := ‖T x.1‖ * (ang x.1 x.2.1 * ‖H (x.1 - x.2.2)‖)
  have hs : Measurable (fun x : Vel d × (Ω × Vel d) ↦ (x.2.1 : Vel d)) :=
    measurable_subtypeVal.comp measurable_snd.fst
  have hi : Measurable (fun x : Vel d × (Ω × Vel d) ↦ ⟪x.1, (x.2.1 : Vel d)⟫ / ‖x.1‖) :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_fst.prodMk hs)).div
      measurable_fst.norm
  have ha : Measurable (fun x : Vel d × (Ω × Vel d) ↦ ang x.1 x.2.1) := hb.comp hi
  have hsub : Measurable (fun x : Vel d × (Ω × Vel d) ↦ x.1 - x.2.2) :=
    measurable_fst.sub measurable_snd.snd
  have hm : Measurable M := (hT.comp measurable_fst).norm.mul (ha.mul (hH.comp hsub).norm)
  have hM0 (x : Vel d × (Ω × Vel d)) : 0 ≤ M x :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (K.ang_nonneg _) (norm_nonneg _))
  have hiH (ξ : Vel d) : Integrable (fun η ↦ ‖H (ξ - η)‖) μ :=
    hHi.norm.comp_sub_left ξ
  have hslice (ξ : Vel d) : Integrable (fun q : Ω × Vel d ↦ M (ξ, q)) (ν.prod μ) := by
    exact (((hK.integrable_ang ξ).mul_prod (hiH ξ)).const_mul ‖T ξ‖)
  have hcalc (ξ : Vel d) :
      (∫ q : Ω × Vel d, ‖M (ξ, q)‖ ∂(ν.prod μ)) =
        ‖T ξ‖ * ((∫ σ, ang ξ σ ∂ν) * ∫ η, ‖H η‖ ∂μ) := by
    simp_rw [Real.norm_of_nonneg (hM0 (ξ, _))]
    rw [integral_prod _ (hslice ξ)]
    have hshift : (∫ η, ‖H (ξ - η)‖ ∂μ) = ∫ η, ‖H η‖ ∂μ :=
      integral_sub_left_eq_self (fun η ↦ ‖H η‖) μ ξ
    simp_rw [M, integral_const_mul, hshift]
    rw [← integral_mul_const, ← integral_const_mul]
  obtain ⟨C, hC⟩ := K.exists_integral_ang_le
  have hMi : Integrable M (μ.prod (ν.prod μ)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hslice, ?_⟩
    refine (hTi.norm.mul_const (C * ∫ η, ‖H η‖ ∂μ)).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun ξ ↦ ?_)
    rw [hcalc, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (integral_nonneg fun _ ↦ K.ang_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _)))]
    gcongr
    exact hC ξ
  have hb0 : 0 ≤ B := (norm_nonneg _).trans (hnG 0)
  have hmeas : Measurable (fourierCollisionDensity K F G H T) := by
    have hshift : Measurable (fun x : Vel d × (Ω × Vel d) ↦
        x.2.2 - postVelStar x.1 0 x.2.1) := by
      unfold postVelStar
      fun_prop
    have heta : Measurable (fun x : Vel d × (Ω × Vel d) ↦ x.2.2) := measurable_snd.snd
    have hdiff : Measurable (fun x : Vel d × (Ω × Vel d) ↦
        F (x.2.2 - postVelStar x.1 0 x.2.1) - F x.2.2) := (hF.comp hshift).sub (hF.comp heta)
    exact (Complex.continuous_conj.measurable.comp (hT.comp measurable_fst)).mul
      (ha.smul ((hdiff.mul (hG.comp heta)).mul (hH.comp hsub)))
  refine (hMi.const_mul ((A + A) * B)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  unfold fourierCollisionDensity M
  rw [norm_mul, norm_smul, Complex.norm_conj, Real.norm_of_nonneg (K.ang_nonneg _)]
  simp only [norm_mul]
  have hd : ‖F (x.2.2 - postVelStar x.1 0 x.2.1) - F x.2.2‖ ≤ A + A :=
    (norm_sub_le _ _).trans (add_le_add (hnF _) (hnF _))
  calc
    _ ≤ ‖T x.1‖ * (ang x.1 x.2.1 * (((A + A) * B) * ‖H (x.1 - x.2.2)‖)) := by
      gcongr
      · exact K.ang_nonneg _
      · exact hnG _
    _ = _ := by ring

/-- The integrable product-space form equals the nested Fourier integral
in Bobylev's formula. -/
theorem integral_fourierCollisionDensity_eq {K : CollisionKernel d} {F G H T : Vel d → ℂ}
    (hi : Integrable (fourierCollisionDensity K F G H T)
      (volume.prod ((sphereMeasure d).prod volume))) :
    (∫ x, fourierCollisionDensity K F G H T x
        ∂(volume.prod ((sphereMeasure d).prod volume))) =
      ∫ ξ, conj (T ξ) * ∫ σ : sphere (0 : Vel d) 1,
        K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) •
          (∫ η, (F (η - postVelStar ξ 0 σ) - F η) * G η * H (ξ - η)) ∂(sphereMeasure d) := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with ξ hξ
  rw [integral_prod _ hξ]
  simp_rw [fourierCollisionDensity, integral_const_mul, integral_smul]

/-- **He (2.3) for angular-cutoff kernels.** Apply the four-sector
decomposition to the Fourier symbols from Bobylev's identity (2.2).
The data conditions are those of the existing cutoff Bobylev theorem. -/
theorem Cutoff.tendsto_fourierInteractionPartialSum (χ : Besov.Cutoff (Vel d))
    {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (hΦ : Integrable (fun z : Vel d ↦ K.kin ‖z‖))
    {g h : Vel d → ℝ} (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 (fun v ↦ (h v : ℂ)))) (hhc : Continuous h)
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) (hfc : Continuous f) :
    Tendsto (fourierInteractionPartialSum χ K ρ
      (𝓕 (fun v : Vel d ↦ (K.kin ‖v‖ : ℂ))) (𝓕 (fun v ↦ (g v : ℂ)))
      (𝓕 (fun v ↦ (h v : ℂ))) (𝓕 f)) atTop
      (𝓝 (Cutoff.weakCollision K g h (fun v ↦ conj (f v)))) := by
  let Φ : Vel d → ℂ := fun v ↦ (K.kin ‖v‖ : ℂ)
  let G : Vel d → ℂ := fun v ↦ (g v : ℂ)
  let H : Vel d → ℂ := fun v ↦ (h v : ℂ)
  have hi : Integrable (fourierCollisionDensity K (𝓕 Φ) (𝓕 G) (𝓕 H) (𝓕 f))
      (volume.prod ((sphereMeasure d).prod volume)) := by
    refine integrable_fourierCollisionDensity hK hb
      (FourierL2.continuous_fourier_of_integrable (hΦ.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable (hg.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable (hh.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable hf).measurable hFh hFf
      (integral_nonneg fun _ ↦ norm_nonneg _) (Real.norm_fourier_le_integral_norm Φ)
      (Real.norm_fourier_le_integral_norm G)
  have ht := tendsto_sum_localizedFourierCollisionDensity χ K hforward hρ
    (𝓕 Φ) (𝓕 G) (𝓕 H) (𝓕 f) hi
  rw [integral_fourierCollisionDensity_eq hi] at ht
  rw [Cutoff.weakCollision_conj_eq_integral_fourier_kin hK hb hΦ hg hh hFh hhc hf hFf hfc]
  exact ht

/-- The non-cutoff version of (2.3) as an iterated limit. For each positive
angular cutoff the four sums converge by Bobylev's formula. The outer limit
is the library's canonical non-cutoff weak form. -/
theorem fourierInteractions_angularTruncation (χ : Besov.Cutoff (Vel d))
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hb : Measurable K.ang) (hk : Measurable K.kin) (hforward : NonCutoff.IsForwardSupported K)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (hΦ : Integrable (fun z : Vel d ↦ K.kin ‖z‖))
    {g h : Vel d → ℝ} (hg : Integrable g)
    (hh : Integrable h) (hFh : Integrable (𝓕 (fun v ↦ (h v : ℂ)))) (hhc : Continuous h)
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f))
    (hfd : Differentiable ℝ (fun v ↦ conj (f v))) {M M₁ : ℝ} {L : NNReal}
    (hM : ∀ v, ‖conj (f v)‖ ≤ M)
    (hM₁ : ∀ v, ‖fderiv ℝ (fun v ↦ conj (f v)) v‖ ≤ M₁)
    (hL : LipschitzWith L (fderiv ℝ (fun v ↦ conj (f v))))
    (hrem : Integrable (fun p : Vel d × Vel d ↦
      g p.2 * h p.1 * ((1 + ‖p.1 - p.2‖⁻¹) * remainderWeight K (p.1 - p.2)))) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fourierInteractionPartialSum χ (K.angularTruncation ε) ρ
        (𝓕 (fun v : Vel d ↦ (K.kin ‖v‖ : ℂ))) (𝓕 (fun v ↦ (g v : ℂ)))
        (𝓕 (fun v ↦ (h v : ℂ))) (𝓕 f)) atTop
        (𝓝 (Cutoff.weakCollision (K.angularTruncation ε) g h (fun v ↦ conj (f v))))) ∧
    Tendsto (fun ε ↦ Cutoff.weakCollision (K.angularTruncation ε) g h (fun v ↦ conj (f v)))
      (𝓝[>] 0) (𝓝 (weakCollision K g h (fun v ↦ conj (f v)))) := by
  have hfc : Continuous f := by
    simpa only [Pi.star_def, starRingEnd_apply, star_star] using hfd.continuous.star
  refine ⟨fun ε hε ↦ ?_, tendsto_weakCollision_angularTruncation hK hk hg.aemeasurable
    hh.aemeasurable hfd hM hM₁ hL hrem⟩
  exact Cutoff.tendsto_fourierInteractionPartialSum χ (K.isGradCutoff_angularTruncation hK hε)
    (K.measurable_angularTruncation_ang hb ε) (hforward.angularTruncation ε) hρ
    hΦ hg hh hFh hhc hf hFf hfc

/-- The signed version of the Fourier density formula. This is the physical
weak-form interface for the localized kinetic factors in `W₁` and `W₄`. -/
theorem Cutoff.signedWeakCollision_eq_integral_fourierCollisionDensity
    {K : CollisionKernel d} (hK : Cutoff.IsGradCutoff K) (hb : Measurable K.ang)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hΦ : Integrable (fun z : Vel d ↦ φ ‖z‖))
    {g h : Vel d → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hFh : Integrable (𝓕 (fun v ↦ (h v : ℂ)))) (hhc : Continuous h)
    (hgh : Integrable (fun z : Vel d × Vel d ↦ g z.2 * h z.1 * φ ‖z.1 - z.2‖)
      (volume.prod volume))
    {f : Vel d → ℂ} (hf : Integrable f) (hFf : Integrable (𝓕 f)) (hfc : Continuous f) :
    Cutoff.signedWeakCollision K φ g h (fun v ↦ conj (f v)) =
      ∫ x, fourierCollisionDensity K (𝓕 (fun v : Vel d ↦ (φ ‖v‖ : ℂ)))
          (𝓕 (fun v ↦ (g v : ℂ))) (𝓕 (fun v ↦ (h v : ℂ))) (𝓕 f) x
        ∂(volume.prod ((sphereMeasure d).prod volume)) := by
  let P (s : Bool) : CollisionKernel d :=
    { kin := fun r ↦ max (if s then φ r else -φ r) 0
      ang := K.ang
      kin_nonneg := fun _ ↦ le_max_right _ _
      ang_nonneg := K.ang_nonneg }
  let pf := fun v : Vel d ↦ conj (f v)
  let Φ := fun v : Vel d ↦ (φ ‖v‖ : ℂ)
  let Ψ (s : Bool) := fun v : Vel d ↦ ((P s).kin ‖v‖ : ℂ)
  let G : Vel d → ℂ := 𝓕 (fun v ↦ (g v : ℂ))
  let H : Vel d → ℂ := 𝓕 (fun v ↦ (h v : ℂ))
  have hsplit (r : ℝ) : (P true).kin r - (P false).kin r = φ r := by
    by_cases hr : 0 ≤ φ r
    · simp [P, max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
    · simp [P, max_eq_right (le_of_not_ge hr), max_eq_left (by linarith : 0 ≤ -φ r)]
  have hm (s : Bool) : Measurable (P s).kin := by
    cases s
    · exact hφ.neg.max measurable_const
    · exact hφ.max measurable_const
  have hnorm (s : Bool) (r : ℝ) : ‖(P s).kin r‖ ≤ ‖φ r‖ := by
    rw [Real.norm_of_nonneg ((P s).kin_nonneg _)]
    cases s
    · change max (-φ r) 0 ≤ ‖φ r‖
      exact max_le (by simpa only [Real.norm_eq_abs] using neg_le_abs (φ r)) (norm_nonneg _)
    · change max (φ r) 0 ≤ ‖φ r‖
      exact max_le (by simpa only [Real.norm_eq_abs] using le_abs_self (φ r)) (norm_nonneg _)
  have hΨr (s : Bool) : Integrable (fun z : Vel d ↦ (P s).kin ‖z‖) :=
    hΦ.norm.mono' ((hm s).comp measurable_norm).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hnorm s ‖z‖)
  have hΨ (s : Bool) : Integrable (Ψ s) := (hΨr s).ofReal
  have hphys (s : Bool) : Integrable (cutoffCollisionDensity (P s) g h pf)
      ((volume.prod volume).prod (sphereMeasure d)) := by
    refine integrable_cutoffCollisionDensity (K := P s) hK hb
      ((hm s).comp measurable_norm).aestronglyMeasurable
      hg.aestronglyMeasurable hh.aestronglyMeasurable ?_
      (hfc.stronglyMeasurable.star) (M := ∫ v, ‖𝓕 f v‖) ?_
    · refine hgh.norm.mono' ((hg.aestronglyMeasurable.comp_snd.mul
        hh.aestronglyMeasurable.comp_fst).mul
          ((hm s).comp (measurable_fst.sub measurable_snd).norm).aestronglyMeasurable) ?_
      exact ae_of_all _ fun z ↦ by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hnorm s _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · intro v
      dsimp [pf]
      rw [Complex.norm_conj, ← congrFun (hfc.fourierInv_fourier_eq hf hFf) v]
      exact FourierL2.norm_fourierInv_le _ _
  have hfour (s : Bool) :
      Integrable (fourierCollisionDensity (P s) (𝓕 (Ψ s)) G H (𝓕 f))
        (volume.prod ((sphereMeasure d).prod volume)) :=
    integrable_fourierCollisionDensity hK hb
      (FourierL2.continuous_fourier_of_integrable (hΨ s)).measurable
      (FourierL2.continuous_fourier_of_integrable (hg.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable (hh.ofReal (𝕜 := ℂ))).measurable
      (FourierL2.continuous_fourier_of_integrable hf).measurable hFh hFf
      (integral_nonneg fun _ ↦ norm_nonneg _) (Real.norm_fourier_le_integral_norm _)
      (Real.norm_fourier_le_integral_norm _)
  have he (s : Bool) : Cutoff.weakCollision (P s) g h pf =
      ∫ x, fourierCollisionDensity (P s) (𝓕 (Ψ s)) G H (𝓕 f) x
        ∂(volume.prod ((sphereMeasure d).prod volume)) :=
    (Cutoff.weakCollision_conj_eq_integral_fourier_kin (K := P s) hK hb (hΨr s)
      hg hh hFh hhc hf hFf hfc).trans (integral_fourierCollisionDensity_eq (hfour s)).symm
  have hp : Cutoff.signedWeakCollision K φ g h pf =
      Cutoff.weakCollision (P true) g h pf - Cutoff.weakCollision (P false) g h pf := by
    change _ = (∫ v, ∫ vs, ∫ σ, cutoffCollisionDensity (P true) g h pf ((v, vs), σ)
        ∂(sphereMeasure d)) - ∫ v, ∫ vs, ∫ σ,
        cutoffCollisionDensity (P false) g h pf ((v, vs), σ) ∂(sphereMeasure d)
    rw [integral_integral_integral_eq_integral_prod (hphys true),
      integral_integral_integral_eq_integral_prod (hphys false),
      ← integral_sub (hphys true) (hphys false)]
    have hs : Integrable (fun x ↦ cutoffCollisionDensity (P true) g h pf x -
        cutoffCollisionDensity (P false) g h pf x)
        ((volume.prod volume).prod (sphereMeasure d)) := (hphys true).sub (hphys false)
    rw [← integral_integral_integral_eq_integral_prod hs]
    unfold Cutoff.signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v ↦ integral_congr_ae (ae_of_all _ fun vs ↦
      integral_congr_ae (ae_of_all _ fun σ ↦ ?_)))
    simp only [cutoffCollisionDensity, CollisionKernel.B,
      CollisionKernel.angularKernel_ang, CollisionKernel.angularKernel_kin, one_mul, ← sub_smul]
    congr 1
    rw [show (P true).ang = K.ang from rfl, show (P false).ang = K.ang from rfl, ← hsplit]
    ring
  have hFT (v : Vel d) : 𝓕 Φ v = 𝓕 (Ψ true) v - 𝓕 (Ψ false) v := by
    simp only [Real.fourier_eq]
    rw [← integral_sub ((Real.fourierIntegral_convergent_iff v).2 (hΨ true))
      ((Real.fourierIntegral_convergent_iff v).2 (hΨ false))]
    apply integral_congr_ae
    filter_upwards with z
    rw [← smul_sub]
    congr 1
    dsimp only [Φ, Ψ]
    rw [← Complex.ofReal_sub, hsplit]
  rw [hp, he true, he false, ← integral_sub (hfour true) (hfour false)]
  apply integral_congr_ae
  filter_upwards with x
  change _ = fourierCollisionDensity K (𝓕 Φ) G H (𝓕 f) x
  simp only [fourierCollisionDensity, hFT, Complex.real_smul]
  simp only [show (P true).ang = K.ang from rfl, show (P false).ang = K.ang from rfl]
  ring

end KineticTheory.Boltzmann

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The De Giorgi iteration lemma and the Chebyshev level-set estimate

Two elementary ingredients of De Giorgi's local boundedness argument for weak subsolutions of
divergence-form elliptic equations.

* `DeGiorgi.tendsto_zero_of_le_mul_rpow` — the **nonlinear recurrence lemma**: if `Y : ℕ → ℝ` is
  nonnegative and `Y_{n+1} ≤ C₀ bⁿ Y_n^{1+ε}` with `C₀ > 0`, `b > 1`, `ε > 0`, then
  `Y_0 ≤ δ := C₀^{-1/ε} b^{-1/ε²}` forces `Y_n → 0` (indeed `Y_n ≤ δ b^{-n/ε}`).
* `DeGiorgi.exists_delta_tendsto_zero` — the same statement with the threshold existentially
  quantified, depending only on `C₀, b, ε`.
* `DeGiorgi.sq_mul_measure_level_set_le_integral` — the **Chebyshev level-set estimate**:
  for `k < h`, `(h − k)² |{x ∈ B : u(x) > h}| ≤ ∫_B (u − k)₊²`, whenever the right-hand side is
  integrable (no measurability of `u` is needed; `B` must be measurable).
-/

open Filter Topology MeasureTheory

namespace DeGiorgi

/-- The one-step algebra of the De Giorgi recurrence: with `q = b^{-1/ε}` and
`δ = C₀^{-1/ε} b^{-1/ε²}`, one has `C₀ bⁿ (δ qⁿ)^{1+ε} = δ q^{n+1}`. -/
theorem recurrence_step {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 1 < b) (hε : 0 < ε) (n : ℕ) :
    C₀ * b ^ n * ((C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ n) ^ (1 + ε)
      = (C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ (n + 1) := by
  have hb0 : 0 < b := by linarith
  have hε0 : ε ≠ 0 := hε.ne'
  -- rewrite natural powers as real powers
  have hqn : (b ^ (-1 / ε)) ^ n = b ^ (-1 / ε * n) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hqn1 : (b ^ (-1 / ε)) ^ (n + 1) = b ^ (-1 / ε * (n + 1 : ℕ)) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hbn : b ^ n = b ^ (n : ℝ) := (Real.rpow_natCast b n).symm
  rw [hqn, hqn1, hbn]
  have h1 : 0 ≤ C₀ ^ (-1 / ε) := (Real.rpow_pos_of_pos hC₀ _).le
  have h2 : 0 ≤ b ^ (-1 / ε ^ 2) := (Real.rpow_pos_of_pos hb0 _).le
  have h3 : 0 ≤ b ^ (-1 / ε * n) := (Real.rpow_pos_of_pos hb0 _).le
  rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2, ← Real.rpow_mul hC₀.le,
    ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
  -- collect powers of `C₀` and of `b`
  have hC : C₀ * C₀ ^ (-1 / ε * (1 + ε)) = C₀ ^ (-1 / ε) := by
    rw [show C₀ * C₀ ^ (-1 / ε * (1 + ε)) = C₀ ^ (1 + -1 / ε * (1 + ε)) by
      rw [Real.rpow_add hC₀, Real.rpow_one]]
    congr 1
    field_simp
    ring
  have hB : b ^ (n : ℝ) * (b ^ (-1 / ε ^ 2 * (1 + ε)) * b ^ (-1 / ε * n * (1 + ε)))
      = b ^ (-1 / ε ^ 2) * b ^ (-1 / ε * ((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hb0, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
    congr 1
    push_cast
    field_simp
    ring
  calc C₀ * b ^ (n : ℝ) * (C₀ ^ (-1 / ε * (1 + ε)) * b ^ (-1 / ε ^ 2 * (1 + ε))
        * b ^ (-1 / ε * n * (1 + ε)))
      = (C₀ * C₀ ^ (-1 / ε * (1 + ε))) *
          (b ^ (n : ℝ) * (b ^ (-1 / ε ^ 2 * (1 + ε)) * b ^ (-1 / ε * n * (1 + ε)))) := by ring
    _ = C₀ ^ (-1 / ε) * (b ^ (-1 / ε ^ 2) * b ^ (-1 / ε * ((n + 1 : ℕ) : ℝ))) := by rw [hC, hB]
    _ = _ := by ring

/-- **De Giorgi's iteration lemma** (explicit threshold). Let `C₀ > 0`, `b > 1`, `ε > 0` and let
`Y : ℕ → ℝ` be nonnegative with `Y (n+1) ≤ C₀ bⁿ (Y n)^{1+ε}` for all `n`. If
`Y 0 ≤ δ := C₀^{-1/ε} b^{-1/ε²}`, then `Y n ≤ δ (b^{-1/ε})ⁿ` for all `n`, and `Y n → 0`. -/
theorem tendsto_zero_of_le_mul_rpow {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 1 < b) (hε : 0 < ε)
    {Y : ℕ → ℝ} (hY0 : ∀ n, 0 ≤ Y n)
    (hrec : ∀ n, Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε))
    (hinit : Y 0 ≤ C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) :
    (∀ n, Y n ≤ (C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2)) * (b ^ (-1 / ε)) ^ n) ∧
      Tendsto Y atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  set δ := C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2) with hδ
  set q := b ^ (-1 / ε) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hb0 _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by
    rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr hε))
  have hδ0 : 0 ≤ δ := mul_nonneg (Real.rpow_pos_of_pos hC₀ _).le (Real.rpow_pos_of_pos hb0 _).le
  have hbound : ∀ n, Y n ≤ δ * q ^ n := by
    intro n
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      calc Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε) := hrec n
        _ ≤ C₀ * b ^ n * (δ * q ^ n) ^ (1 + ε) := by
            have hpow : (Y n) ^ (1 + ε) ≤ (δ * q ^ n) ^ (1 + ε) :=
              Real.rpow_le_rpow (hY0 n) ih (by linarith)
            have hpos : 0 ≤ C₀ * b ^ n := by positivity
            exact mul_le_mul_of_nonneg_left hpow hpos
        _ = δ * q ^ (n + 1) := recurrence_step hC₀ hb hε n
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun n : ℕ => δ * q ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul δ
    simpa using this
  exact squeeze_zero hY0 hbound hlim

/-- **De Giorgi's iteration lemma** (existential form): for `C₀ > 0`, `b > 1`, `ε > 0` there is
`δ > 0`, depending only on `C₀, b, ε`, such that every nonnegative sequence with
`Y (n+1) ≤ C₀ bⁿ (Y n)^{1+ε}` and `Y 0 ≤ δ` tends to `0`. -/
theorem exists_delta_tendsto_zero {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 1 < b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : ℕ → ℝ, (∀ n, 0 ≤ Y n) →
      (∀ n, Y (n + 1) ≤ C₀ * b ^ n * (Y n) ^ (1 + ε)) → Y 0 ≤ δ → Tendsto Y atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  refine ⟨C₀ ^ (-1 / ε) * b ^ (-1 / ε ^ 2),
    mul_pos (Real.rpow_pos_of_pos hC₀ _) (Real.rpow_pos_of_pos hb0 _), fun Y hY0 hrec hinit =>
    (tendsto_zero_of_le_mul_rpow hC₀ hb hε hY0 hrec hinit).2⟩

/-- **Chebyshev level-set estimate**: for `k < h` and a measurable set `B`,
`(h − k)² · μ({x ∈ B : u x > h}) ≤ ∫_B (u − k)₊² dμ`, provided `(u − k)₊² ∈ L¹(B)`. -/
theorem sq_mul_measure_level_set_le_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (hB : MeasurableSet B) {u : α → ℝ} {k h : ℝ} (hkh : k < h)
    (hint : IntegrableOn (fun x => max (u x - k) 0 ^ 2) B μ) :
    (h - k) ^ 2 * (μ ({x | h < u x} ∩ B)).toReal ≤ ∫ x in B, max (u x - k) 0 ^ 2 ∂μ := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict B)
    (f := fun x => max (u x - k) 0 ^ 2) (Eventually.of_forall fun x => sq_nonneg _) hint
    ((h - k) ^ 2)
  have hsub : {x | h < u x} ⊆ {x | (h - k) ^ 2 ≤ max (u x - k) 0 ^ 2} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h1 : h - k ≤ max (u x - k) 0 := le_max_of_le_left (by linarith)
    exact pow_le_pow_left₀ (by linarith) h1 2
  have hle : (μ.restrict B) {x | h < u x} ≤ (μ.restrict B) {x | (h - k) ^ 2 ≤ max (u x - k) 0 ^ 2} :=
    measure_mono hsub
  have hfin : (μ.restrict B) {x | (h - k) ^ 2 ≤ max (u x - k) 0 ^ 2} < ⊤ :=
    hint.measure_ge_lt_top (by positivity)
  have htoReal : ((μ.restrict B) {x | h < u x}).toReal
      ≤ ((μ.restrict B) {x | (h - k) ^ 2 ≤ max (u x - k) 0 ^ 2}).toReal :=
    ENNReal.toReal_mono hfin.ne hle
  rw [Measure.restrict_apply' hB] at htoReal
  rw [measureReal_def] at hmarkov
  calc (h - k) ^ 2 * (μ ({x | h < u x} ∩ B)).toReal
      ≤ (h - k) ^ 2 * ((μ.restrict B) {x | (h - k) ^ 2 ≤ max (u x - k) 0 ^ 2}).toReal :=
        mul_le_mul_of_nonneg_left htoReal (sq_nonneg _)
    _ ≤ ∫ x in B, max (u x - k) 0 ^ 2 ∂μ := hmarkov

end DeGiorgi

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moser's iteration

If the averages of the powers `f^{χⁿ}` over a sequence of sets satisfy reverse Hölder inequalities
with constants that grow geometrically, then `f` is bounded by a multiple of its average.

## Main results

* `exists_ae_le_of_reverse_holder`: **Moser's iteration**.
* `exists_ae_le_of_reverse_holder_radii`: the iteration for a family `B r` of sets, with the
  constant `C₁ (r / (r − ρ))²` in the inequality between the radii `ρ < r`.

## Implementation notes

The numbers `yₙ = (⨍ f^{χⁿ})^{χ⁻ⁿ}` satisfy `yₙ₊₁ ≤ (K aⁿ)^{χ⁻ⁿ} yₙ`, and the product of the factors
converges. The numbers `yₙ` are at least `λ θ^{χ⁻ⁿ}` if `f > λ` on a part of positive measure.

## References

* J. Moser, *A new proof of De Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math., 1960.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- The exponents of the constants in Moser's iteration have a finite sum. -/
private theorem summable_moser_exponents {χ : ℝ} (hχ : 1 < χ) (k l : ℝ) :
    Summable fun i : ℕ ↦ χ⁻¹ ^ i * (k + i * l) := by
  have h0 : ‖χ⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hχ
  have h1 := (summable_geometric_of_norm_lt_one h0).mul_right k
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 h0).mul_right l
  refine (h1.add h2).congr fun i ↦ ?_
  ring

/-- `(e^{t})^{χ⁻ⁿ} = e^{χ⁻ⁿ t}` in `[0, ∞]`. -/
private theorem ofReal_exp_rpow (t r : ℝ) :
    ENNReal.ofReal (Real.exp t) ^ r = ENNReal.ofReal (Real.exp (r * t)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos t), ← Real.exp_mul, mul_comm]

/-- The recursion for `yₙ = Φₙ^{χ⁻ⁿ}`. -/
private theorem rpow_le_of_recursion {χ k l : ℝ} (hχ : 1 < χ) (hk : 0 ≤ k) (hl : 0 ≤ l)
    {Φ : ℕ → ℝ≥0∞}
    (h : ∀ n, Φ (n + 1) ≤ (ENNReal.ofReal (Real.exp (k + n * l)) * Φ n) ^ χ) (n : ℕ) :
    Φ n ^ (χ⁻¹ ^ n) ≤
      ENNReal.ofReal (Real.exp (∑' i : ℕ, χ⁻¹ ^ i * (k + i * l))) * Φ 0 := by
  have hχ0 : 0 < χ := by linarith
  have key : ∀ n, Φ n ^ (χ⁻¹ ^ n) ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, χ⁻¹ ^ i * (k + i * l))) * Φ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 ≤ χ⁻¹ ^ (n + 1) := by positivity
      calc Φ (n + 1) ^ (χ⁻¹ ^ (n + 1))
          ≤ ((ENNReal.ofReal (Real.exp (k + n * l)) * Φ n) ^ χ) ^ (χ⁻¹ ^ (n + 1)) :=
            ENNReal.rpow_le_rpow (h n) hp
        _ = ENNReal.ofReal (Real.exp (χ⁻¹ ^ n * (k + n * l))) * Φ n ^ (χ⁻¹ ^ n) := by
            rw [← ENNReal.rpow_mul, show χ * χ⁻¹ ^ (n + 1) = χ⁻¹ ^ n by
              rw [pow_succ]
              field_simp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ofReal_exp_rpow]
        _ ≤ ENNReal.ofReal (Real.exp (χ⁻¹ ^ n * (k + n * l))) *
              (ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, χ⁻¹ ^ i * (k + i * l))) * Φ 0) := by
            gcongr
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              Finset.sum_range_succ, add_comm]
  refine (key n).trans ?_
  gcongr
  exact (summable_moser_exponents hχ k l).sum_le_tsum _ fun i _ ↦ by positivity

/-- **Moser's iteration**: let `S ⊆ Bₙ ⊆ B₀` be sets of finite measure with
`⨍_{Bₙ₊₁} f^{χⁿ⁺¹} ≤ (K aⁿ ⨍_{Bₙ} f^{χⁿ})^χ` for all `n`, where `χ > 1`. Then
`f ≤ C ⨍_{B₀} f` almost everywhere on `S`, with a constant `C` that depends on `χ`, `K` and `a`. -/
theorem exists_ae_le_of_reverse_holder {χ K a : ℝ} (hχ : 1 < χ) (hK : 1 ≤ K) (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {B : ℕ → Set α}
      {f : α → ℝ≥0∞}, (∀ n, S ⊆ B n) → (∀ n, B n ⊆ B 0) → μ (B 0) ≠ ⊤ →
      AEMeasurable f (μ.restrict S) →
      (∀ n : ℕ, ⨍⁻ x in B (n + 1), f x ^ (χ ^ (n + 1)) ∂μ ≤
        (ENNReal.ofReal (K * a ^ n) * ⨍⁻ x in B n, f x ^ (χ ^ n) ∂μ) ^ χ) →
      ∀ᵐ x ∂μ.restrict S, f x ≤ ENNReal.ofReal C * ⨍⁻ x in B 0, f x ∂μ := by
  have hχ0 : 0 < χ := by linarith
  refine ⟨Real.exp (∑' i : ℕ, χ⁻¹ ^ i * (Real.log K + i * Real.log a)), Real.exp_pos _, ?_⟩
  intro α _ μ S B f hSB hB hBt hf h
  set Φ : ℕ → ℝ≥0∞ := fun n ↦ ⨍⁻ x in B n, f x ^ (χ ^ n) ∂μ with hΦ
  have hexp (n : ℕ) : K * a ^ n = Real.exp (Real.log K + n * Real.log a) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have hy := rpow_le_of_recursion hχ (Real.log_nonneg hK) (Real.log_nonneg ha) (Φ := Φ)
    fun n ↦ (h n).trans_eq (by rw [hexp])
  set M := ENNReal.ofReal (Real.exp (∑' i : ℕ, χ⁻¹ ^ i * (Real.log K + i * Real.log a))) * Φ 0
  have hM : M = ENNReal.ofReal (Real.exp (∑' i : ℕ, χ⁻¹ ^ i * (Real.log K + i * Real.log a))) *
      ⨍⁻ x in B 0, f x ∂μ := by simp [M, hΦ]
  rw [← hM]
  suffices hess : essSup f (μ.restrict S) ≤ M from
    (ENNReal.ae_le_essSup f).mono fun x hx ↦ hx.trans hess
  refine le_of_forall_gt_imp_ge_of_dense fun l hl ↦ essSup_le_of_ae_le l ?_
  rcases eq_or_ne l ⊤ with rfl | hlt
  · exact ae_of_all _ fun x ↦ le_top
  by_contra hcon
  -- `f > l` on a part of positive measure
  set θ := μ.restrict S {x | l ≤ f x} / μ (B 0) with hθ
  have hpos : μ.restrict S {x | l ≤ f x} ≠ 0 := fun h0 ↦ hcon <| by
    refine measure_mono_null (fun x hx ↦ ?_) h0
    have hx' : ¬f x ≤ l := hx
    exact (not_le.1 hx').le
  have hSt : μ.restrict S {x | l ≤ f x} ≤ μ (B 0) :=
    (measure_mono (subset_univ _)).trans
      ((Measure.restrict_apply_univ S).trans_le (measure_mono (hSB 0)))
  have hθ0 : θ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hpos, hBt⟩
  have hB0 : μ (B 0) ≠ 0 := fun h0 ↦ hpos (nonpos_iff_eq_zero.1 (hSt.trans_eq h0))
  have hθt : θ ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_le_ne_top hBt hSt) hB0
  have hle (n : ℕ) : l * θ ^ (χ⁻¹ ^ n) ≤ M := by
    refine le_trans ?_ (hy n)
    have h1 : l ^ (χ ^ n) * θ ≤ Φ n := by
      have h2 : l ^ (χ ^ n) * μ.restrict S {x | l ≤ f x} ≤ ∫⁻ x in S, f x ^ (χ ^ n) ∂μ := by
        have h3 := mul_meas_ge_le_lintegral₀ (hf.pow_const (χ ^ n)) (l ^ (χ ^ n))
        have h4 : {x | l ≤ f x} = {x | l ^ (χ ^ n) ≤ f x ^ (χ ^ n)} := by
          ext x
          exact (ENNReal.rpow_le_rpow_iff (by positivity)).symm
        rwa [← h4] at h3
      change _ ≤ ⨍⁻ x in B n, f x ^ (χ ^ n) ∂μ
      rw [setLAverage_eq, hθ, ← mul_div_assoc]
      exact ENNReal.div_le_div (h2.trans (lintegral_mono_set (hSB n))) (measure_mono (hB n))
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ χ⁻¹ ^ n))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← mul_pow,
      mul_inv_cancel₀ hχ0.ne', one_pow, ENNReal.rpow_one]
  have hlim : Tendsto (fun n : ℕ ↦ l * θ ^ (χ⁻¹ ^ n)) atTop (𝓝 (l * 1)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hlt)
    have h1 : Tendsto (fun n : ℕ ↦ χ⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hχ)
    have hθr : θ = ENNReal.ofReal θ.toReal := (ENNReal.ofReal_toReal hθt).symm
    have hθp : 0 < θ.toReal := ENNReal.toReal_pos hθ0 hθt
    have h2 := ENNReal.tendsto_ofReal (((Real.continuous_const_rpow hθp.ne').tendsto 0).comp h1)
    rw [Real.rpow_zero, ENNReal.ofReal_one] at h2
    refine h2.congr fun n ↦ ?_
    rw [hθr, ENNReal.ofReal_rpow_of_pos hθp, ENNReal.toReal_ofReal hθp.le]
    rfl
  rw [mul_one] at hlim
  exact absurd (le_of_tendsto' hlim hle) (not_le.2 hl)

/-- **Moser's iteration on a family of balls or cylinders**: let the sets `B r` increase with `r`.
If the averages of the powers of `f` satisfy reverse Hölder inequalities between `B r` and `B ρ`,
`R/2 ≤ ρ < r ≤ R`, with the constant `C₁ (r / (r − ρ))²`, then `f` is bounded on `B (R/2)` by a
multiple of its average over `B R`. -/
theorem exists_ae_le_of_reverse_holder_radii {χ C₁ : ℝ} (hχ : 1 < χ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : ℝ → Set α}
      {f : α → ℝ≥0∞} {R : ℝ}, 0 < R → (∀ ρ r, 0 < ρ → ρ ≤ r → B ρ ⊆ B r) → μ (B R) ≠ ⊤ →
      AEMeasurable f (μ.restrict (B (R / 2))) →
      (∀ (n : ℕ) (ρ r : ℝ), R / 2 < ρ → ρ < r → r ≤ R → ⨍⁻ x in B ρ, f x ^ (χ ^ (n + 1)) ∂μ ≤
        (ENNReal.ofReal (C₁ * (r / (r - ρ)) ^ 2) * ⨍⁻ x in B r, f x ^ (χ ^ n) ∂μ) ^ χ) →
      ∀ᵐ x ∂μ.restrict (B (R / 2)), f x ≤ ENNReal.ofReal C * ⨍⁻ x in B R, f x ∂μ := by
  obtain ⟨C, hC, hit⟩ := exists_ae_le_of_reverse_holder (χ := χ) (K := 16 * C₁ + 1) (a := 4) hχ
    (by linarith) (by norm_num)
  refine ⟨C, hC, fun {α _ μ B f R} hR hB hBt hf h ↦ ?_⟩
  set r : ℕ → ℝ := fun n ↦ R / 2 + R / 2 * (1 / 2) ^ n with hr
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr0 : r 0 = R := by
    simp only [hr, pow_zero]
    ring
  have hrR (n : ℕ) : r n ≤ R := by
    have := mul_le_mul_of_nonneg_left (hpow n) (by linarith : 0 ≤ R / 2)
    simp only [hr]
    linarith
  have hrh (n : ℕ) : R / 2 < r n := lt_add_of_pos_right _ (by positivity)
  have hdiff (n : ℕ) : r n - r (n + 1) = R / 4 * (1 / 2) ^ n := by
    simp only [hr, pow_succ]
    ring
  have h1 := hit (μ := μ) (S := B (R / 2)) (B := fun n ↦ B (r n)) (f := f)
    (fun n ↦ hB _ _ (by linarith) (hrh n).le)
    (fun n ↦ hB _ _ (by linarith [hrh n]) ((hrR n).trans hr0.ge)) (by rwa [hr0]) hf fun n ↦ ?_
  · simpa only [hr0] using h1
  · have hpos : 0 < R / 4 * (1 / 2) ^ n := by positivity
    refine (h n _ _ (hrh (n + 1)) (by linarith [hdiff n]) (hrR n)).trans (ENNReal.rpow_le_rpow
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (by linarith))
    rw [hdiff]
    have h2 : r n / (R / 4 * (1 / 2) ^ n) ≤ 4 * 2 ^ n := by
      rw [div_le_iff₀ hpos]
      calc r n ≤ R * (2 * (1 / 2)) ^ n := by simpa using hrR n
        _ = _ := by rw [mul_pow]; ring
    have h3 : 0 ≤ r n / (R / 4 * (1 / 2) ^ n) := div_nonneg (by linarith [hrh n]) hpos.le
    calc C₁ * (r n / (R / 4 * (1 / 2) ^ n)) ^ 2 ≤ C₁ * (4 * 2 ^ n) ^ 2 := by gcongr
      _ = 16 * C₁ * 4 ^ n := by
        rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        ring
      _ ≤ _ := by
        have : (0 : ℝ) < 4 ^ n := by positivity
        linarith

end EllipticRegularity

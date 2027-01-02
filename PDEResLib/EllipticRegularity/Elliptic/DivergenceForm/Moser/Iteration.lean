import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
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

/-- If `w₊² ≤ C I` with `I < ∞`, then `w ≤ √C I^{1/2}`. -/
theorem le_sqrt_mul_toReal_of_ofReal_rpow_two_le {C w : ℝ} {I : ℝ≥0∞} (hC : 0 ≤ C) (hI : I ≠ ⊤)
    (h : ENNReal.ofReal w ^ (2 : ℝ) ≤ ENNReal.ofReal C * I) :
    w ≤ √C * (I ^ (1 / 2 : ℝ)).toReal := by
  rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC]
  rcases le_total w 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  · rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_toReal hI,
      ← ENNReal.ofReal_mul hC] at h
    exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h)

/-- **The supremum as a limit of `L^p` averages**: if `((∫ f^{pₙ}) / V)^{1/pₙ} ≤ M` for exponents
`pₙ → ∞` and a number `0 < V < ∞`, then `f ≤ M` almost everywhere. -/
theorem ae_le_of_forall_rpow_lintegral_div_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {V M : ℝ≥0∞} (hV0 : V ≠ 0)
    (hV : V ≠ ⊤) {p : ℕ → ℝ} (hp0 : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (h : ∀ n, ((∫⁻ x, f x ^ p n ∂μ) / V) ^ (p n)⁻¹ ≤ M) : ∀ᵐ x ∂μ, f x ≤ M := by
  rw [ae_le_const_iff_forall_gt_measure_zero]
  intro l' hl'
  obtain ⟨l, hl, hll⟩ := exists_between hl'
  refine measure_mono_null (t := {x | l ≤ f x}) (fun x hx ↦ hll.le.trans hx)
    (by_contra fun hpos ↦ ?_)
  -- `f ≥ l > M` on a set of positive measure
  set θ := μ {x | l ≤ f x} / V with hθ
  have hθ0 : 0 < θ.toReal := ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hpos, hV⟩)
    (ENNReal.div_ne_top (measure_ne_top _ _) hV0)
  have hle (n : ℕ) : l * θ ^ (p n)⁻¹ ≤ M := by
    refine le_trans ?_ (h n)
    have h1 := mul_meas_ge_le_lintegral₀ (hf.pow_const (p n)) (l ^ p n)
    simp only [ENNReal.rpow_le_rpow_iff (hp0 n)] at h1
    calc l * θ ^ (p n)⁻¹ = (l ^ p n * μ {x | l ≤ f x} / V) ^ (p n)⁻¹ := by
          rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (hp0 n).le),
            ENNReal.rpow_rpow_inv (hp0 n).ne']
      _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.div_le_div_right h1 _) (inv_nonneg.2 (hp0 n).le)
  have hlim : Tendsto (fun n ↦ θ ^ (p n)⁻¹) atTop (𝓝 1) := by
    have h2 := ENNReal.tendsto_ofReal
      (((Real.continuous_const_rpow hθ0.ne').tendsto 0).comp hp.inv_tendsto_atTop)
    simpa [← ENNReal.ofReal_rpow_of_pos hθ0, (ENNReal.toReal_pos_iff.1 hθ0).2.ne,
      Function.comp_def] using h2
  have h3 := ENNReal.Tendsto.const_mul hlim (Or.inr (hll.trans_le le_top).ne) (a := l)
  rw [mul_one] at h3
  exact absurd (le_of_tendsto' h3 hle) (not_le.2 hl)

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
  by_cases hS : μ S = 0
  · rw [Measure.restrict_eq_zero.2 hS]
    simp
  have : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hBt (measure_mono (hSB 0)))
  refine ae_le_of_forall_rpow_lintegral_div_le hf (fun h0 ↦ hS (measure_mono_null (hSB 0) h0)) hBt
    (fun n ↦ by positivity) (tendsto_pow_atTop_atTop_of_one_lt hχ) fun n ↦ ?_
  rw [← inv_pow]
  refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans (hy n)
  simp only [hΦ, setLAverage_eq]
  exact ENNReal.div_le_div (lintegral_mono_set (hSB n)) (measure_mono (hB n))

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

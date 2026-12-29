import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Marcinkiewicz interpolation between weak `(1,1)` and strong `(2,2)`

Let `T` be an operator on functions `α → ℂ` on a measure space `(α, μ)`, defined (at least) on
integrable functions, a.e. additive there, mapping integrable functions to a.e.-strongly
measurable ones, and satisfying

* the **weak type `(1,1)` bound** `μ{|Tf| > λ} ≤ (C₁/λ) ‖f‖₁` for all `λ > 0`;
* the **strong type `(2,2)` bound** `∫ |Tf|² ≤ C₂ ∫ |f|²`

(`MarcinkiewiczWeak11.Hyp`). Then for `1 < p < 2` there is `C = C(p, C₁, C₂)` with
`∫ |Tf|^p ≤ C ∫ |f|^p` for every integrable `f` (`MarcinkiewiczWeak11.exists_lintegral_rpow_le`,
explicit constant `C = p (2|C₁|/(p−1) + 4|C₂|/(2−p))`, see
`MarcinkiewiczWeak11.lintegral_rpow_le`).

The proof is the classical splitting argument. For `λ > 0` split `f = f₁ + f₂` with
`f₁ = f 𝟙_{|f| > λ}`, `f₂ = f 𝟙_{|f| ≤ λ}`; then `{|Tf| > λ} ⊆ {|Tf₁| > λ/2} ∪ {|Tf₂| > λ/2}` up to
a null set, the weak bound for `f₁` and Chebyshev plus the strong bound for `f₂` give

  `μ{|Tf| > λ} ≤ 2C₁ λ⁻¹ ∫_{|f|>λ} |f| + 4C₂ λ⁻² ∫_{|f|≤λ} |f|²`

(`MarcinkiewiczWeak11.meas_lt_le`). Inserting this into the layer-cake formula
`∫ |Tf|^p = p ∫₀^∞ λ^{p−1} μ{|Tf| > λ} dλ` and using Tonelli, the inner `λ`-integrals are
`∫₀^{|f|} λ^{p−2} dλ = |f|^{p−1}/(p−1)` and `∫_{|f|}^∞ λ^{p−3} dλ = |f|^{p−2}/(2−p)`
(`MarcinkiewiczWeak11.lintegral_Ioi_lt_rpow`, `MarcinkiewiczWeak11.lintegral_Ioi_le_rpow`).

This is the interpolation step used to pass from the weak `(1,1)` and `L²` bounds of a
Calderón–Zygmund operator to its `L^p` bounds for `1 < p < 2`
(`Toolkit/HarmonicAnalysis/CalderonZygmund/CalderonZygmundLpBound.lean`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace MarcinkiewiczWeak11

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Hypotheses on an operator `T` defined on integrable functions: a.e.-strong measurability of
`T f`, a.e. additivity, the weak type `(1,1)` bound `μ{|Tf| > λ} ≤ (C₁/λ) ‖f‖₁` and the strong type
`(2,2)` bound `∫ |Tf|² ≤ C₂ ∫ |f|²` (both sides possibly `∞`). -/
structure Hyp (T : (α → ℂ) → (α → ℂ)) (μ : Measure α) (C₁ C₂ : ℝ) : Prop where
  /-- `T f` is a.e. strongly measurable. -/
  aestronglyMeasurable : ∀ f : α → ℂ, Integrable f μ → AEStronglyMeasurable (T f) μ
  /-- `T` is additive almost everywhere. -/
  add : ∀ f g : α → ℂ, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[μ] T f + T g
  /-- The weak type `(1,1)` bound. -/
  weak : ∀ f : α → ℂ, Integrable f μ → ∀ l : ℝ, 0 < l →
    μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤ ENNReal.ofReal (C₁ / l) * ∫⁻ x, ‖f x‖ₑ ∂μ
  /-- The strong type `(2,2)` bound. -/
  strong : ∀ f : α → ℂ, Integrable f μ →
    ∫⁻ x, ‖T f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal C₂ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ

/-- The hypotheses with constants `C₁, C₂` imply those with constants `|C₁|, |C₂|`. -/
theorem Hyp.abs {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} (hT : Hyp T μ C₁ C₂) : Hyp T μ |C₁| |C₂| where
  aestronglyMeasurable := hT.aestronglyMeasurable
  add := hT.add
  weak := fun f hf l hl ↦
    (hT.weak f hf l hl).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_abs_self C₁) hl.le)) le_rfl)
  strong := fun f hf ↦
    (hT.strong f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self C₂)) le_rfl)

/-! ### The splitting estimate -/

section Splitting

variable {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} {f : α → ℂ}

/-- If `a ≤ b + c` and `λ < a` then `λ/2 < b` or `λ/2 < c` (in `ℝ≥0∞`). -/
theorem lt_half_or_lt_half {a b c : ℝ≥0∞} {l : ℝ} (hl : 0 < l) (hab : a ≤ b + c)
    (h : ENNReal.ofReal l < a) : ENNReal.ofReal (l / 2) < b ∨ ENNReal.ofReal (l / 2) < c := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have : b + c ≤ ENNReal.ofReal l := by
    calc b + c ≤ ENNReal.ofReal (l / 2) + ENNReal.ofReal (l / 2) := add_le_add hcon.1 hcon.2
      _ = ENNReal.ofReal l := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  exact absurd (h.trans_le hab) (not_lt.mpr this)

/-- **The splitting estimate**: for `λ > 0`,
`μ{|Tf| > λ} ≤ 2C₁ λ⁻¹ ∫_{|f|>λ} |f| + 4C₂ λ⁻² ∫_{|f|≤λ} |f|²` (constants `C₁, C₂ ≥ 0`). -/
theorem meas_lt_le (hT : Hyp T μ C₁ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hf : Integrable f μ)
    {l : ℝ} (hl : 0 < l) :
    μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤
      ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) *
          ∫⁻ x, {x | l < ‖f x‖}.indicator (fun x ↦ ‖f x‖ₑ) x ∂μ +
        ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
          ∫⁻ x, {x | ‖f x‖ ≤ l}.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x ∂μ := by
  have hl2 : 0 < l / 2 := by positivity
  set S : Set α := {x | l < ‖f x‖} with hS
  have hSc : Sᶜ = {x | ‖f x‖ ≤ l} := by ext x; simp [hS]
  have hSm : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  set f₁ : α → ℂ := S.indicator f with hf₁
  set f₂ : α → ℂ := Sᶜ.indicator f with hf₂
  have hf₁i : Integrable f₁ μ := hf.indicator₀ hSm
  have hf₂i : Integrable f₂ μ := hf.indicator₀ hSm.compl
  have hsum : f = f₁ + f₂ := by
    funext x; simp only [hf₁, hf₂, Pi.add_apply, indicator_self_add_compl_apply]
  -- `{|Tf| > λ} ⊆ {|Tf₁| > λ/2} ∪ {|Tf₂| > λ/2}` a.e.
  have hsub : μ {x | ENNReal.ofReal l < ‖T f x‖ₑ} ≤
      μ {x | ENNReal.ofReal (l / 2) < ‖T f₁ x‖ₑ} + μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    have hadd := hT.add f₁ f₂ hf₁i hf₂i
    rw [← hsum] at hadd
    filter_upwards [hadd] with x hx hlx
    have hle : ‖T f x‖ₑ ≤ ‖T f₁ x‖ₑ + ‖T f₂ x‖ₑ := by
      rw [hx]; exact eNorm_add_le _ _
    exact lt_half_or_lt_half hl hle hlx
  -- the weak bound for `f₁`
  have h₁ : μ {x | ENNReal.ofReal (l / 2) < ‖T f₁ x‖ₑ} ≤
      ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) *
        ∫⁻ x, S.indicator (fun x ↦ ‖f x‖ₑ) x ∂μ := by
    refine (hT.weak f₁ hf₁i (l / 2) hl2).trans (le_of_eq ?_)
    have e1 : ∫⁻ x, ‖f₁ x‖ₑ ∂μ = ∫⁻ x, S.indicator (fun x ↦ ‖f x‖ₑ) x ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      simp only [hf₁, eNorm_indicator_eq_indicator_eNorm]
    have e2 : ENNReal.ofReal (C₁ / (l / 2)) =
        ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (l ^ (-1 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one]
      congr 1; field_simp
    rw [e1, e2]
  -- Chebyshev and the strong bound for `f₂`
  have h₂ : μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} ≤
      ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
        ∫⁻ x, Sᶜ.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x ∂μ := by
    have hTf₂ : AEMeasurable (fun x ↦ ‖T f₂ x‖ₑ ^ 2) μ :=
      (hT.aestronglyMeasurable f₂ hf₂i).eNorm.pow_const _
    have hε0 : ENNReal.ofReal (l / 2) ^ 2 ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.2 hl2).ne'
    have hεt : ENNReal.ofReal (l / 2) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hcheb := meas_ge_le_lintegral_div hTf₂ hε0 hεt
    have hmono : μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ} ≤
        μ {x | ENNReal.ofReal (l / 2) ^ 2 ≤ ‖T f₂ x‖ₑ ^ 2} := by
      refine measure_mono fun x hx ↦ ?_
      simp only [mem_ofPred_eq] at hx ⊢
      exact pow_le_pow_left hx.le 2
    have e1 : ∫⁻ x, ‖f₂ x‖ₑ ^ 2 ∂μ = ∫⁻ x, Sᶜ.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      simp only [hf₂, eNorm_indicator_eq_indicator_eNorm]
      by_cases hx : x ∈ Sᶜ
      · simp [hx]
      · simp [hx]
    have e2 : (ENNReal.ofReal (l / 2) ^ 2)⁻¹ * ENNReal.ofReal C₂ =
        ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) := by
      rw [← ENNReal.ofReal_pow hl2.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl.le, Real.rpow_natCast]
      field_simp
      ring
    calc μ {x | ENNReal.ofReal (l / 2) < ‖T f₂ x‖ₑ}
        ≤ μ {x | ENNReal.ofReal (l / 2) ^ 2 ≤ ‖T f₂ x‖ₑ ^ 2} := hmono
      _ ≤ (∫⁻ x, ‖T f₂ x‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (l / 2) ^ 2 := hcheb
      _ ≤ (ENNReal.ofReal C₂ * ∫⁻ x, ‖f₂ x‖ₑ ^ 2 ∂μ) / ENNReal.ofReal (l / 2) ^ 2 :=
          ENNReal.div_le_div_right (hT.strong f₂ hf₂i) _
      _ = ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (l ^ (-2 : ℝ)) *
            ∫⁻ x, Sᶜ.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x ∂μ := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, e2, e1]
  rw [← hSc]
  exact hsub.trans (add_le_add h₁ h₂)

end Splitting

/-! ### The one-variable integrals in the layer-cake argument -/

section Inner

variable {p : ℝ}

/-- `∫₀^u t^{p−2} dt = u^{p−1}/(p−1)` in `ℝ≥0∞` form (`p > 1`, `u > 0`). -/
theorem lintegral_Ioo_rpow (hp : 1 < p) {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (p - 2)) =
      ENNReal.ofReal (u ^ (p - 1) / (p - 1)) := by
  have hp2 : -1 < p - 2 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Ioo 0 u) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).1
      (intervalIntegral.intervalIntegrable_rpow' hp2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (Or.inl hp2), Real.zero_rpow (by linarith), sub_zero,
    show p - 2 + 1 = p - 1 by ring]

/-- `∫_u^∞ t^{p−3} dt = u^{p−2}/(2−p)` in `ℝ≥0∞` form (`p < 2`, `u > 0`). -/
theorem lintegral_Ioi_rpow (hp : p < 2) {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Ioi u, ENNReal.ofReal (t ^ (p - 3)) = ENNReal.ofReal (u ^ (p - 2) / (2 - p)) := by
  have hp3 : p - 3 < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp3 hu)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Real.rpow_nonneg (hu.trans ht).le _),
    integral_Ioi_rpow_of_lt hp3 hu, show p - 3 + 1 = p - 2 by ring]
  congr 1
  have : 2 - p ≠ 0 := by linarith
  have : p - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- The inner integral of the first (weak-type) term:
`∫₀^∞ 𝟙_{t < u} u t^{p−2} dt = u^p/(p−1)` for `u ≥ 0`. -/
theorem lintegral_Ioi_lt_rpow (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ t in Ioi (0 : ℝ), (if t < u then ENNReal.ofReal u else 0) * ENNReal.ofReal (t ^ (p - 2)) =
      ENNReal.ofReal (1 / (p - 1)) * ENNReal.ofReal u ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hu.eq_or_lt with rfl | hu
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0, mul_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ite_eq_right (not_lt.2 (le_of_lt ht)), zero_mul]
  have e : ∀ t ∈ Ioi (0 : ℝ),
      (if t < u then ENNReal.ofReal u else 0) * ENNReal.ofReal (t ^ (p - 2)) =
        ENNReal.ofReal u * (Iio u).indicator (fun t ↦ ENNReal.ofReal (t ^ (p - 2))) t := by
    intro t _
    by_cases h : t < u
    · rw [ite_eq_left h, indicator_of_mem (mem_Iio.2 h)]
    · rw [ite_eq_right h, indicator_of_notMem (fun h' ↦ h (mem_Iio.1 h')), zero_mul, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, lintegral_Ioo_rpow hp hu, ENNReal.ofReal_rpow_of_pos hu,
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu, Real.rpow_one,
    show 1 + (p - 1) - 1 = p - 1 by ring]
  ring

/-- The inner integral of the second (strong-type) term:
`∫₀^∞ 𝟙_{u ≤ t} u² t^{p−3} dt = u^p/(2−p)` for `u ≥ 0`, `1 < p < 2`. -/
theorem lintegral_Ioi_le_rpow (hp1 : 1 < p) (hp2 : p < 2) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ t in Ioi (0 : ℝ),
        (if u ≤ t then ENNReal.ofReal u ^ 2 else 0) * ENNReal.ofReal (t ^ (p - 3)) =
      ENNReal.ofReal (1 / (2 - p)) * ENNReal.ofReal u ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hu.eq_or_lt with rfl | hu
  · simp [ENNReal.zero_rpow_of_pos hp0]
  have e : ∀ t ∈ Ioi (0 : ℝ),
      (if u ≤ t then ENNReal.ofReal u ^ 2 else 0) * ENNReal.ofReal (t ^ (p - 3)) =
        ENNReal.ofReal u ^ 2 * (Ici u).indicator (fun t ↦ ENNReal.ofReal (t ^ (p - 3))) t := by
    intro t _
    by_cases h : u ≤ t
    · rw [ite_eq_left h, indicator_of_mem (mem_Ici.2 h)]
    · rw [ite_eq_right h, indicator_of_notMem (fun h' ↦ h (mem_Ici.1 h')), zero_mul, mul_zero]
  have hIci : Ici u ∩ Ioi (0 : ℝ) = Ici u := inter_eq_left.2 fun t ht ↦ hu.trans_le ht
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hIci,
    ← restrict_Ioi_eq_restrict_Ici, lintegral_Ioi_rpow hp2 hu, ← ENNReal.ofReal_pow hu.le,
    ENNReal.ofReal_rpow_of_pos hu, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show p = 2 + (p - 2) by ring, Real.rpow_add hu, show 2 + (p - 2) - 2 = p - 2 by ring,
    Real.rpow_two]
  ring

end Inner

/-! ### The interpolation theorem -/

section Main

variable {T : (α → ℂ) → (α → ℂ)} {C₁ C₂ : ℝ} {f : α → ℂ} {p : ℝ}

/-- **Marcinkiewicz interpolation, explicit constant** (`C₁, C₂ ≥ 0`): for `1 < p < 2` and
integrable `f`, `∫ |Tf|^p ≤ p (2C₁/(p−1) + 4C₂/(2−p)) ∫ |f|^p`. -/
theorem lintegral_rpow_le [SFinite μ] (hT : Hyp T μ C₁ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hp1 : 1 < p) (hp2 : p < 2) (hf : Integrable f μ) :
    ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  have hTf : AEStronglyMeasurable (T f) μ := hT.aestronglyMeasurable f hf
  -- the layer-cake formula
  have hlc : ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x ↦ ‖T f x‖)
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg _) hTf.norm.aemeasurable hp0]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  -- the integrand `F t x` of the double integral
  set F : ℝ → α → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (2 * C₁) *
        ({x | t < ‖f x‖}.indicator (fun x ↦ ‖f x‖ₑ) x * ENNReal.ofReal (t ^ (p - 2))) +
      ENNReal.ofReal (4 * C₂) *
        ({x | ‖f x‖ ≤ t}.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x * ENNReal.ofReal (t ^ (p - 3))) with hF
  -- Step 1: the splitting bound, in integrated form
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) ≤ ∫⁻ x, F t x ∂μ := by
    intro t ht
    have ht : 0 < t := ht
    have hset : {x | t < ‖T f x‖} = {x | ENNReal.ofReal t < ‖T f x‖ₑ} := by
      ext x
      simp only [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    have e1 : ENNReal.ofReal (t ^ (-1 : ℝ)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 2; ring
    have e2 : ENNReal.ofReal (t ^ (-2 : ℝ)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 3)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
      congr 2; ring
    rw [hset]
    calc μ {x | ENNReal.ofReal t < ‖T f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (t ^ (-1 : ℝ)) *
              ∫⁻ x, {x | t < ‖f x‖}.indicator (fun x ↦ ‖f x‖ₑ) x ∂μ +
            ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (t ^ (-2 : ℝ)) *
              ∫⁻ x, {x | ‖f x‖ ≤ t}.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x ∂μ) *
            ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' (meas_lt_le hT hC₁ hC₂ hf ht) le_rfl
      _ = ENNReal.ofReal (2 * C₁) *
            ∫⁻ x, {x | t < ‖f x‖}.indicator (fun x ↦ ‖f x‖ₑ) x * ENNReal.ofReal (t ^ (p - 2)) ∂μ +
          ENNReal.ofReal (4 * C₂) *
            ∫⁻ x, {x | ‖f x‖ ≤ t}.indicator (fun x ↦ ‖f x‖ₑ ^ 2) x *
              ENNReal.ofReal (t ^ (p - 3)) ∂μ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← e1, ← e2]
          ring
      _ ≤ ∫⁻ x, F t x ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact le_lintegral_add _ _
  -- Step 2: measurability of the integrand on the product space, and Tonelli
  have hFmeas : AEMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    have h1 : AEMeasurable (fun z : ℝ × α ↦ ‖f z.2‖) ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hf.aestronglyMeasurable.norm.aemeasurable.comp_snd
    have h1e : AEMeasurable (fun z : ℝ × α ↦ ‖f z.2‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hf.aestronglyMeasurable.eNorm.comp_snd
    have hS₁ : NullMeasurableSet {z : ℝ × α | z.1 < ‖f z.2‖}
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      nullMeasurableSet_lt measurable_fst.aemeasurable h1
    have hS₂ : NullMeasurableSet {z : ℝ × α | ‖f z.2‖ ≤ z.1}
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      nullMeasurableSet_le h1 measurable_fst.aemeasurable
    have h3 : Measurable (fun z : ℝ × α ↦ ENNReal.ofReal (z.1 ^ (p - 2))) :=
      (measurable_fst.pow_const _).ennreal_ofReal
    have h4 : Measurable (fun z : ℝ × α ↦ ENNReal.ofReal (z.1 ^ (p - 3))) :=
      (measurable_fst.pow_const _).ennreal_ofReal
    have : Function.uncurry F = fun z : ℝ × α ↦
        ENNReal.ofReal (2 * C₁) *
            ({z : ℝ × α | z.1 < ‖f z.2‖}.indicator (fun z ↦ ‖f z.2‖ₑ) z *
              ENNReal.ofReal (z.1 ^ (p - 2))) +
          ENNReal.ofReal (4 * C₂) *
            ({z : ℝ × α | ‖f z.2‖ ≤ z.1}.indicator (fun z ↦ ‖f z.2‖ₑ ^ 2) z *
              ENNReal.ofReal (z.1 ^ (p - 3))) := by
      funext ⟨t, x⟩
      simp only [Function.uncurry_apply_pair, hF, indicator_apply, mem_ofPred_eq]
    rw [this]
    exact (((h1e.indicator₀ hS₁).mul h3.aemeasurable).const_mul _).add
      ((((h1e.pow_const 2).indicator₀ hS₂).mul h4.aemeasurable).const_mul _)
  have hswap : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F t x) ∂μ :=
    lintegral_lintegral_swap hFmeas
  -- Step 3: the inner integral
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (1 / (p - 1)) +
    ENNReal.ofReal (4 * C₂) * ENNReal.ofReal (1 / (2 - p)) with hK
  have hKt : K ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hinner : ∀ x, ∫⁻ t in Ioi (0 : ℝ), F t x = K * ‖f x‖ₑ ^ p := by
    intro x
    simp only [hF, indicator_apply, mem_ofPred_eq]
    rw [← ofReal_norm (f x)]
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (2 * C₁) *
        ((if t < ‖f x‖ then ENNReal.ofReal ‖f x‖ else 0) * ENNReal.ofReal (t ^ (p - 2))) :=
      ((Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const).mul (measurable_id.pow_const _).ennreal_ofReal).const_mul _
    rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_lt_rpow hp1 (norm_nonneg _),
      lintegral_Ioi_le_rpow hp1 hp2 (norm_nonneg _), hK]
    ring
  -- Step 4: the constant
  have eK : ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) = ENNReal.ofReal p * K := by
    rw [hK, ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_add (by positivity) (by positivity),
      div_eq_mul_one_div (2 * C₁), div_eq_mul_one_div (4 * C₂),
      ENNReal.ofReal_mul (p := 2 * C₁) (by positivity),
      ENNReal.ofReal_mul (p := 4 * C₂) (by positivity)]
  calc ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ
      = ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (t ^ (p - 1)) := hlc
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ := by
        gcongr ENNReal.ofReal p * ?_
        exact setLIntegral_mono' measurableSet_Ioi hbound
    _ = ENNReal.ofReal p * ∫⁻ x, K * ‖f x‖ₑ ^ p ∂μ := by
        rw [hswap]; congr 1; exact lintegral_congr hinner
    _ = ENNReal.ofReal (p * (2 * C₁ / (p - 1) + 4 * C₂ / (2 - p))) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
        rw [lintegral_const_mul' _ _ hKt, eK, mul_assoc]

end Main

/-- **Marcinkiewicz interpolation**: for `1 < p < 2` there is `C = C(p, C₁, C₂)` with
`∫ |Tf|^p ≤ C ∫ |f|^p` for every integrable `f` (both sides possibly `∞`). -/
theorem exists_lintegral_rpow_le [SFinite μ] (C₁ C₂ : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : (α → ℂ) → (α → ℂ), Hyp T μ C₁ C₂ → ∀ f : α → ℂ, Integrable f μ →
      ∫⁻ x, ‖T f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 2 - p := by linarith
  refine ⟨p * (2 * |C₁| / (p - 1) + 4 * |C₂| / (2 - p)), ?_, fun T hT f hf ↦
    lintegral_rpow_le hT.abs (abs_nonneg _) (abs_nonneg _) hp1 hp2 hf⟩
  exact mul_nonneg (by linarith) (add_nonneg (div_nonneg (by positivity) hp1'.le)
    (div_nonneg (by positivity) hp2'.le))

end MarcinkiewiczWeak11
end

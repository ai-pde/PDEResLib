import PDEResLib.Toolkit.FunctionalInequalities.Elementary
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Interpolation of `Lᵖ` norms

Hölder's inequality in *geometric-mean form* and the resulting interpolation inequality between
Lebesgue norms (`pde_latex/PDE/Inequalities/ClassicalInequalities.tex`):

* `Inequalities.lintegral_rpow_mul_rpow_le` —
  `∫ Fᶿ G^{1−θ} ≤ (∫ F)ᶿ (∫ G)^{1−θ}` for `0 < θ < 1` (Hölder with exponents `1/θ`, `1/(1−θ)`);
* `Inequalities.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` —
  if `1/r = a/p + (1−a)/q` with `0 ≤ a ≤ 1` (exponents in `ℝ≥0∞`, `1/∞ = 0`), then
  `‖u‖_{L^r} ≤ ‖u‖_{L^p}^a ‖u‖_{L^q}^{1−a}`; the endpoints `p = ∞` or `q = ∞` are included;
* `Inequalities.exists_inv_eq_ofReal_mul_inv_add` — such an `a` exists whenever `p ≤ r ≤ q`, and
  `Inequalities.eLpNorm_le_add_of_le_of_le` — then `‖u‖_{L^r} ≤ ‖u‖_{L^p} + ‖u‖_{L^q}`;
* `Inequalities.MemLp.interpolate` — `u ∈ Lᵖ ∩ Lᑫ ⇒ u ∈ Lʳ`, with the same bound.

The proof of the `eLpNorm` version writes `|u|^r = |u|^{ar} |u|^{(1−a)r}` and applies Hölder
(`eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm`) with the conjugate exponents `p/(ar)` and
`q/((1−a)r)`, then takes `r`-th roots.
-/

open MeasureTheory ENNReal

namespace Inequalities

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder's inequality in geometric-mean form**: for `0 < θ < 1`,
`∫ Fᶿ G^{1−θ} ≤ (∫ F)ᶿ (∫ G)^{1−θ}`. -/
theorem lintegral_rpow_mul_rpow_le {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hG : AEMeasurable G μ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫⁻ x, F x ^ θ * G x ^ (1 - θ) ∂μ ≤ (∫⁻ x, F x ∂μ) ^ θ * (∫⁻ x, G x ∂μ) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ hθ0]; linarith
    · simp only [one_div, inv_inv]; ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hF.pow_const θ) (hG.pow_const (1 - θ))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne',
    mul_one_div_cancel h1θ.ne', ENNReal.rpow_one, one_div_one_div] at h
  exact h

/-- Cauchy–Schwarz for two functions against a common nonnegative weight. -/
theorem lintegral_mul_mul_le {w F G : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ x, w x * (F x * G x) ∂μ ≤
      (∫⁻ x, w x * F x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, w x * G x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := lintegral_rpow_mul_rpow_le (θ := 1 / 2)
    (hw.mul (hF.pow_const (2 : ℝ))) (hw.mul (hG.pow_const (2 : ℝ)))
    (by norm_num) (by norm_num)
  rw [show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num] at h
  refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) h
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  rw [show w x ^ (1 / 2 : ℝ) * F x * (w x ^ (1 / 2 : ℝ) * G x) =
    (w x ^ (1 / 2 : ℝ) * w x ^ (1 / 2 : ℝ)) * (F x * G x) by ac_rfl,
    ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E]

/-- **Interpolation of `Lᵖ` norms.** If `1/r = a/p + (1−a)/q` with `0 ≤ a ≤ 1` (exponents in
`ℝ≥0∞`, with the convention `1/∞ = 0`) and `p, q ≠ 0`, then
`‖f‖_{L^r} ≤ ‖f‖_{L^p}^a ‖f‖_{L^q}^{1−a}`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow {f : α → E} (hf : AEStronglyMeasurable f μ)
    {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) :
    eLpNorm f r μ ≤ eLpNorm f p μ ^ a * eLpNorm f q μ ^ (1 - a) := by
  -- endpoint `a = 0`: `r = q`
  rcases ha0.eq_or_lt with rfl | ha0'
  · have hrq : r = q := by
      rw [← inv_inj]; rw [hr]; simp
    subst hrq; simp
  -- endpoint `a = 1`: `r = p`
  rcases ha1.eq_or_lt with rfl | ha1'
  · have hrp : r = p := by
      rw [← inv_inj]; rw [hr]; simp
    subst hrp; simp
  have h1a : 0 < 1 - a := by linarith
  have hoa : ENNReal.ofReal a ≠ 0 := by simpa using ha0'
  have ho1a : ENNReal.ofReal (1 - a) ≠ 0 := by simpa using h1a
  -- case `r = ∞`: then `p = q = ∞` and the bound is an identity
  by_cases hrT : r = ⊤
  · subst hrT
    rw [inv_top, eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at hr
    have hpT : p = ⊤ := ENNReal.inv_eq_zero.mp (hr.1.resolve_left hoa)
    have hqT : q = ⊤ := ENNReal.inv_eq_zero.mp (hr.2.resolve_left ho1a)
    subst hpT; subst hqT
    rw [← ENNReal.rpow_add_of_nonneg a (1 - a) ha0'.le h1a.le, add_sub_cancel, ENNReal.rpow_one]
  -- main case: `0 < a < 1`, `r < ∞`
  have hr0 : r ≠ 0 := by
    intro h0; subst h0
    rw [ENNReal.inv_zero, eq_comm, ENNReal.add_eq_top] at hr
    rcases hr with h | h
    · rw [ENNReal.mul_eq_top] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hp (ENNReal.inv_eq_top.mp h)
      · exact ENNReal.ofReal_ne_top h
    · rw [ENNReal.mul_eq_top] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hq (ENNReal.inv_eq_top.mp h)
      · exact ENNReal.ofReal_ne_top h
  set R : ℝ := r.toReal with hRdef
  have hRpos : 0 < R := ENNReal.toReal_pos hr0 hrT
  have hoR : ENNReal.ofReal R = r := ENNReal.ofReal_toReal hrT
  set A : ℝ := a * R with hAdef
  set B : ℝ := (1 - a) * R with hBdef
  have hApos : 0 < A := mul_pos ha0' hRpos
  have hBpos : 0 < B := mul_pos h1a hRpos
  have hoA0 : ENNReal.ofReal A ≠ 0 := by simpa using hApos
  have hoB0 : ENNReal.ofReal B ≠ 0 := by simpa using hBpos
  -- conjugate exponents `p' = p/A`, `q' = q/B`
  have htriple : (p / ENNReal.ofReal A).HolderTriple (q / ENNReal.ofReal B) 1 := by
    refine ⟨?_⟩
    rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hoA0),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hoB0), inv_one,
      div_eq_mul_inv, div_eq_mul_inv, hAdef, hBdef, ENNReal.ofReal_mul ha0'.le,
      ENNReal.ofReal_mul h1a.le, hoR, mul_assoc, mul_assoc, mul_comm r, mul_comm r, ← mul_assoc,
      ← mul_assoc, ← add_mul, ← hr]
    exact ENNReal.inv_mul_cancel hr0 hrT
  -- measurability of the two factors
  have hmA : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ A) μ :=
    (Real.continuous_rpow_const hApos.le).comp_aestronglyMeasurable hf.norm
  have hmB : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ B) μ :=
    (Real.continuous_rpow_const hBpos.le).comp_aestronglyMeasurable hf.norm
  -- Hölder for the product `|f|^A * |f|^B`
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ) (p := p / ENNReal.ofReal A)
    (q := q / ENNReal.ofReal B) (r := 1) (fun s t : ℝ ↦ s * t) 1 continuous_mul hmA hmB
    (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_mul]) (hpqr := htriple)
  -- rewrite the three norms
  have hprod : (fun x ↦ ‖f x‖ ^ A * ‖f x‖ ^ B) = fun x ↦ ‖f x‖ ^ R := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hApos.le hBpos.le]
    congr 1; rw [hAdef, hBdef]; ring
  rw [hprod, eLpNorm_norm_rpow f (by fun_prop) hRpos, eLpNorm_norm_rpow f (by fun_prop) hApos,
    eLpNorm_norm_rpow f (by fun_prop) hBpos,
    one_mul, hoR, ENNReal.div_mul_cancel hoA0 ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel hoB0 ENNReal.ofReal_ne_top, ENNReal.coe_one, one_mul] at hH
  -- take `R`-th roots
  have hroot := ENNReal.rpow_le_rpow hH (le_of_lt (one_div_pos.mpr hRpos))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hRpos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hRpos)), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hAdef, hBdef, mul_one_div, mul_one_div, mul_div_assoc,
    div_self hRpos.ne', mul_one, mul_div_assoc, div_self hRpos.ne', mul_one] at hroot
  exact hroot

/-- **The interpolation parameter.** For `0 < p ≤ r ≤ q` there is `a ∈ [0, 1]` with
`1/r = a/p + (1 - a)/q`, and `a > 0` if `r < q`. -/
theorem exists_inv_eq_ofReal_mul_inv_add {p q r : ℝ≥0∞} (hp : p ≠ 0) (hpr : p ≤ r) (hrq : r ≤ q) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (r < q → 0 < a) ∧
      r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹ := by
  rcases hrq.eq_or_lt with rfl | hrq'
  · exact ⟨0, by simp⟩
  have ht {s : ℝ≥0∞} (hs : p ≤ s) : s⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (hp.bot_lt.trans_le hs).ne'
  have hR := (ENNReal.toReal_lt_toReal (ht (hpr.trans hrq)) (ht hpr)).2 (ENNReal.inv_lt_inv.2 hrq')
  have hP := (ENNReal.toReal_le_toReal (ht hpr) (ht le_rfl)).2 (ENNReal.inv_le_inv.2 hpr)
  have hd : 0 < p⁻¹.toReal - q⁻¹.toReal := by linarith
  have ha := div_pos (sub_pos.2 hR) hd
  have ha1 := (div_le_one hd).2 (sub_le_sub_right hP q⁻¹.toReal)
  have hm := div_mul_cancel₀ (r⁻¹.toReal - q⁻¹.toReal) hd.ne'
  set a := (r⁻¹.toReal - q⁻¹.toReal) / (p⁻¹.toReal - q⁻¹.toReal)
  refine ⟨a, ha.le, ha1, fun _ ↦ ha, ?_⟩
  rw [← ENNReal.ofReal_toReal (ht hpr), ← ENNReal.ofReal_toReal (ht le_rfl),
    ← ENNReal.ofReal_toReal (ht (hpr.trans hrq)), ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_mul (sub_nonneg.2 ha1), ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (sub_nonneg.2 ha1) ENNReal.toReal_nonneg)]
  congr 1
  linear_combination -hm

/-- **`Lᵖ ∩ Lᑫ ⊆ Lʳ` with additive constants**: `‖f‖_{L^r} ≤ ‖f‖_{L^p} + ‖f‖_{L^q}` for
`0 < p ≤ r ≤ q`. -/
theorem eLpNorm_le_add_of_le_of_le {f : α → E} (hf : AEStronglyMeasurable f μ) {p q r : ℝ≥0∞}
    (hp : p ≠ 0) (hpr : p ≤ r) (hrq : r ≤ q) :
    eLpNorm f r μ ≤ eLpNorm f p μ + eLpNorm f q μ := by
  obtain ⟨a, ha0, ha1, -, ha⟩ := exists_inv_eq_ofReal_mul_inv_add hp hpr hrq
  refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hf hp ((hp.bot_lt.trans_le (hpr.trans hrq)).ne')
    ha0 ha1 ha).trans ?_
  rw [mul_comm, add_comm]
  exact PDEResLib.rpow_mul_rpow_le_add _ _ ha0 ha1

/-- **`Lᵖ ∩ Lᑫ ⊆ Lʳ` with the interpolation bound.** -/
theorem MemLp.interpolate {f : α → E} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0)
    (hfp : MemLp f p μ) (hfq : MemLp f q μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) :
    MemLp f r μ ∧ eLpNorm f r μ ≤ eLpNorm f p μ ^ a * eLpNorm f q μ ^ (1 - a) := by
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hfp.aestronglyMeasurable hp hq ha0 ha1 hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [ENNReal.inv_zero] at hr
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hp),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hq)⟩ hr.symm
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hr0).2 (lt_of_le_of_lt h ?_), h⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha0 hfp.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hfq.eLpNorm_ne_top)

/-- Real-valued form of the interpolation bound. -/
theorem toReal_eLpNorm_le_of_interpolate {f : α → E} {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0)
    (hfp : MemLp f p μ) (hfq : MemLp f q μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r⁻¹ = ENNReal.ofReal a * p⁻¹ + ENNReal.ofReal (1 - a) * q⁻¹) :
    (eLpNorm f r μ).toReal ≤ (eLpNorm f p μ).toReal ^ a * (eLpNorm f q μ).toReal ^ (1 - a) := by
  have h := (MemLp.interpolate hp hq hfp hfq ha0 ha1 hr).2
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha0 hfp.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hfq.eLpNorm_ne_top)).ne h

end Inequalities

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convergence in `L²` and continuity of products, norms and pairings

Function-level facts about convergence in `L²(μ)` (stated with `eLpNorm`), used when an
estimate proved for smooth approximants is passed to the limit:

* `L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq`: `‖f‖_{L²} = √(∫ ‖f‖²)`, and the
  vector-valued `L²`-convergence criterion `tendsto_eLpNorm_two_of_tendsto_integral_norm_sq`;
* `L2Convergence.integral_abs_mul_le`: `∫ |a||b| ≤ ‖a‖_{L²} ‖b‖_{L²}` (Hölder);
* `L2Convergence.tendsto_integral_mul`: `f n → f`, `g n → g` in `L²` imply
  `∫ f n · g n → ∫ f · g` (and `tendsto_integral_abs_mul_abs` for `∫ |f n||g n|`);
* `L2Convergence.tendsto_integral_norm_sq`: `∫ ‖f n‖² → ∫ ‖f‖²`.
* `PDEResLib.integrable_inner_of_memLp`: `⟪f, g⟫` is integrable for `f, g ∈ L²`.

The facts which hold for every exponent `p` are in `LpCauchyLimit.lean` and
`LpLimitUniqueness.lean`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace L2Convergence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]

/-- `‖f‖_{L²(μ)} = √(∫ ‖f‖²)` for `f ∈ L²(μ)`. -/
theorem toReal_eLpNorm_two_eq_sqrt_integral_norm_sq {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-- `∫ ‖f‖² = ‖f‖_{L²}²` for `f ∈ L²(μ)`. -/
theorem integral_norm_sq_eq_sq_toReal_eLpNorm_two {f : α → E} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf,
    Real.sq_sqrt (integral_nonneg fun x ↦ by positivity)]

/-- `∫ ‖f‖² ≤ c² ∫ ‖g‖²` in `L²` norms: `‖f‖₂ ≤ c ‖g‖₂`. -/
theorem eLpNorm_two_le_of_integral_norm_sq_le {α G H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {f : α → G} {g : α → H} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, ‖f x‖ ^ 2 ∂ν ≤ c ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂ν) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal c * eLpNorm g 2 ν := by
  rw [integral_norm_sq_eq_sq_toReal_eLpNorm_two hf,
    integral_norm_sq_eq_sq_toReal_eLpNorm_two hg, ← mul_pow,
    sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)] at h
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- `∫ f² = ‖f‖_{L²}²` for a real `f ∈ L²(μ)`. -/
theorem integral_sq_eq_sq_toReal_eLpNorm_two {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← integral_norm_sq_eq_sq_toReal_eLpNorm_two hf]
  simp [Real.norm_eq_abs, sq_abs]

/-- If `∫ ‖F i‖² → 0` and the `F i` are eventually in `L²`, then `‖F i‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral_norm_sq {ι : Type*} {l : Filter ι}
    {F : ι → α → E} (hF : ∀ᶠ i in l, MemLp (F i) 2 μ)
    (h : Tendsto (fun i ↦ ∫ x, ‖F i x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) 2 μ) l (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal h.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hF] with i hi
  rw [← toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hi, ENNReal.ofReal_toReal hi.eLpNorm_ne_top]

/-- Real version: if `∫ (F i)² → 0` and the `F i` are eventually in `L²`, then `‖F i‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral_sq {ι : Type*} {l : Filter ι}
    {F : ι → α → ℝ} (hF : ∀ᶠ i in l, MemLp (F i) 2 μ)
    (h : Tendsto (fun i ↦ ∫ x, F i x ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) 2 μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_two_of_tendsto_integral_norm_sq hF ?_
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- `‖f n‖_{L²} → ‖f‖_{L²}` (real values) when `f n → f` in `L²`. -/
theorem tendsto_toReal_eLpNorm_two {ι : Type*} {l : Filter ι} {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (f n) 2 μ).toReal) l (𝓝 (eLpNorm f₀ 2 μ).toReal) := by
  simpa only [Lp.norm_toLp] using
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 hL).norm

/-- `∫ ‖f n‖² → ∫ ‖f‖²` when `f n → f` in `L²`. -/
theorem tendsto_integral_norm_sq {ι : Type*} {l : Filter ι} {f : ι → α → E} {f₀ : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2 ∂μ) l (𝓝 (∫ x, ‖f₀ x‖ ^ 2 ∂μ)) := by
  have := (tendsto_toReal_eLpNorm_two hf hf₀ hL).pow 2
  simp_rw [integral_norm_sq_eq_sq_toReal_eLpNorm_two (hf _),
    integral_norm_sq_eq_sq_toReal_eLpNorm_two hf₀]
  exact this

/-- `∫ (f n)² → ∫ f²` when `f n → f` in `L²` (real-valued). -/
theorem tendsto_integral_sq {ι : Type*} {l : Filter ι} {f : ι → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x ^ 2 ∂μ) l (𝓝 (∫ x, f₀ x ^ 2 ∂μ)) := by
  simpa using tendsto_integral_norm_sq hf hf₀ hL

/-- **Hölder (`p = q = 2`)**: `∫ |a||b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem integral_abs_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, |a x| * |b x| ∂μ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have hab : AEStronglyMeasurable (fun x ↦ a x * b x) μ :=
    ha.aestronglyMeasurable.mul hb.aestronglyMeasurable
  simp_rw [← abs_mul, ← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hab, ← eLpNorm_one_eq_lintegral_eNorm hab,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) ha.aestronglyMeasurable hb.aestronglyMeasurable)

/-- `|∫ a b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem abs_integral_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  refine (abs_integral_le_integral_abs).trans ?_
  simpa using integral_abs_mul_le ha hb

/-- The product of the absolute values of two real `L²` functions is integrable. -/
theorem integrable_abs_mul_abs {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x ↦ |a x| * |b x|) μ := by
  have := MemLp.integrable_mul ha hb
  simpa [← abs_mul] using this.abs

/-- **Continuity of the `L²` pairing**: if `f n → f` and `g n → g` in `L²(μ)`, then
`∫ f n · g n → ∫ f · g`. -/
theorem tendsto_integral_mul {ι : Type*} {l : Filter ι} {f g : ι → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hfL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) l (𝓝 0))
    (hgL : Tendsto (fun n ↦ eLpNorm (g n - g₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * g n x ∂μ) l (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have key {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      inner ℝ (hb.toLp b) (ha.toLp a) = ∫ x, a x * b x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  simpa only [key] using ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).2 hgL).inner (𝕜 := ℝ)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 hfL)

/-- `|f n| → |f|` in `L²` when `f n → f` in `L²` (real-valued). -/
theorem tendsto_eLpNorm_abs_sub {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf₀ : AEStronglyMeasurable f₀ μ)
    (hL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ |f n x|) - fun x ↦ |f₀ x|) 2 μ) atTop (𝓝 0) := by
  refine tendsto_nhds_bot_mono' hL fun n ↦ ?_
  refine eLpNorm_mono ((hf n).norm.sub hf₀.norm) fun x ↦ ?_
  exact abs_abs_sub_abs_le _ _

/-- `|f| ∈ L²` for a real `f ∈ L²`. -/
theorem memLp_abs {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x ↦ |f x|) 2 μ := by
  simpa [Real.norm_eq_abs] using hf.norm

/-- If `f n → f` and `g n → g` in `L²(μ)`, then `∫ |f n| |g n| → ∫ |f| |g|`. -/
theorem tendsto_integral_abs_mul_abs {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hfL : Tendsto (fun n ↦ eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0))
    (hgL : Tendsto (fun n ↦ eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |f n x| * |g n x| ∂μ) atTop (𝓝 (∫ x, |f₀ x| * |g₀ x| ∂μ)) :=
  tendsto_integral_mul (f := fun n x ↦ |f n x|) (g := fun n x ↦ |g n x|)
    (fun n ↦ memLp_abs (hf n)) (fun n ↦ memLp_abs (hg n)) (memLp_abs hf₀) (memLp_abs hg₀)
    (tendsto_eLpNorm_abs_sub (fun n ↦ (hf n).aestronglyMeasurable) hf₀.aestronglyMeasurable hfL)
    (tendsto_eLpNorm_abs_sub (fun n ↦ (hg n).aestronglyMeasurable) hg₀.aestronglyMeasurable hgL)

end L2Convergence

namespace PDEResLib

/-- The inner product of two square integrable functions is integrable. -/
theorem integrable_inner_of_memLp {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a b : α → V} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) : Integrable (fun x ↦ inner ℝ (a x) (b x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2]

end PDEResLib

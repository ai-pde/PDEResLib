import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence in `L²` and continuity of products, norms and pairings

Function-level facts about convergence in `L²(μ)` (stated with `eLpNorm`), used when an
estimate proved for smooth approximants is passed to the limit:

* `L2Convergence.toReal_eLpNorm_two_eq_sqrt_integral_norm_sq`: `‖f‖_{L²} = √(∫ ‖f‖²)`, and the
  vector-valued `L²`-convergence criterion `tendsto_eLpNorm_two_of_tendsto_integral_norm_sq`;
* `L2Convergence.integral_abs_mul_le`: `∫ |a||b| ≤ ‖a‖_{L²} ‖b‖_{L²}` (Hölder);
* `L2Convergence.tendsto_integral_mul`: `f n → f`, `g n → g` in `L²` imply
  `∫ f n · g n → ∫ f · g` (and `tendsto_integral_abs_mul_abs` for `∫ |f n||g n|`);
* `L2Convergence.tendsto_integral_norm_sq`: `∫ ‖f n‖² → ∫ ‖f‖²`;
* `L2Convergence.cauchy_eLpNorm_sub_of_tendsto`: an `L^p`-convergent sequence is `L^p`-Cauchy;
* `L2Convergence.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae`: the `L^p` limit agrees a.e. with an
  a.e. pointwise limit.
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
    Real.sq_sqrt (integral_nonneg fun x => by positivity)]

/-- `∫ f² = ‖f‖_{L²}²` for a real `f ∈ L²(μ)`. -/
theorem integral_sq_eq_sq_toReal_eLpNorm_two {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← integral_norm_sq_eq_sq_toReal_eLpNorm_two hf]
  simp [Real.norm_eq_abs, sq_abs]

/-- If `∫ ‖F i‖² → 0` and the `F i` are eventually in `L²`, then `‖F i‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral_norm_sq {ι : Type*} {l : Filter ι}
    {F : ι → α → E} (hF : ∀ᶠ i in l, MemLp (F i) 2 μ)
    (h : Tendsto (fun i => ∫ x, ‖F i x‖ ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) 2 μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ENNReal.ofReal (Real.sqrt (∫ x, ‖F i x‖ ^ 2 ∂μ))) l (𝓝 0) := by
    have hs : Tendsto (fun i => Real.sqrt (∫ x, ‖F i x‖ ^ 2 ∂μ)) l (𝓝 0) := by
      simpa using h.sqrt
    simpa using ENNReal.tendsto_ofReal hs
  refine h1.congr' ?_
  filter_upwards [hF] with i hi
  rw [← toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hi, ENNReal.ofReal_toReal hi.eLpNorm_ne_top]

/-- Real version: if `∫ (F i)² → 0` and the `F i` are eventually in `L²`, then `‖F i‖_{L²} → 0`. -/
theorem tendsto_eLpNorm_two_of_tendsto_integral_sq {ι : Type*} {l : Filter ι}
    {F : ι → α → ℝ} (hF : ∀ᶠ i in l, MemLp (F i) 2 μ)
    (h : Tendsto (fun i => ∫ x, F i x ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) 2 μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_two_of_tendsto_integral_norm_sq hF ?_
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- `‖f n‖_{L²} → ‖f‖_{L²}` (real values) when `f n → f` in `L²`. -/
theorem tendsto_toReal_eLpNorm_two {f : ℕ → α → E} {f₀ : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 (eLpNorm f₀ 2 μ).toReal) := by
  have ha : Tendsto (fun n => (eLpNorm (f n - f₀) 2 μ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    simpa [Function.comp_def] using this
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) ha
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have hfin := (hf n).eLpNorm_ne_top
  have hfin₀ := hf₀.eLpNorm_ne_top
  have hfin' := ((hf n).sub hf₀).eLpNorm_ne_top
  constructor
  · have h1 : eLpNorm (f n) 2 μ ≤ eLpNorm (f n - f₀) 2 μ + eLpNorm f₀ 2 μ := by
      have := eLpNorm_add_le (f := f n - f₀) (g := f₀) (μ := μ)
        (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      simpa using this
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin', hfin₀⟩) h1
    rw [ENNReal.toReal_add hfin' hfin₀] at this
    linarith
  · have h1 : eLpNorm f₀ 2 μ ≤ eLpNorm (f n - f₀) 2 μ + eLpNorm (f n) 2 μ := by
      have := eLpNorm_add_le (f := f₀ - f n) (g := f n) (μ := μ)
        (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      rw [show f₀ - f n + f n = f₀ by abel] at this
      rwa [← neg_sub (f n) f₀, eLpNorm_neg] at this
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin', hfin⟩) h1
    rw [ENNReal.toReal_add hfin' hfin] at this
    linarith

/-- `∫ ‖f n‖² → ∫ ‖f‖²` when `f n → f` in `L²`. -/
theorem tendsto_integral_norm_sq {f : ℕ → α → E} {f₀ : α → E}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f₀ x‖ ^ 2 ∂μ)) := by
  have := (tendsto_toReal_eLpNorm_two hf hf₀ hL).pow 2
  simp_rw [integral_norm_sq_eq_sq_toReal_eLpNorm_two (hf _),
    integral_norm_sq_eq_sq_toReal_eLpNorm_two hf₀]
  exact this

/-- `∫ (f n)² → ∫ f²` when `f n → f` in `L²` (real-valued). -/
theorem tendsto_integral_sq {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (hL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f₀ x ^ 2 ∂μ)) := by
  have := tendsto_integral_norm_sq hf hf₀ hL
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- **Hölder (`p = q = 2`)**: `∫ |a||b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem integral_abs_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, |a x| * |b x| ∂μ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have hab : AEStronglyMeasurable (fun x => a x * b x) μ :=
    ha.aestronglyMeasurable.mul hb.aestronglyMeasurable
  have h1 : ∫ x, |a x| * |b x| ∂μ = ∫ x, ‖a x * b x‖ ∂μ := by
    congr 1; funext x; rw [Real.norm_eq_abs, abs_mul]
  rw [h1, integral_norm_eq_lintegral_enorm hab, ← eLpNorm_one_eq_lintegral_enorm (by fun_prop)]
  have h2 : eLpNorm (fun x => a x * b x) 1 μ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ha.aestronglyMeasurable
      hb.aestronglyMeasurable
    exact this
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top) h2

/-- `|∫ a b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem abs_integral_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  refine (abs_integral_le_integral_abs).trans ?_
  simp_rw [abs_mul]
  exact integral_abs_mul_le ha hb

/-- The product of the absolute values of two real `L²` functions is integrable. -/
theorem integrable_abs_mul_abs {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => |a x| * |b x|) μ := by
  have := MemLp.integrable_mul ha hb
  simpa [← abs_mul] using this.abs

/-- **Continuity of the `L²` pairing**: if `f n → f` and `g n → g` in `L²(μ)`, then
`∫ f n · g n → ∫ f · g`. -/
theorem tendsto_integral_mul {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hfL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0))
    (hgL : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have ha : Tendsto (fun n => (eLpNorm (f n - f₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfL
  have hb : Tendsto (fun n => (eLpNorm (g n - g₀) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgL
  have hgn : Tendsto (fun n => (eLpNorm (g n) 2 μ).toReal) atTop (𝓝 (eLpNorm g₀ 2 μ).toReal) :=
    tendsto_toReal_eLpNorm_two hg hg₀ hgL
  rw [← tendsto_sub_nhds_zero_iff]
  have hbound : Tendsto (fun n => (eLpNorm (f n - f₀) 2 μ).toReal * (eLpNorm (g n) 2 μ).toReal +
      (eLpNorm f₀ 2 μ).toReal * (eLpNorm (g n - g₀) 2 μ).toReal) atTop (𝓝 0) := by
    have := (ha.mul hgn).add ((tendsto_const_nhds (x := (eLpNorm f₀ 2 μ).toReal)).mul hb)
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hbound
  have e : ∫ x, f n x * g n x ∂μ - ∫ x, f₀ x * g₀ x ∂μ =
      ∫ x, (f n x - f₀ x) * g n x ∂μ + ∫ x, f₀ x * (g n x - g₀ x) ∂μ := by
    have i1 : Integrable (fun x => (f n x - f₀ x) * g n x) μ :=
      MemLp.integrable_mul ((hf n).sub hf₀) (hg n)
    have i2 : Integrable (fun x => f₀ x * (g n x - g₀ x)) μ :=
      MemLp.integrable_mul hf₀ ((hg n).sub hg₀)
    have i3 : Integrable (fun x => f n x * g n x) μ := MemLp.integrable_mul (hf n) (hg n)
    have i4 : Integrable (fun x => f₀ x * g₀ x) μ := MemLp.integrable_mul hf₀ hg₀
    rw [← integral_add i1 i2, ← integral_sub i3 i4]
    congr 1; funext x; ring
  rw [Real.norm_eq_abs, e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_integral_mul_le ((hf n).sub hf₀) (hg n)
  · exact abs_integral_mul_le hf₀ ((hg n).sub hg₀)

/-- `|f n| → |f|` in `L²` when `f n → f` in `L²` (real-valued). -/
theorem tendsto_eLpNorm_abs_sub {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hf₀ : AEStronglyMeasurable f₀ μ)
    (hL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => |f n x|) - fun x => |f₀ x|) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ => zero_le)
    fun n => ?_
  refine eLpNorm_mono ((hf n).norm.sub hf₀.norm) fun x => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_abs_sub_abs_le _ _

/-- `|f| ∈ L²` for a real `f ∈ L²`. -/
theorem memLp_abs {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x => |f x|) 2 μ := by
  simpa [Real.norm_eq_abs] using hf.norm

/-- If `f n → f` and `g n → g` in `L²(μ)`, then `∫ |f n| |g n| → ∫ |f| |g|`. -/
theorem tendsto_integral_abs_mul_abs {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hfL : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0))
    (hgL : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |f n x| * |g n x| ∂μ) atTop (𝓝 (∫ x, |f₀ x| * |g₀ x| ∂μ)) :=
  tendsto_integral_mul (f := fun n x => |f n x|) (g := fun n x => |g n x|)
    (fun n => memLp_abs (hf n)) (fun n => memLp_abs (hg n)) (memLp_abs hf₀) (memLp_abs hg₀)
    (tendsto_eLpNorm_abs_sub (fun n => (hf n).aestronglyMeasurable) hf₀.aestronglyMeasurable hfL)
    (tendsto_eLpNorm_abs_sub (fun n => (hg n).aestronglyMeasurable) hg₀.aestronglyMeasurable hgL)

/-- An `L^p`-convergent sequence is `L^p`-Cauchy (in the form used by
`LpCauchyLimit.exists_memLp_tendsto_eLpNorm_sub`). -/
theorem cauchy_eLpNorm_sub_of_tendsto {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → E} {h : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hh : AEStronglyMeasurable h μ)
    (hL : Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' → eLpNorm (f m - f m') p μ < ε := by
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hL.eventually (gt_mem_nhds hε2))
  refine ⟨N, fun m m' hm hm' => ?_⟩
  have h1 : eLpNorm (f m - f m') p μ ≤ eLpNorm (f m - h) p μ + eLpNorm (f m' - h) p μ := by
    have := eLpNorm_sub_le (f := f m - h) (g := f m' - h) (μ := μ) hp
    rwa [show (f m - h) - (f m' - h) = f m - f m' by abel] at this
  calc eLpNorm (f m - f m') p μ ≤ eLpNorm (f m - h) p μ + eLpNorm (f m' - h) p μ := h1
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN m hm) (hN m' hm')
    _ = ε := ENNReal.add_halves ε

/-- Real-valued Cauchy criterion converted to the `ℝ≥0∞` form: if the `L^p` distances
`‖f m − f m'‖_{L^p}` are finite and eventually `< ε` for every real `ε > 0`, they are eventually
`< ε` for every `ε : ℝ≥0∞`, `ε > 0`. -/
theorem cauchy_eLpNorm_sub_of_toReal {p : ℝ≥0∞} {f : ℕ → α → E}
    (hfin : ∀ m m', eLpNorm (f m - f m') p μ ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' →
      (eLpNorm (f m - f m') p μ).toReal < ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m m', N ≤ m → N ≤ m' → eLpNorm (f m - f m') p μ < ε := by
  intro ε hε
  rcases eq_or_ne ε ∞ with hεtop | hεtop
  · exact ⟨0, fun m m' _ _ => hεtop ▸ (hfin m m').lt_top⟩
  obtain ⟨N, hN⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
  refine ⟨N, fun m m' hm hm' => ?_⟩
  rw [← ENNReal.ofReal_toReal (hfin m m'), ← ENNReal.ofReal_toReal hεtop]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hεtop)).mpr (hN m m' hm hm')

/-- If `f n → h` in `L^p` (`p ≠ 0`) and `f n → g` a.e. pointwise, then `h = g` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_of_tendsto_ae {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → E}
    {g h : α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hh : AEStronglyMeasurable h μ)
    (hL : Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0))
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : h =ᵐ[μ] g := by
  have hmeas : TendstoInMeasure μ f atTop h := tendstoInMeasure_of_tendsto_eLpNorm hp hL
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, hpt] with x hx hx'
  exact tendsto_nhds_unique hx (hx'.comp hns.tendsto_atTop)

end L2Convergence

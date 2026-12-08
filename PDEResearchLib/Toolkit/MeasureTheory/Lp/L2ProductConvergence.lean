import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PDEResearchLib.Toolkit.Calculus.Contrib.B46.Ref.Background.CalculusMeasureTheory.L2ProductConvergence
import PDEResearchLib.Toolkit.Calculus.ELpNormTwoIntegral
import PDEResearchLib.Toolkit.Calculus.Library.SteklovAverages
import PDEResearchLib.Toolkit.FunctionalInequalities.Library.SobolevEmbeddings
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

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
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 :=
  _root_.Library.L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two hf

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
    Tendsto (fun n => (eLpNorm (f n) 2 μ).toReal) atTop (𝓝 (eLpNorm f₀ 2 μ).toReal) :=
  _root_.GraduateBatchB46.Library.L2Convergence.tendsto_toReal_eLpNorm_two hf hf₀ hL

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
    ∫ x, |a x| * |b x| ∂μ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal :=
  _root_.GraduateBatchB46.Library.L2Convergence.integral_abs_mul_le ha hb

/-- `|∫ a b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem abs_integral_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal :=
  _root_.Library.Inequalities.abs_integral_mul_le_two ha hb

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

/-- If `f n → h` in `L^p` (`p ≠ 0`) and `f n → g` a.e. pointwise, then `h = g` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_of_tendsto_ae {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → E}
    {g h : α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hh : AEStronglyMeasurable h μ)
    (hL : Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0))
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : h =ᵐ[μ] g :=
  _root_.GraduateBatchB46.Library.L2Convergence.ae_eq_of_tendsto_eLpNorm_of_tendsto_ae hp hf hh hL hpt

end L2Convergence

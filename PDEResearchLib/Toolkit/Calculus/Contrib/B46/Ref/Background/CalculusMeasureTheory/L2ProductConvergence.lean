import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GraduateBatchB46

/-! Ported from `PDE.Background.CalculusMeasureTheory.L2ProductConvergence` (reference snapshot `PDE/Background/CalculusMeasureTheory/L2ProductConvergence.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library

open MeasureTheory Filter Topology
open scoped ENNReal

namespace L2Convergence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]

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
      have := eLpNorm_add_le ((hf n).sub hf₀).aestronglyMeasurable hf₀.aestronglyMeasurable
        (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      simpa using this
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin', hfin₀⟩) h1
    rw [ENNReal.toReal_add hfin' hfin₀] at this
    linarith
  · have h1 : eLpNorm f₀ 2 μ ≤ eLpNorm (f n - f₀) 2 μ + eLpNorm (f n) 2 μ := by
      have := eLpNorm_add_le (hf₀.sub (hf n)).aestronglyMeasurable (hf n).aestronglyMeasurable
        (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      rw [show f₀ - f n + f n = f₀ by abel] at this
      rwa [← neg_sub (f n) f₀, eLpNorm_neg] at this
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin', hfin⟩) h1
    rw [ENNReal.toReal_add hfin' hfin] at this
    linarith

/-- **Hölder (`p = q = 2`)**: `∫ |a||b| ≤ ‖a‖_{L²} ‖b‖_{L²}` for real `a, b ∈ L²(μ)`. -/
theorem integral_abs_mul_le {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, |a x| * |b x| ∂μ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have hab : AEStronglyMeasurable (fun x => a x * b x) μ :=
    ha.aestronglyMeasurable.mul hb.aestronglyMeasurable
  have h1 : ∫ x, |a x| * |b x| ∂μ = ∫ x, ‖a x * b x‖ ∂μ := by
    congr 1; funext x; rw [Real.norm_eq_abs, abs_mul]
  rw [h1, integral_norm_eq_lintegral_enorm hab, ← eLpNorm_one_eq_lintegral_enorm]
  have h2 : eLpNorm (fun x => a x * b x) 1 μ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hb.aestronglyMeasurable
      ha.aestronglyMeasurable
    exact this
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top) h2

/-- If `f n → h` in `L^p` (`p ≠ 0`) and `f n → g` a.e. pointwise, then `h = g` a.e. -/
theorem ae_eq_of_tendsto_eLpNorm_of_tendsto_ae {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → E}
    {g h : α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hh : AEStronglyMeasurable h μ)
    (hL : Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0))
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : h =ᵐ[μ] g := by
  have hmeas : TendstoInMeasure μ f atTop h := tendstoInMeasure_of_tendsto_eLpNorm hp hf hh hL
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hae, hpt] with x hx hx'
  exact tendsto_nhds_unique hx (hx'.comp hns.tendsto_atTop)

end L2Convergence

end Library

end GraduateBatchB46

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Extended Lᵖ seminorm without a measurability condition

Mathlib v4.36 assigns `∞` to the extended Lᵖ seminorm of a function that is not
almost everywhere strongly measurable. The integral formula on arbitrary
functions was the definition through v4.33 and is used in estimates whose
hypotheses only control the pointwise norm.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PDEResLib

variable {α E : Type*} [MeasurableSpace α] [ENorm E]
variable {f : α → E} {p : ℝ≥0∞} {μ : Measure α}

/-- The extended Lᵖ seminorm given by the integral formula for arbitrary functions. -/
def eLpNormWithoutMeasurability (f : α → E) (p : ℝ≥0∞)
    (μ : Measure α := by volume_tac) : ℝ≥0∞ :=
  if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ

theorem eLpNormWithoutMeasurability_eq [TopologicalSpace E]
    (hf : AEStronglyMeasurable f μ) :
    eLpNormWithoutMeasurability f p μ = eLpNorm f p μ := by
  simp [eLpNormWithoutMeasurability, eLpNorm, hf]

theorem eLpNormWithoutMeasurability_le [TopologicalSpace E] :
    eLpNormWithoutMeasurability f p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNormWithoutMeasurability_eq hf]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

theorem eLpNormWithoutMeasurability_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNormWithoutMeasurability f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  simp [eLpNormWithoutMeasurability, hp0, hp, eLpNorm']

theorem eLpNormWithoutMeasurability_top :
    eLpNormWithoutMeasurability f ∞ μ = eLpNormEssSup f μ := by
  simp [eLpNormWithoutMeasurability]

theorem eLpNormWithoutMeasurability_congr_eNorm_ae {F : Type*} [ENorm F] {g : α → F}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    eLpNormWithoutMeasurability f p μ = eLpNormWithoutMeasurability g p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNormWithoutMeasurability, eLpNormEssSup] using essSup_congr_ae hfg
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, eLpNormWithoutMeasurability_eq_lintegral hp0 hp]
  congr 1
  exact lintegral_congr_ae (hfg.mono fun _ h => congrArg (· ^ p.toReal) h)

theorem eLpNormWithoutMeasurability_mono_eNorm_ae {F : Type*} [ENorm F] {g : α → F}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLpNormWithoutMeasurability f p μ ≤ eLpNormWithoutMeasurability g p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNormWithoutMeasurability] using eLpNormEssSup_mono_eNorm_ae hfg
  simpa [eLpNormWithoutMeasurability, hp0, hp] using
    eLpNorm'_mono_eNorm_ae (q := p.toReal) ENNReal.toReal_nonneg hfg

theorem eLpNormWithoutMeasurability_congr_ae {g : α → E} (hfg : f =ᵐ[μ] g) :
    eLpNormWithoutMeasurability f p μ = eLpNormWithoutMeasurability g p μ :=
  eLpNormWithoutMeasurability_congr_eNorm_ae (hfg.fun_comp eNorm)

@[simp]
theorem eLpNormWithoutMeasurability_zero {F : Type*} [NormedAddCommGroup F] :
    eLpNormWithoutMeasurability (0 : α → F) p μ = 0 := by
  rw [eLpNormWithoutMeasurability_eq aestronglyMeasurable_zero, eLpNorm_zero]

theorem eLpNormWithoutMeasurability_le_mul {F : Type*} [ENorm F] {g : α → F}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ c * ‖g x‖ₑ) :
    eLpNormWithoutMeasurability f p μ ≤ c * eLpNormWithoutMeasurability g p μ := by
  have hq := ENNReal.toReal_pos hp0 hp
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, eLpNormWithoutMeasurability_eq_lintegral hp0 hp]
  calc
    _ ≤ (∫⁻ x, c ^ p.toReal * ‖g x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (hfg.mono fun x hx => by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        exact ENNReal.rpow_le_rpow hx hq.le)) (by positivity)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem eLpNormWithoutMeasurability_le_mul_of_ae_le_mul {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G}
    {c : ℝ} (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    eLpNormWithoutMeasurability f p μ ≤ ENNReal.ofReal c * eLpNormWithoutMeasurability g p μ := by
  have hle' : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal c * ‖g x‖ₑ :=
    hle.mono fun x hx => by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hx
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNormWithoutMeasurability, ENNReal.top_ne_zero, ite_eq_left]
    exact eLpNormEssSup_le_of_ae_eNorm_bound <|
      hle'.mp ((ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun x hx hy =>
        hy.trans (mul_le_mul_right hx _))
  exact eLpNormWithoutMeasurability_le_mul ENNReal.ofReal_ne_top hp0 hp hle'

theorem eLpNormWithoutMeasurability_restrict_eq_of_support_subset {F : Type*}
    [NormedAddCommGroup F] {f : α → F} {s : Set α} (hs : f.support ⊆ s) :
    eLpNormWithoutMeasurability f p (μ.restrict s) =
      eLpNormWithoutMeasurability f p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNormWithoutMeasurability, ENNReal.top_ne_zero, ite_eq_left, eLpNormEssSup]
    exact ENNReal.essSup_restrict_eq_of_support_subset fun _ hx => hs (eNorm_ne_zero.1 hx)
  rw [eLpNormWithoutMeasurability_eq_lintegral hp0 hp, eLpNormWithoutMeasurability_eq_lintegral hp0 hp]
  congr 1
  apply setLIntegral_eq_of_support_subset
  have hq := ENNReal.toReal_pos hp0 hp
  exact fun x hx => hs fun h => hx (by simp [h, hq])

theorem eLpNormWithoutMeasurability_mono_measure {ν : Measure α} (h : ν ≤ μ) :
    eLpNormWithoutMeasurability f p ν ≤ eLpNormWithoutMeasurability f p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNormWithoutMeasurability] using
      eLpNormEssSup_mono_measure f (Measure.absolutelyContinuous_of_le h)
  simpa [eLpNormWithoutMeasurability, hp0, hp] using
    eLpNorm'_mono_measure f h (show 0 ≤ p.toReal from ENNReal.toReal_nonneg)

theorem eLpNormWithoutMeasurability_const_smul {F 𝕜 : Type*} [NormedAddCommGroup F]
    [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F] (c : 𝕜) (g : α → F) :
    eLpNormWithoutMeasurability (c • g) p μ = ‖c‖ₑ * eLpNormWithoutMeasurability g p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNormWithoutMeasurability]
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa [eLpNormWithoutMeasurability] using eLpNormEssSup_const_smul (μ := μ) c g
  simpa [eLpNormWithoutMeasurability, hp0, hp] using
    eLpNorm'_const_smul (μ := μ) (f := g) c (ENNReal.toReal_pos hp0 hp)

end PDEResLib

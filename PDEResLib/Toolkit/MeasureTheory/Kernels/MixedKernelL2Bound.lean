import PDEResLib.Toolkit.MeasureTheory.Kernels.VolterraKernelL2Bound

/-! # An L² bound for kernels with two separately translated weights -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PDEResLib

open VolterraKernel (rpow_half_pow_two)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SFinite μ] [Measure.IsAddHaarMeasure μ]
  [Measure.IsNegInvariant μ]

omit [μ.IsAddHaarMeasure] in
/-- The integral with a translated weight factors into the integral of the weight and that of the
function. -/
private theorem lintegral_translated_weight_mul [μ.IsAddLeftInvariant]
    {w : E → ℝ≥0∞} {f : E × E → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) :
    (∫⁻ z : E × E, ∫⁻ s, w (s - z.2) * f (z.1, s) ∂μ ∂μ.prod μ) =
      (∫⁻ r, w r ∂μ) * ∫⁻ z, f z ∂μ.prod μ := by
  rw [lintegral_prod _ (Measurable.lintegral_prod_right (by fun_prop)).aemeasurable,
    lintegral_prod _ hf.aemeasurable, ← lintegral_const_mul _ (hf.lintegral_prod_right')]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun s ↦ ?_
  dsimp only
  rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self]

/-- The Cauchy–Schwarz inequality for nonnegative functions. -/
private theorem lintegral_mul_le_half_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ x, f x * g x ∂ν) ≤
      (∫⁻ x, f x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
  simpa only [ENNReal.rpow_two, Pi.mul_apply] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      hf hg

omit [μ.IsAddHaarMeasure] in
/-- A uniform local L² bound controls a four-variable kernel pairing.
The two weights are translated along opposite coordinates of the outer
pair. The test functions depend on disjoint pairs of variables. -/
theorem lintegral_mixed_kernel_le [μ.IsAddLeftInvariant]
    {w : E → ℝ≥0∞} {f g : E × E → ℝ≥0∞} {H : (E × E) × (E × E) → ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g) (hH : Measurable H)
    {C : ℝ≥0∞} (hC : ∀ z : E × E, (∫⁻ k, H (z, k) ^ 2 ∂μ.prod μ) ≤ C ^ 2) :
    (∫⁻ z : E × E, ∫⁻ k : E × E,
      H (z, k) * ((w (k.1 - z.2) ^ (1 / 2 : ℝ) * f (z.1, k.1)) *
        (w (k.2 - z.1) ^ (1 / 2 : ℝ) * g (z.2, k.2))) ∂μ.prod μ ∂μ.prod μ) ≤
      C * (∫⁻ x, w x ∂μ) *
        ((∫⁻ u, f u ^ 2 ∂μ.prod μ) ^ (1 / 2 : ℝ) *
          (∫⁻ v, g v ^ 2 ∂μ.prod μ) ^ (1 / 2 : ℝ)) := by
  let f' (z : E × E) := ∫⁻ s, w (s - z.2) * f (z.1, s) ^ 2 ∂μ
  let g' (z : E × E) := ∫⁻ t, w (t - z.1) * g (z.2, t) ^ 2 ∂μ
  have hf' : Measurable f' := Measurable.lintegral_prod_right (by fun_prop)
  have hg' : Measurable g' := Measurable.lintegral_prod_right (by fun_prop)
  have hpoint (z : E × E) :
      (∫⁻ k : E × E, H (z, k) * ((w (k.1 - z.2) ^ (1 / 2 : ℝ) * f (z.1, k.1)) *
        (w (k.2 - z.1) ^ (1 / 2 : ℝ) * g (z.2, k.2))) ∂μ.prod μ) ≤
      C * (f' z ^ (1 / 2 : ℝ) * g' z ^ (1 / 2 : ℝ)) := by
    refine (lintegral_mul_le_half_rpow (by fun_prop) (by fun_prop)).trans ?_
    simp only [mul_pow, rpow_half_pow_two]
    rw [lintegral_prod_mul (f := fun s ↦ w (s - z.2) * f (z.1, s) ^ 2)
      (g := fun t ↦ w (t - z.1) * g (z.2, t) ^ 2) (by fun_prop) (by fun_prop),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    refine (ENNReal.rpow_le_rpow (hC z) (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hF : (∫⁻ z, f' z ∂μ.prod μ) = (∫⁻ r, w r ∂μ) * ∫⁻ z, f z ^ 2 ∂μ.prod μ :=
    lintegral_translated_weight_mul (f := fun z ↦ f z ^ 2) hw (hf.pow_const 2)
  have hG : (∫⁻ z, g' z ∂μ.prod μ) = (∫⁻ r, w r ∂μ) * ∫⁻ z, g z ^ 2 ∂μ.prod μ := by
    rw [← lintegral_prod_swap (μ := μ) (ν := μ) g']
    exact lintegral_translated_weight_mul (f := fun z ↦ g z ^ 2) hw (hg.pow_const 2)
  calc
    _ ≤ ∫⁻ z : E × E, C * (f' z ^ (1 / 2 : ℝ) * g' z ^ (1 / 2 : ℝ)) ∂μ.prod μ :=
      lintegral_mono hpoint
    _ ≤ C * ((∫⁻ z, f' z ∂μ.prod μ) ^ (1 / 2 : ℝ) * (∫⁻ z, g' z ∂μ.prod μ) ^ (1 / 2 : ℝ)) := by
      rw [lintegral_const_mul _ (by fun_prop)]
      gcongr
      simpa only [rpow_half_pow_two] using lintegral_mul_le_half_rpow (ν := μ.prod μ)
        (hf'.pow_const (1 / 2 : ℝ)).aemeasurable (hg'.pow_const (1 / 2 : ℝ)).aemeasurable
    _ = _ := by
      rw [hF, hG]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      rw [mul_mul_mul_comm, ← sq, rpow_half_pow_two, mul_assoc]

end PDEResLib

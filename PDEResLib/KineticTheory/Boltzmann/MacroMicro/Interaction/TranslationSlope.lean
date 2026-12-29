import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment

/-! # Spatial difference quotients in the moment interaction functional -/

open Filter MeasureTheory PDEResLib Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "L" => Lp ℝ 2 μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Translation by a fixed displacement acts isometrically on spatial L². -/
def momentTranslation (h : E) : L →L[ℝ] L :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ x + h)
    (measurePreserving_add_right μ h)).toContinuousLinearMap

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The translation acts by `f (x + h)` almost everywhere. -/
private theorem momentTranslation_apply_ae (h : E) (f : L) :
    (momentTranslation h f : E → ℝ) =ᵐ[μ] fun x ↦ f (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ h)

omit [FiniteDimensional ℝ E] in
/-- A difference quotient is a continuous linear map on spatial L²
at each fixed step. -/
def momentSlope (v : E) (t : ℝ) : L →L[ℝ] L :=
  t⁻¹ • (momentTranslation (t • v) - ContinuousLinearMap.id ℝ L)

omit [FiniteDimensional ℝ E] in
/-- The difference quotient acts by `t⁻¹ (f (x + t v) - f x)` almost everywhere. -/
theorem momentSlope_apply_ae (v : E) (t : ℝ) (f : L) :
    (momentSlope v t f : E → ℝ) =ᵐ[μ] fun x ↦ t⁻¹ • (f (x + t • v) - f x) := by
  change ((t⁻¹ • (momentTranslation (t • v) f - f) : L) : E → ℝ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul t⁻¹ (momentTranslation (t • v) f - f),
    Lp.coeFn_sub (momentTranslation (t • v) f) f, momentTranslation_apply_ae (t • v) f]
    with x h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The adjoint of a translation is the opposite translation. -/
private theorem inner_momentTranslation (h : E) (f g : L) :
    ⟪f, momentTranslation h g⟫ = ⟪momentTranslation (-h) f, g⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have he₁ : (∫ x, ⟪f x, momentTranslation h g x⟫ ∂μ) = ∫ x, f x * g (x + h) ∂μ := by
    apply integral_congr_ae
    filter_upwards [momentTranslation_apply_ae h g] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  have he₂ : (∫ x, ⟪momentTranslation (-h) f x, g x⟫ ∂μ) =
      ∫ x, f (x - h) * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [momentTranslation_apply_ae (-h) f] with x hx
    rw [hx, Real.inner_apply, sub_eq_add_neg, mul_comm]
  let A := MeasurableEquiv.addRight h
  have hA : MeasurePreserving A μ μ := measurePreserving_add_right μ h
  rw [he₁, he₂, ← hA.integral_comp' (fun x ↦ f (x - h) * g x)]
  change (∫ x, f x * g (x + h) ∂μ) = ∫ x, f ((x + h) - h) * g (x + h) ∂μ
  simp only [add_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
/-- Opposite spatial differences are skew adjoints. -/
theorem inner_momentSlope (v : E) (t : ℝ) (f g : L) :
    ⟪f, momentSlope v t g⟫ = -⟪momentSlope v (-t) f, g⟫ := by
  change ⟪f, t⁻¹ • (momentTranslation (t • v) g - g)⟫ =
    -⟪(-t)⁻¹ • (momentTranslation ((-t) • v) f - f), g⟫
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_momentTranslation, neg_smul, inv_neg, inner_neg_left, neg_neg]

/-- On the domain of the weak derivative the slopes are uniformly
bounded by that derivative's L² norm. -/
theorem norm_momentSlope_le {f g : L} {v : E}
    (h : HasWeakLineDeriv μ ⊤ (f : E → ℝ) v g) (t : ℝ) :
    ‖momentSlope v t f‖ ≤ ‖g‖ := by
  have hh := h.eLpNorm_slope_le (A := univ) (t := t) (p := 2) (fun _ _ _ _ ↦ by simp)
    (by norm_num)
  simp only [Opens.coe_top, Measure.restrict_univ] at hh
  rw [← eLpNorm_congr_ae (momentSlope_apply_ae v t f), ← Lp.eNorm_def, ← Lp.eNorm_def] at hh
  simpa only [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hh

/-- Spatial slopes converge strongly to the weak directional derivative. -/
theorem tendsto_momentSlope {f g : L} {v : E}
    (h : HasWeakLineDeriv μ ⊤ (f : E → ℝ) v g) :
    Tendsto (fun t : ℝ ↦ momentSlope v t f) (𝓝[≠] 0) (𝓝 g) := by
  have hg : MemLp (g : E → ℝ) 2 (μ.restrict ↑(⊤ : Opens E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp g
  have hh := h.tendsto_eLpNorm_slope_sub (by norm_num) (by norm_num) hg (A := univ)
    (show (0 : ℝ) < 1 by norm_num) (fun _ _ _ _ ↦ by simp)
  simp only [Measure.restrict_univ] at hh
  have he (t : ℝ) : ‖momentSlope v t f - g‖ₑ =
      eLpNorm (fun x ↦ t⁻¹ • (f (x + t • v) - f x) - g x) 2 μ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ((Lp.coeFn_sub (momentSlope v t f) g).trans
      ((momentSlope_apply_ae v t f).sub EventuallyEq.rfl))
  simp_rw [← he] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero]
    using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh

end KineticTheory.Boltzmann

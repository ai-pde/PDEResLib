import Mathlib.MeasureTheory.Function.L2Space

/-!
# Complexification of real `Lp` classes

Mathlib's `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`) acts on complex-valued
classes. To apply it to real-valued `L²` data (heat semigroup on `L²(ℝⁿ, ℝ)`, real Sobolev
spaces) we record the complexification `f ↦ (f : ℂ)` as a bounded linear map
`ofRealLp : Lp ℝ p μ →L[ℝ] Lp ℂ p μ` (`Complex.ofRealCLM.compLpL`), its left inverse
`reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ` (real part), and the basic identities:

* `coeFn_ofRealLp`, `coeFn_reLp`: a.e. descriptions;
* `norm_ofRealLp`: `ofRealLp` is an isometry; `norm_reLp_le`: `‖Re F‖ ≤ ‖F‖`;
* `reLp_ofRealLp`: `Re (f : ℂ) = f`;
* `inner_ofRealLp` (`p = 2`): `⟪(f : ℂ), (g : ℂ)⟫_ℂ = (⟪f, g⟫_ℝ : ℂ)`, so in particular
  `re_inner_ofRealLp : Re ⟪(f : ℂ), (g : ℂ)⟫_ℂ = ⟪f, g⟫_ℝ`;
* `inner_ofRealLp_eq_integral` / `re_inner_reLp`: the real pairing of a complex class with a real
  class is the pairing of its real part.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace LpComplexification

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Complexification `f ↦ (f : ℂ)` of a real `Lp` class. -/
noncomputable def ofRealLp : Lp ℝ p μ →L[ℝ] Lp ℂ p μ :=
  Complex.ofRealCLM.compLpL p μ

/-- Real part of a complex `Lp` class. -/
noncomputable def reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ :=
  Complex.reCLM.compLpL p μ

/-- `(ofRealLp f : α → ℂ)` agrees with the map `fun x ↦ ((f x : ℝ) : ℂ)` almost everywhere with
respect to `μ`. -/
theorem coeFn_ofRealLp (f : Lp ℝ p μ) :
    (ofRealLp f : α → ℂ) =ᵐ[μ] fun x ↦ ((f x : ℝ) : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ f

/-- `(reLp F : α → ℝ)` agrees with the map `fun x ↦ (F x).re` almost everywhere with respect to
`μ`. -/
theorem coeFn_reLp (F : Lp ℂ p μ) : (reLp F : α → ℝ) =ᵐ[μ] fun x ↦ (F x).re :=
  ContinuousLinearMap.coeFn_compLpL _ F

/-- The norm of `ofRealLp f` equals the norm of `f`. -/
theorem norm_ofRealLp (f : Lp ℝ p μ) : ‖ofRealLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_ofRealLp f)]
  congr 1
  have hf := (Lp.memLp f).aestronglyMeasurable
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Regarding a real `L^p` function as complex preserves the norm. -/
theorem enorm_ofRealLp (f : Lp ℝ p μ) : ‖ofRealLp f‖ₑ = ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_ofRealLp]

/-- The norm of `reLp F` is bounded above by the norm of `F`. -/
theorem norm_reLp_le (F : Lp ℂ p μ) : ‖reLp F‖ ≤ ‖F‖ := by
  have h1 : ‖(Complex.reCLM : ℂ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have h := (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ) Complex.reCLM).trans h1
  calc ‖reLp F‖ ≤ ‖(reLp : Lp ℂ p μ →L[ℝ] Lp ℝ p μ)‖ * ‖F‖ := ContinuousLinearMap.le_opNorm _ F
    _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖F‖ := one_mul _

/-- `reLp (ofRealLp f)` equals `f`. -/
theorem reLp_ofRealLp (f : Lp ℝ p μ) : reLp (ofRealLp f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reLp (ofRealLp f), coeFn_ofRealLp f] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

/-- The map from real to complex `L^p` functions is injective. -/
theorem ofRealLp_injective : Function.Injective (ofRealLp : Lp ℝ p μ → Lp ℂ p μ) :=
  fun f g h ↦ by rw [← reLp_ofRealLp f, h, reLp_ofRealLp]

section inner

/-- `⟪(f : ℂ), (g : ℂ)⟫_ℂ = (⟪f, g⟫_ℝ : ℂ)` for real `L²` classes. -/
theorem inner_ofRealLp (f g : Lp ℝ 2 μ) :
    (inner ℂ (ofRealLp f) (ofRealLp g) : ℂ) = ((inner ℝ f g : ℝ) : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealLp f, coeFn_ofRealLp g] with x hf hg
  rw [hf, hg]
  simp [Complex.ofReal_mul, mul_comm]

/-- The real part of the complex inner product of two real functions is their real inner product. -/
theorem re_inner_ofRealLp (f g : Lp ℝ 2 μ) :
    (inner ℂ (ofRealLp f) (ofRealLp g) : ℂ).re = inner ℝ f g := by
  rw [inner_ofRealLp, Complex.ofReal_re]

/-- The real pairing of a complex `L²` class `F` with the complexification of a real class `g` is
the pairing of `Re F` with `g`: `Re ⟪F, (g : ℂ)⟫_ℂ = ⟪Re F, g⟫_ℝ`. -/
theorem re_inner_reLp (F : Lp ℂ 2 μ) (g : Lp ℝ 2 μ) :
    (inner ℂ F (ofRealLp g) : ℂ).re = inner ℝ (reLp F) g := by
  rw [L2.inner_def, L2.inner_def]
  have h := integral_re (𝕜 := ℂ) (L2.integrable_inner F (ofRealLp g))
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealLp g, coeFn_reLp F] with x hg hF
  rw [hg, hF]
  simp [mul_comm]

end inner

end LpComplexification

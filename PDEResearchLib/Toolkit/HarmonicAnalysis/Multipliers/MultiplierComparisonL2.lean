import PDEResearchLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.BernsteinL2
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

/-!
# Comparison of `L²` Fourier multipliers and frequency-localised `L²`–`L^∞` bounds

For bounded symbols `s₁, s₂` (`FourierMultiplierL2.BoundedSymbol`) and `g ∈ L²(V)`:

* `integrable_norm_sq_mul_norm_sq_fourier`: `|m|² |𝓕g|² ∈ L¹`;
* `norm_multiplier_le_of_ae_le` / `norm_multiplier_le_of_le`: if `|m₁(ξ)| |𝓕g(ξ)| ≤ K |m₂(ξ)| |𝓕g(ξ)|`
  a.e. (in particular if `|m₁| ≤ K |m₂|` pointwise), then `‖T_{m₁} g‖ ≤ K ‖T_{m₂} g‖` (Plancherel);
* `fourier_multiplier_ae_eq`: `𝓕(T_m g) = m · 𝓕g` a.e.;
* `ae_norm_multiplier_le`: if `m` vanishes outside a set `A` of finite measure, then
  `|T_m g(x)| ≤ |A|^{1/2} ‖T_m g‖₂` a.e. (Bernstein's `L²`–`L^∞` inequality for the
  frequency-localised function `T_m g`).

Constructors: `BoundedSymbol.ofReal` (a bounded measurable real symbol) and the heat symbol
`heatSymbol t = e^{-4π² t |ξ|²}` (`t ≥ 0`), the Fourier symbol of `e^{tΔ}` in Mathlib's convention
`𝓕(Δf)(ξ) = −4π²|ξ|² 𝓕f(ξ)` (`FourierSchwartz.fourier_laplacian_apply`).
-/

open MeasureTheory Real
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierMultiplierL2

section constructors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- A bounded measurable real-valued symbol, as a `BoundedSymbol`. -/
def BoundedSymbol.ofReal (m : V → ℝ) (hm : Measurable m) (B : ℝ) (hB : ∀ x, |m x| ≤ B) :
    BoundedSymbol V :=
  let s := _root_.GraduateBatchB273.Library.FourierMultiplierL2.BoundedSymbol.ofReal m hm B hB
  ⟨s.m, s.measurable, s.bound, s.norm_le⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] in
/-- If `m` is measurable and `∀ x, |m x| ≤ B`, then `(BoundedSymbol.ofReal m hm B hB).m x` equals
`(m x : ℂ)`. -/
@[simp] lemma BoundedSymbol.ofReal_m (m : V → ℝ) (hm : Measurable m) (B : ℝ) (hB : ∀ x, |m x| ≤ B)
    (x : V) : (BoundedSymbol.ofReal m hm B hB).m x = (m x : ℂ) := rfl

/-- The heat symbol `e^{-4π² t |ξ|²}` (`t ≥ 0`), bounded by `1`. -/
def heatSymbol (t : ℝ) (ht : 0 ≤ t) : BoundedSymbol V :=
  BoundedSymbol.ofReal (fun ξ => Real.exp (-(4 * π ^ 2 * t) * ‖ξ‖ ^ 2))
    (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))) 1
    (fun ξ => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      have h1 : 0 ≤ 4 * π ^ 2 * t := by positivity
      have h2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
      nlinarith)

omit [InnerProductSpace ℝ V] in
/-- If `0 ≤ t`, then `(heatSymbol t ht).m ξ` equals `((Real.exp (-(4 * π ^ 2 * t) * ‖ξ‖ ^ 2) : ℝ)
: ℂ)`. -/
@[simp] lemma heatSymbol_m (t : ℝ) (ht : 0 ≤ t) (ξ : V) :
    (heatSymbol t ht).m ξ = ((Real.exp (-(4 * π ^ 2 * t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := rfl

end constructors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|m|² |𝓕g|²` is integrable for a bounded symbol `m` and `g ∈ L²`. -/
theorem integrable_norm_sq_mul_norm_sq_fourier (s : BoundedSymbol V)
    (g : Lp ℂ 2 (volume : Measure V)) :
    Integrable fun ξ => ‖s.m ξ‖ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
  refine (integrable_norm_sq_fourier g).bdd_mul (c := s.bound ^ 2)
    (s.measurable.norm.pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (s.norm_le ξ) 2

/-- **Comparison of multipliers (a.e. form)**: if `|m₁(ξ)| |𝓕g(ξ)| ≤ K |m₂(ξ)| |𝓕g(ξ)|` for a.e. `ξ`,
then `‖T_{m₁} g‖ ≤ K ‖T_{m₂} g‖`. -/
theorem norm_multiplier_le_of_ae_le (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᵐ ξ, ‖s₁.m ξ‖ * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ≤
      K * (‖s₂.m ξ‖ * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖)) :
    ‖multiplier s₁ g‖ ≤ K * ‖multiplier s₂ g‖ := by
  have h1 : ‖multiplier s₁ g‖ ^ 2 ≤ (K * ‖multiplier s₂ g‖) ^ 2 := by
    rw [mul_pow, norm_multiplier_sq, norm_multiplier_sq, ← integral_const_mul]
    refine integral_mono_ae (integrable_norm_sq_mul_norm_sq_fourier s₁ g)
      ((integrable_norm_sq_mul_norm_sq_fourier s₂ g).const_mul _) ?_
    filter_upwards [h] with ξ hξ
    have h2 := pow_le_pow_left₀ (by positivity) hξ 2
    calc ‖s₁.m ξ‖ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2
        = (‖s₁.m ξ‖ * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖) ^ 2 := by ring
      _ ≤ (K * (‖s₂.m ξ‖ * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖)) ^ 2 := h2
      _ = K ^ 2 * (‖s₂.m ξ‖ ^ 2 * ‖(𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

/-- **Comparison of multipliers (pointwise form)**: `|m₁| ≤ K |m₂|` implies
`‖T_{m₁} g‖ ≤ K ‖T_{m₂} g‖`. -/
theorem norm_multiplier_le_of_le (s₁ s₂ : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V))
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ ξ, ‖s₁.m ξ‖ ≤ K * ‖s₂.m ξ‖) :
    ‖multiplier s₁ g‖ ≤ K * ‖multiplier s₂ g‖ := by
  refine norm_multiplier_le_of_ae_le s₁ s₂ g hK (Filter.Eventually.of_forall fun ξ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

/-- `‖T_m g‖ ≤ (sup |m|) ‖g‖`. -/
theorem norm_multiplier_le_symbolBound (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ‖multiplier s g‖ ≤ s.bound * ‖g‖ := by
  have hb : 0 ≤ s.bound := (norm_nonneg _).trans (s.norm_le 0)
  have h := norm_multiplier_le_of_le s BoundedSymbol.one g hb fun ξ => by
    rw [BoundedSymbol.one_m, norm_one, mul_one]; exact s.norm_le ξ
  rwa [multiplier_one] at h

/-- `𝓕(T_m g) = m · 𝓕g` a.e. -/
theorem fourier_multiplier_ae_eq (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) :
    ((𝓕 (multiplier s g) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume]
      fun ξ => s.m ξ * (𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ := by
  rw [multiplier, FourierTransform.fourier_fourierInv_eq]
  exact coeFn_mulL2 s (𝓕 g)

/-- **`L²`–`L^∞` Bernstein inequality for a frequency-localised multiplier**: if the symbol `m`
vanishes outside a measurable set `A` of finite measure, then
`|T_m g(x)| ≤ |A|^{1/2} ‖T_m g‖₂` for a.e. `x`. -/
theorem ae_norm_multiplier_le (s : BoundedSymbol V) (g : Lp ℂ 2 (volume : Measure V)) {A : Set V}
    (hA : MeasurableSet A) (hAfin : volume A < ∞) (hs : ∀ ξ, ξ ∉ A → s.m ξ = 0) :
    ∀ᵐ x, ‖(multiplier s g : V → ℂ) x‖ ≤ Real.sqrt (volume A).toReal * ‖multiplier s g‖ := by
  refine FourierL2.ae_norm_le_sqrt_measure_mul_norm (multiplier s g) hA hAfin ?_
  filter_upwards [fourier_multiplier_ae_eq s g] with ξ hξ hξA
  rw [hξ, hs ξ hξA, zero_mul]

end FourierMultiplierL2

end

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Sup bounds for the derivatives of Fourier integrals of functions with integrable moments

Let `F : V → E` be a function on a finite-dimensional real inner product space `V` whose moments
`‖v‖ⁿ ‖F v‖` are all integrable (`F ∈ L¹` with all polynomial weights). Mathlib proves that the
Fourier transform `𝓕 F` is then `C^∞` (`Real.contDiff_fourier`) and identifies its `n`-th derivative
as the Fourier transform of `(−2πi ⟪v, ·⟫)ⁿ F v` (`Real.iteratedFDeriv_fourier`). Taking norms gives
the classical estimate

  `‖Dⁿ(𝓕F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv`   for every `x`   (`norm_iteratedFDeriv_fourier_le`),

so that every derivative of `𝓕F` is a **bounded** continuous function. The same holds for the
inverse transform `𝓕⁻ F = 𝓕 (F ∘ neg)` (`norm_iteratedFDeriv_fourierInv_le`), which is the form
used when passing from Fourier-side information (`ξ^α f̂ ∈ L¹`) to the classical derivatives of a
representative `𝓕⁻ f̂` of `f` (Sobolev embeddings, `⋂ₛ Hˢ ⊂ C^∞`).

Only the moments of order `≤ n` are needed for the order-`n` statements; the hypotheses are stated
for all orders up to `n` through `∀ k ≤ n`.
-/

open MeasureTheory FourierTransform Real
open scoped ContDiff

noncomputable section

namespace FourierIteratedDerivBound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖(−2πi⟪v,·⟫)ⁿ • F v‖ ≤ (2π)ⁿ ‖v‖ⁿ ‖F v‖` (the operator norm of `innerSL ℝ` is `≤ 1`). -/
theorem norm_fourierPowSMulRight_innerSL_le (F : V → E) (v : V) (n : ℕ) :
    ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) F v n‖ ≤ (2 * π) ^ n * (‖v‖ ^ n * ‖F v‖) := by
  refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) F v n).trans ?_
  have h1 : 2 * π * ‖innerSL ℝ (E := V)‖ ≤ 2 * π := by
    have := norm_innerSL_le (𝕜 := ℝ) (E := V)
    nlinarith [Real.pi_pos]
  have h2 : (2 * π * ‖innerSL ℝ (E := V)‖) ^ n ≤ (2 * π) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- **Bounded derivatives of a Fourier transform.** If `‖v‖ᵏ ‖F v‖ ∈ L¹` for all `k ≤ n`, then
`‖Dⁿ(𝓕F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv` for every `x`. -/
theorem norm_iteratedFDeriv_fourier_le {F : V → E} (hF : AEStronglyMeasurable F)
    {n : ℕ} (hmom : ∀ k : ℕ, k ≤ n → Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) (x : V) :
    ‖iteratedFDeriv ℝ n (𝓕 F) x‖ ≤ (2 * π) ^ n * ∫ v, ‖v‖ ^ n * ‖F v‖ := by
  have hmom' : ∀ k : ℕ, (k : ℕ∞) ≤ (n : ℕ∞) → Integrable (fun v => ‖v‖ ^ k * ‖F v‖) :=
    fun k hk => hmom k (by exact_mod_cast hk)
  rw [Real.iteratedFDeriv_fourier (N := (n : ℕ∞)) hmom' hF le_rfl]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
    ((hmom n le_rfl).const_mul _) (Filter.Eventually.of_forall fun v => ?_)
  exact norm_fourierPowSMulRight_innerSL_le F v n

omit [NormedSpace ℂ E] in
/-- Moments of `F ∘ neg` are moments of `F`. -/
theorem integrable_pow_mul_norm_comp_neg {F : V → E} {k : ℕ}
    (h : Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) :
    Integrable (fun v => ‖v‖ ^ k * ‖F (-v)‖) := by
  have := h.comp_neg
  simpa only [norm_neg] using this

/-- **Bounded derivatives of an inverse Fourier transform.** If `‖v‖ᵏ ‖F v‖ ∈ L¹` for all
`k ≤ n`, then `‖Dⁿ(𝓕⁻F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv` for every `x`. -/
theorem norm_iteratedFDeriv_fourierInv_le {F : V → E} (hF : AEStronglyMeasurable F)
    {n : ℕ} (hmom : ∀ k : ℕ, k ≤ n → Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) (x : V) :
    ‖iteratedFDeriv ℝ n (𝓕⁻ F) x‖ ≤ (2 * π) ^ n * ∫ v, ‖v‖ ^ n * ‖F v‖ := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have hF' : AEStronglyMeasurable (fun v => F (-v)) :=
    hF.comp_measurePreserving (Measure.measurePreserving_neg _)
  have h := norm_iteratedFDeriv_fourier_le hF'
    (fun k hk => integrable_pow_mul_norm_comp_neg (hmom k hk)) x
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ∫ v, ‖v‖ ^ n * ‖F (-v)‖ = ∫ v, ‖-v‖ ^ n * ‖F (-v)‖ := by
    simp only [norm_neg]
  rw [this, integral_neg_eq_self (fun v => ‖v‖ ^ n * ‖F v‖)]

/-- If all moments of `F` are integrable, `𝓕⁻ F` is `C^∞` with all derivatives bounded:
`‖Dⁿ(𝓕⁻F)(x)‖ ≤ (2π)ⁿ ∫ ‖v‖ⁿ ‖F v‖ dv`. -/
theorem contDiff_fourierInv_and_bounded {F : V → E} (hF : AEStronglyMeasurable F)
    (hmom : ∀ k : ℕ, Integrable (fun v => ‖v‖ ^ k * ‖F v‖)) :
    ContDiff ℝ ∞ (𝓕⁻ F) ∧
      ∀ n : ℕ, ∀ x : V, ‖iteratedFDeriv ℝ n (𝓕⁻ F) x‖ ≤ (2 * π) ^ n * ∫ v, ‖v‖ ^ n * ‖F v‖ := by
  refine ⟨?_, fun n x => norm_iteratedFDeriv_fourierInv_le hF (fun k _ => hmom k) x⟩
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact Real.contDiff_fourier (N := ⊤) fun k _ => integrable_pow_mul_norm_comp_neg (hmom k)

end FourierIteratedDerivBound

end

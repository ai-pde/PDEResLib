import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tonelli for a product of two one-variable marginals in two variables

On a two-factor product space `∀ i : Fin 2, X i` with product measure `Measure.pi μ`, consider
two nonnegative measurable functions `f g`. Integrating out the first coordinate of `f` gives a
function of the second coordinate only, `A x = ∫⁻ s, f (update x 0 s)`; integrating out the second
coordinate of `g` gives `B x = ∫⁻ t, g (update x 1 t)`, a function of the first coordinate only.
Tonelli's theorem then yields

  `∫⁻ x, A x * B x = (∫⁻ x, f x) * (∫⁻ x, g x)`

(`Background.lintegral_marginal_zero_mul_marginal_one`). This is the Fubini/Tonelli step of the
elementary two-dimensional Gagliardo–Nirenberg–Sobolev argument
`∫ u² ≤ (∫ |∂₁u|) (∫ |∂₂u|)` (two different functions in the two factors, which is why Mathlib's
grid-lines lemma `lintegral_prod_lintegral_pow_le`, where the same function appears in every
factor, does not directly apply). The specialisation to Lebesgue measure on `Fin 2 → ℝ` is
`Background.lintegral_marginal_zero_mul_marginal_one_volume`.

The proof identifies the product space with `X 0 × X 1`, where the left-hand side is the integral of
a product of a function of the first and a function of the second variable.
-/

open MeasureTheory Function
open scoped ENNReal

namespace Background

variable {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- Tonelli for a product of two one-variable marginals: with
`A x = ∫⁻ s, f (update x 0 s) ∂μ 0` and `B x = ∫⁻ t, g (update x 1 t) ∂μ 1`,
`∫⁻ x, A x * B x ∂(Measure.pi μ) = (∫⁻ f) * (∫⁻ g)`. -/
theorem lintegral_marginal_zero_mul_marginal_one {f g : (∀ i, X i) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ s, f (update x 0 s) ∂μ 0) * (∫⁻ t, g (update x 1 t) ∂μ 1) ∂Measure.pi μ
      = (∫⁻ x, f x ∂Measure.pi μ) * (∫⁻ x, g x ∂Measure.pi μ) := by
  have he := (measurePreserving_piFinTwo μ).symm
  have hm : Measurable (MeasurableEquiv.piFinTwo X).symm := MeasurableEquiv.measurable _
  have h0 (a b s) : update ((MeasurableEquiv.piFinTwo X).symm (a, b)) 0 s =
      (MeasurableEquiv.piFinTwo X).symm (s, b) := by
    ext i; fin_cases i <;> rfl
  have h1 (a b t) : update ((MeasurableEquiv.piFinTwo X).symm (a, b)) 1 t =
      (MeasurableEquiv.piFinTwo X).symm (a, t) := by
    ext i; fin_cases i <;> rfl
  have hf' : Measurable fun z ↦ f ((MeasurableEquiv.piFinTwo X).symm z) := hf.comp hm
  have hg' : Measurable fun z ↦ g ((MeasurableEquiv.piFinTwo X).symm z) := hg.comp hm
  simp_rw [← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [lintegral_prod _ hg'.aemeasurable, lintegral_prod_symm _ hf'.aemeasurable, mul_comm,
    ← lintegral_prod_mul hg'.lintegral_prod_right'.aemeasurable
      hf'.lintegral_prod_left'.aemeasurable]
  exact lintegral_congr fun z ↦ by simp only [h0 z.1 z.2, h1 z.1 z.2, mul_comm]

/-- `lintegral_marginal_zero_mul_marginal_one` for Lebesgue measure on `Fin 2 → ℝ`. -/
theorem lintegral_marginal_zero_mul_marginal_one_volume {f g : (Fin 2 → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ s, f (update x 0 s)) * (∫⁻ t, g (update x 1 t))
      = (∫⁻ x, f x) * (∫⁻ x, g x) := by
  have := lintegral_marginal_zero_mul_marginal_one (fun _ : Fin 2 ↦ (volume : Measure ℝ)) hf hg
  simpa only [← volume_pi] using this

end Background

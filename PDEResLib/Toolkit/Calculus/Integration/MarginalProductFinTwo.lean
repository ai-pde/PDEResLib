import Mathlib.MeasureTheory.Integral.Marginal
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

The proof is written with Mathlib's `lmarginal` calculus (`∫⋯∫⁻_s`): peel off the two
coordinates of `univ = {1} ∪ {0}` and use that a marginal does not depend on the integrated
variables.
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
  classical
  rcases isEmpty_or_nonempty (∀ i, X i) with hE | hne
  · simp only [lintegral_of_isEmpty, zero_mul]
  obtain ⟨x₀⟩ := hne
  -- the marginals as `lmarginal`s
  have hA : ∀ x, ∫⁻ s, f (update x 0 s) ∂μ 0 = (∫⋯∫⁻_{0}, f ∂μ) x := fun x => by
    rw [lmarginal_singleton]
  have hB : ∀ x, ∫⁻ t, g (update x 1 t) ∂μ 1 = (∫⋯∫⁻_{1}, g ∂μ) x := fun x => by
    rw [lmarginal_singleton]
  have hAm : Measurable (∫⋯∫⁻_{0}, f ∂μ) := hf.lmarginal μ
  have hBm : Measurable (∫⋯∫⁻_{1}, g ∂μ) := hg.lmarginal μ
  have hABm : Measurable (fun x => (∫⋯∫⁻_{0}, f ∂μ) x * (∫⋯∫⁻_{1}, g ∂μ) x) := hAm.mul hBm
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have huniv1 : (Finset.univ : Finset (Fin 2)) = insert 1 {0} := by decide
  have huniv0 : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  calc ∫⁻ x, (∫⁻ s, f (update x 0 s) ∂μ 0) * (∫⁻ t, g (update x 1 t) ∂μ 1) ∂Measure.pi μ
      = ∫⁻ x, (∫⋯∫⁻_{0}, f ∂μ) x * (∫⋯∫⁻_{1}, g ∂μ) x ∂Measure.pi μ := by
        simp only [hA, hB]
    _ = (∫⋯∫⁻_insert 1 {0}, (fun x => (∫⋯∫⁻_{0}, f ∂μ) x * (∫⋯∫⁻_{1}, g ∂μ) x) ∂μ) x₀ := by
        rw [lintegral_eq_lmarginal_univ x₀, huniv1]
    _ = ∫⁻ x₁, ∫⁻ y₀, (∫⋯∫⁻_{0}, f ∂μ) (update (update x₀ 1 x₁) 0 y₀)
          * (∫⋯∫⁻_{1}, g ∂μ) (update (update x₀ 1 x₁) 0 y₀) ∂μ 0 ∂μ 1 := by
        rw [lmarginal_insert _ hABm h10, lmarginal_singleton]
    _ = ∫⁻ x₁, ∫⁻ y₀, (∫⋯∫⁻_{0}, f ∂μ) (update x₀ 1 x₁)
          * (∫⋯∫⁻_{1}, g ∂μ) (update x₀ 0 y₀) ∂μ 0 ∂μ 1 := by
        refine lintegral_congr fun x₁ => lintegral_congr fun y₀ => ?_
        rw [lmarginal_update_of_mem μ (Finset.mem_singleton_self 0),
          update_comm (show (1 : Fin 2) ≠ 0 by decide),
          lmarginal_update_of_mem μ (Finset.mem_singleton_self 1)]
    _ = (∫⁻ x₁, (∫⋯∫⁻_{0}, f ∂μ) (update x₀ 1 x₁) ∂μ 1)
          * (∫⁻ y₀, (∫⋯∫⁻_{1}, g ∂μ) (update x₀ 0 y₀) ∂μ 0) := by
        have hBm' : Measurable fun y₀ => (∫⋯∫⁻_{1}, g ∂μ) (update x₀ 0 y₀) :=
          hBm.comp (measurable_update x₀)
        have hAm' : Measurable fun x₁ => (∫⋯∫⁻_{0}, f ∂μ) (update x₀ 1 x₁) :=
          hAm.comp (measurable_update x₀)
        simp_rw [lintegral_const_mul _ hBm']
        rw [lintegral_mul_const _ hAm']
    _ = (∫⁻ x, f x ∂Measure.pi μ) * (∫⁻ x, g x ∂Measure.pi μ) := by
        congr 1
        · rw [lintegral_eq_lmarginal_univ x₀, huniv1, lmarginal_insert _ hf h10]
        · rw [lintegral_eq_lmarginal_univ x₀, huniv0, lmarginal_insert _ hg h01]

/-- `lintegral_marginal_zero_mul_marginal_one` for Lebesgue measure on `Fin 2 → ℝ`. -/
theorem lintegral_marginal_zero_mul_marginal_one_volume {f g : (Fin 2 → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ s, f (update x 0 s)) * (∫⁻ t, g (update x 1 t))
      = (∫⁻ x, f x) * (∫⁻ x, g x) := by
  have := lintegral_marginal_zero_mul_marginal_one (fun _ : Fin 2 => (volume : Measure ℝ)) hf hg
  simpa only [← volume_pi] using this

end Background

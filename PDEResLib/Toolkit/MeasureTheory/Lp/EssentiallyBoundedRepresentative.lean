import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Everywhere-bounded representatives of essentially bounded functions

An `L∞` coefficient `a` is only known to satisfy `|a x| ≤ Λ` for a.e. `x`. Many library lemmas
(integrability of `a f g` for `f, g ∈ L²`, bilinear-form bounds, …) are stated for coefficients
bounded **everywhere**. The truncation

  `boundedRep a Λ x = if |a x| ≤ Λ then a x else 0`

is a measurable representative of the same a.e.-class, bounded everywhere by `max Λ 0`:

* `MeasureTheory.measurable_boundedRep` — measurability;
* `MeasureTheory.abs_boundedRep_le` — `|boundedRep a Λ x| ≤ max Λ 0` for all `x`;
* `MeasureTheory.boundedRep_ae_eq` — `boundedRep a Λ =ᵐ[μ] a` whenever `|a| ≤ Λ` a.e.
-/

namespace MeasureTheory

variable {X : Type*}

/-- The everywhere-bounded representative of an essentially bounded function: `a x` where
`|a x| ≤ Λ`, and `0` elsewhere. -/
noncomputable def boundedRep (a : X → ℝ) (Λ : ℝ) : X → ℝ :=
  fun x ↦ if |a x| ≤ Λ then a x else 0

/-- The bounded representative of a measurable function is measurable. -/
theorem measurable_boundedRep [MeasurableSpace X] {a : X → ℝ} (ha : Measurable a) (Λ : ℝ) :
    Measurable (boundedRep a Λ) := by
  have habs : Measurable fun x ↦ |a x| := by
    simpa only [Real.norm_eq_abs] using ha.norm
  exact Measurable.ite (measurableSet_le habs measurable_const) ha measurable_const

/-- The bounded representative is bounded by `max Λ 0` at every point. -/
theorem abs_boundedRep_le (a : X → ℝ) (Λ : ℝ) (x : X) : |boundedRep a Λ x| ≤ max Λ 0 := by
  unfold boundedRep
  split_ifs with h
  · exact h.trans (le_max_left _ _)
  · simp

/-- The bounded representative agrees with `a` almost everywhere when `|a| ≤ Λ` almost everywhere.
-/
theorem boundedRep_ae_eq [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} {Λ : ℝ}
    (h : ∀ᵐ x ∂μ, |a x| ≤ Λ) : boundedRep a Λ =ᵐ[μ] a := by
  filter_upwards [h] with x hx
  simp [boundedRep, hx]

end MeasureTheory

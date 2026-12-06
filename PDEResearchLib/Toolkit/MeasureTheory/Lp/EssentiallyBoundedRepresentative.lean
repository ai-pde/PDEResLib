import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Contrib.B1.EllipticForms
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Library.EllipticForms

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
  toolkit_unfold% (_root_.Library.boundedRep a Λ)

end MeasureTheory

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  MeasureTheory.boundedRep.eq_1

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shear changes of variables on `ℝ²`

A *shear* `(s, t) ↦ (s + h(t), t)` (or `(r, x) ↦ (x, r + h(x))`) with `h : ℝ → ℝ` measurable
preserves Lebesgue measure on `ℝ²`: each vertical (resp. horizontal) slice is merely translated.
These maps straighten the characteristics of first-order equations — for `u_t + c u_x = 0` the
substitution `x = s + c t` turns `∬ F(x, t) dx dt` into `∫ ∫ F(s + c t, t) dt ds`, and for
`u_x + h'(x) u_t = 0` the substitution `t = r + h(x)` gives `∫ ∫ F(x, r + h(x)) dx dr` — so the
weak formulation of such equations reduces to the fundamental theorem of calculus in one variable.

## Main declarations

* `ShearChangeOfVariables.skewEquiv h` — `(a, b) ↦ (a, b + h a)` as a measurable equivalence, with
  `measurePreserving_skewEquiv` (from `MeasureTheory.MeasurePreserving.skew_product`).
* `ShearChangeOfVariables.shearFstEquiv h` — `(s, t) ↦ (s + h t, t)`, measure preserving.
* `ShearChangeOfVariables.shearSndEquiv h` — `(r, x) ↦ (x, r + h x)`, measure preserving.
* `integral_eq_integral_shearFst`: `∫ p, F p = ∫ s, ∫ t, F (s + h t, t)` for integrable `F`.
* `integral_eq_integral_shearSnd`: `∫ p, F p = ∫ r, ∫ x, F (x, r + h x)` for integrable `F`.
* `integrable_comp_shearFst`, `integrable_comp_shearSnd` — integrability is preserved.
-/

open MeasureTheory Set

namespace ShearChangeOfVariables

variable {h : ℝ → ℝ}

/-- The skew map `(a, b) ↦ (a, b + h a)` as a measurable equivalence of `ℝ × ℝ`. -/
def skewEquiv (h : ℝ → ℝ) (hh : Measurable h) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.2 + h p.1)
  invFun p := (p.1, p.2 - h p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hh.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hh.comp measurable_fst))

@[simp] theorem skewEquiv_apply (hh : Measurable h) (p : ℝ × ℝ) :
    skewEquiv h hh p = (p.1, p.2 + h p.1) := rfl

/-- The skew map preserves Lebesgue measure on `ℝ²`. -/
theorem measurePreserving_skewEquiv (hh : Measurable h) :
    MeasurePreserving (skewEquiv h hh) volume volume := by
  have key := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (μc := (volume : Measure ℝ))
    (μd := (volume : Measure ℝ)) (g := fun a b => b + h a)
    (measurable_snd.add (hh.comp measurable_fst))
    (Filter.Eventually.of_forall fun a => map_add_right_eq_self (volume : Measure ℝ) (h a))
  exact key

/-- The shear `(s, t) ↦ (s + h t, t)` as a measurable equivalence of `ℝ × ℝ`. -/
def shearFstEquiv (h : ℝ → ℝ) (hh : Measurable h) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans ((skewEquiv h hh).trans MeasurableEquiv.prodComm)

@[simp] theorem shearFstEquiv_apply (hh : Measurable h) (p : ℝ × ℝ) :
    shearFstEquiv h hh p = (p.1 + h p.2, p.2) := rfl

/-- The shear `(r, x) ↦ (x, r + h x)` as a measurable equivalence of `ℝ × ℝ`. -/
def shearSndEquiv (h : ℝ → ℝ) (hh : Measurable h) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans (skewEquiv h hh)

@[simp] theorem shearSndEquiv_apply (hh : Measurable h) (p : ℝ × ℝ) :
    shearSndEquiv h hh p = (p.2, p.1 + h p.2) := rfl

theorem measurePreserving_prodComm :
    MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))

theorem measurePreserving_shearFstEquiv (hh : Measurable h) :
    MeasurePreserving (shearFstEquiv h hh) volume volume :=
  (measurePreserving_prodComm.comp (measurePreserving_skewEquiv hh)).comp
    measurePreserving_prodComm

theorem measurePreserving_shearSndEquiv (hh : Measurable h) :
    MeasurePreserving (shearSndEquiv h hh) volume volume :=
  (measurePreserving_skewEquiv hh).comp measurePreserving_prodComm

variable {F : ℝ × ℝ → ℝ}

theorem integrable_comp_shearFst (hh : Measurable h) :
    Integrable (fun q : ℝ × ℝ => F (q.1 + h q.2, q.2)) ↔ Integrable F :=
  (measurePreserving_shearFstEquiv hh).integrable_comp_emb (shearFstEquiv h hh).measurableEmbedding

theorem integrable_comp_shearSnd (hh : Measurable h) :
    Integrable (fun q : ℝ × ℝ => F (q.2, q.1 + h q.2)) ↔ Integrable F :=
  (measurePreserving_shearSndEquiv hh).integrable_comp_emb (shearSndEquiv h hh).measurableEmbedding

/-- **Shear change of variables, first coordinate**: `∫ F(x,t) dx dt = ∫ ∫ F(s + h t, t) dt ds`. -/
theorem integral_eq_integral_shearFst (hh : Measurable h) (hF : Integrable F) :
    ∫ p, F p = ∫ s, ∫ t, F (s + h t, t) := by
  rw [← (measurePreserving_shearFstEquiv hh).integral_comp' F]
  have hi : Integrable (F ∘ shearFstEquiv h hh) ((volume : Measure ℝ).prod volume) :=
    ((measurePreserving_shearFstEquiv hh).integrable_comp_emb
      (shearFstEquiv h hh).measurableEmbedding).mpr hF
  exact integral_prod (F ∘ shearFstEquiv h hh) hi

/-- **Shear change of variables, second coordinate**: `∫ F(x,t) dx dt = ∫ ∫ F(x, r + h x) dx dr`. -/
theorem integral_eq_integral_shearSnd (hh : Measurable h) (hF : Integrable F) :
    ∫ p, F p = ∫ r, ∫ x, F (x, r + h x) := by
  rw [← (measurePreserving_shearSndEquiv hh).integral_comp' F]
  have hi : Integrable (F ∘ shearSndEquiv h hh) ((volume : Measure ℝ).prod volume) :=
    ((measurePreserving_shearSndEquiv hh).integrable_comp_emb
      (shearSndEquiv h hh).measurableEmbedding).mpr hF
  exact integral_prod (F ∘ shearSndEquiv h hh) hi

end ShearChangeOfVariables

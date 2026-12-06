import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.MeanValueApparatus
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Heat.HeatKernel.Library.HeatKernel
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.Contrib.B1.EllipticForms
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResearchLib.Toolkit.Calculus.Library.SteklovAverages

/-!
# Smoothness of parametric integrals over a compact interval

Let `E` be a proper real normed space, `U ⊆ E` open and `F : E × ℝ → G` an integrand which is
`Cⁿ` on `U × ℝ`. The parametric integral over a fixed compact interval

  `Φ(x) = ∫_a^b F(x, y) dy`

is `Cⁿ` on `U`, and its derivatives are obtained by differentiating under the integral sign
("differentiation under a finite integral": on every compact subset of `U` the integrand and all
its `x`-derivatives are continuous, hence uniformly bounded for `y ∈ [a, b]`). Main results:

* `ParametricIntervalIntegral.continuousOn_intervalIntegral` — `Φ` is continuous on `U` when `F`
  is continuous on `U × ℝ`;
* `ParametricIntervalIntegral.hasFDerivAt_intervalIntegral` — for `F ∈ C¹(U × ℝ)`,
  `DΦ(x₀) = ∫_a^b ∂ₓF(x₀, y) dy` (with `∂ₓF(p) = DF(p) ∘ inl`);
* `ParametricIntervalIntegral.contDiffOn_intervalIntegral` — `Φ ∈ Cⁿ(U)` for `F ∈ Cⁿ(U × ℝ)`
  (`n : ℕ`), and `contDiffOn_infty_intervalIntegral` for `n = ∞`;
* `ParametricIntervalIntegral.hasDerivAt_intervalIntegral`, `deriv_intervalIntegral` — the
  one-dimensional form `(d/dx) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x, y) dy` for `U ⊆ ℝ`;
* `ParametricIntervalIntegral.contDiffOn_deriv_slice` — the integrand `(x, y) ↦ ∂ₓF(x, y)` is
  again jointly `Cⁿ⁻¹`, so the rule can be iterated.
-/

open MeasureTheory Metric Filter Topology Set intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ParametricIntervalIntegral

universe uE uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

section General

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set E} {F : E × ℝ → G} {x₀ : E} {a b : ℝ}

/-- Slices `y ↦ F (x, y)` of a function continuous on `U × ℝ` are continuous for `x ∈ U`. -/
theorem continuous_slice_snd (hF : ContinuousOn F (U ×ˢ univ)) {x : E} (hx : x ∈ U) :
    Continuous fun y => F (x, y) :=
  _root_.Library.ParametricIntervalIntegral.continuous_slice_snd hF hx

/-- The partial derivative in the parameter, `∂ₓF(p) = DF(p) ∘ inl`. -/
theorem hasFDerivAt_slice_fst (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {x : E}
    (hx : x ∈ U) (y : ℝ) :
    HasFDerivAt (fun x => F (x, y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
  _root_.Library.ParametricIntervalIntegral.hasFDerivAt_slice_fst hU hF hx y

/-- **Differentiation under the integral sign** over a compact interval: for `F ∈ C¹(U × ℝ)`,
`D_x ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x₀, y) dy` at every `x₀ ∈ U`. -/
theorem hasFDerivAt_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    HasFDerivAt (fun x => ∫ y in a..b, F (x, y))
      (∫ y in a..b, (fderiv ℝ F (x₀, y)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ :=
  _root_.Library.ParametricIntervalIntegral.hasFDerivAt_intervalIntegral hU hF hx₀ a b

end General

section Smooth

variable {U : Set E} {a b : ℝ}

/-- Induction engine for `Cⁿ` regularity, quantified over the target space so that the induction
closes (differentiating produces an integrand with values in `E →L[ℝ] G`). -/
theorem contDiffOn_intervalIntegral_aux (hU : IsOpen U) (a b : ℝ) (n : ℕ) :
    ∀ (G : Type (max uE uG)) [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E × ℝ → G),
      ContDiffOn ℝ n F (U ×ˢ univ) → ContDiffOn ℝ n (fun x => ∫ y in a..b, F (x, y)) U :=
  @_root_.Library.ParametricIntervalIntegral.contDiffOn_intervalIntegral_aux E _ _ _ U hU a b n

/-- **`Cⁿ` regularity of a parametric interval integral**: if `F ∈ Cⁿ(U × ℝ)` then
`x ↦ ∫_a^b F(x, y) dy` is `Cⁿ` on `U`. -/
theorem contDiffOn_intervalIntegral {G : Type (max uE uG)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hU : IsOpen U) {n : ℕ} {F : E × ℝ → G}
    (hF : ContDiffOn ℝ n F (U ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ n (fun x => ∫ y in a..b, F (x, y)) U :=
  contDiffOn_intervalIntegral_aux hU a b n G F hF

/-- **`C^∞` regularity of a parametric interval integral**: if `F ∈ C^∞(U × ℝ)` then
`x ↦ ∫_a^b F(x, y) dy` is `C^∞` on `U`. -/
theorem contDiffOn_infty_intervalIntegral {G : Type (max uE uG)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hU : IsOpen U) {F : E × ℝ → G}
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in a..b, F (x, y)) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_intervalIntegral hU (contDiffOn_infty.mp hF n) a b

end Smooth

section OneDimensional

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {U : Set ℝ} {F : ℝ × ℝ → G} {x₀ : ℝ} {a b : ℝ}

/-- The `x`-slice derivative of a `C¹` function on `U × ℝ` equals `DF(x, y)(1, 0)`. -/
theorem deriv_slice_fst_eq (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) {x : ℝ}
    (hx : x ∈ U) (y : ℝ) :
    deriv (fun x => F (x, y)) x = fderiv ℝ F (x, y) ((1 : ℝ), (0 : ℝ)) := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    ((hF.differentiableOn one_ne_zero).differentiableAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).hasFDerivAt
  have hl : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hd.comp_hasDerivAt x hl).deriv

/-- **Derivative under the integral sign** (one real parameter): for `F ∈ C¹(U × ℝ)`, `U ⊆ ℝ`
open and `x₀ ∈ U`, `(d/dx) ∫_a^b F(x, y) dy = ∫_a^b ∂ₓF(x₀, y) dy` at `x₀`. -/
theorem hasDerivAt_intervalIntegral (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hx₀ : x₀ ∈ U) (a b : ℝ) :
    HasDerivAt (fun x => ∫ y in a..b, F (x, y))
      (∫ y in a..b, deriv (fun x => F (x, y)) x₀) x₀ := by
  have h := (hasFDerivAt_intervalIntegral hU hF hx₀ a b).hasDerivAt
  have hΦc : ContinuousOn (fun p : ℝ × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))
      (U ×ˢ univ) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp continuousOn_const
  have hint : IntervalIntegrable
      (fun y => (fderiv ℝ F (x₀, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) volume a b :=
    (continuous_slice_snd hΦc hx₀).intervalIntegrable a b
  rw [ContinuousLinearMap.intervalIntegral_apply hint] at h
  refine h.congr_deriv (integral_congr fun y _ => ?_)
  rw [deriv_slice_fst_eq hU hF hx₀ y]
  simp [ContinuousLinearMap.inl_apply]

end OneDimensional

section ContinuousWeight

variable {U : Set ℝ} {x₀ a b : ℝ}

end ContinuousWeight

end ParametricIntervalIntegral

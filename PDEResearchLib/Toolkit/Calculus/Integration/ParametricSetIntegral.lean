import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousOn
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Parabolic.Library.ParabolicEnergy

/-!
# Parameter integrals over a set of finite measure: derivative and continuity

For an integrand `f : X → ℝ → ℝ`, `(x, τ) ↦ f x τ`, jointly continuous on `K' × I` where `K'` is a
compact set containing the integration set `K` (of finite `μ`-measure) and `I` a compact interval,

* `ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn`: if `τ ↦ f x τ` has derivative
  `f' x τ` on `(t − δ, t + δ)` for `x ∈ K` and `f'` is jointly continuous on
  `K' × [t − δ, t + δ]`, then `τ ↦ ∫_K f(x, τ) dμ` has derivative `∫_K f'(x, t) dμ` at `t`
  (differentiation under the integral sign, dominated by the sup of `|f'|` on the compact set);
* `ParametricIntegral.continuousOn_setIntegral_of_continuousOn`: `τ ↦ ∫_K f(x, τ) dμ` is
  continuous on `I` (dominated convergence).

These are the measure-space-agnostic versions of the `EN m` lemmas used by the energy identities
(`Parabolic.hasDerivAt_setIntegral_of_continuousOn`); they apply in particular to balls in
`EuclideanSpace ℝ (Fin n)` with Lebesgue measure.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ParametricIntegral

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {K K' : Set X}

/-- **Differentiation under the integral sign** over a set `K` of finite measure contained in a
compact set `K'` on which `f` and `f'` are jointly continuous. -/
theorem hasDerivAt_setIntegral_of_continuousOn (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hKm : MeasurableSet K) (hμK : μ K < ∞)
    {f f' : X → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hcont' : ContinuousOn (fun p : X × ℝ => f' p.1 p.2) (K' ×ˢ Icc (t - δ) (t + δ)))
    (hderiv : ∀ x ∈ K, ∀ τ ∈ Ioo (t - δ) (t + δ), HasDerivAt (f x) (f' x τ) τ) :
    HasDerivAt (fun τ => ∫ x in K, f x τ ∂μ) (∫ x in K, f' x t ∂μ) t :=
  _root_.Library.Parabolic.hasDerivAt_setIntegral_of_continuousOn_prod hK' hKK' hKm hμK hδ hcont hcont' hderiv

/-- **Continuity of a parameter integral** over a set of finite measure inside a compact set on
which the integrand is jointly continuous. -/
theorem continuousOn_setIntegral_of_continuousOn (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hKm : MeasurableSet K) (hμK : μ K < ∞)
    {f : X → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hcont : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (K' ×ˢ I)) :
    ContinuousOn (fun τ => ∫ x in K, f x τ ∂μ) I :=
  _root_.Library.Parabolic.continuousOn_setIntegral_of_continuousOn_prod hK' hKK' hKm hμK hI hcont

end ParametricIntegral

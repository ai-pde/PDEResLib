import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.SchwartzComplexGaussian
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable
import PDEResearchLib.Toolkit.HarmonicAnalysis.Schwartz.FourierTransformSchwartz
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.FourierHs.HomogeneousSobolevL2
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.FourierSobolevApparatus
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.CriticalSobolevEmbedding
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.RieszPotentials

/-!
# The Fourier transform of `|x|^{−α}` (`0 < α < d`) as a tempered distribution

On a finite-dimensional real inner product space `V` of dimension `d`, for `0 < α < d`, the
locally integrable function `|x|^{−α}` (polynomially bounded at infinity) defines a tempered
distribution, and so does `|ξ|^{α−d}`. The distributional Fourier transform of `|x|^{−α}` is,
by definition, the functional `φ ↦ ∫ |x|^{−α} 𝓕φ(x) dx` on Schwartz functions. We prove
(`RieszPotentialFT.integral_norm_rpow_neg_mul_fourier`) that for every `φ ∈ 𝓢(V, ℂ)`

`∫ |x|^{−α} 𝓕φ(x) dx = π^{α − d/2} Γ((d−α)/2)/Γ(α/2) ∫ |ξ|^{α−d} φ(ξ) dξ`,

i.e. `𝓕(|x|^{−α}) = π^{α−d/2} Γ((d−α)/2)/Γ(α/2) |ξ|^{α−d}` in `𝓢'(V)`, for Mathlib's convention
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`. In the convention `f̂(ξ) = ∫ e^{−i x·ξ} f(x) dx`
(`FourierSchwartz.unnormalizedFT`) the constant becomes `2^{d−α} π^{d/2} Γ((d−α)/2)/Γ(α/2)`
(`integral_norm_rpow_neg_mul_unnormalizedFT`).

The proof is the classical Gamma-function subordination
`|x|^{−α} = Γ(α/2)⁻¹ ∫_0^∞ t^{α/2−1} e^{−t|x|²} dt`, Fubini, the Gaussian Fourier transform
`𝓕(e^{−t|x|²}) = (π/t)^{d/2} e^{−π²|ξ|²/t}`, Fubini again, and the Gamma integral
`∫_0^∞ t^{γ−1} e^{−c/t} dt = c^{γ} Γ(−γ)` (`γ = (α−d)/2 < 0`).
-/

open Real MeasureTheory Set SchwartzMap Metric
open scoped FourierTransform ENNReal

noncomputable section

namespace RieszPotentialFT

/-! ### Gamma-function integrals on `(0, ∞)` -/

/-! ### `|x|^{−a}` against Schwartz functions -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|x|^{−a}` is integrable on every ball `B(0,R)` when `a < d`. -/
theorem integrableOn_norm_rpow_neg_ball [Nontrivial V] {a : ℝ} (ha : a < Module.finrank ℝ V)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : V => ‖x‖ ^ (-a)) (ball (0 : V) R) :=
  _root_.Library.RieszPotentialFT.integrableOn_norm_rpow_neg_ball ha hR

/-- `|x|^{−a} |ψ(x)|` is integrable for `0 ≤ a < d` and Schwartz `ψ`. -/
theorem integrable_norm_rpow_neg_mul_schwartz [Nontrivial V] {a : ℝ} (ha0 : 0 ≤ a)
    (had : a < Module.finrank ℝ V) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : V => ‖x‖ ^ (-a) * ‖ψ x‖) := by
  set S := SchwartzMap.seminorm ℂ 0 0 ψ with hS_def
  have hS : ∀ x, ‖ψ x‖ ≤ S := fun x => ψ.norm_le_seminorm ℂ x
  have h0 : IntegrableOn (fun x : V => ‖x‖ ^ (-a) * S) (ball (0 : V) 1) :=
    (integrableOn_norm_rpow_neg_ball had one_pos).mul_const S
  have hint1 : Integrable ((ball (0 : V) 1).indicator fun x => ‖x‖ ^ (-a) * S) :=
    h0.integrable_indicator measurableSet_ball
  have hint2 : Integrable (fun x => ‖ψ x‖) := ψ.integrable.norm
  refine (hint1.add hint2).mono' ?_ ?_
  · exact ((measurable_norm.pow_const _).mul ψ.continuous.measurable.norm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    by_cases hx : x ∈ ball (0 : V) 1
    · rw [Set.indicator_of_mem hx]
      have h1 := hS x
      have h0 : 0 ≤ ‖x‖ ^ (-a) := by positivity
      nlinarith [norm_nonneg (ψ x)]
    · rw [Set.indicator_of_notMem hx, zero_add]
      rw [mem_ball, dist_zero_right, not_lt] at hx
      have h1 : ‖x‖ ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
      calc ‖x‖ ^ (-a) * ‖ψ x‖ ≤ 1 * ‖ψ x‖ := by gcongr
        _ = ‖ψ x‖ := one_mul _

/-- Complex form: `|x|^{−a} ψ(x)` is integrable for `0 ≤ a < d` and Schwartz `ψ`. -/
theorem integrable_norm_rpow_neg_smul_schwartz [Nontrivial V] {a : ℝ} (ha0 : 0 ≤ a)
    (had : a < Module.finrank ℝ V) (ψ : 𝓢(V, ℂ)) :
    Integrable (fun x : V => ((‖x‖ ^ (-a) : ℝ) : ℂ) * ψ x) := by
  refine (integrable_norm_rpow_neg_mul_schwartz ha0 had ψ).mono' ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
      ψ.continuous.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-! ### Fubini on `(0, ∞) × V` -/

/-! ### The Gaussian Fourier duality -/

/-! ### Assembly: `𝓕(|x|^{−α}) = C |ξ|^{α−d}` -/

/-- For almost every `x` with respect to `(volume : Measure V)`, `x` is nonzero. -/
theorem ae_ne_zero [Nontrivial V] : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 :=
  _root_.HomogeneousSobolevL2.ae_ne_zero

section main

variable [Nontrivial V] {α : ℝ}

end main

end RieszPotentialFT

end

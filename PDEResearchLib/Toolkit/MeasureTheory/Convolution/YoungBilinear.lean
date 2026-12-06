import PDEResearchLib.Toolkit.MeasureTheory.Convolution.YoungInequality
import Mathlib.Analysis.Normed.Operator.Mul
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Young's convolution inequality for vector-valued functions and bilinear pairings

`Convolution/YoungInequality.lean` proves Young's inequality for real-valued functions and the
pairing `ContinuousLinearMap.lsmul ℝ ℝ`. Here we extend it to Mathlib's general convolution
`k ⋆[L, μ] f = ∫ L (k t) (f (· − t)) dμ(t)` for an arbitrary continuous bilinear map
`L : E →L[ℝ] F →L[ℝ] E'`, at the price of the factor `‖L‖`:

* `YoungConvolution.eLpNorm_convolution_le_bilin` — for `p, r, q ∈ [1, ∞]` with
  `1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`;
* `YoungConvolution.eLpNorm_convolution_mul_le` — the complex-valued case `L = mul ℂ ℂ`
  (`‖mul ℂ ℂ‖ ≤ 1`): `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}` for `k, f : G → ℂ`;
* `YoungConvolution.convolution_mul_apply` — `(k ⋆ f)(x) = ∫ k(x − y) f(y) dy`, the form in which
  convolutions appear in the Fourier-analytic modules.

The proofs only use the pointwise bound `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`
(`enorm_convolution_le_bilin`) and the `ℝ≥0∞`-valued positive Young inequality
`YoungConvolution.lintegral_rpow_lintegral_mul_le` (finite exponents), resp. Hölder and the
translation invariance of `μ` (endpoints).
-/

open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')

/-! ### The pointwise bound -/

/-! ### Finite exponents -/

/-! ### Endpoints -/

/-! ### The unified statement -/

/-- **Young's convolution inequality for bilinear pairings**, exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q`: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_le_bilin μ L hk hf hp hr hpqr

/-! ### Complex-valued functions -/


/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings define the same convolution. -/
theorem convolution_mulC_eq (k f : G → ℂ) :
    k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f = k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f :=
  _root_.Library.YoungConvolution.convolution_mulC_eq μ k f

/-- **Young's inequality for complex-valued functions**, with Mathlib's `ℂ`-bilinear pairing
`mul ℂ ℂ` (the one appearing in `Real.fourier_mul_convolution_eq`). -/
theorem eLpNorm_convolution_mulC_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_mul_le μ hk hf hp hr hpqr

/-- `(k ⋆[mul ℂ ℂ] f)(x) = ∫ k(x − y) f(y) dy`. -/
theorem convolution_mulC_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ :=
  _root_.Library.YoungConvolution.convolution_mul_apply μ k f x

end YoungConvolution

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PDEResLib.Toolkit.DeclarationCompatibility
import PDEResLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Young's convolution inequality and the necessity of `1 + 1/q = 1/p + 1/r`

Let `G` be a finite-dimensional real normed space with an additive Haar measure `μ` (e.g. `ℝⁿ`
with Lebesgue measure) and let `k ⋆ f = ∫ k(t) f(· − t) dμ(t)` be Mathlib's convolution
(`k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f`) of real-valued functions.

## Sufficiency (Young's inequality)

* `YoungConvolution.eLpNorm_convolution_le` — for real exponents `1 ≤ p, r`, `0 < q` with
  `1/p + 1/r = 1 + 1/q`: `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. The proof is the three-factor
  Hölder inequality (`ENNReal.lintegral_prod_norm_pow_le`) applied pointwise to
  `|k(t)| |f(x−t)| = (|k(t)|^r |f(x−t)|^p)^{1/q} (|k(t)|^r)^{1/r−1/q} (|f(x−t)|^p)^{1/p−1/q}`,
  followed by Tonelli and translation invariance.
* `YoungConvolution.eLpNorm_convolution_le_top` (`q = ∞`, `1/p + 1/r = 1`, Hölder),
  `eLpNorm_convolution_le_top_left` (`r = ∞`, `p = 1`) and
  `eLpNorm_convolution_le_top_right` (`p = ∞`, `r = 1`): the endpoint cases.
* `YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv` — the unified statement for
  exponents `p, r, q ∈ [1, ∞]` (in `ℝ≥0∞`) with `p⁻¹ + r⁻¹ = 1 + q⁻¹`.

## Necessity (scaling)

* `YoungConvolution.inv_add_inv_eq_of_convolution_bound` — if for some `C` the bound
  `‖k ⋆ f‖_{L^q} ≤ C ‖k‖_{L^r} ‖f‖_{L^p}` holds for all `k ∈ L^r`, `f ∈ L^p`, then
  `p⁻¹ + r⁻¹ = 1 + q⁻¹`. The proof applies the bound to the dilates `k(ρ·)`, `f(ρ·)` of a fixed
  pair of normalized bump functions, using `(k_ρ ⋆ f_ρ)(x) = ρ^{−d} (k ⋆ f)(ρx)`
  (`convolution_dilate`) and `‖g(ρ·)‖_{L^s} = ρ^{−d/s} ‖g‖_{L^s}` (`eLpNorm_dilate`), and compares
  powers of `ρ`.
-/

open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-! ### The pointwise bound for the convolution -/

/-- For a convergent convolution of nonnegative real functions, its norm
equals the positive convolution integral in the reversed variable. -/
theorem enorm_convolution_eq_lintegral_of_nonneg {k f : G → ℝ} (x : G)
    (hk : ∀ t, 0 ≤ k t) (hf : ∀ t, 0 ≤ f t)
    (h : ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ =
      ∫⁻ y, ENNReal.ofReal (k (x - y) * f y) ∂μ := by
  have hn : ∀ t, 0 ≤ k t * f (x - t) := fun t => mul_nonneg (hk _) (hf _)
  change Integrable (fun t => k t * f (x - t)) μ at h
  rw [convolution_def]
  change ‖∫ t, k t * f (x - t) ∂μ‖ₑ = _
  rw [Real.enorm_eq_ofReal (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hn)]
  let F := fun y => ENNReal.ofReal (k (x - y) * f y)
  have hs : (fun t => ENNReal.ofReal (k t * f (x - t))) = fun t => F (x - t) := by
    funext t
    simp [F]
  rw [hs]
  exact (μ.measurePreserving_sub_left x).lintegral_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding F

/-! ### Young's inequality, finite exponents -/

section Finite

variable {K F : G → ℝ≥0∞}

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow (hK : AEMeasurable K μ) (hF : AEMeasurable F μ) {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : G) :
    ∫⁻ t, K t * F (x - t) ∂μ ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, K t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, F t ^ p ∂μ) ^ (1 / p - 1 / q) :=
  _root_.Library.YoungConvolution.lintegral_mul_le_rpow μ hK hF hp hr hq hpqr x

/-- **Young's convolution inequality** (finite exponents): for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (ENNReal.ofReal q) μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_le μ hk hf hp hr hq hpqr

end Finite

/-! ### The endpoint cases -/

section Endpoints

/-- **Young's inequality, `q = ∞`** (Hölder): for conjugate exponents `1/p + 1/r = 1`,
`‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_top {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_le_top μ hk hf hpr

/-- **Young's inequality, `r = ∞`, `p = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^∞} ‖f‖_{L^1}`. -/
theorem eLpNorm_convolution_le_top_left {k f : G → ℝ} (hf : AEStronglyMeasurable f μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      PDEResLib.eLpNormWithoutMeasurability k ∞ μ * PDEResLib.eLpNormWithoutMeasurability f 1 μ :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_le_top_left μ hf

/-- **Young's inequality, `p = ∞`, `r = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^1} ‖f‖_{L^∞}`. -/
theorem eLpNorm_convolution_le_top_right {k f : G → ℝ} (hk : AEStronglyMeasurable k μ) :
    PDEResLib.eLpNormWithoutMeasurability (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      PDEResLib.eLpNormWithoutMeasurability k 1 μ * PDEResLib.eLpNormWithoutMeasurability f ∞ μ :=
  _root_.Library.YoungConvolution.eLpNorm_convolution_le_top_right μ hk

end Endpoints

/-! ### Young's inequality for exponents in `[1, ∞]` -/

section Unified

/-- **Young's convolution inequality** for exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q` (in `ℝ≥0∞`, `1/∞ = 0`): `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_of_inv_add_inv {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ :=
  @_root_.Library.YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv G _ _ _ _ _ μ _ k f hk hf p r q hp hr hpqr

end Unified

/-! ### Necessity of the exponent relation (scaling) -/

section Scaling

/-- The dilation `g_ρ(x) = g(ρ x)`. -/
def dilate (ρ : ℝ) (g : G → ℝ) : G → ℝ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.YoungConvolution.dilate ρ g)

/-- **`L^s` scaling**: `‖g(ρ ·)‖_{L^s} = (ρ^d)^{−1/s} ‖g‖_{L^s}` (`d = dim G`). -/
theorem eLpNorm_dilate {ρ : ℝ} (hρ : 0 < ρ) {g : G → ℝ} (hg : AEStronglyMeasurable g μ)
    (s : ℝ≥0∞) :
    eLpNorm (dilate ρ g) s μ =
      ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ (1 / s).toReal * eLpNorm g s μ :=
  _root_.GraduateBatchB273.Library.YoungConvolution.eLpNorm_dilate μ hρ hg s

end Scaling

section Necessity

variable [Nontrivial G]

/-- The normalized bump `g = φ.normed μ` with `φ` the standard bump of radii `1 < 2`. -/
noncomputable def bump (μ : Measure G) [μ.IsAddHaarMeasure] : G → ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : G)).normed μ

end Necessity

/-- The `L^q` bound for the positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` of two nonnegative
functions (the integrated form of Young's inequality):
`∫⁻ (∫⁻ K(t) F(x−t) dt)^q dx ≤ (∫⁻ K^r)^{q/r} (∫⁻ F^p)^{q/p}`. -/
theorem lintegral_rpow_lintegral_mul_le {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ ≤
      (∫⁻ t, K t ^ r ∂μ) ^ (q / r) * (∫⁻ t, F t ^ p ∂μ) ^ (q / p) :=
  _root_.Library.YoungConvolution.lintegral_rpow_lintegral_mul_le μ hK hF hp hr hq hpqr

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q` (`q < ∞`), the convolution integral
`∫ k(t) f(x − t) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (hkr : ∫⁻ t, ‖k t‖ₑ ^ r ∂μ ≠ ∞)
    (hfp : ∫⁻ t, ‖f t‖ₑ ^ p ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
  _root_.Library.YoungConvolution.ae_convolutionExistsAt μ hk hf hp hr hq hpqr hkr hfp

/-- Positive convolution as a lower integral almost everywhere under the finite-exponent
Young hypotheses. -/
theorem ae_enorm_convolution_eq_lintegral_of_nonneg {k f : G → ℝ} {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q)
    (hk : MemLp k (ENNReal.ofReal r) μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hk₀ : ∀ t, 0 ≤ k t) (hf₀ : ∀ t, 0 ≤ f t) :
    ∀ᵐ x ∂μ, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ =
      ∫⁻ y, ENNReal.ofReal (k (x - y) * f y) ∂μ := by
  have hfinite {g : G → ℝ} {a : ℝ} (ha : 0 < a)
      (hg : MemLp g (ENNReal.ofReal a) μ) : (∫⁻ t, ‖g t‖ₑ ^ a ∂μ) ≠ ⊤ := by
    have h := hg.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [ha]) (by simp)
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal ha.le] at h
    intro htop
    exact h (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr ha)])
  filter_upwards [ae_convolutionExistsAt μ hk.aestronglyMeasurable hf.aestronglyMeasurable
    hp hr hq hpqr (hfinite (by linarith) hk) (hfinite (by linarith) hf)] with x hx
  exact enorm_convolution_eq_lintegral_of_nonneg μ x hk₀ hf₀ hx

end YoungConvolution

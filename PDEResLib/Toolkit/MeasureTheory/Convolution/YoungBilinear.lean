import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PDEResLib.Toolkit.MeasureTheory.Convolution.KernelYoung

/-!
# Young's convolution inequality for vector-valued functions and bilinear pairings

Let `G` be a finite-dimensional real normed space with an additive Haar measure `μ`. Young's
inequality is proved for Mathlib's general convolution `k ⋆[L, μ] f = ∫ L (k t) (f (· − t)) dμ(t)`
with an arbitrary continuous bilinear map `L : E →L[ℝ] F →L[ℝ] E'`, with the factor `‖L‖`. The
real-valued case is in `YoungInequality.lean`.

* `YoungConvolution.eLpNorm_convolution_le_bilin` — for `p, r, q ∈ [1, ∞]` with
  `1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`;
* `YoungConvolution.eLpNorm_convolution_mul_le` — the complex-valued case `L = mul ℂ ℂ`
  (`‖mul ℂ ℂ‖ ≤ 1`): `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}` for `k, f : G → ℂ`;
* `YoungConvolution.convolution_mul_apply` — `(k ⋆ f)(x) = ∫ k(x − y) f(y) dy`, the form in which
  convolutions appear in the Fourier-analytic modules.

The proofs only use the pointwise bound `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`
(`enorm_convolution_le_bilin`) and Young's inequality for lower integrals
(`PDEResLib.eLpNorm_lintegral_mul_sub_le_of_inv_add_inv`), which is the case `K(x, t) = F(x − t)` of
Young's inequality for positive kernels (`PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le` in
`KernelYoung.lean`), all slices of this kernel having the same `L^p` norm as `F`.
-/

open MeasureTheory ENNReal Filter PDEResLib
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-! ### The positive convolution -/

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : G) :
    ∫⁻ t, K t * F (x - t) ∂μ ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, K t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, F t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  have h := lintegral_mul_le_rpow_mul_rpow_mul_rpow (g := fun t ↦ F (x - t)) hK
    (hF.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving) hp hr hq hpqr
  rwa [lintegral_sub_left_eq_self (fun t ↦ F t ^ p) x] at h

/-- The `L^q` bound for the positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` of two nonnegative
functions (the integrated form of Young's inequality):
`∫⁻ (∫⁻ K(t) F(x−t) dt)^q dx ≤ (∫⁻ K^r)^{q/r} (∫⁻ F^p)^{q/p}`. -/
theorem lintegral_rpow_lintegral_mul_le {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ ≤
      (∫⁻ t, K t ^ r ∂μ) ^ (q / r) * (∫⁻ t, F t ^ p ∂μ) ^ (q / p) :=
  lintegral_rpow_lintegral_mul_le_of_ae_lintegral_rpow_le (K := fun x t ↦ F (x - t)) hK
    (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)) hp hr hq hpqr
    (.of_forall fun x ↦ (lintegral_sub_left_eq_self (fun t ↦ F t ^ p) x).le)
    (.of_forall fun t ↦ (lintegral_sub_right_eq_self (fun x ↦ F x ^ p) t).le)

/-- **Young's convolution inequality for lower integrals**, exponents in `[1, ∞]`:
`‖∫ K(t) F(· - t) dt‖_{L^q} ≤ ‖K‖_{L^r} ‖F‖_{Lᵖ}` if `1/p + 1/r = 1 + 1/q`. -/
theorem _root_.PDEResLib.eLpNorm_lintegral_mul_sub_le_of_inv_add_inv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {K F : E → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (fun x ↦ ∫⁻ t, K t * F (x - t) ∂μ) q μ ≤ eLpNorm K r μ * eLpNorm F p μ :=
  eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (K := fun x t ↦ F (x - t)) hK
    (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)) hp hr hpqr
    (.of_forall fun x ↦ (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
      (Measure.measurePreserving_sub_left μ x)).le)
    (.of_forall fun t ↦ (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
      (measurePreserving_sub_right μ t)).le)

/-- **Young's convolution inequality for lower integrals**: for `K, F : E → ℝ≥0∞`, `1 ≤ p, r`,
`0 < q` with `1/p + 1/r = 1 + 1/q`, the function `x ↦ ∫ K(t) F(x - t) dt` satisfies
`‖∫ K(t) F(· - t) dt‖_{L^q} ≤ ‖K‖_{L^r} ‖F‖_{Lᵖ}`. No integrability is assumed. -/
theorem _root_.PDEResLib.eLpNorm_lintegral_mul_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {K F : E → ℝ≥0∞} (hK : AEMeasurable K μ) (hF : AEMeasurable F μ)
    {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (fun x ↦ ∫⁻ t, K t * F (x - t) ∂μ) (ENNReal.ofReal q) μ ≤
      eLpNorm K (ENNReal.ofReal r) μ * eLpNorm F (ENNReal.ofReal p) μ :=
  eLpNorm_lintegral_mul_sub_le_of_inv_add_inv hK hF (by simpa) (by simpa)
    (inv_ofReal_add_inv_ofReal (by linarith) (by linarith) hq hpqr)

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')

/-! ### The pointwise bound -/

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖L a b‖ₑ ≤ ‖L‖ₑ ‖a‖ₑ ‖b‖ₑ`. -/
theorem enorm_bilin_apply_le (a : E) (b : F) : ‖L a b‖ₑ ≤ ‖L‖ₑ * (‖a‖ₑ * ‖b‖ₑ) := by
  rw [← mul_assoc]
  exact L.le_opENorm₂ a b

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`. -/
theorem enorm_convolution_le_bilin (k : G → E) (f : G → F) (x : G) :
    ‖(k ⋆[L, μ] f) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_mono fun t ↦ enorm_bilin_apply_le L _ _

/-! ### Young's inequality -/

/-- **Young's convolution inequality for bilinear pairings**, exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q`: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) := by
  have h := eLpNorm_lintegral_mul_sub_le_of_inv_add_inv hk.eNorm hf.eNorm hp hr hpqr
  rw [eLpNorm_eNorm _ hk, eLpNorm_eNorm _ hf] at h
  refine le_trans ?_ (mul_le_mul_right h _)
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (hk.convolution L hf)
    (.of_forall (enorm_convolution_le_bilin μ L k f))

/-- For `k ∈ L^r`, `f ∈ L^p` with `p, r ∈ [1, ∞]`, `1/p + 1/r = 1 + 1/q`, the convolution integral
`∫ L (k t) (f (x − t)) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x L μ := by
  have hkm := hk.aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hq : q ≠ 0 := by
    rintro rfl
    simp [ENNReal.add_eq_top, (one_pos.trans_le hp).ne', (one_pos.trans_le hr).ne'] at hpqr
  have h := eLpNorm_lintegral_mul_sub_le_of_inv_add_inv hkm.eNorm hfm.eNorm hp hr hpqr
  rw [eLpNorm_eNorm _ hkm, eLpNorm_eNorm _ hfm] at h
  filter_upwards [ae_lt_top_of_eLpNorm_ne_top hq
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hk.eLpNorm_ne_top hf.eLpNorm_ne_top) h)] with x hx
  refine ⟨hkm.convolution_integrand_snd L hfm x,
    (lintegral_mono fun t ↦ enorm_bilin_apply_le L _ _).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  exact ENNReal.mul_lt_top eNorm_lt_top hx

/-- **Young's inequality for bilinear pairings, finite exponents**: for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_of_real {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[L, μ] f) (ENNReal.ofReal q) μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) :=
  eLpNorm_convolution_le_bilin μ L hk hf (by simpa) (by simpa)
    (inv_ofReal_add_inv_ofReal (by linarith) (by linarith) hq hpqr)

/-! ### Endpoints -/

/-- **`q = ∞`** for conjugate exponents in `[1, ∞]`. -/
private theorem eLpNorm_convolution_le_bilin_of_conj {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r : ℝ≥0∞}
    [r.HolderConjugate p] :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) := by
  rw [eLpNorm_exponent_top (hk.convolution L hf), ← mul_assoc]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall (eNorm_convolution_le L hk hf))

/-- **`q = ∞`** (Hölder): for conjugate exponents `1/p + 1/r = 1`,
`‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_top {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) :=
  have := hpr.symm.ennrealOfReal
  eLpNorm_convolution_le_bilin_of_conj μ L hk hf

/-- **`r = ∞`, `p = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^∞} ‖f‖_{L¹}`. -/
theorem eLpNorm_convolution_le_bilin_top_left {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k ∞ μ * eLpNorm f 1 μ) :=
  eLpNorm_convolution_le_bilin_of_conj μ L hk hf

/-- **`p = ∞`, `r = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L¹} ‖f‖_{L^∞}`. -/
theorem eLpNorm_convolution_le_bilin_top_right {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f ∞ μ) :=
  eLpNorm_convolution_le_bilin_of_conj μ L hk hf

/-! ### Complex-valued functions -/

/-- **Young's inequality for complex-valued functions**: for `k, f : G → ℂ` and exponents
`p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`,
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`, where `(k ⋆ f)(x) = ∫ k(t) f(x − t) dt`. -/
theorem eLpNorm_convolution_mul_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  simpa only [ContinuousLinearMap.opENorm_mul, one_mul] using
    eLpNorm_convolution_le_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hk hf hp hr hpqr

/-- The complex convolution `∫ k(x − y) f(y) dy` in the "`x − y` in the kernel" form equals
Mathlib's `k ⋆[mul ℝ ℂ] f`. -/
theorem convolution_mul_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ := by
  rw [convolution_def]
  change ∫ t, k t * f (x - t) ∂μ = _
  rw [← integral_sub_left_eq_self (fun t ↦ k t * f (x - t)) μ x]
  simp

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings define the same convolution. -/
theorem convolution_mulC_eq (k f : G → ℂ) :
    k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f = k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f := by
  funext x
  rw [convolution_def, convolution_def]
  rfl

/-- **Young's inequality for complex-valued functions**, with Mathlib's `ℂ`-bilinear pairing
`mul ℂ ℂ` (the one appearing in `Real.fourier_mul_convolution_eq`). -/
theorem eLpNorm_convolution_mulC_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  rw [convolution_mulC_eq]
  exact eLpNorm_convolution_mul_le μ hk hf hp hr hpqr

/-- `(k ⋆[mul ℂ ℂ] f)(x) = ∫ k(x − y) f(y) dy`. -/
theorem convolution_mulC_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ := by
  rw [convolution_mulC_eq, convolution_mul_apply]

end YoungConvolution

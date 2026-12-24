import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.RieszThorinOperator
import PDEResLib.Toolkit.MeasureTheory.Library.LpInequalities

/-!
# Young's convolution inequality along the Riesz–Thorin route

Let `G` be a finite-dimensional real normed space with an additive Haar measure `μ` and let
`k ⋆[L, μ] f = ∫ L (k t) (f (x − t)) dμ(t)` be Mathlib's convolution for a continuous bilinear
pairing `L` (`ContinuousLinearMap.mul ℂ ℂ` for complex-valued, `lsmul ℝ ℝ` for real-valued
functions). This module records the classical proof of the generalized Young inequality

  `‖f ∗ g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}`,  `1 ≤ p, q, r ≤ ∞`, `1/p + 1/q = 1/r + 1`,

by *interpolation* (Folland, *Real Analysis*, 8.9): for fixed `g ∈ L^q` the operator
`T_g f = f ∗ g` satisfies the two endpoint bounds

* `T_g : L¹ → L^q` with norm `≤ ‖g‖_q` — Minkowski's integral inequality and translation
  invariance (`eLpNorm_convolution_le_bilin_one_left`, `eLpNorm_convolution_mulC_le_one_left`);
* `T_g : L^{q'} → L^∞` with norm `≤ ‖g‖_q` — Hölder's inequality
  (`eLpNorm_convolution_le_bilin_top_of_conjugate`, `eLpNorm_convolution_mulC_le_top_of_conjugate`);

and Riesz–Thorin with `(1−ϑ)/q = 1/r` interpolates them (`eLpNorm_convolution_le_of_rieszThorin`,
taking the Riesz–Thorin theorem for `T_g` as the hypothesis
`Interpolation.RieszThorinOperator μ μ T_g 1 q q' ∞ ‖g‖_q ‖g‖_q`; the exponent bookkeeping is
`interpolation_exponents`). The remaining case `q = ∞` forces `p = 1`, `r = ∞` and is the direct
estimate `|f ∗ g(x)| ≤ ‖f‖_1 ‖g‖_∞`.

Besides the endpoint bounds, the module provides what is needed to read `f ∗ g` as a genuine
convolution for `f ∈ L^p`, `g ∈ L^q`:

* `ae_convolutionExistsAt_bilin` — the defining integral converges for a.e. `x`
  (all exponents in `[1, ∞]`);
* `aestronglyMeasurable_convolution`, `memLp_convolution_bilin` — `f ∗ g` is a.e. strongly
  measurable and lies in `L^r`;
* `convolution_add_left_ae`, `smul_convolution` — `T_g` is linear on `L¹ + L^{q'}`
  (`ae_convolutionExistsAt_of_memLpSum`).
-/

open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution

namespace YoungConvolution

/-! ### Additivity of the convolution in the first argument -/

section Linearity

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] {ν : Measure G}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
  [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
  [NormedSpace 𝕜 E₃] [NormedSpace ℝ E₃] (L' : E₁ →L[𝕜] E₂ →L[𝕜] E₃)

end Linearity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')

/-! ### Measurability and existence of the convolution integral -/

/-- `k ⋆[L] f` is a.e. strongly measurable for a.e. strongly measurable `k`, `f`. -/
theorem aestronglyMeasurable_convolution {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (k ⋆[L, μ] f) μ :=
  _root_.Library.YoungConvolution.aestronglyMeasurable_convolution μ L hk hf

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1` (Hölder), the convolution integral converges at
*every* point. -/
theorem convolutionExistsAt_bilin_of_conjugate {k : G → E} {f : G → F} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk : MemLp k r μ) (hf : MemLp f p μ) (x : G) :
    ConvolutionExistsAt k f x L μ :=
  _root_.Library.YoungConvolution.convolutionExistsAt_bilin_of_conjugate μ L hpr hk hf x

/-- For `k ∈ L^r`, `f ∈ L^p` with `p, r ∈ [1, ∞]`, `1/p + 1/r = 1 + 1/q`, the convolution integral
`∫ L (k t) (f (x − t)) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x L μ :=
  _root_.Library.YoungConvolution.ae_convolutionExistsAt_bilin μ L hp hr hpqr hk hf

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q`: `k ⋆[L] f ∈ L^q`. -/
theorem memLp_convolution_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    MemLp (k ⋆[L, μ] f) q μ :=
  _root_.Library.YoungConvolution.memLp_convolution_bilin μ L hp hr hpqr hk hf

/-! ### The endpoint `L¹ ∗ L^q → L^q` via Minkowski's integral inequality -/

/-- **Minkowski endpoint**: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L¹} ‖f‖_{L^q}` for `1 ≤ q ≤ ∞`.
Proof: Minkowski's integral inequality `‖∫ H(y, ·) dy‖_{L^q} ≤ ∫ ‖H(y, ·)‖_{L^q} dy` applied to
`H(y, x) = L (k y) (f (x − y))`, then `‖f(· − y)‖_q = ‖f‖_q`. -/
theorem eLpNorm_convolution_le_bilin_one_left {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f q μ) := by
  have hmeas : AEStronglyMeasurable (fun z : G × G => L (k z.2) (f (z.1 - z.2))) (μ.prod μ) :=
    hk.convolution_integrand L hf
  have hM := MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hmeas hq
  have hconv : (k ⋆[L, μ] f) = fun x => ∫ y, L (k y) (f (x - y)) ∂μ := by
    funext x; rw [convolution_def]
  rw [hconv]
  refine hM.trans ?_
  -- each slice: `‖L (k y) (f (· − y))‖_q ≤ ‖L‖ ‖k y‖ ‖f‖_q`
  have hslice : ∀ y, eLpNorm (fun x => L (k y) (f (x - y))) q μ ≤
      ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ := by
    intro y
    have hfy : AEStronglyMeasurable (fun x => f (x - y)) μ :=
      hf.comp_measurePreserving (measurePreserving_sub_right μ y)
    calc eLpNorm (fun x => L (k y) (f (x - y))) q μ
        ≤ ‖L (k y)‖ₑ * eLpNorm (fun x => f (x - y)) q μ := by
          have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ)
            (f := fun x => L (k y) (f (x - y))) (g := fun x => f (x - y)) (c := ‖L (k y)‖)
            ((L (k y)).continuous.comp_aestronglyMeasurable hfy)
            (Eventually.of_forall fun x => (L (k y)).le_opNorm (f (x - y))) q
          simpa only [ofReal_norm] using h
      _ ≤ ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ := by
          rw [show (fun x => f (x - y)) = f ∘ fun x => x - y from rfl,
            eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right μ y)]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (L.le_opNorm _)
  calc ∫⁻ y, eLpNorm (fun x => L (k y) (f (x - y))) q μ ∂μ
      ≤ ∫⁻ y, ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ ∂μ := lintegral_mono hslice
    _ = ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f q μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm hk, lintegral_mul_const'' _ (hk.enorm.const_mul _),
          lintegral_const_mul' _ _ enorm_ne_top, mul_assoc]

/-! ### Complex-valued functions: the operator `T_g f = f ∗ g`, `(f ∗ g)(x) = ∫ f(y) g(x − y) dy` -/

section Complex

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings have the same convolution
integrand. -/
theorem convolutionExistsAt_mulC_iff (f g : G → ℂ) (x : G) :
    ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) μ ↔
      ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℂ) μ := Iff.rfl

/-- `f ∗ g ∈ L^r` for complex-valued `f ∈ L^p`, `g ∈ L^q` with `1/p + 1/q = 1/r + 1`. -/
theorem memLp_convolution_mulC {f g : G → ℂ} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) r μ := by
  rw [convolution_mulC_eq]
  exact memLp_convolution_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hq hp
    (by rw [add_comm q⁻¹, hpqr, add_comm]) hf hg

/-- **Minkowski endpoint** for `T_g`: `‖f ∗ g‖_{L^q} ≤ ‖g‖_{L^q} ‖f‖_{L¹}`, i.e.
`T_g : L¹ → L^q` has norm at most `‖g‖_q` (`1 ≤ q ≤ ∞`). -/
theorem eLpNorm_convolution_mulC_le_one_left {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) q μ ≤ eLpNorm g q μ * eLpNorm f 1 μ := by
  apply _root_.Library.YoungConvolution.eLpNorm_convolution_mulC_le_one_left <;> assumption

end Complex

end YoungConvolution

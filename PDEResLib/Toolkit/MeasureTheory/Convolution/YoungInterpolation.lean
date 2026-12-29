import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear
import PDEResLib.Toolkit.MeasureTheory.Integrals.MinkowskiIntegralInequality
import PDEResLib.Toolkit.HarmonicAnalysis.Interpolation.RieszThorinOperator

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

/-- `(k + k') ⋆[L] f = k ⋆[L] f + k' ⋆[L] f` a.e., when both convolution integrals converge a.e. -/
theorem convolution_add_left_ae {k k' : G → E₁} {f : G → E₂}
    (h : ∀ᵐ x ∂ν, ConvolutionExistsAt k f x L' ν)
    (h' : ∀ᵐ x ∂ν, ConvolutionExistsAt k' f x L' ν) :
    (k + k') ⋆[L', ν] f =ᵐ[ν] k ⋆[L', ν] f + k' ⋆[L', ν] f := by
  filter_upwards [h, h'] with x hx hx'
  simp only [Pi.add_apply, convolution_def]
  rw [← integral_add hx hx']
  congr 1
  funext t
  simp [map_add]

end Linearity

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')

/-! ### Measurability and existence of the convolution integral -/

omit [μ.IsAddHaarMeasure] in
/-- `k ⋆[L] f` is a.e. strongly measurable for a.e. strongly measurable `k`, `f`. -/
theorem aestronglyMeasurable_convolution [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (k ⋆[L, μ] f) μ := by
  have h := (hk.convolution_integrand L hf).integral_prod_right'
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  rw [convolution_def]

omit [μ.IsAddHaarMeasure] in
/-- If `t ↦ ‖k t‖ ‖f (x − t)‖` is integrable, the convolution integral `∫ L (k t) (f (x − t)) dt`
converges. -/
theorem convolutionExistsAt_of_integrable_norm_mul [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {x : G}
    (h : Integrable (fun t ↦ ‖k t‖ * ‖f (x - t)‖) μ) : ConvolutionExistsAt k f x L μ := by
  refine (h.const_mul ‖L‖).mono' (hk.convolution_integrand_snd L hf x)
    (Eventually.of_forall fun t ↦ ?_)
  rw [← mul_assoc]
  exact L.le_opNorm₂ _ _

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1` (Hölder), the convolution integral converges at
*every* point. -/
theorem convolutionExistsAt_bilin_of_conjugate {k : G → E} {f : G → F} {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) (hk : MemLp k r μ) (hf : MemLp f p μ) (x : G) :
    ConvolutionExistsAt k f x L μ := by
  refine convolutionExistsAt_of_integrable_norm_mul μ L hk.aestronglyMeasurable
    hf.aestronglyMeasurable ?_
  have : ENNReal.HolderTriple r p 1 := ⟨by rw [add_comm, hpr, inv_one]⟩
  have hfx : MemLp (fun t ↦ ‖f (x - t)‖) p μ :=
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left μ x)).norm
  exact memLp_one_iff_integrable.mp (MemLp.fun_mul (𝕜 := ℝ) hk.norm hfx)

/-- For `k ∈ L^r`, `f ∈ L^p` with `p, r ∈ [1, ∞]`, `1/p + 1/r = 1 + 1/q`, the convolution integral
`∫ L (k t) (f (x − t)) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x L μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  by_cases hqt : q = ∞
  · -- conjugate exponents: the integral converges everywhere
    subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    exact Eventually.of_forall (convolutionExistsAt_bilin_of_conjugate μ L hpqr hk hf)
  -- `q < ∞` forces `p, r < ∞`
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero, add_top] at hpqr
    exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
  have hpt : p ≠ ∞ := by
    intro h; rw [h, ENNReal.inv_top, zero_add] at hpqr
    have : 1 + q⁻¹ ≤ 1 := hpqr ▸ hrinv
    have h1 : q⁻¹ = 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (this.trans (le_of_eq (add_zero _).symm))
      exact le_antisymm this zero_le
    exact hqt (ENNReal.inv_eq_zero.mp h1)
  have hrt : r ≠ ∞ := by
    intro h; rw [h, ENNReal.inv_top, add_zero] at hpqr
    have : 1 + q⁻¹ ≤ 1 := hpqr ▸ hpinv
    have h1 : q⁻¹ = 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (this.trans (le_of_eq (add_zero _).symm))
      exact le_antisymm this zero_le
    exact hqt (ENNReal.inv_eq_zero.mp h1)
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
    rw [← hsum, hpqr, ENNReal.toReal_add one_ne_top (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
  have hkr : ∫⁻ t, ‖k t‖ₑ ^ r.toReal ∂μ ≠ ∞ := by
    have := hk.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hk.aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at this
    exact this.ne
  have hfp : ∫⁻ t, ‖f t‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at this
    exact this.ne
  -- the real-valued statement for `‖k‖`, `‖f‖`
  have hae := ae_convolutionExistsAt μ (k := fun t ↦ ‖k t‖) (f := fun t ↦ ‖f t‖)
    hk.aestronglyMeasurable.norm
    hf.aestronglyMeasurable.norm hpR hrR hqR0 hrel (by simpa using hkr) (by simpa using hfp)
  filter_upwards [hae] with x hx
  refine convolutionExistsAt_of_integrable_norm_mul μ L hk.aestronglyMeasurable
    hf.aestronglyMeasurable ?_
  simpa [ConvolutionExistsAt, smul_eq_mul] using hx

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q`: `k ⋆[L] f ∈ L^q`. -/
theorem memLp_convolution_bilin {k : G → E} {f : G → F} {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hk : MemLp k r μ) (hf : MemLp f p μ) :
    MemLp (k ⋆[L, μ] f) q μ := by
  have hlt := lt_of_le_of_lt (eLpNorm_convolution_le_bilin μ L hk.aestronglyMeasurable
    hf.aestronglyMeasurable hp hr hpqr)
      (ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top hk.eLpNorm_lt_top hf.eLpNorm_lt_top))
  rcases eq_or_ne q 0 with rfl | hq
  · -- `q = 0` contradicts `1/p + 1/r ≤ 2`
    have h2 : p⁻¹ + r⁻¹ ≤ 1 + 1 :=
      add_le_add (ENNReal.inv_le_one.mpr hp) (ENNReal.inv_le_one.mpr hr)
    rw [hpqr, ENNReal.inv_zero, add_top] at h2
    exact absurd h2 (by simp)
  · exact (memLp_iff_eLpNorm_of_ne_zero hq).2 hlt

/-! ### The endpoint `L¹ ∗ L^q → L^q` via Minkowski's integral inequality -/

omit [μ.IsAddHaarMeasure] in
/-- **Minkowski endpoint**: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L¹} ‖f‖_{L^q}` for `1 ≤ q ≤ ∞`.
Proof: Minkowski's integral inequality `‖∫ H(y, ·) dy‖_{L^q} ≤ ∫ ‖H(y, ·)‖_{L^q} dy` applied to
`H(y, x) = L (k y) (f (x − y))`, then `‖f(· − y)‖_q = ‖f‖_q`. -/
theorem eLpNorm_convolution_le_bilin_one_left [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f q μ) := by
  have hmeas : AEStronglyMeasurable (fun z : G × G ↦ L (k z.2) (f (z.1 - z.2))) (μ.prod μ) :=
    hk.convolution_integrand L hf
  have hM := MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hmeas hq
  have hconv : (k ⋆[L, μ] f) = fun x ↦ ∫ y, L (k y) (f (x - y)) ∂μ := by
    funext x; rw [convolution_def]
  rw [hconv]
  refine hM.trans ?_
  -- each slice: `‖L (k y) (f (· − y))‖_q ≤ ‖L‖ ‖k y‖ ‖f‖_q`
  have hslice : ∀ y, eLpNorm (fun x ↦ L (k y) (f (x - y))) q μ ≤
      ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ := by
    intro y
    have hfy : AEStronglyMeasurable (fun x ↦ f (x - y)) μ :=
      hf.comp_measurePreserving (measurePreserving_sub_right μ y)
    calc eLpNorm (fun x ↦ L (k y) (f (x - y))) q μ
        ≤ ‖L (k y)‖ₑ * eLpNorm (fun x ↦ f (x - y)) q μ := by
          have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := μ)
            (f := fun x ↦ L (k y) (f (x - y))) (g := fun x ↦ f (x - y)) (c := ‖L (k y)‖)
            ((L (k y)).continuous.comp_aestronglyMeasurable hfy)
            (Eventually.of_forall fun x ↦ (L (k y)).le_opNorm (f (x - y))) q
          simpa only [ofReal_norm] using h
      _ ≤ ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ := by
          rw [show (fun x ↦ f (x - y)) = f ∘ fun x ↦ x - y from rfl,
            eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right μ y)]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (L.le_opNorm _)
  calc ∫⁻ y, eLpNorm (fun x ↦ L (k y) (f (x - y))) q μ ∂μ
      ≤ ∫⁻ y, ‖L‖ₑ * ‖k y‖ₑ * eLpNorm f q μ ∂μ := lintegral_mono hslice
    _ = ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f q μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hk, lintegral_mul_const'' _ (hk.eNorm.const_mul _),
          lintegral_const_mul' _ _ eNorm_ne_top, mul_assoc]

/-- **Hölder endpoint**: for conjugate exponents `1/p + 1/r = 1` (in `ℝ≥0∞`),
`‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}` (pointwise Hölder inequality and translation
invariance). -/
theorem eLpNorm_convolution_le_bilin_top_of_conjugate {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r : ℝ≥0∞}
    (hpr : p⁻¹ + r⁻¹ = 1) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) := by
  have hp : 1 ≤ p := ENNReal.inv_le_one.mp (hpr ▸ le_self_add)
  have hr : 1 ≤ r := ENNReal.inv_le_one.mp (hpr ▸ le_add_self)
  exact eLpNorm_convolution_le_bilin μ L hk hf hp hr (by rw [hpr, ENNReal.inv_top, add_zero])

/-! ### Complex-valued functions: the operator `T_g f = f ∗ g`, `(f ∗ g)(x) = ∫ f(y) g(x − y) dy` -/

section Complex

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The multiplication pairing `mul ℝ ℂ` has norm `≤ 1`. -/
theorem enorm_mul_real_complex_le_one : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    _ = 1 := ENNReal.ofReal_one

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings have the same convolution
integrand. -/
theorem convolutionExistsAt_mulC_iff (f g : G → ℂ) (x : G) :
    ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) μ ↔
      ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℂ) μ := Iff.rfl

/-- The convolution integral `∫ f(y) g(x − y) dy` of complex-valued `f ∈ L^p`, `g ∈ L^q` with
`1/p + 1/q = 1/r + 1` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt_mulC {f g : G → ℂ} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) μ := by
  have h := ae_convolutionExistsAt_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hq hp
    (by rw [add_comm q⁻¹, hpqr, add_comm]) hf hg
  filter_upwards [h] with x hx
  exact (convolutionExistsAt_mulC_iff μ f g x).mpr hx

/-- `f ∗ g ∈ L^r` for complex-valued `f ∈ L^p`, `g ∈ L^q` with `1/p + 1/q = 1/r + 1`. -/
theorem memLp_convolution_mulC {f g : G → ℂ} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) r μ := by
  rw [convolution_mulC_eq]
  exact memLp_convolution_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hq hp
    (by rw [add_comm q⁻¹, hpqr, add_comm]) hf hg

omit [μ.IsAddHaarMeasure] in
/-- **Minkowski endpoint** for `T_g`: `‖f ∗ g‖_{L^q} ≤ ‖g‖_{L^q} ‖f‖_{L¹}`, i.e.
`T_g : L¹ → L^q` has norm at most `‖g‖_q` (`1 ≤ q ≤ ∞`). -/
theorem eLpNorm_convolution_mulC_le_one_left [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) q μ ≤ eLpNorm g q μ * eLpNorm f 1 μ := by
  rw [convolution_mulC_eq]
  refine (eLpNorm_convolution_le_bilin_one_left μ _ hf hg hq).trans ?_
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * (eLpNorm f 1 μ * eLpNorm g q μ)
      ≤ 1 * (eLpNorm f 1 μ * eLpNorm g q μ) := by gcongr; exact enorm_mul_real_complex_le_one
    _ = eLpNorm g q μ * eLpNorm f 1 μ := by rw [one_mul, mul_comm]

/-- **Hölder endpoint** for `T_g`: for `1/q + 1/q' = 1`, `‖f ∗ g‖_{L^∞} ≤ ‖g‖_{L^q} ‖f‖_{L^{q'}}`,
i.e. `T_g : L^{q'} → L^∞` has norm at most `‖g‖_q`. -/
theorem eLpNorm_convolution_mulC_le_top_of_conjugate {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {q q' : ℝ≥0∞} (hqq' : q⁻¹ + q'⁻¹ = 1) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) ∞ μ ≤ eLpNorm g q μ * eLpNorm f q' μ := by
  rw [convolution_mulC_eq]
  refine (eLpNorm_convolution_le_bilin_top_of_conjugate μ _ hf hg hqq').trans ?_
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * (eLpNorm f q' μ * eLpNorm g q μ)
      ≤ 1 * (eLpNorm f q' μ * eLpNorm g q μ) := by gcongr; exact enorm_mul_real_complex_le_one
    _ = eLpNorm g q μ * eLpNorm f q' μ := by rw [one_mul, mul_comm]

/-- **The direct estimate for `q = ∞`**: `‖f ∗ g‖_{L^∞} ≤ ‖f‖_{L¹} ‖g‖_{L^∞}`
(`|f ∗ g(x)| ≤ ∫ |f(y)| |g(x − y)| dy ≤ ‖f‖_1 ‖g‖_∞`). -/
theorem eLpNorm_convolution_mulC_le_one_top {f g : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) ∞ μ ≤ eLpNorm f 1 μ * eLpNorm g ∞ μ := by
  rw [convolution_mulC_eq]
  refine (eLpNorm_convolution_le_bilin_top_right μ _ hf hg).trans ?_
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * (eLpNorm f 1 μ * eLpNorm g ∞ μ)
      ≤ 1 * (eLpNorm f 1 μ * eLpNorm g ∞ μ) := by gcongr; exact enorm_mul_real_complex_le_one
    _ = eLpNorm f 1 μ * eLpNorm g ∞ μ := one_mul _

/-- For `f ∈ L¹ + L^{q'}` and `g ∈ L^q` (`1/q + 1/q' = 1`), the convolution integral converges
a.e.; hence `T_g` is defined on `L¹ + L^{q'}`. -/
theorem ae_convolutionExistsAt_of_memLpSum {f g : G → ℂ} {q q' : ℝ≥0∞} (hq : 1 ≤ q)
    (hqq' : q⁻¹ + q'⁻¹ = 1) (hf : Interpolation.MemLpSum f 1 q' μ) (hg : MemLp g q μ) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℂ ℂ) μ := by
  obtain ⟨f₀, f₁, h₀, h₁, rfl⟩ := hf
  have hq' : 1 ≤ q' := ENNReal.inv_le_one.mp (hqq' ▸ le_add_self)
  have e₀ := ae_convolutionExistsAt_mulC μ (p := 1) (r := q) le_rfl hq
    (by rw [inv_one, add_comm]) h₀ hg
  have e₁ := ae_convolutionExistsAt_mulC μ (p := q') (r := ∞) hq' hq
    (by rw [ENNReal.inv_top, zero_add, add_comm, hqq']) h₁ hg
  filter_upwards [e₀, e₁] with x hx₀ hx₁
  refine (hx₀.add hx₁).congr (Eventually.of_forall fun t ↦ ?_)
  simp [map_add]

/-- **The interpolation parameter.** For `q < ∞`, `1/p + 1/q = 1/r + 1` and `1/q + 1/q' = 1`,
the parameter `ϑ ∈ [0, 1]` defined by `(1 − ϑ)/q = 1/r` satisfies
`1/p = (1 − ϑ)/1 + ϑ/q'` and `1/r = (1 − ϑ)/q + ϑ/∞`: the interpolated pair of
`(a₀, b₀) = (1, q)`, `(a₁, b₁) = (q', ∞)` is `(p, r)`. -/
theorem interpolation_exponents {p q r q' : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (hqq' : q⁻¹ + q'⁻¹ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * q'⁻¹ ∧
      r⁻¹ = ENNReal.ofReal (1 - θ) * q⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hqinv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq0
  have hqinv_pos : 0 < q⁻¹ := ENNReal.inv_pos.mpr hq_top
  have hqinv_le : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
  set a := q⁻¹.toReal with ha
  have ha_pos : 0 < a := ENNReal.toReal_pos hqinv_pos.ne' hqinv_top
  -- `1/r ≤ 1/q`
  have hrq : r⁻¹ ≤ q⁻¹ := by
    have h1 : r⁻¹ + 1 ≤ q⁻¹ + 1 := by
      rw [← hpqr, add_comm]; exact add_le_add_right (ENNReal.inv_le_one.mpr hp) _
    exact (ENNReal.add_le_add_iff_right one_ne_top).mp h1
  have hrinv_top : r⁻¹ ≠ ∞ := ne_top_of_le_ne_top hqinv_top hrq
  set b := r⁻¹.toReal with hb
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hba : b ≤ a := ENNReal.toReal_mono hqinv_top hrq
  have hpinv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (lt_of_lt_of_le zero_lt_one hp).ne'
  set c := p⁻¹.toReal with hc
  have hcab : c + a = b + 1 := by
    have := congrArg ENNReal.toReal hpqr
    rwa [ENNReal.toReal_add hpinv_top hqinv_top, ENNReal.toReal_add hrinv_top one_ne_top,
      ENNReal.toReal_one] at this
  have hq'inv : q'⁻¹ = 1 - q⁻¹ := by
    rw [← hqq']; exact (ENNReal.add_sub_cancel_left hqinv_top).symm
  have hq'inv_top : q'⁻¹ ≠ ∞ := by
    rw [hq'inv]; exact ne_top_of_le_ne_top one_ne_top tsub_le_self
  have hd : q'⁻¹.toReal = 1 - a := by
    rw [hq'inv, ENNReal.toReal_sub_of_le hqinv_le one_ne_top, ENNReal.toReal_one]
  have hba1 : b / a ≤ 1 := (div_le_one ha_pos).mpr hba
  have hba0 : 0 ≤ b / a := div_nonneg hb_nonneg ha_pos.le
  refine ⟨1 - b / a, by linarith, by linarith, ?_, ?_⟩
  · have h1 : ENNReal.ofReal (1 - (1 - b / a)) * (1 : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have h2 : ENNReal.ofReal (1 - b / a) * q'⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq'inv_top
    rw [← ENNReal.toReal_eq_toReal_iff' hpinv_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩),
      ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith), inv_one,
      ENNReal.toReal_one, hd]
    have key : (1 - (1 - b / a)) * 1 + (1 - b / a) * (1 - a) = 1 - a + b := by
      field_simp
      ring
    rw [key]; linarith
  · rw [ENNReal.inv_top, mul_zero, add_zero,
      ← ENNReal.toReal_eq_toReal_iff' hrinv_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqinv_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    rw [_root_.sub_sub_cancel, div_mul_cancel₀ b ha_pos.ne']

/-- **Young's inequality via Riesz–Thorin** (the classical interpolation proof). Fix `g ∈ L^q`,
`1 ≤ q ≤ ∞`, and let `1/q + 1/q' = 1`. The operator `T_g f = f ∗ g` satisfies
`T_g : L¹ → L^q` and `T_g : L^{q'} → L^∞` with norms `≤ ‖g‖_q` (Minkowski, Hölder). Assuming the
Riesz–Thorin interpolation theorem for `T_g` between these endpoints (`hRT`), for every
`1 ≤ p, r ≤ ∞` with `1/p + 1/q = 1/r + 1` and every `f ∈ L^p`:
`‖f ∗ g‖_{L^r} ≤ ‖f‖_{L^p} ‖g‖_{L^q}` (interpolation parameter `(1 − ϑ)/q = 1/r`; for `q = ∞`,
`p = 1`, `r = ∞` and the bound is the direct estimate `|f ∗ g(x)| ≤ ‖f‖_1 ‖g‖_∞`). -/
theorem eLpNorm_convolution_le_of_rieszThorin {g : G → ℂ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hg : MemLp g q μ) {q' : ℝ≥0∞} (hqq' : q⁻¹ + q'⁻¹ = 1)
    (hRT : Interpolation.RieszThorinOperator μ μ
      (fun f ↦ f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) 1 q q' ∞ (eLpNorm g q μ) (eLpNorm g q μ))
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f : G → ℂ}
    (hf : MemLp f p μ) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  by_cases hqt : q = ∞
  · -- `q = ∞` forces `p = 1`, `r = ∞`: the direct estimate `|f ∗ g(x)| ≤ ‖f‖_1 ‖g‖_∞`
    subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    have hr0 : r⁻¹ = 0 := by
      have : r⁻¹ + 1 ≤ 0 + 1 := by rw [zero_add, ← hpqr]; exact hpinv
      exact le_antisymm ((ENNReal.add_le_add_iff_right one_ne_top).mp this) zero_le
    have hr_top : r = ∞ := ENNReal.inv_eq_zero.mp hr0
    have hp1 : p = 1 := by
      rw [hr0, zero_add] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hr_top; subst hp1
    exact eLpNorm_convolution_mulC_le_one_top μ hf.aestronglyMeasurable hg.aestronglyMeasurable
  -- `q < ∞`: interpolate the endpoints `(1, q)` and `(q', ∞)` with `(1 − ϑ)/q = 1/r`
  have hq' : 1 ≤ q' := ENNReal.inv_le_one.mp (hqq' ▸ le_add_self)
  obtain ⟨θ, hθ0, hθ1, hpθ, hrθ⟩ := interpolation_exponents hp hq hqt hpqr hqq'
  have hmeas : ∀ f : G → ℂ, Interpolation.MemLpSum f 1 q' μ →
      AEStronglyMeasurable (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) μ := fun f hf ↦ by
    rw [convolution_mulC_eq]
    exact aestronglyMeasurable_convolution μ _ hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hadd : ∀ f f' : G → ℂ, Interpolation.MemLpSum f 1 q' μ → Interpolation.MemLpSum f' 1 q' μ →
      (f + f') ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g =ᵐ[μ]
        f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g + f' ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g :=
    fun f f' hf hf' ↦ convolution_add_left_ae _
      (ae_convolutionExistsAt_of_memLpSum μ hq hqq' hf hg)
      (ae_convolutionExistsAt_of_memLpSum μ hq hqq' hf' hg)
  have hsmul : ∀ (c : ℂ) (f : G → ℂ), Interpolation.MemLpSum f 1 q' μ →
      (c • f) ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g =ᵐ[μ]
        c • (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) :=
    fun c f _ ↦ Filter.EventuallyEq.of_eq smul_convolution
  have hb₀ : ∀ f : G → ℂ, MemLp f 1 μ →
      eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) q μ ≤ eLpNorm g q μ * eLpNorm f 1 μ :=
    fun f hf ↦ eLpNorm_convolution_mulC_le_one_left μ hf.aestronglyMeasurable
      hg.aestronglyMeasurable hq
  have hb₁ : ∀ f : G → ℂ, MemLp f q' μ →
      eLpNorm (f ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] g) ∞ μ ≤ eLpNorm g q μ * eLpNorm f q' μ :=
    fun f hf ↦ eLpNorm_convolution_mulC_le_top_of_conjugate μ hf.aestronglyMeasurable
      hg.aestronglyMeasurable hqq'
  have hbound := hRT le_rfl hq hq' le_top hmeas hadd hsmul hb₀ hb₁ θ hθ0 hθ1 p r hpθ hrθ f hf
  have hC : eLpNorm g q μ ^ (1 - θ) * eLpNorm g q μ ^ θ = eLpNorm g q μ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0, sub_add_cancel, ENNReal.rpow_one]
  rw [hC, mul_comm] at hbound
  exact hbound

end Complex

end YoungConvolution

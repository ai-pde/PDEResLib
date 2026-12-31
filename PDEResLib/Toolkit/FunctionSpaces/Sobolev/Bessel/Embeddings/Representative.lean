import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Basic

/-!
# Continuous representatives and interpolation between Sobolev levels in `H^s`

For `s > d/2` (`d = dim E`) an element `u` of the Bessel potential space `H^s = H^{s,2}(E; F)`
(`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`; `F` a complex Hilbert space) is
the continuous function `toZeroAtInfty F hs u = 𝓕⁻ (fourierRep u)`
(`Sobolev/Bessel/Embeddings/Basic.lean`). This file adds the facts used to turn `H^s`-valued
solutions into classical ones, with Mathlib's convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`.

## Main results

* `toZeroAtInfty_inclusion`: the continuous representative does not depend on the Sobolev level;
  `toZeroAtInfty_injective`; `coeFn_toL2_ae_eq_toZeroAtInfty` (it represents the `L²` function).
* `contDiff_toZeroAtInfty` (`Cⁿ` for `s > n + d/2`) and `fderiv_toZeroAtInfty`: for `s > 1 + d/2`,
  `∂_v (toZeroAtInfty u) = toZeroAtInfty (∂_v u)` with the derivative
  `BesselPotentialSpace.lineDerivCLM` of `Sobolev/Bessel/Multipliers/Basic.lean`.
* `integral_norm_mul_norm_fourierRep_le`: `∫ ‖ξ‖ ‖𝓕u(ξ)‖ dξ ≤ C_{E,s−1} ‖u‖_{H^s}` for
  `s > 1 + d/2`.
* `PDEResLib.im_fourierInv_eq_zero_of_ae_conj`, `im_toZeroAtInfty_eq_zero_of_ae_conj`: a Hermitian
  symmetric Fourier transform (`𝓕u(−ξ) = conj 𝓕u(ξ)`) gives a real-valued representative.
* `norm_inclusion_sq_le_interp` (**interpolation between Sobolev levels**): for `r ≤ t ≤ s` and
  `R > 0`, `‖u‖²_{H^t} ≤ R^{2(t−r)} ‖u‖²_{H^r} + R^{−2(s−t)} ‖u‖²_{H^s}` (split the frequencies at
  `1 + ‖ξ‖² = R²`), and `continuousOn_inclusion_of_bounded`: a path bounded in `H^s` and
  continuous into `H^r` is continuous into every `H^t`, `r ≤ t < s`.

Vector fields `u : E → ℂᵐ` are the case `F = EuclideanSpace ℂ (Fin m)`; the results above apply to
them directly.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap ComplexConjugate RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Real representatives -/

/-- The inverse Fourier transform of a Hermitian symmetric function (`G(−ξ) = conj G(ξ)` a.e.) is
real. -/
theorem im_fourierInv_eq_zero_of_ae_conj {G : E → ℂ}
    (hG : (fun ξ ↦ G (-ξ)) =ᵐ[volume] fun ξ ↦ conj (G ξ)) (x : E) : (𝓕⁻ G x).im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  rw [Real.fourierInv_eq', ← integral_conj]
  set g : E → ℂ := fun v ↦ Complex.exp (↑(2 * Real.pi * ⟪v, x⟫) * Complex.I) • G v with hg
  calc ∫ v, conj (g v) = ∫ v, g (-v) := integral_congr_ae (hG.mono fun v hv ↦ ?_)
    _ = ∫ v, g v := integral_neg_eq_self g volume
  simp only [hg, smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left, hv]
  congr 2
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

namespace BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s t r : ℝ}

/-! ### The continuous representative -/

section Representative

/-- The continuous representative does not depend on the Sobolev level. -/
theorem toZeroAtInfty_inclusion (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (ht : (Module.finrank ℝ E : ℝ) < 2 * t) (h : t ≤ s) (u : BesselPotentialSpace E F s 2) :
    toZeroAtInfty F ht (inclusion F h u) = toZeroAtInfty F hs u := by
  ext x
  rw [toZeroAtInfty_apply, toZeroAtInfty_apply, Real.fourierInv_congr_ae (fourierRep_inclusion h u)]

/-- For `s > d/2` the continuous representative represents the `L²` function `u`. -/
theorem coeFn_toL2_ae_eq_toZeroAtInfty (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) :
    (toL2 F (nonneg_of_finrank_lt hs) u : E → F) =ᵐ[volume] toZeroAtInfty F hs u :=
  coeFn_toL2_ae_eq_fourierInv _ u (integrable_fourierRep hs u)

/-- The Sobolev embedding `H^s ⊂ C₀`, `s > d/2`, is injective. -/
theorem toZeroAtInfty_injective (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    Function.Injective (toZeroAtInfty F (E := E) hs) := by
  intro u v h
  refine toL2_injective (nonneg_of_finrank_lt hs) (Lp.ext ?_)
  refine (coeFn_toL2_ae_eq_toZeroAtInfty hs u).trans ?_
  rw [h]
  exact (coeFn_toL2_ae_eq_toZeroAtInfty hs v).symm

/-- For `F = ℂ`: if the Fourier transform of `u` is Hermitian symmetric, `𝓕u(−ξ) = conj 𝓕u(ξ)`, the
continuous representative is real-valued. -/
theorem im_toZeroAtInfty_eq_zero_of_ae_conj (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : BesselPotentialSpace E ℂ s 2}
    (hu : (fun ξ ↦ (fourierRep u : E → ℂ) (-ξ)) =ᵐ[volume] fun ξ ↦ conj (fourierRep u ξ))
    (x : E) : (toZeroAtInfty ℂ hs u x).im = 0 := by
  rw [toZeroAtInfty_apply]
  exact im_fourierInv_eq_zero_of_ae_conj hu x

/-- **Sobolev embedding `H^s ⊂ Cⁿ`**, `s > n + d/2`, for the continuous representative. -/
theorem contDiff_toZeroAtInfty (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) {n : ℕ} (hn : (Module.finrank ℝ E : ℝ) < 2 * (s - n)) :
    ContDiff ℝ n (toZeroAtInfty F hs u) :=
  contDiff_fourierInv u hn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- If `(Module.finrank ℝ E : ℝ) < 2 * (s - 1)`, then `(Module.finrank ℝ E : ℝ)` is strictly less
than `2 * s`. -/
theorem finrank_lt_of_sub_one [NormedSpace ℝ E] (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1)) :
    (Module.finrank ℝ E : ℝ) < 2 * s := by
  linarith

/-- `∫ ‖ξ‖ ‖𝓕u(ξ)‖ dξ ≤ C_{E,s−1} ‖u‖_{H^s}` for `s > 1 + d/2`. -/
theorem integral_norm_mul_norm_fourierRep_le (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))
    (u : BesselPotentialSpace E F s 2) :
    ∫ ξ, ‖ξ‖ * ‖fourierRep u ξ‖ ≤ (sobolevEmbeddingConst E (s - 1)).toReal * ‖u‖ := by
  have hint : Integrable fun ξ ↦ ‖ξ‖ * ‖fourierRep u ξ‖ := by
    simpa only [pow_one] using integrable_pow_mul_fourierRep u (k := 1) (by simpa using hs)
  have h := lintegral_pow_mul_enorm_le s 1 (aestronglyMeasurable_fourierRep u)
  simp only [pow_one, Nat.cast_one] at h
  rw [← enorm_sq_eq_lintegral, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 : ℝ) - s = -(s - 1) by ring, ← sobolevEmbeddingConst] at h
  norm_num at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ξ ↦ by positivity)
    hint.aestronglyMeasurable]
  have he : ∀ ξ, ENNReal.ofReal (‖ξ‖ * ‖fourierRep u ξ‖) = ‖ξ‖ₑ * ‖fourierRep u ξ‖ₑ := fun ξ ↦ by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  simp_rw [he]
  rw [← toReal_eNorm u, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (sobolevEmbeddingConst_lt_top (s := s - 1) (by linarith)).ne eNorm_ne_top) h

open Real in
/-- **Derivatives of the continuous representative**: for `s > 1 + d/2`,
`∂_v (toZeroAtInfty u) = toZeroAtInfty (∂_v u)`. -/
theorem fderiv_toZeroAtInfty (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - 1))
    (u : BesselPotentialSpace E F s 2) (x v : E) :
    fderiv ℝ (toZeroAtInfty F (finrank_lt_of_sub_one hs) u) x v =
      toZeroAtInfty F hs (lineDerivCLM F v u) x := by
  set G : E → F := fun ξ ↦ fourierRep u (-ξ) with hGdef
  have hG : Integrable G := (integrable_fourierRep (finrank_lt_of_sub_one hs) u).comp_neg
  have hG1 : Integrable (fun ξ ↦ ‖ξ‖ * ‖G ξ‖) := by
    have h := (integrable_pow_mul_fourierRep u (k := 1) (by simpa using hs)).comp_neg
    simpa only [pow_one, norm_neg] using h
  have hGS : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) G) := by
    refine (hG1.const_mul (2 * π)).mono' hG.1.fourierSMulRight (ae_of_all _ fun ξ ↦ ?_)
    rw [VectorFourier.norm_fourierSMulRight, innerSL_apply_norm, mul_assoc]
  have e : (toZeroAtInfty F (finrank_lt_of_sub_one hs) u : E → F) = 𝓕 G := funext fun y ↦ by
    rw [toZeroAtInfty_apply, Real.fourierInv_eq_fourier_comp_neg]
  rw [e, (Real.hasFDerivAt_fourier hG hG1 x).fderiv, Real.fourier_continuousLinearMap_apply hGS,
    toZeroAtInfty_apply, Real.fourierInv_congr_ae (fourierRep_lineDerivCLM v u),
    Real.fourierInv_eq_fourier_comp_neg]
  refine congrArg (fun f : E → F ↦ 𝓕 f x) (funext fun ξ ↦ ?_)
  simp only [VectorFourier.fourierSMulRight_apply, inner_neg_left, hGdef]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  rw [innerSL_apply_apply]
  push_cast
  ring

end Representative

/-! ### Interpolation between Sobolev levels -/

section Interpolation

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise interpolation inequality `xᵗ ≤ R^{2(t−r)} xʳ + R^{−2(s−t)} xˢ`, `x > 0`. -/
private theorem rpow_le_interp {r t s R x : ℝ} (hrt : r ≤ t) (hts : t ≤ s) (hR : 0 < R)
    (hx : 0 < x) : x ^ t ≤ R ^ (2 * (t - r)) * x ^ r + (R ^ (2 * (s - t)))⁻¹ * x ^ s := by
  rcases le_or_gt x (R ^ 2) with h | h
  · have h1 : x ^ t ≤ R ^ (2 * (t - r)) * x ^ r := by
      rw [Real.rpow_mul hR.le, Real.rpow_two,
        show x ^ t = x ^ (t - r) * x ^ r by rw [← Real.rpow_add hx]; ring_nf]
      gcongr
    have h2 : 0 ≤ (R ^ (2 * (s - t)))⁻¹ * x ^ s := by positivity
    linarith
  · have h1 : x ^ t ≤ (R ^ (2 * (s - t)))⁻¹ * x ^ s := by
      rw [Real.rpow_mul hR.le, Real.rpow_two,
        show x ^ t = (x ^ (s - t))⁻¹ * x ^ s by
          rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx]; ring_nf]
      gcongr
    have h2 : 0 ≤ R ^ (2 * (t - r)) * x ^ r := by positivity
    linarith

/-- **Interpolation between Sobolev levels**: for `r ≤ t ≤ s` and `R > 0`,
`‖u‖²_{H^t} ≤ R^{2(t−r)} ‖u‖²_{H^r} + R^{−2(s−t)} ‖u‖²_{H^s}`. -/
theorem norm_inclusion_sq_le_interp (hrt : r ≤ t) (hts : t ≤ s) {R : ℝ} (hR : 0 < R)
    (u : BesselPotentialSpace E F s 2) :
    ‖inclusion F hts u‖ ^ 2 ≤
      R ^ (2 * (t - r)) * ‖inclusion F (hrt.trans hts) u‖ ^ 2 +
        (R ^ (2 * (s - t)))⁻¹ * ‖u‖ ^ 2 := by
  have ha : 0 ≤ R ^ (2 * (t - r)) := by positivity
  have hb : 0 ≤ (R ^ (2 * (s - t)))⁻¹ := by positivity
  set G : E → F := (fourierRep u : E → F)
  have hpt : ∀ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖G ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (R ^ (2 * (t - r))) * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * ‖G ξ‖ₑ ^ 2) +
        ENNReal.ofReal (R ^ (2 * (s - t)))⁻¹ *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2) := fun ξ ↦ by
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    gcongr
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_interp hrt hts hR (by positivity))
  have hm : Measurable fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r) * ‖G ξ‖ₑ ^ 2 :=
    (by fun_prop : Measurable fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ r)).mul
      ((Lp.stronglyMeasurable (fourierRep u)).eNorm.pow_const 2)
  have key : ‖inclusion F hts u‖ₑ ^ 2 ≤ ENNReal.ofReal (R ^ (2 * (t - r))) *
      ‖inclusion F (hrt.trans hts) u‖ₑ ^ 2 + ENNReal.ofReal (R ^ (2 * (s - t)))⁻¹ * ‖u‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_inclusion hts u),
      enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_inclusion (hrt.trans hts) u),
      enorm_sq_eq_lintegral]
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hfin : ∀ (c : ℝ) {e : ℝ≥0∞}, e ≠ ⊤ → ENNReal.ofReal c * e ^ 2 ≠ ⊤ := fun c e he ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top he)
  have h1 := hfin (R ^ (2 * (t - r))) (eNorm_ne_top (x := inclusion F (hrt.trans hts) u))
  have h2 := hfin (R ^ (2 * (s - t)))⁻¹ (eNorm_ne_top (x := u))
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) key
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at this
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using this

/-- A path bounded in `H^s` and continuous into `H^r` is continuous into `H^t`, `r ≤ t < s`. -/
theorem continuousOn_inclusion_of_bounded (hrt : r ≤ t) (hts : t < s) {S : Set ℝ}
    {w : ℝ → BesselPotentialSpace E F s 2} {M : ℝ} (hM : ∀ τ ∈ S, ‖w τ‖ ≤ M)
    (hc : ContinuousOn (fun τ ↦ inclusion F (hrt.trans hts.le) (w τ)) S) :
    ContinuousOn (fun τ ↦ inclusion F hts.le (w τ)) S := by
  intro τ₀ hτ₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have hp : 0 < 2 * (s - t) := by linarith
  obtain ⟨R, hRε, hR⟩ := (((tendsto_rpow_atTop hp).inv_tendsto_atTop.mul_const
    ((2 * M) ^ 2)).eventually_lt_const (by simpa only [zero_mul] using hε2) |>.and
    (eventually_gt_atTop 0)).exists
  have hT : Tendsto (fun τ ↦ R ^ (2 * (t - r)) *
      ‖inclusion F (hrt.trans hts.le) (w τ) - inclusion F (hrt.trans hts.le) (w τ₀)‖ ^ 2)
      (𝓝[S] τ₀) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hc τ₀ hτ₀)).pow 2).const_mul
      (R ^ (2 * (t - r)))
  filter_upwards [hT.eventually_lt_const hε2, self_mem_nhdsWithin] with τ h1 hτ
  rw [dist_eq_norm]
  simp only [Pi.inv_apply] at hRε
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have key := norm_inclusion_sq_le_interp hrt hts.le hR (w τ - w τ₀)
  simp only [map_sub] at key
  have hd : ‖w τ - w τ₀‖ ^ 2 ≤ (2 * M) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    linarith [norm_sub_le (w τ) (w τ₀), hM τ hτ, hM τ₀ hτ₀]
  have hb : 0 ≤ (R ^ (2 * (s - t)))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd hb]

end Interpolation

end BesselPotentialSpace

end PDEResLib

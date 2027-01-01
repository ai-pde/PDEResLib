import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Embeddings.Basic
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierInversionTempered
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ShortTimeFourier

/-!
# Multiplication by functions with integrable weighted Fourier transform on `H^s`

Let `q : E → ℂ` be integrable with `∫ (1 + ‖ζ‖²)^{a/2} ‖q(ζ)‖ dζ < ∞`, and let `φ = 𝓕⁻ q` (a bounded
continuous function). For `|s| ≤ a`, multiplication by `φ` is bounded on the Bessel potential space
`H^s = H^{s,2}(E; F)` (`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`), `F` a
complex Hilbert space:

`‖φ u‖_{H^s} ≤ 2^{|s|/2} (∫ (1 + ‖ζ‖²)^{a/2} ‖q(ζ)‖ dζ) ‖u‖_{H^s}`.

The proof is the classical one: the product–convolution formula `𝓕(φ f) = q ⋆ 𝓕f`, Peetre's
inequality `⟨ξ⟩^s ≤ 2^{|s|/2} ⟨ξ - ζ⟩^{|s|} ⟨ζ⟩^s` for `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}`, and Young's
inequality `L¹ ⋆ L² → L²`. Mathlib's Fourier convention `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx` is used
throughout.

## Main definitions

* `BesselPotentialSpace.smulLeftFourierInv hs hq hqa : H^s(E; F) →L[ℂ] H^s(E; F)`: multiplication
  by `𝓕⁻ q`, the bounded extension (`BesselPotentialSpace.extendOfSchwartz`) of
  `BesselPotentialSpace.smulLeftFourierInvₗ : 𝓢(E, F) →ₗ[ℂ] H^s(E; F)`, `f ↦ (𝓕⁻ q) f`.

## Main results

Harmonic analysis:

* `PDEResLib.one_add_norm_sq_rpow_le_mul` (**Peetre's inequality**):
  `(1 + ‖ξ‖²)^t ≤ 2^{|t|} (1 + ‖ξ - η‖²)^{|t|} (1 + ‖η‖²)^t`.
* `PDEResLib.lintegral_convolution_sq_le` (**Young's inequality `L¹ ⋆ L² → L²`**, `lintegral` form).
* `PDEResLib.fourier_fourierInv_smul_eq_integral` (**product–convolution formula**):
  `𝓕((𝓕⁻ q) f)(ξ) = ∫ q(ζ) 𝓕f(ξ - ζ) dζ` for integrable `q` and `f`.
* `PDEResLib.lintegral_rpow_mul_enorm_fourier_fourierInv_smul_le` (**the multiplier estimate** on
  the Fourier side, for every integrable `f`).

On `H^s`:

* `BesselPotentialSpace.memSobolev_fourierInv_smul`, `norm_ofMemSobolev_fourierInv_smul_le`: an
  integrable function `f ∈ H^s` gives `φ f ∈ H^s` with the norm bound.
* `BesselPotentialSpace.smulLeftFourierInv_ofSchwartz`,
  `toDistribution_smulLeftFourierInv_ofSchwartz`, `coeFn_fourierRep_smulLeftFourierInv_ofSchwartz`:
  on Schwartz functions the operator is multiplication by `φ`.
* `BesselPotentialSpace.norm_smulLeftFourierInv_le`:
  `‖smulLeftFourierInv‖ ≤ 2^{|s|/2} ∫ (1 + ‖ζ‖²)^{a/2} ‖q(ζ)‖ dζ`.
* `BesselPotentialSpace.smulLeftFourierInv_unique`, `existsUnique_smulLeftFourierInv`,
  `existsUnique_smulLeftFourierInv_fourierRep`: uniqueness of the extension.
* `BesselPotentialSpace.inclusion_smulLeftFourierInv`: compatibility with `H^s ⊂ H^{s'}`.
* `BesselPotentialSpace.toDistribution_smulLeftFourierInv`: if `φ` has temperate growth, the
  operator is Mathlib's multiplication `TemperedDistribution.smulLeftCLM` of tempered distributions
  by `φ`; hence `memSobolev_smulLeftCLM_fourierInv` and
  `norm_ofMemSobolev_smulLeftCLM_fourierInv_le`.
* `BesselPotentialSpace.coeFn_toL2_smulLeftFourierInv`: for `s ≥ 0` the operator is the pointwise
  multiplication of `L²` functions, `(φ u)(x) = φ(x) u(x)` a.e. (no smoothness of `φ` needed).
* Schwartz multipliers `φ ∈ 𝓢(E, ℂ)`: `BesselPotentialSpace.memSobolev_smulLeftCLM_schwartz`,
  `norm_ofMemSobolev_smulLeftCLM_schwartz_le`, `norm_ofSchwartz_smulLeftCLM_le`:
  `‖φ u‖_{H^s} ≤ 2^{|s|/2} (∫ (1 + ‖ζ‖²)^{|s|/2} ‖𝓕φ(ζ)‖ dζ) ‖u‖_{H^s}` for every `s`.

Auxiliary: `PDEResLib.integrable_one_add_norm_sq_rpow_mul_norm` (weighted integrability of
Schwartz functions).
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap RealInnerProductSpace
open FourierL2 (continuous_fourierInv_of_integrable norm_fourierInv_le)
open TemperedFourierInversion (fourierInv_fourier_schwartz)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Bracket

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `1 + ‖ξ‖² ≤ 2 (1 + ‖ξ - η‖²) (1 + ‖η‖²)`. -/
theorem one_add_norm_sq_le_two_mul_mul (ξ η : E) :
    1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by
  have h1 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
  have h2 := mul_self_le_mul_self (norm_nonneg ξ) h1
  nlinarith [mul_self_nonneg (‖η‖ - ‖ξ - η‖), mul_self_nonneg (‖η‖ * ‖ξ - η‖), norm_nonneg η,
    norm_nonneg (ξ - η)]

/-- **Peetre's inequality**: `(1 + ‖ξ‖²)^t ≤ 2^{|t|} (1 + ‖ξ - η‖²)^{|t|} (1 + ‖η‖²)^t`. -/
theorem one_add_norm_sq_rpow_le_mul (ξ η : E) (t : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ t ≤ 2 ^ |t| * (1 + ‖ξ - η‖ ^ 2) ^ |t| * (1 + ‖η‖ ^ 2) ^ t := by
  have hξ : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hη : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
  have hd : (0 : ℝ) < 1 + ‖ξ - η‖ ^ 2 := by positivity
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, ← Real.mul_rpow zero_le_two hd.le, ← Real.mul_rpow (by positivity) hη.le]
    exact Real.rpow_le_rpow hξ.le (one_add_norm_sq_le_two_mul_mul ξ η) ht
  · have h := Real.rpow_le_rpow_of_nonpos hη (one_add_norm_sq_le_two_mul_mul η ξ) ht.le
    rw [Real.mul_rpow (by positivity) hξ.le, Real.mul_rpow zero_le_two (by positivity),
      norm_sub_rev] at h
    rw [abs_of_neg ht, Real.rpow_neg zero_le_two, Real.rpow_neg hd.le, ← mul_inv, ← div_eq_inv_mul,
      le_div_iff₀' (by positivity)]
    exact h

/-- Peetre's inequality for the Japanese bracket `⟨ξ⟩^s = (1 + ‖ξ‖²)^{s/2}`, in `ℝ≥0∞`:
`⟨ξ⟩^s ≤ 2^{|s|/2} ⟨ξ - η⟩^{|s|} ⟨η⟩^s`. -/
theorem ofReal_one_add_norm_sq_rpow_half_le (ξ η : E) (s : ℝ) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) * ENNReal.ofReal ((1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2)) *
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (s / 2)) := by
  have h := one_add_norm_sq_rpow_le_mul ξ η (s / 2)
  rw [abs_div, abs_two] at h
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end Bracket

section Young

/-- **Young's inequality `L¹ ⋆ L² ⊂ L²`** for `ℝ≥0∞`-valued functions:
`‖∫ K(η) L(· − η) dη‖_{L²} ≤ (∫ K) ‖L‖_{L²}` (the case `p = q = 2`, `r = 1` of
`PDEResLib.eLpNorm_lintegral_mul_sub_le`, `Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`). -/
theorem eLpNorm_two_lintegral_mul_sub_le {K L : E → ℝ≥0∞} (hK : AEMeasurable K)
    (hL : AEMeasurable L) :
    eLpNorm (fun ξ ↦ ∫⁻ η, K η * L (ξ - η)) 2 volume ≤ (∫⁻ η, K η) * eLpNorm L 2 volume := by
  have h := eLpNorm_lintegral_mul_sub_le hK hL (p := 2) (r := 1) (q := 2)
    one_le_two le_rfl two_pos (by norm_num)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable] at h
  simpa only [eNorm_eq_self] using h

/-- Young's inequality `L¹ ⋆ L² ⊂ L²` for a function bounded by a positive convolution: if
`f(ξ) ≤ C ∫ K(ζ) G(ξ - ζ) dζ`, then `∫ f² ≤ (C ∫ K)² ∫ G²`. -/
theorem lintegral_sq_le_of_le_lintegral_mul_sub {f K G : E → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hK : AEMeasurable K) (hG : AEMeasurable G)
    (h : ∀ ξ, f ξ ≤ C * ∫⁻ ζ, K ζ * G (ξ - ζ)) :
    ∫⁻ ξ, f ξ ^ 2 ≤ (C * ∫⁻ ζ, K ζ) ^ 2 * ∫⁻ η, G η ^ 2 := by
  have hm : AEMeasurable (fun ξ ↦ ∫⁻ ζ, K ζ * G (ξ - ζ)) (volume : Measure E) :=
    (hK.comp_snd.mul (hG.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume))).lintegral_prod_right'
  have hsq {g : E → ℝ≥0∞} (hg : AEMeasurable g) : eLpNorm g 2 volume ^ 2 = ∫⁻ x, g x ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hY := pow_le_pow_left₀ bot_le (eLpNorm_two_lintegral_mul_sub_le hK hG) 2
  rw [mul_pow, hsq hm, hsq hG] at hY
  calc ∫⁻ ξ, f ξ ^ 2 ≤ ∫⁻ ξ, C ^ 2 * (∫⁻ ζ, K ζ * G (ξ - ζ)) ^ 2 :=
        lintegral_mono fun ξ ↦ by rw [← mul_pow]; gcongr; exact h ξ
    _ = C ^ 2 * ∫⁻ ξ, (∫⁻ ζ, K ζ * G (ξ - ζ)) ^ 2 := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ (C * ∫⁻ ζ, K ζ) ^ 2 * ∫⁻ η, G η ^ 2 := by rw [mul_pow, mul_assoc]; gcongr C ^ 2 * ?_

/-- **Young's inequality `L¹ ⋆ L² → L²`** (squared, `lintegral` form):
`∫ (∫ K(ζ) G(ξ - ζ) dζ)² dξ ≤ (∫ K)² ∫ G²`. The case `p = q = 2`, `r = 1` of
`PDEResLib.eLpNorm_lintegral_mul_sub_le` (`Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`),
squared. -/
theorem lintegral_convolution_sq_le {K G : E → ℝ≥0∞} (hK : AEMeasurable K) (hG : Measurable G) :
    ∫⁻ ξ, (∫⁻ ζ, K ζ * G (ξ - ζ)) ^ 2 ≤ (∫⁻ ζ, K ζ) ^ 2 * ∫⁻ η, G η ^ 2 := by
  simpa using lintegral_sq_le_of_le_lintegral_mul_sub ENNReal.one_ne_top hK hG.aemeasurable
    fun ξ ↦ (one_mul _).ge

end Young

section FourierInv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Product–convolution formula**: for integrable `q : E → ℂ` and `f : E → F`,
`𝓕((𝓕⁻ q) • f)(ξ) = ∫ q(ζ) • 𝓕f(ξ - ζ) dζ`. -/
theorem fourier_fourierInv_smul_eq_integral {q : E → ℂ} (hq : Integrable q) {f : E → F}
    (hf : Integrable f) (ξ : E) :
    𝓕 (fun x ↦ 𝓕⁻ q x • f x) ξ = ∫ ζ, q ζ • 𝓕 f (ξ - ζ) := by
  have hg : Integrable fun x ↦ Real.fourierChar (-⟪x, ξ⟫) • f x :=
    (Real.fourierIntegral_convergent_iff ξ).2 hf
  have hshift (ζ : E) : 𝓕⁻ (fun x ↦ Real.fourierChar (-⟪x, ξ⟫) • f x) ζ = 𝓕 f (ξ - ζ) := by
    rw [Real.fourierInv_eq, Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
    ring_nf
  have h := integral_fourierInv_smul_eq_integral_smul_fourierInv hq hg
  simp only [hshift, smul_comm (𝓕⁻ q _)] at h
  rw [Real.fourier_eq, h]

/-- The function `φ = 𝓕⁻ q` is bounded: it lies in `L^∞`. -/
theorem memLp_top_fourierInv {q : E → ℂ} (hq : Integrable q) :
    MemLp (𝓕⁻ q) ∞ (volume : Measure E) :=
  memLp_top_of_bound (continuous_fourierInv_of_integrable hq).aestronglyMeasurable
    (∫ ζ, ‖q ζ‖) (ae_of_all _ (norm_fourierInv_le q))

omit [CompleteSpace F] in
/-- `(𝓕⁻ q) • f` is integrable for integrable `q` and `f`. -/
theorem integrable_fourierInv_smul {q : E → ℂ} (hq : Integrable q) {f : E → F}
    (hf : Integrable f) : Integrable fun x ↦ 𝓕⁻ q x • f x :=
  hf.bdd_smul (∫ ζ, ‖q ζ‖) (continuous_fourierInv_of_integrable hq).aestronglyMeasurable
    (ae_of_all _ (norm_fourierInv_le q))

end FourierInv

/-! ### The multiplier estimate -/

section Estimate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Pointwise form of the multiplier estimate: with `⟨ξ⟩ = (1 + ‖ξ‖²)^{1/2}` and `φ = 𝓕⁻ q`,
`⟨ξ⟩^s ‖𝓕(φ f)(ξ)‖ ≤ 2^{|s|/2} ∫ ⟨ζ⟩^{|s|} ‖q(ζ)‖ ⟨ξ - ζ⟩^s ‖𝓕f(ξ - ζ)‖ dζ`. -/
theorem ofReal_rpow_mul_enorm_fourier_fourierInv_smul_le {q : E → ℂ} (hq : Integrable q)
    {f : E → F} (hf : Integrable f) (s : ℝ) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖𝓕 (fun x ↦ 𝓕⁻ q x • f x) ξ‖ₑ ≤
      ENNReal.ofReal (2 ^ (|s| / 2)) *
        ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (|s| / 2)) * ‖q ζ‖ₑ *
          (ENNReal.ofReal ((1 + ‖ξ - ζ‖ ^ 2) ^ (s / 2)) * ‖𝓕 f (ξ - ζ)‖ₑ) := by
  rw [fourier_fourierInv_smul_eq_integral hq hf ξ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ∫⁻ ζ, ‖q ζ • 𝓕 f (ξ - ζ)‖ₑ := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) * (‖q ζ‖ₑ * ‖𝓕 f (ξ - ζ)‖ₑ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [eNorm_smul]
    _ ≤ _ := lintegral_mono fun ζ ↦ by
        have h := ofReal_one_add_norm_sq_rpow_half_le ξ (ξ - ζ) s
        rw [sub_sub_cancel] at h
        calc _ ≤ ENNReal.ofReal (2 ^ (|s| / 2)) * ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (|s| / 2)) *
              ENNReal.ofReal ((1 + ‖ξ - ζ‖ ^ 2) ^ (s / 2)) * (‖q ζ‖ₑ * ‖𝓕 f (ξ - ζ)‖ₑ) := by
              gcongr
          _ = _ := by ring

/-- **The multiplier estimate** on the Fourier side. Let `φ = 𝓕⁻ q` with `q` integrable and
`∫ (1 + ‖ζ‖²)^{a/2} ‖q(ζ)‖ dζ < ∞`, and `|s| ≤ a`. For every integrable `f`,
`∫ (1 + ‖ξ‖²)^s ‖𝓕(φ f)(ξ)‖² dξ ≤ (2^{|s|/2} ∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ)² ∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ`. -/
theorem lintegral_rpow_mul_enorm_fourier_fourierInv_smul_le {a s : ℝ} (hs : |s| ≤ a)
    {q : E → ℂ} (hq : Integrable q) (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖)
    {f : E → F} (hf : Integrable f) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 (fun x ↦ 𝓕⁻ q x • f x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) ^ 2 *
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2 := by
  have hw : ∀ t : ℝ, AEMeasurable fun ζ : E ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ t) := fun t ↦
    (ENNReal.measurable_ofReal.comp (continuous_one_add_norm_sq_rpow t).measurable).aemeasurable
  have hKint : ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (|s| / 2)) * ‖q ζ‖ₑ ≤
      ENNReal.ofReal (∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqa (ae_of_all _ fun ζ ↦ by positivity)]
    refine lintegral_mono fun ζ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    gcongr ?_ * _
    exact ENNReal.ofReal_le_ofReal (one_add_norm_sq_rpow_le_rpow ζ (by linarith))
  simp_rw [ofReal_one_add_norm_sq_rpow_eq_sq s, ← mul_pow]
  refine (lintegral_sq_le_of_le_lintegral_mul_sub ENNReal.ofReal_ne_top
    ((hw _).mul hq.aemeasurable.eNorm)
    ((hw _).mul (FourierL2.continuous_fourier_of_integrable hf).eNorm.measurable.aemeasurable)
    (ofReal_rpow_mul_enorm_fourier_fourierInv_smul_le hq hf s)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (pow_le_pow_left₀ bot_le (mul_le_mul_right hKint _) 2) _

/-- Finiteness form of the multiplier estimate: `φ f ∈ H^s` on the Fourier side if `f` is. -/
theorem lintegral_fourier_fourierInv_smul_lt_top {a s : ℝ} (hs : |s| ≤ a) {q : E → ℂ}
    (hq : Integrable q) (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) {f : E → F}
    (hf : Integrable f) (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2 < ⊤) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 (fun x ↦ 𝓕⁻ q x • f x) ξ‖ₑ ^ 2 < ⊤ :=
  (lintegral_rpow_mul_enorm_fourier_fourierInv_smul_le hs hq hqa hf).trans_lt
    (ENNReal.mul_lt_top (by finiteness) h)

end Estimate

/-- A Schwartz function has finite weighted `L¹` norm `∫ (1 + ‖ζ‖²)^{a/2} ‖g(ζ)‖ dζ` for every
`a`. -/
theorem integrable_one_add_norm_sq_rpow_mul_norm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (a : ℝ) (g : 𝓢(E, V)) :
    Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖g ζ‖ := by
  refine (SchwartzMap.smulLeftCLM V (fun ζ : E ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2)) g).integrable.norm.congr
    (ae_of_all _ fun ζ ↦ ?_)
  beta_reduce
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), norm_smul,
    Real.norm_of_nonneg (by positivity)]

namespace BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {a s : ℝ} {q : E → ℂ}

/-! ### Multiplication of integrable functions in `H^s` -/

section Integrable

/-- **Multiplication by `φ = 𝓕⁻ q` preserves `L¹ ∩ H^s`**, `|s| ≤ a`: if `f` is integrable with
`∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ < ∞`, then `φ f` lies in `H^s`. -/
theorem memSobolev_fourierInv_smul (hs : |s| ≤ a) (hq : Integrable q)
    (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) {f : E → F} (hf : Integrable f)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2 < ⊤) :
    MemSobolev s 2
      ((memLp_one_iff_integrable.2 (integrable_fourierInv_smul hq hf)).toLp _ : 𝓢'(E, F)) :=
  memSobolev_of_integrable (integrable_fourierInv_smul hq hf)
    (lintegral_fourier_fourierInv_smul_lt_top hs hq hqa hf h)

/-- **The multiplier estimate in `H^s`**: for `φ = 𝓕⁻ q` with `∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ < ∞`, `|s| ≤ a`,
and an integrable `f ∈ H^s`, `‖φ f‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ) ‖f‖_{H^s}`. -/
theorem norm_ofMemSobolev_fourierInv_smul_le (hs : |s| ≤ a) (hq : Integrable q)
    (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) {f : E → F} (hf : Integrable f)
    (h : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2 < ⊤) :
    ‖ofMemSobolev (memSobolev_fourierInv_smul hs hq hqa hf h)‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) *
        ‖ofMemSobolev (memSobolev_of_integrable hf h)‖ := by
  have hC : 0 ≤ 2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun ζ ↦ by positivity)
  have key : ‖ofMemSobolev (memSobolev_fourierInv_smul hs hq hqa hf h)‖ₑ ≤
      ENNReal.ofReal (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) *
        ‖ofMemSobolev (memSobolev_of_integrable hf h)‖ₑ := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
      enorm_sq_ofMemSobolev_of_integrable (integrable_fourierInv_smul hq hf)
        (lintegral_fourier_fourierInv_smul_lt_top hs hq hqa hf h),
      enorm_sq_ofMemSobolev_of_integrable hf h]
    exact lintegral_rpow_mul_enorm_fourier_fourierInv_smul_le hs hq hqa hf
  simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono (by finiteness) key

/-- `∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ < ∞` for a Schwartz function `f`. -/
theorem lintegral_fourier_schwartz_lt_top (s : ℝ) (f : 𝓢(E, F)) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 (f : E → F) ξ‖ₑ ^ 2 < ⊤ := by
  have h := enorm_sq_ofSchwartz (s := s) f
  rw [SchwartzMap.fourier_coe] at h
  rw [← h]
  exact ENNReal.pow_lt_top eNorm_lt_top

/-- A Schwartz function, viewed as an integrable function in `H^s`, is `ofSchwartz f`. -/
theorem ofMemSobolev_of_integrable_schwartz (f : 𝓢(E, F)) :
    ofMemSobolev (memSobolev_of_integrable f.integrable (lintegral_fourier_schwartz_lt_top s f)) =
      ofSchwartz f :=
  ext <| (toDistribution_ofMemSobolev _).trans <|
    (coe_lp_eq_of_ae_eq ((memLp_one_iff_integrable.2 f.integrable).coeFn_toLp.trans
      (f.coeFn_toLp one_ne_zero volume).symm)).trans (Lp.toTemperedDistribution_toLp_eq f)

end Integrable

/-! ### The multiplication operator on `H^s` -/

section Operator

variable (hs : |s| ≤ a) (hq : Integrable q)
  (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖)

/-- Multiplication by `φ = 𝓕⁻ q` on Schwartz functions, `f ↦ φ f`, as a linear map
`𝓢(E, F) → H^s(E; F)`, for `|s| ≤ a` and `∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ < ∞`. -/
def smulLeftFourierInvₗ : 𝓢(E, F) →ₗ[ℂ] BesselPotentialSpace E F s 2 where
  toFun f := ofMemSobolev
    (memSobolev_fourierInv_smul hs hq hqa f.integrable (lintegral_fourier_schwartz_lt_top s f))
  map_add' f g := ext <| by
    simp only [toDistribution_ofMemSobolev, toDistribution_add]
    rw [← coe_lp_add, ← MemLp.toLp_add]
    exact congrArg _ (MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ smul_add _ _ _))
  map_smul' c f := ext <| by
    simp only [toDistribution_ofMemSobolev, toDistribution_smul, RingHom.id_apply]
    rw [← coe_lp_smul, ← MemLp.toLp_const_smul]
    exact congrArg _ (MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ smul_comm _ _ _))

/-- `smulLeftFourierInvₗ f` is the integrable function `(𝓕⁻ q) f` in `H^s`. -/
theorem smulLeftFourierInvₗ_apply (f : 𝓢(E, F)) :
    smulLeftFourierInvₗ hs hq hqa f = ofMemSobolev
      (memSobolev_fourierInv_smul hs hq hqa f.integrable (lintegral_fourier_schwartz_lt_top s f)) :=
  rfl

/-- The multiplier estimate on Schwartz functions:
`‖(𝓕⁻ q) f‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ) ‖f‖_{H^s}`. -/
theorem norm_smulLeftFourierInvₗ_le (f : 𝓢(E, F)) :
    ‖smulLeftFourierInvₗ hs hq hqa f‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) *
        ‖(ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  rw [smulLeftFourierInvₗ_apply, ← ofMemSobolev_of_integrable_schwartz f]
  exact norm_ofMemSobolev_fourierInv_smul_le hs hq hqa f.integrable
    (lintegral_fourier_schwartz_lt_top s f)

/-- **Multiplication by `φ = 𝓕⁻ q` on `H^s`**: for `|s| ≤ a` and `∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ < ∞`, the
unique bounded operator on `H^s(E; F)` which is `f ↦ φ f` on Schwartz functions
(`smulLeftFourierInv_ofSchwartz`, `smulLeftFourierInv_unique`), of norm at most
`2^{|s|/2} ∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ` (`norm_smulLeftFourierInv_le`). -/
def smulLeftFourierInv : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s 2 :=
  extendOfSchwartz s 2 (smulLeftFourierInvₗ hs hq hqa)

/-- On a Schwartz function `f`, `smulLeftFourierInv` is the integrable function `φ f`. -/
theorem smulLeftFourierInv_ofSchwartz (f : 𝓢(E, F)) :
    smulLeftFourierInv hs hq hqa (ofSchwartz f) = ofMemSobolev
      (memSobolev_fourierInv_smul hs hq hqa f.integrable (lintegral_fourier_schwartz_lt_top s f)) :=
  extendOfSchwartz_ofSchwartz (by simp) _ (norm_smulLeftFourierInvₗ_le hs hq hqa) f

/-- On a Schwartz function `f`, `smulLeftFourierInv` is the tempered distribution defined by the
integrable function `(𝓕⁻ q) f`. -/
theorem toDistribution_smulLeftFourierInv_ofSchwartz (f : 𝓢(E, F)) :
    (smulLeftFourierInv hs hq hqa (ofSchwartz f)).toDistribution =
      ((memLp_one_iff_integrable.2 (integrable_fourierInv_smul hq f.integrable)).toLp
        (fun x ↦ 𝓕⁻ q x • f x) : 𝓢'(E, F)) := by
  rw [smulLeftFourierInv_ofSchwartz, toDistribution_ofMemSobolev]

/-- On a Schwartz function `f`, the Fourier transform of `smulLeftFourierInv (ofSchwartz f)` is the
Fourier integral `𝓕((𝓕⁻ q) f)`. -/
theorem coeFn_fourierRep_smulLeftFourierInv_ofSchwartz (f : 𝓢(E, F)) :
    (fourierRep (smulLeftFourierInv hs hq hqa (ofSchwartz f)) : E → F) =ᵐ[volume]
      𝓕 (fun x ↦ 𝓕⁻ q x • f x) := by
  rw [smulLeftFourierInv_ofSchwartz]
  exact coeFn_fourierRep_ofMemSobolev_of_integrable (integrable_fourierInv_smul hq f.integrable)
    (lintegral_fourier_fourierInv_smul_lt_top hs hq hqa f.integrable
      (lintegral_fourier_schwartz_lt_top s f))

/-- `‖(𝓕⁻ q) u‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ) ‖u‖_{H^s}` for every `u ∈ H^s`. -/
theorem norm_smulLeftFourierInv_apply_le (u : BesselPotentialSpace E F s 2) :
    ‖smulLeftFourierInv hs hq hqa u‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) * ‖u‖ :=
  norm_extendOfSchwartz_apply_le (by simp) _ (norm_smulLeftFourierInvₗ_le hs hq hqa) u

/-- **Norm bound**: `‖φ u‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ) ‖u‖_{H^s}` for `φ = 𝓕⁻ q`. -/
theorem norm_smulLeftFourierInv_le :
    ‖smulLeftFourierInv (F := F) hs hq hqa‖ ≤
      2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖ :=
  norm_extendOfSchwartz_le (by simp) _
    (mul_nonneg (by positivity) (integral_nonneg fun ζ ↦ by positivity))
    (norm_smulLeftFourierInvₗ_le hs hq hqa)

/-- Uniqueness: a bounded operator on `H^s` which is multiplication by `𝓕⁻ q` on Schwartz
functions is `smulLeftFourierInv`. -/
theorem smulLeftFourierInv_unique
    (M : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s 2)
    (hM : ∀ f : 𝓢(E, F), M (ofSchwartz f) = ofMemSobolev
      (memSobolev_fourierInv_smul hs hq hqa f.integrable (lintegral_fourier_schwartz_lt_top s f))) :
    M = smulLeftFourierInv hs hq hqa :=
  (extendOfSchwartz_unique (by simp) _ (norm_smulLeftFourierInvₗ_le hs hq hqa) M hM).symm

include hs hqa in
/-- **Existence and uniqueness**: there is exactly one bounded operator on `H^s(E; F)` which is
multiplication by `𝓕⁻ q` on Schwartz functions. -/
theorem existsUnique_smulLeftFourierInv :
    ∃! M : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s 2, ∀ f : 𝓢(E, F),
      (M (ofSchwartz f)).toDistribution =
        ((memLp_one_iff_integrable.2 (integrable_fourierInv_smul hq f.integrable)).toLp
          (fun x ↦ 𝓕⁻ q x • f x) : 𝓢'(E, F)) :=
  ⟨smulLeftFourierInv hs hq hqa, toDistribution_smulLeftFourierInv_ofSchwartz hs hq hqa,
    fun M hM ↦ smulLeftFourierInv_unique hs hq hqa M fun f ↦ ext (hM f)⟩

include hs hq hqa in
/-- **Existence and uniqueness, Fourier form**: there is exactly one bounded operator `M` on
`H^s(E; F)` with `𝓕(M f) = 𝓕((𝓕⁻ q) f)` almost everywhere for every Schwartz function `f`. -/
theorem existsUnique_smulLeftFourierInv_fourierRep :
    ∃! M : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s 2, ∀ f : 𝓢(E, F),
      (fourierRep (M (ofSchwartz f)) : E → F) =ᵐ[volume] 𝓕 (fun x ↦ 𝓕⁻ q x • f x) := by
  refine ⟨smulLeftFourierInv hs hq hqa, coeFn_fourierRep_smulLeftFourierInv_ofSchwartz hs hq hqa,
    fun M hM ↦ smulLeftFourierInv_unique hs hq hqa M fun f ↦ ?_⟩
  refine (fourierRepₗᵢ E F s).injective (Lp.ext ((hsMeasure_absolutelyContinuous s).ae_le ?_))
  simp only [fourierRepₗᵢ_apply]
  filter_upwards [hM f, coeFn_fourierRep_smulLeftFourierInv_ofSchwartz hs hq hqa f] with ξ h₁ h₂
  rw [h₁, ← h₂, smulLeftFourierInv_ofSchwartz]

/-- The multiplication operators for different orders are compatible with the inclusion
`H^s ⊂ H^{s'}`. -/
theorem inclusion_smulLeftFourierInv {s' : ℝ} (h : s' ≤ s) (hs' : |s'| ≤ a)
    (u : BesselPotentialSpace E F s 2) :
    inclusion F h (smulLeftFourierInv hs hq hqa u) =
      smulLeftFourierInv hs' hq hqa (inclusion F h u) := by
  have key : inclusion F h ∘L smulLeftFourierInv hs hq hqa =
      smulLeftFourierInv hs' hq hqa ∘L inclusion F h := by
    refine ext_ofSchwartz (by simp) fun f ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, inclusion_ofSchwartz]
    refine ext ?_
    rw [toDistribution_inclusion, toDistribution_smulLeftFourierInv_ofSchwartz,
      toDistribution_smulLeftFourierInv_ofSchwartz]
  exact congrArg (fun M ↦ M u) key

end Operator

/-! ### Identification with the multiplication of distributions and of `L²` functions -/

section Identification

variable (hs : |s| ≤ a) (hq : Integrable q)
  (hqa : Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖)

/-- If `φ = 𝓕⁻ q` has temperate growth (e.g. `q` is a Schwartz function), then
`smulLeftFourierInv` is Mathlib's multiplication `TemperedDistribution.smulLeftCLM` of tempered
distributions by `φ`. -/
theorem toDistribution_smulLeftFourierInv (hφ : (𝓕⁻ q).HasTemperateGrowth)
    (u : BesselPotentialSpace E F s 2) :
    (smulLeftFourierInv hs hq hqa u).toDistribution = smulLeftCLM F (𝓕⁻ q) u.toDistribution := by
  refine induction_on_ofSchwartz (by simp) u
    (isClosed_eq (continuous_toDistribution.comp (smulLeftFourierInv hs hq hqa).continuous)
      ((smulLeftCLM F (𝓕⁻ q)).continuous.comp continuous_toDistribution)) fun f ↦ ?_
  simp only [Function.comp_apply]
  rw [toDistribution_smulLeftFourierInv_ofSchwartz, toDistribution_ofSchwartz]
  ext ψ
  rw [Lp.toTemperedDistribution_apply, smulLeftCLM_apply_apply, SchwartzMap.coe_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2
    (integrable_fourierInv_smul hq f.integrable))] with x hx
  rw [hx, SchwartzMap.smulLeftCLM_apply_apply hφ, smul_smul, smul_eq_mul, mul_comm]

/-- For `s ≥ 0`, `smulLeftFourierInv` is the pointwise multiplication of `L²` functions by
`φ = 𝓕⁻ q`: `(φ u)(x) = φ(x) u(x)` for almost every `x`. -/
theorem coeFn_toL2_smulLeftFourierInv (hs0 : 0 ≤ s) (u : BesselPotentialSpace E F s 2) :
    (toL2 F hs0 (smulLeftFourierInv hs hq hqa u) : E → F) =ᵐ[volume]
      fun x ↦ 𝓕⁻ q x • toL2 F hs0 u x := by
  let T : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2
      ((memLp_top_fourierInv hq).toLp _)
  have hTg (g : Lp F 2 (volume : Measure E)) : (T g : E → F) =ᵐ[volume] fun x ↦ 𝓕⁻ q x • g x := by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2)
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F)
      ((memLp_top_fourierInv hq).toLp _) g, (memLp_top_fourierInv hq).coeFn_toLp] with x h₁ h₂
    exact h₁.trans (by rw [h₂, ContinuousLinearMap.lsmul_apply])
  have key : toL2 F hs0 ∘L smulLeftFourierInv hs hq hqa = T ∘L toL2 F hs0 := by
    refine ext_ofSchwartz (by simp) fun f ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, toL2_ofSchwartz]
    refine (toL2_eq_iff hs0).2 ?_
    rw [toDistribution_smulLeftFourierInv_ofSchwartz]
    refine coe_lp_eq_of_ae_eq ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2
      (integrable_fourierInv_smul hq f.integrable)), hTg (f.toLp 2),
      f.coeFn_toLp two_ne_zero volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hu : toL2 F hs0 (smulLeftFourierInv hs hq hqa u) = T (toL2 F hs0 u) :=
    DFunLike.congr_fun key u
  exact hu ▸ hTg _

include hs hq hqa in
/-- **Multiplication of `H^s` distributions by `φ = 𝓕⁻ q`**: if `φ` has temperate growth and
`∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ < ∞` with `|s| ≤ a`, then `u ∈ H^s` implies `φ u ∈ H^s`. -/
theorem memSobolev_smulLeftCLM_fourierInv (hφ : (𝓕⁻ q).HasTemperateGrowth) {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) : MemSobolev s 2 (smulLeftCLM F (𝓕⁻ q) u) := by
  have h := (smulLeftFourierInv hs hq hqa (ofMemSobolev hu)).memSobolev
  rwa [toDistribution_smulLeftFourierInv hs hq hqa hφ, toDistribution_ofMemSobolev] at h

/-- The norm bound for `memSobolev_smulLeftCLM_fourierInv`:
`‖φ u‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^a ‖q(ζ)‖ dζ) ‖u‖_{H^s}`. -/
theorem norm_ofMemSobolev_smulLeftCLM_fourierInv_le (hφ : (𝓕⁻ q).HasTemperateGrowth)
    {u : 𝓢'(E, F)} (hu : MemSobolev s 2 u) :
    ‖(ofMemSobolev (memSobolev_smulLeftCLM_fourierInv hs hq hqa hφ hu) :
        BesselPotentialSpace E F s 2)‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (a / 2) * ‖q ζ‖) *
        ‖(ofMemSobolev hu : BesselPotentialSpace E F s 2)‖ := by
  have e : (ofMemSobolev (memSobolev_smulLeftCLM_fourierInv hs hq hqa hφ hu) :
      BesselPotentialSpace E F s 2) = smulLeftFourierInv hs hq hqa (ofMemSobolev hu) :=
    ext <| (toDistribution_ofMemSobolev _).trans <| by
      rw [toDistribution_smulLeftFourierInv hs hq hqa hφ, toDistribution_ofMemSobolev]
  simpa [e] using norm_smulLeftFourierInv_apply_le hs hq hqa _

end Identification

/-! ### Multiplication by Schwartz functions -/

section SchwartzMultiplier

/-- **Multiplication by a Schwartz function preserves every `H^s`**: `u ∈ H^s` implies
`φ u ∈ H^s` for `φ ∈ 𝓢(E, ℂ)`. -/
theorem memSobolev_smulLeftCLM_schwartz (φ : 𝓢(E, ℂ)) {u : 𝓢'(E, F)} (hu : MemSobolev s 2 u) :
    MemSobolev s 2 (smulLeftCLM F (φ : E → ℂ) u) := by
  have h := memSobolev_smulLeftCLM_fourierInv le_rfl (𝓕 φ).integrable
    (integrable_one_add_norm_sq_rpow_mul_norm |s| (𝓕 φ))
    (by rw [SchwartzMap.fourier_coe, fourierInv_fourier_schwartz]; exact φ.hasTemperateGrowth) hu
  rwa [SchwartzMap.fourier_coe, fourierInv_fourier_schwartz] at h

/-- **Multiplication by a Schwartz function `φ` is bounded on every `H^s`**:
`‖φ u‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^{|s|} ‖𝓕φ(ζ)‖ dζ) ‖u‖_{H^s}`. -/
theorem norm_ofMemSobolev_smulLeftCLM_schwartz_le (φ : 𝓢(E, ℂ)) {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) :
    ‖(ofMemSobolev (memSobolev_smulLeftCLM_schwartz φ hu) : BesselPotentialSpace E F s 2)‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 (φ : E → ℂ) ζ‖) *
        ‖(ofMemSobolev hu : BesselPotentialSpace E F s 2)‖ := by
  have hq : Integrable (𝓕 (φ : E → ℂ)) := (𝓕 φ).integrable
  have hqa := integrable_one_add_norm_sq_rpow_mul_norm |s| (𝓕 φ)
  have e : (ofMemSobolev (memSobolev_smulLeftCLM_schwartz φ hu) :
      BesselPotentialSpace E F s 2) = smulLeftFourierInv le_rfl hq hqa (ofMemSobolev hu) :=
    ext <| (toDistribution_ofMemSobolev _).trans <| by
      rw [toDistribution_smulLeftFourierInv le_rfl hq hqa
        (by rw [fourierInv_fourier_schwartz]; exact φ.hasTemperateGrowth),
        toDistribution_ofMemSobolev, fourierInv_fourier_schwartz]
  simpa [e] using norm_smulLeftFourierInv_apply_le le_rfl hq hqa _

/-- The Schwartz-level statement: for `φ ∈ 𝓢(E, ℂ)` and `f ∈ 𝓢(E, F)`,
`‖φ f‖_{H^s} ≤ 2^{|s|/2} (∫ ⟨ζ⟩^{|s|} ‖𝓕φ(ζ)‖ dζ) ‖f‖_{H^s}`. -/
theorem norm_ofSchwartz_smulLeftCLM_le (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) :
    ‖(ofSchwartz (SchwartzMap.smulLeftCLM F (φ : E → ℂ) f) : BesselPotentialSpace E F s 2)‖ ≤
      (2 ^ (|s| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 (φ : E → ℂ) ζ‖) *
        ‖(ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  have e : (ofSchwartz (SchwartzMap.smulLeftCLM F (φ : E → ℂ) f) :
      BesselPotentialSpace E F s 2) =
      ofMemSobolev (memSobolev_smulLeftCLM_schwartz φ (ofSchwartz f :
        BesselPotentialSpace E F s 2).memSobolev) := ext <| by
    rw [toDistribution_ofSchwartz, toDistribution_ofMemSobolev, toDistribution_ofSchwartz,
      smulLeftCLM_coe_schwartz φ.hasTemperateGrowth]
  exact e ▸ norm_ofMemSobolev_smulLeftCLM_schwartz_le φ _

end SchwartzMultiplier

end BesselPotentialSpace

end PDEResLib

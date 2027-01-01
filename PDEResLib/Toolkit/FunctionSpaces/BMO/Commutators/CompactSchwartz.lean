import PDEResLib.Toolkit.FunctionSpaces.BMO.Commutators.Riesz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Basic
import PDEResLib.Toolkit.FunctionalAnalysis.Compactness.SequentialCompactOperator
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.HilbertBoundedSeqWeakSubseq
import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.Compact.ConvolutionMultiplierCompact
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Commutators of multipliers with Schwartz functions are compact

For a Schwartz function `φ` and a bounded symbol `m`, the commutator `[φ, T_m] f = φ T_m f - T_m (φ
f)` on `L²(ℝⁿ)` becomes, on the Fourier side, the operator with the kernel `φ̂(ξ - η) (m(η) -
m(ξ))`. If `|m(ξ) - m(η)| ≤ Λ |ξ - η| / |ξ|`, as for symbols that are homogeneous of degree `0` and
smooth away from the origin, then the commutator is a compact operator: the part with `|ξ| > R`
tends to `0` in norm as `R → ∞`, and the part with `|ξ| ≤ R` maps weakly convergent sequences to
strongly convergent ones by dominated convergence.

## Main definitions

* `BMO.commL2 b s`: the commutator of the multiplication by `b` with the multiplier `T_s` on `L²`,
  for bounded `b`.

## Main results

* `BMO.fourier_mul_fourierInv_eq_conv`: `𝓕(φ 𝓕⁻F) = φ̂ ∗ F` for `F ∈ L²`;
* `BMO.isCompactOperator_commL2`: the commutator with a Schwartz function is compact.
-/

open MeasureTheory Set Filter Topology ConvolutionL2 FourierMultiplierL2 SchwartzMap
open scoped ENNReal NNReal FourierTransform ContDiff InnerProductSpace

noncomputable section

namespace BMO

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "L²" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ### Pairings in `L²` -/

/-- The pairing `∫ h F` with an `L²` function `h` is an inner product. -/
theorem integral_mul_eq_inner {h : 𝔼 → ℂ} (hh : MemLp h 2 volume) (F : L²) :
    ∫ x, h x * F x = ⟪hh.star.toLp _, F⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.star.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply]
  simp [mul_comm]

/-- The pairing `∫ h F` with an `L²` function `h` is continuous in `F ∈ L²`. -/
theorem continuous_integral_mul {h : 𝔼 → ℂ} (hh : MemLp h 2 volume) :
    Continuous fun F : L² ↦ ∫ x, h x * F x := by
  simp_rw [integral_mul_eq_inner hh]
  exact continuous_const.inner continuous_id

/-- If all real inner products with a sequence in `L²` tend to `0`, so do all pairings `∫ h F_k`. -/
theorem tendsto_integral_mul_of_tendsto_inner {F : ℕ → L²}
    (hF : ∀ v : L², Tendsto (fun k ↦ ⟪F k, v⟫_ℝ) atTop (𝓝 0)) {h : 𝔼 → ℂ}
    (hh : MemLp h 2 volume) : Tendsto (fun k ↦ ∫ x, h x * F k x) atTop (𝓝 0) := by
  have key {h : 𝔼 → ℂ} (hh : MemLp h 2 volume) (k : ℕ) :
      (∫ x, h x * F k x).re = ⟪F k, hh.star.toLp _⟫_ℝ := by
    have hi : Integrable fun x ↦ h x * F k x := hh.integrable_mul (Lp.memLp (F k))
    rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae ?_
    filter_upwards [hh.star.coeFn_toLp] with x hx
    rw [hx, Complex.inner]
    simp
  have hre := (hF (hh.star.toLp _)).congr fun k ↦ (key hh k).symm
  have hh' : MemLp (fun x ↦ -Complex.I * h x) 2 volume := hh.const_mul _
  have him : Tendsto (fun k ↦ (∫ x, h x * F k x).im) atTop (𝓝 0) := by
    refine (hF (hh'.star.toLp _)).congr fun k ↦ ?_
    rw [← key hh' k]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    simp
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp hre
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I
  have h3 := h1.add h2
  simp only [Function.comp_def, Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero] at h3
  exact h3

/-! ### Multiplication by a Schwartz function on the Fourier side -/

/-- `𝓕(φ 𝓕⁻ψ) = φ̂ ∗ ψ` for Schwartz functions. -/
theorem fourier_mul_fourierInv_schwartz (φ ψ : 𝓢(𝔼, ℂ)) (ξ : 𝔼) :
    𝓕 (fun x ↦ φ x * 𝓕⁻ (ψ : 𝔼 → ℂ) x) ξ = conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ ξ := by
  have h1 : (fun x ↦ φ x * 𝓕⁻ (ψ : 𝔼 → ℂ) x) = 𝓕⁻ (conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ) := by
    funext x
    have h2 : 𝓕⁻ ((𝓕 φ : 𝓢(𝔼, ℂ)) : 𝔼 → ℂ) x = φ x := by
      rw [← SchwartzMap.fourierInv_coe (𝓕 φ), FourierTransform.fourierInv_fourier_eq]
    rw [conv_eq_convolution, PDEResLib.fourierInv_convolution _ ψ.integrable (𝓕 φ).integrable,
      ContinuousLinearMap.mul_apply', h2, mul_comm]
  have hG : Integrable (conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ) := by
    rw [conv_eq_convolution]
    exact ψ.integrable.integrable_convolution _ (𝓕 φ).integrable
  have hGc : Continuous (conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ) :=
    CZKernel.continuous_conv_of_continuous (𝓕 φ).continuous
      (𝓕 φ).toBoundedContinuousFunction.norm_coe_le_norm ψ.integrable
  have hGi : Integrable (𝓕⁻ (conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ)) := by
    rw [← h1, ← SchwartzMap.fourierInv_coe ψ]
    exact (φ.memLp 2 two_ne_zero volume).integrable_mul ((𝓕⁻ ψ).memLp 2 two_ne_zero volume)
  have hGi' : Integrable (𝓕 (conv (𝓕 φ : 𝓢(𝔼, ℂ)) ψ)) :=
    hGi.comp_neg.congr (ae_of_all _ fun x ↦ by
      simp only [Real.fourierInv_eq_fourier_neg, neg_neg])
  rw [h1]
  exact congrFun (hGc.fourier_fourierInv_eq hG hGi') ξ

/-- For a Schwartz function `φ`, the value at `ξ` of `𝓕(φ 𝓕⁻F)` is continuous in `F ∈ L²`. -/
theorem continuous_fourier_mul_fourierInv (φ : 𝓢(𝔼, ℂ)) (ξ : 𝔼) :
    Continuous fun F : L² ↦ 𝓕 (fun x ↦ φ x * (𝓕⁻ F : L²) x) ξ := by
  have h1 : MemLp (fun x ↦ (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) * φ x) 2 volume := by
    refine MemLp.of_le (φ.memLp 2 two_ne_zero volume)
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
  refine ((continuous_integral_mul h1).comp
    (Lp.fourierTransformₗᵢ (𝔼) ℂ).symm.continuous).congr fun F ↦ ?_
  rw [Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, mul_assoc]
  rfl

/-- **Multiplication becomes convolution**: `𝓕(φ 𝓕⁻F) = φ̂ ∗ F` for a Schwartz function `φ` and
`F ∈ L²`, at every point. -/
theorem fourier_mul_fourierInv_eq_conv (φ : 𝓢(𝔼, ℂ)) (F : L²) (ξ : 𝔼) :
    𝓕 (fun x ↦ φ x * (𝓕⁻ F : L²) x) ξ = conv (𝓕 φ : 𝓢(𝔼, ℂ)) F ξ := by
  have hright : Continuous fun F : L² ↦ conv (𝓕 φ : 𝓢(𝔼, ℂ)) F ξ :=
    continuous_integral_mul (memLp_sub_left ((𝓕 φ).memLp 2 two_ne_zero volume) ξ)
  have hdense : DenseRange fun ψ : 𝓢(𝔼, ℂ) ↦ (ψ.toLp 2 volume : L²) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hdense.induction_on (p := fun F : L² ↦ 𝓕 (fun x ↦ φ x * (𝓕⁻ F : L²) x) ξ =
    conv (𝓕 φ : 𝓢(𝔼, ℂ)) F ξ) F
    (isClosed_eq (continuous_fourier_mul_fourierInv φ ξ) hright) fun ψ ↦ ?_
  have hψ : ((ψ.toLp 2 volume : L²) : 𝔼 → ℂ) =ᵐ[volume] ψ := ψ.coeFn_toLp two_ne_zero volume
  have h1 : (fun x ↦ φ x * (𝓕⁻ (ψ.toLp 2 volume : L²) : L²) x) =ᵐ[volume]
      fun x ↦ φ x * 𝓕⁻ (ψ : 𝔼 → ℂ) x := by
    filter_upwards [FourierL2.coeFn_fourierInv_ae_eq _ (ψ.integrable.congr hψ.symm)] with x hx
    rw [hx, Real.fourierInv_congr_ae hψ x]
  rw [conv_congr_right hψ, Real.fourier_congr_ae h1, fourier_mul_fourierInv_schwartz]

/-! ### The commutator with a bounded function -/

/-- The commutator `[b, T_s]` on `L²` of the multiplication by a bounded function `b` and of the
Fourier multiplier with the symbol `s`. -/
def commL2 (b s : BoundedSymbol 𝔼) : L² →L[ℂ] L² :=
  (mulL2CLM b).comp (multiplierCLM s) - (multiplierCLM s).comp (mulL2CLM b)

/-- The commutator `[b, T_s] f = b T_s f - T_s (b f)`. -/
theorem commL2_apply (b s : BoundedSymbol 𝔼) (f : L²) :
    commL2 b s f = mulL2 b (multiplier s f) - multiplier s (mulL2 b f) := rfl

/-- A Schwartz function as a bounded symbol. -/
def ofSchwartz (φ : 𝓢(𝔼, ℂ)) : BoundedSymbol 𝔼 :=
  ⟨φ, φ.continuous.measurable, ‖φ.toBoundedContinuousFunction‖,
    fun x ↦ φ.toBoundedContinuousFunction.norm_coe_le_norm x⟩

/-- The commutator with a Schwartz function on the Fourier side. -/
def fourierComm (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) (F : L²) (ξ : 𝔼) : ℂ :=
  conv (𝓕 φ : 𝓢(𝔼, ℂ)) (mulL2 s F) ξ - s.m ξ * conv (𝓕 φ : 𝓢(𝔼, ℂ)) F ξ

/-- Multiplication by a Schwartz function on the Fourier side, as an identity in `L²`. -/
theorem fourier_mulL2_fourierInv_ae_eq (φ : 𝓢(𝔼, ℂ)) (G : L²) :
    (𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ G)) : L²) =ᵐ[volume] conv (𝓕 φ : 𝓢(𝔼, ℂ)) G := by
  have h1 := coeFn_mulL2 (ofSchwartz φ) (𝓕⁻ G)
  have h2 : Integrable (mulL2 (ofSchwartz φ) (𝓕⁻ G) : L²) :=
    ((φ.memLp 2 two_ne_zero volume).integrable_mul (Lp.memLp (𝓕⁻ G : L²))).congr h1.symm
  filter_upwards [FourierL2.coeFn_fourier_ae_eq _ h2] with ξ hξ
  rw [hξ, Real.fourier_congr_ae h1]
  exact fourier_mul_fourierInv_eq_conv φ G ξ

/-- The Fourier transform of a difference in `L²`. -/
theorem fourier_sub_L2 (F G : L²) : (𝓕 (F - G) : L²) = 𝓕 F - 𝓕 G :=
  map_sub (Lp.fourierTransformₗᵢ (𝔼) ℂ) F G

/-- The inverse Fourier transform of a difference in `L²`. -/
theorem fourierInv_sub_L2 (F G : L²) : (𝓕⁻ (F - G) : L²) = 𝓕⁻ F - 𝓕⁻ G :=
  map_sub (Lp.fourierTransformₗᵢ (𝔼) ℂ).symm F G

/-- The Fourier transform preserves the norm of `L²`. -/
theorem eNorm_fourier_L2 (F : L²) : ‖(𝓕 F : L²)‖ₑ = ‖F‖ₑ :=
  (Lp.fourierTransformₗᵢ (𝔼) ℂ).eNorm_map F

/-- `𝓕([φ, T_s] 𝓕⁻F) = φ̂ ∗ (s F) - s (φ̂ ∗ F)`. -/
theorem fourier_commL2_ae_eq (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) (F : L²) :
    (𝓕 (commL2 (ofSchwartz φ) s (𝓕⁻ F)) : L²) =ᵐ[volume] fourierComm φ s F := by
  have e1 : multiplier s (𝓕⁻ F) = 𝓕⁻ (mulL2 s F) := by
    rw [multiplier, FourierTransform.fourier_fourierInv_eq]
  have e2 : 𝓕 (commL2 (ofSchwartz φ) s (𝓕⁻ F)) = 𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ (mulL2 s F))) -
      mulL2 s (𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ F))) := by
    rw [commL2_apply, e1, multiplier, fourier_sub_L2, FourierTransform.fourier_fourierInv_eq]
  rw [e2]
  filter_upwards [Lp.coeFn_sub (𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ (mulL2 s F))))
    (mulL2 s (𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ F)))), fourier_mulL2_fourierInv_ae_eq φ (mulL2 s F),
    fourier_mulL2_fourierInv_ae_eq φ F,
    coeFn_mulL2 s (𝓕 (mulL2 (ofSchwartz φ) (𝓕⁻ F)))] with ξ h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h4, h3, fourierComm]

/-- The kernel of the commutator on the Fourier side is `φ̂(ξ - η) (s(η) - s(ξ))`. -/
theorem fourierComm_eq_integral (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) (F : L²) (ξ : 𝔼) :
    fourierComm φ s F ξ =
      ∫ η, (𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η) * (s.m η - s.m ξ) * F η := by
  have hβ : MemLp (fun η ↦ (𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η)) 2 volume :=
    memLp_sub_left ((𝓕 φ).memLp 2 two_ne_zero volume) ξ
  have h1 : Integrable fun η ↦ (𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η) * mulL2 s F η :=
    hβ.integrable_mul (Lp.memLp _)
  have h2 : Integrable fun η ↦ (𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η) * F η := hβ.integrable_mul (Lp.memLp _)
  unfold fourierComm conv
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 s F] with η hη
  rw [hη]
  ring

/-- The weighted kernel `min(2 B, Λ |ζ| / R) |φ̂(ζ)|` which dominates the commutator for `|ξ| > R`.
-/
def tailKernel (φ : 𝓢(𝔼, ℂ)) (B Λ R : ℝ) (ζ : 𝔼) : ℝ :=
  min (2 * B) (Λ * ‖ζ‖ / R) * ‖(𝓕 φ : 𝓢(𝔼, ℂ)) ζ‖

/-- The `L¹` norm of the tail kernel tends to `0` as `R → ∞`. -/
theorem tendsto_eLpNorm_tailKernel (φ : 𝓢(𝔼, ℂ)) {B Λ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (tailKernel φ B Λ ((N : ℝ) + 1)) 1 volume) atTop (𝓝 0) := by
  have hmeas (N : ℕ) : Continuous (tailKernel φ B Λ ((N : ℝ) + 1)) := by
    unfold tailKernel
    have := (𝓕 φ).continuous
    fun_prop
  simp_rw [fun N : ℕ ↦ eLpNorm_one_eq_lintegral_eNorm (hmeas N).aestronglyMeasurable (μ := volume)]
  have hnn (N : ℕ) (ζ : 𝔼) : 0 ≤ min (2 * B) (Λ * ‖ζ‖ / ((N : ℝ) + 1)) := by positivity
  rw [← lintegral_zero (μ := (volume : Measure 𝔼))]
  refine tendsto_lintegral_of_dominated_convergence
    (fun ζ ↦ ‖2 * B * ‖(𝓕 φ : 𝓢(𝔼, ℂ)) ζ‖‖ₑ) (fun N ↦ (hmeas N).measurable.eNorm)
    (fun N ↦ ae_of_all _ fun ζ ↦ ?_) ?_ (ae_of_all _ fun ζ ↦ ?_)
  · simp only [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tailKernel, norm_mul, norm_mul, Real.norm_of_nonneg (hnn N ζ),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * B)]
    gcongr
    exact min_le_left _ _
  · exact ((𝓕 φ).integrable.norm.const_mul (2 * B)).hasFiniteIntegral.ne
  · have h1 : Tendsto (fun N : ℕ ↦ Λ * ‖ζ‖ / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ min (2 * B) (Λ * ‖ζ‖ / ((N : ℝ) + 1))) atTop (𝓝 0) :=
      squeeze_zero (hnn · ζ) (fun N ↦ min_le_right _ _) h1
    have h3 := (h2.mul_const ‖(𝓕 φ : 𝓢(𝔼, ℂ)) ζ‖).eNorm
    simpa only [zero_mul, eNorm_zero, tailKernel] using h3

/-- **The tail of the commutator** on the Fourier side: if `|s(ξ) - s(η)| ≤ Λ |ξ - η| / |ξ|`, then
the part of `[φ, T_s]` with `|ξ| > R` has norm at most the `L¹` norm of the tail kernel. -/
theorem lintegral_fourierComm_compl_ball_le (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) {Λ : ℝ}
    (hs : ∀ ξ η, ξ ≠ 0 → ‖s.m ξ - s.m η‖ ≤ Λ * ‖ξ - η‖ / ‖ξ‖) (hΛ : 0 ≤ Λ) (F : L²) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ ξ in (Metric.closedBall 0 R)ᶜ, ‖fourierComm φ s F ξ‖ₑ ^ 2 ≤
      (eLpNorm (tailKernel φ s.bound Λ R) 1 volume * ‖F‖ₑ) ^ 2 := by
  have hB := s.bound_nonneg
  set K := tailKernel φ s.bound Λ R
  have hK : Continuous K := by
    unfold K tailKernel
    have := (𝓕 φ).continuous
    fun_prop
  have hK0 (ζ) : 0 ≤ K ζ := by unfold K tailKernel; positivity
  set g : 𝔼 → ℝ := fun η ↦ ‖F η‖
  have hg : AEStronglyMeasurable g volume := (Lp.aestronglyMeasurable F).norm
  have hpt (ξ : 𝔼) (hξ : ξ ∈ (Metric.closedBall 0 R)ᶜ) :
      ‖fourierComm φ s F ξ‖ₑ ≤ ‖ConvolutionMultiplierCompact.conv K g ξ‖ₑ := by
    have hξR : R < ‖ξ‖ := by simpa using hξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (hR.trans hξR)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [fourierComm_eq_integral, ConvolutionMultiplierCompact.conv_apply,
      Real.norm_of_nonneg (integral_nonneg fun η ↦ mul_nonneg (hK0 _) (norm_nonneg _))]
    have hKL2 : MemLp K 2 volume := by
      refine MemLp.of_le (((𝓕 φ).memLp 2 two_ne_zero volume).norm.const_mul (2 * s.bound))
        hK.aestronglyMeasurable (ae_of_all _ fun ζ ↦ ?_)
      rw [Real.norm_of_nonneg (hK0 ζ), Real.norm_of_nonneg (by positivity)]
      unfold K tailKernel
      gcongr
      exact min_le_left _ _
    have hint : Integrable fun η ↦ K (ξ - η) * g η :=
      (hKL2.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)).integrable_mul
        (Lp.memLp F).norm
    refine norm_integral_le_of_norm_le hint (ae_of_all _ fun η ↦ ?_)
    rw [norm_mul, norm_mul, mul_comm ‖(𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η)‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (norm_nonneg _)
    · exact (norm_sub_le _ _).trans (by linarith [s.norm_le η, s.norm_le ξ])
    · rw [norm_sub_rev]
      refine (hs ξ η hξ0).trans ?_
      gcongr
  calc ∫⁻ ξ in (Metric.closedBall 0 R)ᶜ, ‖fourierComm φ s F ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ in (Metric.closedBall 0 R)ᶜ, ‖ConvolutionMultiplierCompact.conv K g ξ‖ₑ ^ 2 :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl fun ξ hξ ↦ by
          gcongr; exact hpt ξ hξ
    _ ≤ ∫⁻ ξ, ‖ConvolutionMultiplierCompact.conv K g ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = eLpNorm (ConvolutionMultiplierCompact.conv K g) 2 volume ^ 2 :=
        (PDEResLib.eLpNorm_two_sq (ConvolutionMultiplierCompact.aestronglyMeasurable_conv
          hK.aestronglyMeasurable hg)).symm
    _ ≤ _ := by
        gcongr
        refine (ConvolutionMultiplierCompact.eLpNorm_conv_le hK.aestronglyMeasurable hg).trans_eq ?_
        rw [Lp.eNorm_def, ← eLpNorm_norm (f := F) (Lp.aestronglyMeasurable F)]

/-- Pointwise bound of the commutator on the Fourier side:
`|(φ̂ ∗ (s F) - s (φ̂ ∗ F))(ξ)| ≤ 2 ‖s‖_∞ ‖φ̂‖₂ ‖F‖₂`. -/
theorem norm_fourierComm_le (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) (F : L²) (ξ : 𝔼) :
    ‖fourierComm φ s F ξ‖ ≤
      2 * s.bound * (eLpNorm (𝓕 φ : 𝓢(𝔼, ℂ)) 2 volume).toReal * ‖F‖ := by
  have hβ : MemLp (𝓕 φ : 𝓢(𝔼, ℂ)) 2 volume := (𝓕 φ).memLp 2 two_ne_zero volume
  have hB := s.bound_nonneg
  have h1 := ConvolutionL2.norm_conv_le hβ (Lp.memLp (mulL2 s F)) ξ
  have h2 := ConvolutionL2.norm_conv_le hβ (Lp.memLp F) ξ
  rw [← Lp.norm_def] at h1 h2
  set D : ℝ := (eLpNorm (𝓕 φ : 𝓢(𝔼, ℂ)) 2 volume).toReal
  calc _ ≤ ‖conv (𝓕 φ : 𝓢(𝔼, ℂ)) (mulL2 s F) ξ‖ + ‖s.m ξ‖ * ‖conv (𝓕 φ : 𝓢(𝔼, ℂ)) F ξ‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ D * (s.bound * ‖F‖) + s.bound * (D * ‖F‖) := by
        gcongr
        · exact h1.trans (by gcongr; exact norm_mulL2_le s F)
        · exact s.norm_le ξ
    _ = _ := by ring

/-- If `F k → 0` weakly in `L²` with `‖F k‖ ≤ M`, and `|s(ξ) - s(η)| ≤ Λ |ξ - η| / |ξ|`, then
`∫ |φ̂ ∗ (s F k) - s (φ̂ ∗ F k)|² → 0`. -/
theorem tendsto_lintegral_fourierComm (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hs : ∀ ξ η, ξ ≠ 0 → ‖s.m ξ - s.m η‖ ≤ Λ * ‖ξ - η‖ / ‖ξ‖) {F : ℕ → L²}
    (hF0 : ∀ v : L², Tendsto (fun k ↦ ⟪F k, v⟫_ℝ) atTop (𝓝 0)) {M : ℝ} (hFM : ∀ k, ‖F k‖ ≤ M) :
    Tendsto (fun k ↦ ∫⁻ ξ, ‖fourierComm φ s (F k) ξ‖ₑ ^ 2) atTop (𝓝 0) := by
  have hB := s.bound_nonneg
  have hβ : MemLp (𝓕 φ : 𝓢(𝔼, ℂ)) 2 volume := (𝓕 φ).memLp 2 two_ne_zero volume
  have hker (ξ : 𝔼) : MemLp (fun η ↦ (𝓕 φ : 𝓢(𝔼, ℂ)) (ξ - η) * (s.m η - s.m ξ)) 2 volume := by
    refine MemLp.of_le_mul (c := 2 * s.bound) (memLp_sub_left hβ ξ)
      ((memLp_sub_left hβ ξ).aestronglyMeasurable.mul
        (s.measurable.sub_const _).aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
    rw [norm_mul, mul_comm]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [s.norm_le η, s.norm_le ξ])
  have hpt (ξ : 𝔼) : Tendsto (fun k ↦ ‖fourierComm φ s (F k) ξ‖ₑ ^ 2) atTop (𝓝 0) := by
    simp_rw [fourierComm_eq_integral]
    have h1 := (tendsto_integral_mul_of_tendsto_inner hF0 (hker ξ)).eNorm
    simpa using ENNReal.Tendsto.pow (n := 2) h1
  have hmeas (k : ℕ) : AEMeasurable (fun ξ ↦ ‖fourierComm φ s (F k) ξ‖ₑ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).congr (fourier_commL2_ae_eq φ s (F k))).eNorm.pow_const 2
  have hball (R : ℝ) : Tendsto (fun k ↦ ∫⁻ ξ in Metric.closedBall 0 R,
      ‖fourierComm φ s (F k) ξ‖ₑ ^ 2) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure 𝔼).restrict (Metric.closedBall 0 R))]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun _ ↦ ENNReal.ofReal (2 * s.bound * (eLpNorm (𝓕 φ : 𝓢(𝔼, ℂ)) 2 volume).toReal * M) ^ 2)
      (fun k ↦ (hmeas k).restrict)
      (fun k ↦ ae_of_all _ fun ξ ↦ ?_) ?_ (ae_of_all _ hpt)
    · refine pow_le_pow_left ?_ 2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((norm_fourierComm_le φ s (F k) ξ).trans (by gcongr; exact hFM k))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by finiteness) measure_closedBall_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have htail : Tendsto (fun N : ℕ ↦ (eLpNorm (tailKernel φ s.bound Λ ((N : ℝ) + 1)) 1 volume *
      ENNReal.ofReal M) ^ 2) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (tendsto_eLpNorm_tailKernel φ s.bound_nonneg hΛ)
      (b := ENNReal.ofReal M) (.inr ENNReal.ofReal_ne_top)
    simpa using ENNReal.Tendsto.pow (n := 2) h1
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_zero.1 htail) (ε / 2) hε2).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hball ((N : ℝ) + 1))) (ε / 2) hε2] with k hk
  rw [← lintegral_add_compl _ (Metric.isClosed_closedBall (x := (0 : 𝔼))
    (ε := (N : ℝ) + 1)).measurableSet, ← ENNReal.add_halves ε]
  refine add_le_add hk (le_trans ?_ hN)
  refine (lintegral_fourierComm_compl_ball_le φ s hs hΛ (F k) (by positivity)).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hFM k)

/-- **Commutators with Schwartz functions are compact**: `[φ, T_s]` is a compact operator on `L²`
for a bounded symbol with `|s(ξ) - s(η)| ≤ Λ |ξ - η| / |ξ|`. -/
theorem isCompactOperator_commL2 (φ : 𝓢(𝔼, ℂ)) (s : BoundedSymbol 𝔼) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hs : ∀ ξ η, ξ ≠ 0 → ‖s.m ξ - s.m η‖ ≤ Λ * ‖ξ - η‖ / ‖ξ‖) :
    IsCompactOperator (commL2 (ofSchwartz φ) s) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  apply CompactOperator.isCompactOperator_of_exists_subseq_tendsto
  intro u M hM
  have hM' (k : ℕ) : ‖(𝓕 (u k) : L²)‖ ≤ M :=
    ((Lp.fourierTransformₗᵢ (𝔼) ℂ).norm_map (u k)).trans_le (hM k)
  obtain ⟨σ, A, hσ, hweak⟩ := bounded_seq_weak_subseq hM'
  refine ⟨σ, commL2 (ofSchwartz φ) s (𝓕⁻ A), hσ, ?_⟩
  set F : ℕ → L² := fun k ↦ 𝓕 (u (σ k)) - A
  have hF0 (v : L²) : Tendsto (fun k ↦ ⟪F k, v⟫_ℝ) atTop (𝓝 0) := by
    simp_rw [F, inner_sub_left]
    simpa using (hweak v).sub_const ⟪A, v⟫_ℝ
  set M' : ℝ := M + ‖A‖
  have hFM (k : ℕ) : ‖F k‖ ≤ M' := (norm_sub_le _ _).trans (add_le_add_left (hM' _) _)
  have hdiff (k : ℕ) : ‖commL2 (ofSchwartz φ) s (u (σ k)) - commL2 (ofSchwartz φ) s (𝓕⁻ A)‖ₑ ^ 2 =
      ∫⁻ ξ, ‖fourierComm φ s (F k) ξ‖ₑ ^ 2 := by
    have e1 : u (σ k) - 𝓕⁻ A = 𝓕⁻ (F k) := by
      rw [fourierInv_sub_L2, FourierTransform.fourierInv_fourier_eq]
    rw [← map_sub, e1, ← eNorm_fourier_L2, Lp.eNorm_def,
      PDEResLib.eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [fourier_commL2_ae_eq φ s (F k)] with ξ hξ
    rw [hξ]
  have hsq := tendsto_lintegral_fourierComm φ s hΛ hs hF0 hFM
  simp_rw [← hdiff] at hsq
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub]
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun k ↦ ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end BMO

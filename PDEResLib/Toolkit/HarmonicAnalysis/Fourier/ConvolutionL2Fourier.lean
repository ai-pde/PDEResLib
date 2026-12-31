import Mathlib.Analysis.Fourier.Convolution
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

/-!
# Convolution of `L²` functions and the Fourier transform (Plancherel in the extended sense)

For `f, g ∈ L²(V)` on a finite-dimensional real inner product space `V`, the pointwise convolution
`ConvolutionL2.conv f g x = ∫ f(x − y) g(y) dy` is defined for every `x` (Cauchy–Schwarz,
`enorm_conv_le`: `|f ⋆ g (x)| ≤ ‖f‖₂ ‖g‖₂`). Writing `𝓕₂` for the `L²` (Plancherel) Fourier
transform `MeasureTheory.Lp.fourierTransformₗᵢ` (Mathlib's normalisation
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`), we prove

* `conv_eq_fourierInv_mul`: **the `L²` convolution formula** `f ⋆ g = 𝓕⁻(𝓕₂f · 𝓕₂g)` pointwise,
  where `𝓕₂f · 𝓕₂g ∈ L¹` and `𝓕⁻` is the inverse Fourier integral. It is first obtained for
  Schwartz functions (`conv_schwartz_eq`, from Mathlib's `Real.fourier_mul_convolution_eq` and
  Fourier inversion) and then extended by density of `𝓢` in `L²`, using the bilinear estimates
  `|(f ⋆ g)(x)| ≤ ‖f‖₂ ‖g‖₂` and `|𝓕⁻H(x)| ≤ ‖H‖₁ ≤ ‖F‖₂ ‖G‖₂` for `H = F G`.
* `eLpNorm_fourierInv_eq_of_integrable`: **Plancherel in the extended sense** for `H ∈ L¹`:
  `‖𝓕⁻ H‖_{L²} = ‖H‖_{L²}` in `ℝ≥0∞` (both sides may be `∞`; in particular `𝓕⁻H ∈ L²` iff
  `H ∈ L²`). The nontrivial direction (`𝓕⁻H ∈ L²` forces `H ∈ L²`) identifies `𝓕₂(𝓕⁻H)` with `H`
  through tempered distributions (`fourier_toLp_fourierInv_ae_eq`).
* `eLpNorm_conv_eq`: consequently `‖f ⋆ g‖_{L²} = ‖𝓕₂f · 𝓕₂g‖_{L²}` in the extended sense, so
  `f ⋆ g ∈ L²` iff `𝓕₂f · 𝓕₂g ∈ L²`.
* `eLpNorm_conv_sq_le`: **`‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂`** for all `f, g ∈ L²(V)`, in `ℝ≥0∞`
  (the extended sense: trivially true when a right-hand norm is infinite, and `‖g ⋆ g‖₂ = 0`
  forces `g = 0`), by Cauchy–Schwarz on the Fourier side: `∫ |F|²|G|² ≤ (∫ |F|⁴)^{1/2} (∫
  |G|⁴)^{1/2}`.

`conv_eq_convolution` identifies `conv f g` with Mathlib's `g ⋆[ContinuousLinearMap.mul ℂ ℂ] f`.
-/

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace Convolution

noncomputable section

namespace ConvolutionL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The pointwise convolution `(f ⋆ g)(x) = ∫ f(x − y) g(y) dy`. -/
def conv (f g : V → ℂ) (x : V) : ℂ := ∫ y, f (x - y) * g y

/-- The convolution `conv f g` is Mathlib's convolution with the factors exchanged. -/
theorem conv_eq_convolution (f g : V → ℂ) :
    conv f g = g ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
  funext x
  rw [convolution_def]
  unfold conv
  congr 1
  funext y
  rw [ContinuousLinearMap.mul_apply', mul_comm]

/-- The `L²` Fourier transform of `f ∈ L²(V)`, as a function. -/
abbrev ftL2 (f : Lp ℂ 2 (volume : Measure V)) : V → ℂ :=
  ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ)

/-! ### Translation invariance and the Cauchy–Schwarz bound -/

/-- If `f` belongs to $L^{p}$, then the map `fun y ↦ f (x - y)` belongs to $L^{p}$. -/
theorem memLp_sub_left {p : ℝ≥0∞} {f : V → ℂ} (hf : MemLp f p) (x : V) :
    MemLp (fun y ↦ f (x - y)) p :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- The map `fun y ↦ f (x - y)` agrees with the map `fun y ↦ f' (x - y)` almost everywhere with
respect to `volume`. -/
theorem ae_eq_sub_left {f f' : V → ℂ} (h : f =ᵐ[volume] f') (x : V) :
    (fun y ↦ f (x - y)) =ᵐ[volume] fun y ↦ f' (x - y) :=
  (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp h

/-- The convolution integrand `y ↦ f(x − y) g(y)` is integrable for `f, g ∈ L²`. -/
theorem integrable_conv_integrand {f g : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : V) :
    Integrable (fun y ↦ f (x - y) * g y) :=
  (memLp_sub_left hf x).integrable_mul hg

/-- The $L^2$ seminorm of `f` for `volume` equals `(∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)`. -/
theorem eLpNorm_two_eq {f : V → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

/-- **Cauchy–Schwarz**: `|(f ⋆ g)(x)| ≤ ‖f‖₂ ‖g‖₂` (in `ℝ≥0∞`, for any measurable `f, g`). -/
theorem enorm_conv_le {f g : V → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (x : V) :
    ‖conv f g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hfx : AEStronglyMeasurable (fun y ↦ f (x - y)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  calc ‖conv f g x‖ₑ ≤ ∫⁻ y, ‖f (x - y) * g y‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ := by simp_rw [eNorm_mul]
    _ ≤ (∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
          Real.HolderConjugate.two_two hfx.aemeasurable.eNorm hg.aemeasurable.eNorm
        simpa using h
    _ = eLpNorm f 2 volume * eLpNorm g 2 volume := by
        rw [← eLpNorm_two_eq hfx, ← eLpNorm_two_eq hg]
        congr 1
        exact eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_sub_left volume x)

/-- Real form of the Cauchy–Schwarz bound for `f, g ∈ L²`. -/
theorem norm_conv_le {f g : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : V) :
    ‖conv f g x‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h := enorm_conv_le hf.aestronglyMeasurable hg.aestronglyMeasurable x
  have hT : eLpNorm f 2 volume * eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have h2 := ENNReal.toReal_mono hT h
  rw [toReal_eNorm, ENNReal.toReal_mul] at h2
  exact h2

/-! ### Bilinearity and a.e.-invariance -/

/-- The convolution of `L²` functions is compatible with differences in the first factor. -/
theorem conv_sub_left {f f' g : V → ℂ} (hf : MemLp f 2) (hf' : MemLp f' 2) (hg : MemLp g 2)
    (x : V) : conv (f - f') g x = conv f g x - conv f' g x := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hf hg x) (integrable_conv_integrand hf' hg x)]
  congr 1
  funext y
  simp [sub_mul]

/-- The convolution of `L²` functions is compatible with differences in the second factor. -/
theorem conv_sub_right {f g g' : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (hg' : MemLp g' 2)
    (x : V) : conv f (g - g') x = conv f g x - conv f g' x := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hf hg x) (integrable_conv_integrand hf hg' x)]
  congr 1
  funext y
  simp [mul_sub]

/-- `conv f g` equals `conv f' g`. -/
theorem conv_congr_left {f f' g : V → ℂ} (h : f =ᵐ[volume] f') : conv f g = conv f' g := by
  funext x
  unfold conv
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_sub_left h x] with y hy
  rw [hy]

/-- `conv f g` equals `conv f g'`. -/
theorem conv_congr_right {f g g' : V → ℂ} (h : g =ᵐ[volume] g') : conv f g = conv f g' := by
  funext x
  unfold conv
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-! ### The convolution formula for Schwartz functions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- A Schwartz function is bounded. -/
theorem bddAbove_range_norm [NormedSpace ℝ V]
    (φ : 𝓢(V, ℂ)) : BddAbove (Set.range fun x ↦ ‖φ x‖) := by
  refine ⟨‖φ.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := φ.toBoundedContinuousFunction.norm_coe_le_norm x
  simpa using this

/-- For Schwartz `φ, ψ`: `(φ ⋆ ψ)(x) = 𝓕⁻(𝓕φ · 𝓕ψ)(x)`. -/
theorem conv_schwartz_eq (φ ψ : 𝓢(V, ℂ)) (x : V) :
    conv (φ : V → ℂ) ψ x = 𝓕⁻ (fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) x := by
  set c : V → ℂ := (ψ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : V → ℂ) with hc
  have hconv : conv (φ : V → ℂ) ψ = c := conv_eq_convolution _ _
  have hFc : 𝓕 c = fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ := by
    funext ξ
    rw [hc, Real.fourier_mul_convolution_eq ψ.integrable φ.integrable, mul_comm]
  have hcont : Continuous c :=
    BddAbove.continuous_convolution_right_of_integrable _ (bddAbove_range_norm φ) ψ.integrable
      φ.continuous
  have hint : Integrable c := ψ.integrable.integrable_convolution _ φ.integrable
  have hint' : Integrable (𝓕 c) := by
    rw [hFc]
    have h1 : Integrable (𝓕 (ψ : V → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ : 𝓢(V, ℂ)).integrable
    refine h1.bdd_mul (f := 𝓕 (φ : V → ℂ))
      (c := ‖(𝓕 φ : 𝓢(V, ℂ)).toBoundedContinuousFunction‖) ?_ ?_
    · rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
    · rw [← SchwartzMap.fourier_coe]
      exact Eventually.of_forall fun ξ ↦ by
        have := (𝓕 φ : 𝓢(V, ℂ)).toBoundedContinuousFunction.norm_coe_le_norm ξ
        simpa using this
  have hinv := hcont.fourierInv_fourier_eq hint hint'
  rw [hconv, ← hFc, hinv]

/-! ### Norm bookkeeping between `Lp` elements and functions -/

/-- The `L²` norm of a representative is the norm of the element of `L²`. -/
theorem eLpNorm_coe (f : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (f : V → ℂ) 2 volume = ‖f‖ₑ := (Lp.eNorm_def f).symm

/-- The `L²` norm of a Schwartz function is the norm of its class in `L²`. -/
theorem eLpNorm_schwartz (φ : 𝓢(V, ℂ)) : eLpNorm (φ : V → ℂ) 2 volume = ‖φ.toLp 2 volume‖ₑ := by
  rw [Lp.eNorm_def]
  exact (eLpNorm_congr_ae (φ.coeFn_toLp two_ne_zero volume)).symm

/-- The `L²` distance from `f` to a Schwartz function, computed with representatives. -/
theorem eLpNorm_coe_sub_schwartz (f : Lp ℂ 2 (volume : Measure V)) (φ : 𝓢(V, ℂ)) :
    eLpNorm ((f : V → ℂ) - (φ : V → ℂ)) 2 volume = ‖f - φ.toLp 2 volume‖ₑ := by
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (φ.toLp 2 volume), φ.coeFn_toLp two_ne_zero volume] with x h1 h2
  rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

/-- `ftL2 (φ.toLp 2 volume)` agrees with the Fourier transform of `(φ : V → ℂ)` almost everywhere
with respect to `volume`. -/
theorem coeFn_fourier_toLp (φ : 𝓢(V, ℂ)) : ftL2 (φ.toLp 2 volume) =ᵐ[volume] 𝓕 (φ : V → ℂ) := by
  have h1 : (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) = (𝓕 φ : 𝓢(V, ℂ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq φ
  have h2 := (𝓕 φ : 𝓢(V, ℂ)).coeFn_toLp two_ne_zero (volume : Measure V)
  rw [SchwartzMap.fourier_coe] at h2
  change ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ)
  rw [h1]
  exact h2

/-- The Fourier transform on `L²` is compatible with differences. -/
theorem fourier_sub_Lp (a b : Lp ℂ 2 (volume : Measure V)) :
    (𝓕 (a - b) : Lp ℂ 2 (volume : Measure V)) = 𝓕 a - 𝓕 b :=
  map_sub (Lp.fourierTransformₗᵢ V ℂ) a b

/-- The Fourier transform preserves the `L²` norm. -/
theorem enorm_fourier_Lp (a : Lp ℂ 2 (volume : Measure V)) :
    ‖(𝓕 a : Lp ℂ 2 (volume : Measure V))‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- The inverse Fourier transform preserves the `L²` norm. -/
theorem enorm_fourierInv_Lp (a : Lp ℂ 2 (volume : Measure V)) :
    ‖(𝓕⁻ a : Lp ℂ 2 (volume : Measure V))‖ₑ = ‖a‖ₑ := by
  have h : (𝓕 (𝓕⁻ a : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) = a :=
    FourierTransform.fourier_fourierInv_eq a
  conv_rhs => rw [← h]
  rw [enorm_fourier_Lp]

/-- Plancherel's theorem for the representative `ftL2 f`. -/
theorem eLpNorm_ftL2 (f : Lp ℂ 2 (volume : Measure V)) : eLpNorm (ftL2 f) 2 volume = ‖f‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.eNorm_def]

/-- Plancherel's theorem for the difference of two representatives. -/
theorem eLpNorm_ftL2_sub (a b : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (ftL2 a - ftL2 b) 2 volume = ‖a - b‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.eNorm_def, fourier_sub_Lp]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (𝓕 a : Lp ℂ 2 (volume : Measure V)) (𝓕 b)] with x hx
  rw [hx]

/-- Plancherel's theorem for the difference of a Schwartz function and an `L²` function. -/
theorem eLpNorm_fourier_schwartz_sub (φ : 𝓢(V, ℂ)) (f : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (𝓕 (φ : V → ℂ) - ftL2 f) 2 volume = ‖φ.toLp 2 volume - f‖ₑ := by
  rw [← eLpNorm_ftL2_sub]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_fourier_toLp φ] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- Plancherel's theorem for a Schwartz function. -/
theorem eLpNorm_fourier_schwartz (φ : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 (φ : V → ℂ)) 2 volume = ‖φ.toLp 2 volume‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.eNorm_def]
  exact (eLpNorm_congr_ae (coeFn_fourier_toLp φ)).symm

/-! ### The inverse Fourier integral: `L¹` bound and linearity -/

/-- The inverse Fourier transform is bounded by the `L¹` norm. -/
theorem enorm_fourierInv_le (H : V → ℂ) (x : V) : ‖𝓕⁻ H x‖ₑ ≤ eLpNorm H 1 volume := by
  by_cases hH : AEStronglyMeasurable H volume
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hH]
  rw [Real.fourierInv_eq, eLpNorm_one_eq_lintegral_eNorm hH]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  congr 1
  funext v
  rw [← ofReal_norm, Circle.norm_smul, ofReal_norm]

/-- The integrand of the inverse Fourier transform of an integrable function is integrable. -/
theorem integrable_fourierInv_integrand {H : V → ℂ} (hH : Integrable H) (x : V) :
    Integrable (fun v ↦ 𝐞 (⟪v, x⟫) • H v) := by
  have := (Real.fourierIntegral_convergent_iff (f := H) (μ := volume) (-x)).mpr hH
  simpa [inner_neg_right] using this

/-- The inverse Fourier integral is compatible with differences of integrable functions. -/
theorem fourierInv_sub {H₁ H₂ : V → ℂ} (hH₁ : Integrable H₁) (hH₂ : Integrable H₂) (x : V) :
    𝓕⁻ (H₁ - H₂) x = 𝓕⁻ H₁ x - 𝓕⁻ H₂ x := by
  simp only [Real.fourierInv_eq]
  rw [← integral_sub (integrable_fourierInv_integrand hH₁ x)
    (integrable_fourierInv_integrand hH₂ x)]
  congr 1
  funext v
  rw [Pi.sub_apply, smul_sub]

/-- Hölder: `‖F G‖₁ ≤ ‖F‖₂ ‖G‖₂`. -/
theorem eLpNorm_mul_le_two_two {F G : V → ℂ} (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun ξ ↦ F ξ * G ξ) 1 volume ≤ eLpNorm F 2 volume * eLpNorm G 2 volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hF hG
  have e : (F • G) = fun ξ ↦ F ξ * G ξ := by
    funext ξ
    rfl
  rw [e] at h
  exact h

/-- The product of the Fourier transforms of two `L²` functions is integrable. -/
theorem integrable_ftL2_mul (f g : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) :=
  (Lp.memLp (𝓕 f : Lp ℂ 2 (volume : Measure V))).integrable_mul
    (Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure V)))

/-- The product of the Fourier transforms of two Schwartz functions is integrable. -/
theorem integrable_fourier_schwartz_mul (φ ψ : 𝓢(V, ℂ)) :
    Integrable (fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) := by
  have h := ((𝓕 φ : 𝓢(V, ℂ)).memLp 2 two_ne_zero volume).integrable_mul
    ((𝓕 ψ : 𝓢(V, ℂ)).memLp 2 two_ne_zero volume)
  simp only [SchwartzMap.fourier_coe] at h
  exact h

/-! ### The `L²` convolution formula by density -/

/-- The approximation estimate: for `0 < ε ≤ 1`,
`|(f ⋆ g)(x) − 𝓕⁻(𝓕₂f 𝓕₂g)(x)| ≤ ε (2‖f‖ + 2‖g‖ + 2)`. -/
theorem norm_conv_sub_fourierInv_le (f g : Lp ℂ 2 (volume : Measure V)) (x : V) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖conv f g x - 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖ ≤ ε * (2 * ‖f‖ + 2 * ‖g‖ + 2) := by
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) f ε hε
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) g ε hε
  rw [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hφ hψ
  have hf2 : MemLp (f : V → ℂ) 2 := Lp.memLp f
  have hg2 : MemLp (g : V → ℂ) 2 := Lp.memLp g
  have hφ2 : MemLp (φ : V → ℂ) 2 := φ.memLp 2 two_ne_zero volume
  have hψ2 : MemLp (ψ : V → ℂ) 2 := ψ.memLp 2 two_ne_zero volume
  -- the convolution side
  have hT1 : conv f g x - conv φ ψ x =
      conv ((f : V → ℂ) - (φ : V → ℂ)) g x + conv φ ((g : V → ℂ) - (ψ : V → ℂ)) x := by
    rw [conv_sub_left hf2 hφ2 hg2, conv_sub_right hφ2 hg2 hψ2]
    ring
  have hb1 : ‖conv ((f : V → ℂ) - (φ : V → ℂ)) g x‖ ≤ ‖f - φ.toLp 2 volume‖ * ‖g‖ := by
    have h := norm_conv_le (hf2.sub hφ2) hg2 x
    rwa [eLpNorm_coe_sub_schwartz, eLpNorm_coe, toReal_eNorm, toReal_eNorm] at h
  have hb2 : ‖conv φ ((g : V → ℂ) - (ψ : V → ℂ)) x‖ ≤
      ‖φ.toLp 2 volume‖ * ‖g - ψ.toLp 2 volume‖ := by
    have h := norm_conv_le hφ2 (hg2.sub hψ2) x
    rwa [eLpNorm_coe_sub_schwartz, eLpNorm_schwartz, toReal_eNorm, toReal_eNorm] at h
  -- the Fourier side
  have hint1 := integrable_fourier_schwartz_mul φ ψ
  have hint2 := integrable_ftL2_mul f g
  have hT2 : 𝓕⁻ (fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) x -
      𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x =
      𝓕⁻ ((fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) - fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x :=
    (fourierInv_sub hint1 hint2 x).symm
  have hdiff : ((fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) - fun ξ ↦ ftL2 f ξ * ftL2 g ξ) =
      fun ξ ↦ (𝓕 (φ : V → ℂ) ξ - ftL2 f ξ) * 𝓕 (ψ : V → ℂ) ξ +
        ftL2 f ξ * (𝓕 (ψ : V → ℂ) ξ - ftL2 g ξ) := by
    funext ξ
    simp only [Pi.sub_apply]
    ring
  have hmφ : AEStronglyMeasurable (𝓕 (φ : V → ℂ)) volume :=
    (FourierL2.continuous_fourier_of_integrable φ.integrable).aestronglyMeasurable
  have hmψ : AEStronglyMeasurable (𝓕 (ψ : V → ℂ)) volume :=
    (FourierL2.continuous_fourier_of_integrable ψ.integrable).aestronglyMeasurable
  have hmf : AEStronglyMeasurable (ftL2 f) volume := Lp.aestronglyMeasurable _
  have hmg : AEStronglyMeasurable (ftL2 g) volume := Lp.aestronglyMeasurable _
  have hb3 : ‖𝓕⁻ ((fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) -
      fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖ₑ ≤
      ‖φ.toLp 2 volume - f‖ₑ * ‖ψ.toLp 2 volume‖ₑ + ‖f‖ₑ * ‖ψ.toLp 2 volume - g‖ₑ := by
    refine (enorm_fourierInv_le _ x).trans ?_
    rw [hdiff]
    refine (eLpNorm_add_le le_rfl).trans ?_
    refine add_le_add ((eLpNorm_mul_le_two_two (hmφ.sub hmf) hmψ).trans_eq ?_)
      ((eLpNorm_mul_le_two_two hmf (hmψ.sub hmg)).trans_eq ?_)
    · rw [eLpNorm_fourier_schwartz_sub, eLpNorm_fourier_schwartz]
    · rw [eLpNorm_ftL2, eLpNorm_fourier_schwartz_sub]
  have hb3' : ‖𝓕⁻ ((fun ξ ↦ 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) -
      fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖ ≤
      ‖φ.toLp 2 volume - f‖ * ‖ψ.toLp 2 volume‖ + ‖f‖ * ‖ψ.toLp 2 volume - g‖ := by
    have hT : ‖φ.toLp 2 volume - f‖ₑ * ‖ψ.toLp 2 volume‖ₑ + ‖f‖ₑ * ‖ψ.toLp 2 volume - g‖ₑ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
        ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩
    have h := ENNReal.toReal_mono hT hb3
    rwa [toReal_eNorm, ENNReal.toReal_add (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
      (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_eNorm, toReal_eNorm, toReal_eNorm, toReal_eNorm] at h
  -- combine
  have hφ' : ‖φ.toLp 2 volume - f‖ < ε := by rwa [norm_sub_rev]
  have hψ' : ‖ψ.toLp 2 volume - g‖ < ε := by rwa [norm_sub_rev]
  have hψn : ‖ψ.toLp 2 volume‖ ≤ ‖g‖ + ε := by
    have := norm_sub_norm_le (ψ.toLp 2 volume) g
    linarith
  have hφn : ‖φ.toLp 2 volume‖ ≤ ‖f‖ + ε := by
    have := norm_sub_norm_le (φ.toLp 2 volume) f
    linarith
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hg0 : 0 ≤ ‖g‖ := norm_nonneg _
  calc ‖conv f g x - 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖
      = ‖(conv f g x - conv φ ψ x) +
          (conv φ ψ x - 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x)‖ := by ring_nf
    _ ≤ ‖conv f g x - conv φ ψ x‖ +
          ‖conv φ ψ x - 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖ := norm_add_le _ _
    _ ≤ (‖f - φ.toLp 2 volume‖ * ‖g‖ + ‖φ.toLp 2 volume‖ * ‖g - ψ.toLp 2 volume‖) +
          (‖φ.toLp 2 volume - f‖ * ‖ψ.toLp 2 volume‖ + ‖f‖ * ‖ψ.toLp 2 volume - g‖) := by
        refine add_le_add ?_ ?_
        · rw [hT1]
          exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
        · rw [conv_schwartz_eq, hT2]
          exact hb3'
    _ ≤ (ε * ‖g‖ + (‖f‖ + ε) * ε) + (ε * (‖g‖ + ε) + ‖f‖ * ε) := by
        gcongr
    _ ≤ ε * (2 * ‖f‖ + 2 * ‖g‖ + 2) := by nlinarith

/-- **The `L²` convolution formula**: for `f, g ∈ L²(V)` and every `x`,
`(f ⋆ g)(x) = 𝓕⁻(𝓕₂f · 𝓕₂g)(x)`, where `𝓕₂` is the `L²` Fourier transform and `𝓕⁻` the inverse
Fourier integral of the `L¹` function `𝓕₂f · 𝓕₂g`. -/
theorem conv_eq_fourierInv_mul (f g : Lp ℂ 2 (volume : Measure V)) (x : V) :
    conv f g x = 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set K : ℝ := 2 * ‖f‖ + 2 * ‖g‖ + 2 with hK
  have hKpos : 0 < K := by positivity
  set ε : ℝ := min 1 (δ / K) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hδ hKpos)
  have h := norm_conv_sub_fourierInv_le f g x hεpos (min_le_left _ _)
  calc ‖conv f g x - 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) x‖ ≤ ε * K := h
    _ ≤ (δ / K) * K := by gcongr; exact min_le_right _ _
    _ = 0 + δ := by rw [div_mul_cancel₀ δ hKpos.ne', zero_add]

/-! ### Plancherel in the extended sense for `L¹` functions -/

/-- If `H ∈ L¹` and `𝓕⁻H ∈ L²`, then the `L²` Fourier transform of `𝓕⁻H` is `H` a.e. -/
theorem fourier_toLp_fourierInv_ae_eq {H : V → ℂ} (hH : Integrable H) (hu : MemLp (𝓕⁻ H) 2) :
    ftL2 (hu.toLp (𝓕⁻ H)) =ᵐ[volume] H := by
  set ul : Lp ℂ 2 (volume : Measure V) := hu.toLp (𝓕⁻ H) with hul
  refine PDEResLib.ae_eq_of_integral_schwartz_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hH.locallyIntegrable fun ψ ↦ ?_
  have h1 : ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) ψ =
      ∫ x, ψ x • ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ ψ
  have h2 : ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : 𝓢'(V, ℂ)) = 𝓕 (ul : 𝓢'(V, ℂ)) :=
    (Lp.fourier_toTemperedDistribution_eq ul).symm
  have h3 : (𝓕 (ul : 𝓢'(V, ℂ))) ψ = (ul : 𝓢'(V, ℂ)) (𝓕 ψ) := rfl
  have h4 : (ul : 𝓢'(V, ℂ)) (𝓕 ψ) = ∫ x, (𝓕 ψ : 𝓢(V, ℂ)) x • (ul : V → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  simp only [smul_eq_mul] at h1 h4 ⊢
  have h5 : ∫ x, (𝓕 ψ : 𝓢(V, ℂ)) x * (ul : V → ℂ) x =
      ∫ x, 𝓕 (ψ : V → ℂ) x * 𝓕⁻ H x := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have h6 : ∫ x, 𝓕 (ψ : V → ℂ) x * 𝓕⁻ H x = ∫ x, ψ x * H x := by
    have hint : Integrable (𝓕 (ψ : V → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ : 𝓢(V, ℂ)).integrable
    rw [← FourierL2.integral_fourierInv_mul_eq hint hH]
    congr 1
    funext x
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  change ∫ x, ψ x * ((𝓕 ul : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x = ∫ x, ψ x * H x
  rw [← h1, h2, h3, h4, h5, h6]

/-- **Plancherel in the extended sense**: for `H ∈ L¹(V)`, `‖𝓕⁻ H‖_{L²} = ‖H‖_{L²}` in `ℝ≥0∞`
(both sides may be `∞`). -/
theorem eLpNorm_fourierInv_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕⁻ H) 2 volume = eLpNorm H 2 volume := by
  by_cases hH2 : MemLp H 2
  · set Hl : Lp ℂ 2 (volume : Measure V) := hH2.toLp H with hHl
    have hHli : Integrable (Hl : V → ℂ) := hH.congr hH2.coeFn_toLp.symm
    have h1 := FourierL2.coeFn_fourierInv_ae_eq Hl hHli
    have h2 : 𝓕⁻ (Hl : V → ℂ) = 𝓕⁻ H := by
      funext w
      simp only [Real.fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hH2.coeFn_toLp] with v hv
      rw [hv]
    rw [h2] at h1
    rw [← eLpNorm_congr_ae h1, ← Lp.eNorm_def, enorm_fourierInv_Lp, Lp.eNorm_def,
      eLpNorm_congr_ae hH2.coeFn_toLp]
  · have hHT : eLpNorm H 2 volume = ⊤ := by
      by_contra h
      exact hH2 ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.mpr h))
    rw [hHT]
    by_contra h
    have hu : MemLp (𝓕⁻ H) 2 :=
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.mpr h))
    exact hH2 ((Lp.memLp _).ae_eq (fourier_toLp_fourierInv_ae_eq hH hu))

/-- `‖f ⋆ g‖_{L²} = ‖𝓕₂f · 𝓕₂g‖_{L²}` in the extended sense, for `f, g ∈ L²(V)`. -/
theorem eLpNorm_conv_eq (f g : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (conv f g) 2 volume = eLpNorm (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) 2 volume := by
  have h : conv (f : V → ℂ) g = 𝓕⁻ (fun ξ ↦ ftL2 f ξ * ftL2 g ξ) :=
    funext (conv_eq_fourierInv_mul f g)
  rw [h, eLpNorm_fourierInv_eq_of_integrable (integrable_ftL2_mul f g)]

/-! ### The inequality `‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂` -/

/-- In `ℝ≥0∞`, `1/4 + 1/4 = 1/2`. -/
theorem inv_four_add_inv_four : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- `‖F²‖₂ = ‖F‖₄²`. -/
theorem eLpNorm_mul_self_two {F : V → ℂ} (hF : AEStronglyMeasurable F volume) :
    eLpNorm (fun ξ ↦ F ξ * F ξ) 2 volume = eLpNorm F 4 volume ^ 2 := by
  have h : eLpNorm (fun ξ ↦ F ξ * F ξ) 2 volume =
      eLpNorm (fun ξ ↦ ‖F ξ‖ ^ (2 : ℝ)) 2 volume := by
    refine eLpNorm_congr_norm_ae (hF.fun_mul hF) (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two, sq]
  rw [h, eLpNorm_norm_rpow F hF two_pos, ENNReal.ofReal_ofNat, ENNReal.rpow_two]
  norm_num

/-- Cauchy–Schwarz on the Fourier side: `‖F G‖₂² ≤ ‖F²‖₂ ‖G²‖₂`. -/
theorem eLpNorm_mul_sq_le {F G : V → ℂ} (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun ξ ↦ F ξ * G ξ) 2 volume ^ 2 ≤
      eLpNorm (fun ξ ↦ F ξ * F ξ) 2 volume * eLpNorm (fun ξ ↦ G ξ * G ξ) 2 volume := by
  have h1 : eLpNorm (fun ξ ↦ F ξ * G ξ) 2 volume ≤ eLpNorm F 4 volume * eLpNorm G 4 volume := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hF hG
      (hpqr := ⟨inv_four_add_inv_four⟩)
    have e : (F • G) = fun ξ ↦ F ξ * G ξ := by
      funext ξ
      rfl
    rw [e] at h
    exact h
  rw [eLpNorm_mul_self_two hF, eLpNorm_mul_self_two hG, ← mul_pow]
  exact pow_le_pow_left h1 2

/-- **`‖f ⋆ g‖₂² ≤ ‖f ⋆ f‖₂ ‖g ⋆ g‖₂` for `f, g ∈ L²(V)`**, in the extended sense (`ℝ≥0∞`). -/
theorem eLpNorm_conv_sq_le (f g : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (conv f g) 2 volume ^ 2 ≤
      eLpNorm (conv f f) 2 volume * eLpNorm (conv g g) 2 volume := by
  rw [eLpNorm_conv_eq, eLpNorm_conv_eq, eLpNorm_conv_eq]
  exact eLpNorm_mul_sq_le (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)

end ConvolutionL2

end

import PDEResLib.Toolkit.MeasureTheory.Lp.NormWithoutMeasurability
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResLib.Toolkit.HarmonicAnalysis.Library.FourierTransform

namespace GraduateBatchB46
open _root_.Library

/-! Ported from `PDE.Background.HarmonicAnalysis.ConvolutionL2Fourier` (reference snapshot `PDE/Background/HarmonicAnalysis/ConvolutionL2Fourier.lean`) for batch B46.
Namespace `Schrodinger` is renamed `SchrodingerRef` to avoid clashes with the Library.
Only the declarations in the dependency cone of the B46 contract are kept.
Reuse rationale: reference-encoding infrastructure (`BoundedSymbol` multipliers, the reference
propagator `SchrodingerRef.propagator`, the reference `lpNorm`/`HLS` and radial-profile vocabulary)
on which the B46 contract proofs rest; it is transported to the Library encoding by
`Contrib/B46/Ref/Bridge.lean` and stays in Contrib because it twins Library vocabulary. -/

namespace Library
open _root_.Library

open MeasureTheory FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace Convolution

noncomputable section

namespace ConvolutionL2
open _root_.Library.ConvolutionL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `conv f g` equals `g ⋆[ContinuousLinearMap.mul ℂ ℂ] f`. -/
theorem conv_eq_convolution (f g : V → ℂ) :
    conv f g = g ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
  funext x
  rw [convolution_def]
  unfold conv
  congr 1
  funext y
  rw [ContinuousLinearMap.mul_apply', mul_comm]

/-- If `f` belongs to $L^{p}$, then the map `fun y => f (x - y)` belongs to $L^{p}$. -/
theorem memLp_sub_left {p : ℝ≥0∞} {f : V → ℂ} (hf : MemLp f p) (x : V) :
    MemLp (fun y => f (x - y)) p :=
  hf.comp_measurePreserving (measurePreserving_sub_left x)

/-- If `f` is almost everywhere strongly measurable with respect to `volume`, then the $L^{p}$
seminorm of `fun y => f (x - y)` for `volume` equals the $L^{p}$ seminorm of `f` for `volume`. -/
theorem eLpNorm_sub_left {p : ℝ≥0∞} {f : V → ℂ} (hf : AEStronglyMeasurable f volume) (x : V) :
    eLpNorm (fun y => f (x - y)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_sub_left x)

/-- The map `fun y => f (x - y)` agrees with the map `fun y => f' (x - y)` almost everywhere with
respect to `volume`. -/
theorem ae_eq_sub_left {f f' : V → ℂ} (h : f =ᵐ[volume] f') (x : V) :
    (fun y => f (x - y)) =ᵐ[volume] fun y => f' (x - y) :=
  (measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h

/-- The convolution integrand `y ↦ f(x − y) g(y)` is integrable for `f, g ∈ L²`. -/
theorem integrable_conv_integrand {f g : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : V) :
    Integrable (fun y => f (x - y) * g y) :=
  (memLp_sub_left hf x).integrable_mul hg

/-- **Cauchy–Schwarz**: `|(f ⋆ g)(x)| ≤ ‖f‖₂ ‖g‖₂` (in `ℝ≥0∞`, for any measurable `f, g`). -/
theorem enorm_conv_le {f g : V → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (x : V) :
    ‖conv f g x‖ₑ ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hfx : AEStronglyMeasurable (fun y => f (x - y)) volume :=
    hf.comp_measurePreserving (measurePreserving_sub_left x)
  calc ‖conv f g x‖ₑ ≤ ∫⁻ y, ‖f (x - y) * g y‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ := by simp_rw [enorm_mul]
    _ ≤ (∫⁻ y, ‖f (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V)
          Real.HolderConjugate.two_two hfx.aemeasurable.enorm hg.aemeasurable.enorm
        simpa using h
    _ = eLpNorm f 2 volume * eLpNorm g 2 volume := by
        rw [← eLpNorm_two_eq_of_aestronglyMeasurable hfx,
          ← eLpNorm_two_eq_of_aestronglyMeasurable hg, eLpNorm_sub_left hf x]

/-- Real form of the Cauchy–Schwarz bound for `f, g ∈ L²`. -/
theorem norm_conv_le {f g : V → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (x : V) :
    ‖conv f g x‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h := enorm_conv_le hf.aestronglyMeasurable hg.aestronglyMeasurable x
  have hT : eLpNorm f 2 volume * eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have h2 := ENNReal.toReal_mono hT h
  rw [toReal_enorm, ENNReal.toReal_mul] at h2
  exact h2

/-- Assume `f` belongs to $L^2$, `f'` belongs to $L^2$, and `g` belongs to $L^2$. Then `conv`
preserves subtraction in the first argument. -/
theorem conv_sub_left {f f' g : V → ℂ} (hf : MemLp f 2) (hf' : MemLp f' 2) (hg : MemLp g 2)
    (x : V) : conv (f - f') g x = conv f g x - conv f' g x := by
  unfold conv
  rw [← integral_sub (integrable_conv_integrand hf hg x) (integrable_conv_integrand hf' hg x)]
  congr 1
  funext y
  simp [sub_mul]

/-- Assume `f` belongs to $L^2$, `g` belongs to $L^2$, and `g'` belongs to $L^2$. Then `conv`
preserves subtraction in the second argument. -/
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

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The range of `fun x => ‖φ x‖` is bounded above. -/
theorem bddAbove_range_norm (φ : 𝓢(V, ℂ)) : BddAbove (Set.range fun x => ‖φ x‖) := by
  refine ⟨‖φ.toBoundedContinuousFunction‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := φ.toBoundedContinuousFunction.norm_coe_le_norm x
  simpa using this

/-- For Schwartz `φ, ψ`: `(φ ⋆ ψ)(x) = 𝓕⁻(𝓕φ · 𝓕ψ)(x)`. -/
theorem conv_schwartz_eq (φ ψ : 𝓢(V, ℂ)) (x : V) :
    conv (φ : V → ℂ) ψ x = 𝓕⁻ (fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) x := by
  set c : V → ℂ := (ψ : V → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : V → ℂ) with hc
  have hconv : conv (φ : V → ℂ) ψ = c := conv_eq_convolution _ _
  have hFc : 𝓕 c = fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ := by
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
      exact Eventually.of_forall fun ξ => by
        have := (𝓕 φ : 𝓢(V, ℂ)).toBoundedContinuousFunction.norm_coe_le_norm ξ
        simpa using this
  have hinv := hcont.fourierInv_fourier_eq hint hint'
  rw [hconv, ← hFc, hinv]

/-- The $L^2$ seminorm of `(f : V → ℂ)` for `volume` equals the extended norm of `f`. -/
theorem eLpNorm_coe (f : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (f : V → ℂ) 2 volume = ‖f‖ₑ := (Lp.enorm_def f).symm

/-- The $L^2$ seminorm of `(φ : V → ℂ)` for `volume` equals the extended norm of `φ.toLp 2
volume`. -/
theorem eLpNorm_schwartz (φ : 𝓢(V, ℂ)) : eLpNorm (φ : V → ℂ) 2 volume = ‖φ.toLp 2 volume‖ₑ := by
  rw [Lp.enorm_def]
  exact (eLpNorm_congr_ae (φ.coeFn_toLp 2 volume)).symm

/-- The $L^2$ seminorm of `(f : V → ℂ) - (φ : V → ℂ)` for `volume` equals the extended norm of `f
- φ.toLp 2 volume`. -/
theorem eLpNorm_coe_sub_schwartz (f : Lp ℂ 2 (volume : Measure V)) (φ : 𝓢(V, ℂ)) :
    eLpNorm ((f : V → ℂ) - (φ : V → ℂ)) 2 volume = ‖f - φ.toLp 2 volume‖ₑ := by
  rw [Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f (φ.toLp 2 volume), φ.coeFn_toLp 2 volume] with x h1 h2
  rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

/-- `ftL2 (φ.toLp 2 volume)` agrees with the Fourier transform of `(φ : V → ℂ)` almost everywhere
with respect to `volume`. -/
theorem coeFn_fourier_toLp (φ : 𝓢(V, ℂ)) : ftL2 (φ.toLp 2 volume) =ᵐ[volume] 𝓕 (φ : V → ℂ) := by
  have h1 : (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) = (𝓕 φ : 𝓢(V, ℂ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq φ
  have h2 := (𝓕 φ : 𝓢(V, ℂ)).coeFn_toLp 2 (volume : Measure V)
  rw [SchwartzMap.fourier_coe] at h2
  show ((𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 (φ : V → ℂ)
  rw [h1]
  exact h2

/-- `(𝓕 (a - b) : Lp ℂ 2 (volume : Measure V))` equals `𝓕 a - 𝓕 b`. -/
theorem fourier_sub_Lp (a b : Lp ℂ 2 (volume : Measure V)) :
    (𝓕 (a - b) : Lp ℂ 2 (volume : Measure V)) = 𝓕 a - 𝓕 b :=
  map_sub (Lp.fourierTransformₗᵢ V ℂ) a b

/-- The $L^2$ seminorm of `ftL2 f` for `volume` equals the extended norm of `f`. -/
theorem eLpNorm_ftL2 (f : Lp ℂ 2 (volume : Measure V)) : eLpNorm (ftL2 f) 2 volume = ‖f‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.enorm_def]

/-- The $L^2$ seminorm of `ftL2 a - ftL2 b` for `volume` equals the extended norm of `a - b`. -/
theorem eLpNorm_ftL2_sub (a b : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (ftL2 a - ftL2 b) 2 volume = ‖a - b‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.enorm_def, fourier_sub_Lp]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (𝓕 a : Lp ℂ 2 (volume : Measure V)) (𝓕 b)] with x hx
  rw [hx]

/-- The $L^2$ seminorm of `𝓕 (φ : V → ℂ) - ftL2 f` for `volume` equals the extended norm of
`φ.toLp 2 volume - f`. -/
theorem eLpNorm_fourier_schwartz_sub (φ : 𝓢(V, ℂ)) (f : Lp ℂ 2 (volume : Measure V)) :
    eLpNorm (𝓕 (φ : V → ℂ) - ftL2 f) 2 volume = ‖φ.toLp 2 volume - f‖ₑ := by
  rw [← eLpNorm_ftL2_sub]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_fourier_toLp φ] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- The $L^2$ seminorm of `𝓕 (φ : V → ℂ)` for `volume` equals the extended norm of `φ.toLp 2
volume`. -/
theorem eLpNorm_fourier_schwartz (φ : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 (φ : V → ℂ)) 2 volume = ‖φ.toLp 2 volume‖ₑ := by
  rw [← enorm_fourier_Lp, Lp.enorm_def]
  exact (eLpNorm_congr_ae (coeFn_fourier_toLp φ)).symm

/-- The extended norm of `𝓕⁻ H x` is bounded above by the $L^1$ seminorm of `H` for `volume`. -/
theorem enorm_fourierInv_le (H : V → ℂ) (x : V) : ‖𝓕⁻ H x‖ₑ ≤ PDEResLib.eLpNormWithoutMeasurability H 1 volume := by
  rw [Real.fourierInv_eq, PDEResLib.eLpNormWithoutMeasurability_eq_lintegral one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  congr 1
  funext v
  rw [← ofReal_norm, Circle.norm_smul, ofReal_norm]

/-- If `H` is integrable, then `fun v => 𝐞 (⟪v, x⟫) • H v` is integrable. -/
theorem integrable_fourierInv_integrand {H : V → ℂ} (hH : Integrable H) (x : V) :
    Integrable (fun v => 𝐞 (⟪v, x⟫) • H v) := by
  have := (Real.fourierIntegral_convergent_iff (f := H) (μ := volume) (-x)).mpr hH
  simpa [inner_neg_right] using this

/-- If `H₁` is integrable and `H₂` is integrable, then `𝓕⁻ (H₁ - H₂) x` equals `𝓕⁻ H₁ x - 𝓕⁻ H₂
x`. -/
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
    eLpNorm (fun ξ => F ξ * G ξ) 1 volume ≤ eLpNorm F 2 volume * eLpNorm G 2 volume := by
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hF hG

/-- `fun ξ => ftL2 f ξ * ftL2 g ξ` is integrable. -/
theorem integrable_ftL2_mul (f g : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun ξ => ftL2 f ξ * ftL2 g ξ) :=
  (Lp.memLp (𝓕 f : Lp ℂ 2 (volume : Measure V))).integrable_mul
    (Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure V)))

/-- `fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ` is integrable. -/
theorem integrable_fourier_schwartz_mul (φ ψ : 𝓢(V, ℂ)) :
    Integrable (fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) := by
  have h := ((𝓕 φ : 𝓢(V, ℂ)).memLp 2 volume).integrable_mul ((𝓕 ψ : 𝓢(V, ℂ)).memLp 2 volume)
  simp only [SchwartzMap.fourier_coe] at h
  exact h

/-- The approximation estimate: for `0 < ε ≤ 1`,
`|(f ⋆ g)(x) − 𝓕⁻(𝓕₂f 𝓕₂g)(x)| ≤ ε (2‖f‖ + 2‖g‖ + 2)`. -/
theorem norm_conv_sub_fourierInv_le (f g : Lp ℂ 2 (volume : Measure V)) (x : V) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖conv f g x - 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x‖ ≤ ε * (2 * ‖f‖ + 2 * ‖g‖ + 2) := by
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) f ε hε
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) g ε hε
  rw [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hφ hψ
  have hf2 : MemLp (f : V → ℂ) 2 := Lp.memLp f
  have hg2 : MemLp (g : V → ℂ) 2 := Lp.memLp g
  have hφ2 : MemLp (φ : V → ℂ) 2 := φ.memLp 2 volume
  have hψ2 : MemLp (ψ : V → ℂ) 2 := ψ.memLp 2 volume
  -- the convolution side
  have hT1 : conv f g x - conv φ ψ x =
      conv ((f : V → ℂ) - (φ : V → ℂ)) g x + conv φ ((g : V → ℂ) - (ψ : V → ℂ)) x := by
    rw [conv_sub_left hf2 hφ2 hg2, conv_sub_right hφ2 hg2 hψ2]
    ring
  have hb1 : ‖conv ((f : V → ℂ) - (φ : V → ℂ)) g x‖ ≤ ‖f - φ.toLp 2 volume‖ * ‖g‖ := by
    have h := norm_conv_le (hf2.sub hφ2) hg2 x
    rwa [eLpNorm_coe_sub_schwartz, eLpNorm_coe, toReal_enorm, toReal_enorm] at h
  have hb2 : ‖conv φ ((g : V → ℂ) - (ψ : V → ℂ)) x‖ ≤ ‖φ.toLp 2 volume‖ * ‖g - ψ.toLp 2 volume‖ := by
    have h := norm_conv_le hφ2 (hg2.sub hψ2) x
    rwa [eLpNorm_coe_sub_schwartz, eLpNorm_schwartz, toReal_enorm, toReal_enorm] at h
  -- the Fourier side
  have hint1 := integrable_fourier_schwartz_mul φ ψ
  have hint2 := integrable_ftL2_mul f g
  have hT2 : 𝓕⁻ (fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) x -
      𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x =
      𝓕⁻ ((fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) - fun ξ => ftL2 f ξ * ftL2 g ξ) x :=
    (fourierInv_sub hint1 hint2 x).symm
  have hdiff : ((fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) - fun ξ => ftL2 f ξ * ftL2 g ξ) =
      fun ξ => (𝓕 (φ : V → ℂ) ξ - ftL2 f ξ) * 𝓕 (ψ : V → ℂ) ξ +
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
  have hb3 : ‖𝓕⁻ ((fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) -
      fun ξ => ftL2 f ξ * ftL2 g ξ) x‖ₑ ≤
      ‖φ.toLp 2 volume - f‖ₑ * ‖ψ.toLp 2 volume‖ₑ + ‖f‖ₑ * ‖ψ.toLp 2 volume - g‖ₑ := by
    refine ((enorm_fourierInv_le _ x).trans PDEResLib.eLpNormWithoutMeasurability_le).trans ?_
    rw [hdiff]
    refine (eLpNorm_add_le le_rfl).trans ?_
    refine add_le_add ((eLpNorm_mul_le_two_two (hmφ.sub hmf) hmψ).trans_eq ?_)
      ((eLpNorm_mul_le_two_two hmf (hmψ.sub hmg)).trans_eq ?_)
    · rw [eLpNorm_fourier_schwartz_sub, eLpNorm_fourier_schwartz]
    · rw [eLpNorm_ftL2, eLpNorm_fourier_schwartz_sub]
  have hb3' : ‖𝓕⁻ ((fun ξ => 𝓕 (φ : V → ℂ) ξ * 𝓕 (ψ : V → ℂ) ξ) -
      fun ξ => ftL2 f ξ * ftL2 g ξ) x‖ ≤
      ‖φ.toLp 2 volume - f‖ * ‖ψ.toLp 2 volume‖ + ‖f‖ * ‖ψ.toLp 2 volume - g‖ := by
    have hT : ‖φ.toLp 2 volume - f‖ₑ * ‖ψ.toLp 2 volume‖ₑ + ‖f‖ₑ * ‖ψ.toLp 2 volume - g‖ₑ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top enorm_ne_top enorm_ne_top,
        ENNReal.mul_ne_top enorm_ne_top enorm_ne_top⟩
    have h := ENNReal.toReal_mono hT hb3
    rwa [toReal_enorm, ENNReal.toReal_add (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)
      (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_enorm, toReal_enorm, toReal_enorm, toReal_enorm] at h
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
  calc ‖conv f g x - 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x‖
      = ‖(conv f g x - conv φ ψ x) +
          (conv φ ψ x - 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x)‖ := by ring_nf
    _ ≤ ‖conv f g x - conv φ ψ x‖ +
          ‖conv φ ψ x - 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x‖ := norm_add_le _ _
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
    conv f g x = 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K : ℝ := 2 * ‖f‖ + 2 * ‖g‖ + 2 with hK
  have hKpos : 0 < K := by positivity
  set ε : ℝ := min 1 (δ / K) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hδ hKpos)
  have h := norm_conv_sub_fourierInv_le f g x hεpos (min_le_left _ _)
  calc ‖conv f g x - 𝓕⁻ (fun ξ => ftL2 f ξ * ftL2 g ξ) x‖ ≤ ε * K := h
    _ ≤ (δ / K) * K := by gcongr; exact min_le_right _ _
    _ = 0 + δ := by rw [div_mul_cancel₀ δ hKpos.ne', zero_add]

end ConvolutionL2

end

end Library

end GraduateBatchB46

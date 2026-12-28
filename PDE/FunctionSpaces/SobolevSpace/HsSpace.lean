import PDE.FunctionSpaces.SobolevSpace.FourierSobolevL2
import PDE.FunctionSpaces.SobolevSpace.HsMultiplicationBounded
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Sobolev space `Hˢ(V)`, `s ∈ ℝ`, as a Hilbert space

For a finite-dimensional real inner product space `V` (e.g. `ℝᵈ`) and a real `s`, the Sobolev
space `Hˢ(V)` is realised on the Fourier side as the weighted `L²` space

  `Hs V s = L²(V, ⟨ξ⟩^{2s} dξ)`,  `⟨ξ⟩^{2s} = (1 + |ξ|²)ˢ`  (`HsSpace.hsMeasure`),

so that the norm of `F = 𝓕u` is `‖u‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |𝓕u(ξ)|² dξ)^{1/2}` — the Fourier-side
`Hˢ` norm of `FourierSobolevL2`/`SchwartzHs`. Since `𝓕 : Hˢ → L²(⟨ξ⟩^{2s} dξ)` is the defining
isometry, `Hs V s` *is* the Sobolev space with the Fourier transform built in; for `s < 0` it
contains the (Fourier transforms of) tempered distributions which are not `L²` functions.

`Hs V s` is a Mathlib `Lp` space, hence a complete normed space and a Hilbert space
(`NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`) for free. The weighted measure
`hsMeasure V s` is shown to be locally finite, open-positive, mutually absolutely continuous with
Lebesgue measure and of temperate growth, so Mathlib's `SchwartzMap.toLp` applies.

## Main declarations

* `HsSpace.hsMeasure V s`, `HsSpace.Hs V s`; `HsSpace.enorm_eq`/`HsSpace.norm_eq`: the norm is
  `(∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}`.
* `HsSpace.ofSchwartz s : 𝓢(V, ℂ) →L[ℂ] Hs V s`, `φ ↦ 𝓕φ`; `norm_ofSchwartz`:
  `‖ofSchwartz s φ‖ = ‖φ‖_{Hˢ}` (`SchwartzHs.hsENorm`); `ofSchwartz_injective`.
* **Density**: `HsSpace.denseRange_ofSchwartz`: Schwartz functions are dense in `Hˢ(V)` for every
  real `s`.
* **Identification with `L²` functions for `s ≥ 0`**: `toL2 hs : Hs V s →ₗ[ℂ] L²(V)`
  (`u = 𝓕⁻F`), injective with `‖toL2 hs F‖ ≤ ‖F‖`, `memHs_toL2 : toL2 hs F ∈ Hˢ`
  (`FourierSobolevL2.MemHs`), `hsENorm_toL2 : ‖toL2 hs F‖_{Hˢ} = ‖F‖`; conversely
  `ofMemHs : MemHs s f → Hs V s` with `toL2_ofMemHs`, `ofMemHs_toL2`, `enorm_ofMemHs`; and
  `toL2_ofSchwartz : toL2 hs (ofSchwartz s φ) = φ.toLp 2`.
* `HsSpace.ofIntegrable`: the element of `Hs V s` of an integrable function with finite Fourier-side
  `Hˢ` norm (`HsMultiplication.hsENormSqFn`).
* **Bounded extension principle**: `HsSpace.extend T C hT : Hs V s →L[ℂ] F` for a linear map
  `T : 𝓢(V, ℂ) →ₗ[ℂ] F` into a complete normed space with `‖T φ‖ ≤ C ‖φ‖_{Hˢ}`, with
  `extend_ofSchwartz` (`extend T (𝓕φ) = T φ`), `norm_extend_le` (`‖extend T‖ ≤ C`) and
  `extend_unique`; `HsSpace.existsUnique_extension`. The helper
  `HsSpace.norm_ofSchwartz_le_of_hsENorm_le` converts `ℝ≥0∞` estimates
  `‖ψ‖_{Hʳ} ≤ C ‖φ‖_{Hˢ}` on Schwartz functions into the real hypothesis of `extend`.
-/

open MeasureTheory ENNReal FourierTransform SchwartzMap Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace HsSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The weight `(1 + |ξ|²)ˢ` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_eq_ofReal (s : ℝ) (ξ : V) :
    SchwartzHs.weight s ξ = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
  unfold SchwartzHs.weight
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_toReal (s : ℝ) (ξ : V) : (SchwartzHs.weight s ξ).toReal = (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [weight_eq_ofReal, ENNReal.toReal_ofReal (by positivity)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_ne_zero (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ ≠ 0 := by
  rw [weight_eq_ofReal, Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem weight_lt_top (s : ℝ) (ξ : V) : SchwartzHs.weight s ξ < ⊤ :=
  (HsMultiplication.weight_ne_top s ξ).lt_top

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem one_le_weight {s : ℝ} (hs : 0 ≤ s) (ξ : V) : 1 ≤ SchwartzHs.weight s ξ := by
  have h := HsMultiplication.weight_mono hs ξ
  unfold SchwartzHs.weight at h
  rwa [ENNReal.rpow_zero] at h

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(1 + |ξ|²)ˢ ≤ (1 + |ξ|)^{2 max(s,0)}`. -/
theorem one_add_norm_sq_rpow_le (s : ℝ) (ξ : V) :
    (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖) ^ (2 * max s 0) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, mul_zero, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) hs
  · rw [max_eq_left hs.le]
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg ξ]
    calc (1 + ‖ξ‖ ^ 2) ^ s ≤ ((1 + ‖ξ‖) ^ (2 : ℕ)) ^ s :=
          Real.rpow_le_rpow (by positivity) h1 hs.le
      _ = (1 + ‖ξ‖) ^ (2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num

/-! ### The weighted measure `⟨ξ⟩^{2s} dξ` -/

variable (V) in
/-- The measure `(1 + |ξ|²)ˢ dξ` on `V`. -/
def hsMeasure (s : ℝ) : Measure V := volume.withDensity (SchwartzHs.weight s)

theorem lintegral_hsMeasure (s : ℝ) (g : V → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂hsMeasure V s = ∫⁻ ξ, SchwartzHs.weight s ξ * g ξ := by
  rw [hsMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (FourierSobolevL2.measurable_weight s) (ae_of_all _ fun ξ ↦ weight_lt_top s ξ)]
  rfl

theorem ae_hsMeasure_iff (s : ℝ) {p : V → Prop} :
    (∀ᵐ ξ ∂hsMeasure V s, p ξ) ↔ ∀ᵐ ξ, p ξ := by
  rw [hsMeasure, ae_withDensity_iff (FourierSobolevL2.measurable_weight s)]
  exact ⟨fun h ↦ h.mono fun ξ hξ ↦ hξ (weight_ne_zero s ξ), fun h ↦ h.mono fun ξ hξ _ ↦ hξ⟩

theorem hsMeasure_absolutelyContinuous (s : ℝ) : hsMeasure V s ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_hsMeasure (s : ℝ) : (volume : Measure V) ≪ hsMeasure V s := by
  intro S hS
  rw [← compl_mem_ae_iff] at hS ⊢
  exact (ae_hsMeasure_iff s).mp hS

theorem hsMeasure_eq_withDensity_ofReal (s : ℝ) :
    hsMeasure V s = volume.withDensity fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
  unfold hsMeasure
  congr 1
  funext ξ
  exact weight_eq_ofReal s ξ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_one_add_norm_sq_rpow (s : ℝ) :
    Continuous fun ξ : V ↦ (1 + ‖ξ‖ ^ 2) ^ s :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)

instance instIsLocallyFiniteMeasure (s : ℝ) : IsLocallyFiniteMeasure (hsMeasure V s) := by
  rw [hsMeasure_eq_withDensity_ofReal]
  exact IsLocallyFiniteMeasure.withDensity_ofReal (continuous_one_add_norm_sq_rpow s)

instance instIsOpenPosMeasure (s : ℝ) : (hsMeasure V s).IsOpenPosMeasure :=
  ⟨fun _U hU hne h0 ↦ hU.measure_ne_zero volume hne (absolutelyContinuous_hsMeasure s h0)⟩

/-- The weighted measure has temperate growth: `(1 + |ξ|)^{-n} (1 + |ξ|²)ˢ` is integrable for
`n > 2 max(s,0) + dim V`. -/
instance instHasTemperateGrowth (s : ℝ) : (hsMeasure V s).HasTemperateGrowth := by
  set n : ℕ := ⌈2 * max s 0⌉₊ + Module.finrank ℝ V + 1 with hn
  refine ⟨⟨n, ?_⟩⟩
  rw [hsMeasure, integrable_withDensity_iff (FourierSobolevL2.measurable_weight s)
    (ae_of_all _ fun ξ ↦ weight_lt_top s ξ)]
  simp_rw [weight_toReal]
  have hr : (Module.finrank ℝ V : ℝ) < (n : ℝ) - 2 * max s 0 := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (2 * max s 0)]
  have hint := integrable_one_add_norm (E := V) (μ := volume) hr
  refine hint.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · exact (((continuous_const.add continuous_norm).rpow_const fun ξ ↦
      Or.inl (show (1 : ℝ) + ‖ξ‖ ≠ 0 by positivity)).mul
      (continuous_one_add_norm_sq_rpow s)).aestronglyMeasurable
  · have h0 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ s
        ≤ (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖) ^ (2 * max s 0) :=
          mul_le_mul_of_nonneg_left (one_add_norm_sq_rpow_le s ξ) (by positivity)
      _ = (1 + ‖ξ‖) ^ (-((n : ℝ) - 2 * max s 0)) := by
          rw [← Real.rpow_add h0]
          congr 1
          ring

/-- The `L²(⟨ξ⟩^{2s} dξ)` seminorm of a function is `(∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}`. -/
theorem eLpNorm_two_hsMeasure (s : ℝ) {F : V → ℂ} (hF : AEStronglyMeasurable F (hsMeasure V s)) :
    eLpNorm F 2 (hsMeasure V s) =
      (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_hsMeasure]

/-! ### The space `Hˢ(V)` -/

variable (V) in
/-- The Sobolev space `Hˢ(V)`, realised on the Fourier side as `L²(V, (1 + |ξ|²)ˢ dξ)`: an element
`F` represents the function/distribution `u = 𝓕⁻ F`, and `‖F‖ = (∫ (1 + |ξ|²)ˢ |F|²)^{1/2}` is
the `Hˢ` norm of `u`. -/
abbrev Hs (s : ℝ) := Lp ℂ 2 (hsMeasure V s)

example (s : ℝ) : NormedAddCommGroup (Hs V s) := inferInstance
example (s : ℝ) : InnerProductSpace ℂ (Hs V s) := inferInstance
example (s : ℝ) : CompleteSpace (Hs V s) := inferInstance

/-- `‖F‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}`. -/
theorem enorm_eq {s : ℝ} (F : Hs V s) :
    ‖F‖ₑ = (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Lp.eNorm_def, eLpNorm_two_hsMeasure _ (Lp.aestronglyMeasurable F)]

theorem norm_eq {s : ℝ} (F : Hs V s) :
    ‖F‖ = ((∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal := by
  rw [← toReal_eNorm, enorm_eq]

theorem enorm_sq_eq {s : ℝ} (F : Hs V s) :
    ‖F‖ₑ ^ (2 : ℝ) = ∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ) := by
  rw [enorm_eq, ← ENNReal.rpow_mul]
  norm_num

/-! ### Schwartz functions in `Hˢ` -/

/-- The canonical map `𝓢(V, ℂ) → Hˢ(V)`, `φ ↦ 𝓕φ` (an element of `L²(⟨ξ⟩^{2s} dξ)`). -/
def ofSchwartz (s : ℝ) : 𝓢(V, ℂ) →L[ℂ] Hs V s :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (hsMeasure V s)).comp (fourierTransformCLM ℂ)

theorem ofSchwartz_apply (s : ℝ) (φ : 𝓢(V, ℂ)) :
    ofSchwartz s φ = (fourierTransformCLM ℂ φ).toLp 2 (hsMeasure V s) := rfl

theorem coeFn_ofSchwartz (s : ℝ) (φ : 𝓢(V, ℂ)) :
    (ofSchwartz s φ : V → ℂ) =ᵐ[hsMeasure V s] fourierTransformCLM ℂ φ :=
  SchwartzMap.coeFn_toLp _ two_ne_zero _

/-- `‖𝓕φ‖_{Hˢ} = ‖φ‖_{Hˢ}` (the Schwartz `Hˢ` norm `SchwartzHs.hsENorm`). -/
theorem enorm_ofSchwartz (s : ℝ) (φ : 𝓢(V, ℂ)) :
    ‖ofSchwartz s φ‖ₑ = SchwartzHs.hsENorm s φ := by
  rw [ofSchwartz_apply, Lp.eNorm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ two_ne_zero _),
    eLpNorm_two_hsMeasure _ (SchwartzMap.continuous _).aestronglyMeasurable]
  rfl

theorem norm_ofSchwartz (s : ℝ) (φ : 𝓢(V, ℂ)) :
    ‖ofSchwartz s φ‖ = (SchwartzHs.hsENorm s φ).toReal := by
  rw [← toReal_eNorm, enorm_ofSchwartz]

theorem hsENorm_ne_top (s : ℝ) (φ : 𝓢(V, ℂ)) : SchwartzHs.hsENorm s φ ≠ ⊤ := by
  rw [← enorm_ofSchwartz]
  exact eNorm_ne_top

theorem fourierTransformCLM_injective :
    Function.Injective (fourierTransformCLM ℂ : 𝓢(V, ℂ) → 𝓢(V, ℂ)) := by
  intro f g h
  have h1 : 𝓕⁻ (fourierTransformCLM ℂ f) = 𝓕⁻ (fourierTransformCLM ℂ g) := by rw [h]
  rwa [fourierTransformCLM_apply, fourierTransformCLM_apply, FourierPair.fourierInv_fourier_eq,
    FourierPair.fourierInv_fourier_eq] at h1

theorem fourierTransformCLM_surjective :
    Function.Surjective (fourierTransformCLM ℂ : 𝓢(V, ℂ) → 𝓢(V, ℂ)) := fun g ↦
  ⟨𝓕⁻ g, by rw [fourierTransformCLM_apply, FourierInvPair.fourier_fourierInv_eq]⟩

theorem ofSchwartz_injective (s : ℝ) : Function.Injective (ofSchwartz (V := V) s) :=
  (SchwartzMap.injective_toLp two_ne_zero (hsMeasure V s)).comp fourierTransformCLM_injective

/-- **Density of Schwartz functions in `Hˢ(V)`**, for every real `s`. -/
theorem denseRange_ofSchwartz (s : ℝ) : DenseRange (ofSchwartz (V := V) s) := by
  have h1 : DenseRange (fun φ : 𝓢(V, ℂ) ↦ φ.toLp 2 (hsMeasure V s)) :=
    SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := hsMeasure V s) ENNReal.ofNat_ne_top
  have h2 : (ofSchwartz (V := V) s : 𝓢(V, ℂ) → Hs V s) =
      (fun φ : 𝓢(V, ℂ) ↦ φ.toLp 2 (hsMeasure V s)) ∘ (fourierTransformCLM ℂ) := rfl
  unfold DenseRange
  rw [h2, fourierTransformCLM_surjective.range_comp]
  exact h1

/-! ### `Hˢ(V) ⊂ L²(V)` for `s ≥ 0` -/

section Nonneg

variable {s : ℝ}

theorem volume_le_hsMeasure (hs : 0 ≤ s) : (volume : Measure V) ≤ hsMeasure V s := by
  have h : (volume : Measure V) = volume.withDensity 1 := withDensity_one.symm
  rw [h, hsMeasure]
  exact withDensity_mono (ae_of_all _ fun ξ ↦ one_le_weight hs ξ)

theorem memLp_volume (hs : 0 ≤ s) (F : Hs V s) : MemLp (F : V → ℂ) 2 volume :=
  (Lp.memLp F).mono_measure (volume_le_hsMeasure hs)

/-- The Fourier side `F ∈ L²(⟨ξ⟩^{2s} dξ) ⊂ L²(V)` of `F ∈ Hˢ`, `s ≥ 0`. -/
def toL2Fourier (hs : 0 ≤ s) (F : Hs V s) : Lp ℂ 2 (volume : Measure V) :=
  (memLp_volume hs F).toLp

theorem coeFn_toL2Fourier (hs : 0 ≤ s) (F : Hs V s) :
    (toL2Fourier hs F : V → ℂ) =ᵐ[volume] F :=
  MemLp.coeFn_toLp _

theorem toL2Fourier_add (hs : 0 ≤ s) (F G : Hs V s) :
    toL2Fourier hs (F + G) = toL2Fourier hs F + toL2Fourier hs G := by
  unfold toL2Fourier
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ ((absolutelyContinuous_hsMeasure s).ae_eq (Lp.coeFn_add F G))

theorem toL2Fourier_smul (hs : 0 ≤ s) (c : ℂ) (F : Hs V s) :
    toL2Fourier hs (c • F) = c • toL2Fourier hs F := by
  unfold toL2Fourier
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ ((absolutelyContinuous_hsMeasure s).ae_eq (Lp.coeFn_smul c F))

variable (V) in
/-- `u = 𝓕⁻F`: the `L²(V)` function represented by `F ∈ Hˢ(V)`, `s ≥ 0` (linear in `F`). -/
def toL2 (hs : 0 ≤ s) : Hs V s →ₗ[ℂ] Lp ℂ 2 (volume : Measure V) where
  toFun F := 𝓕⁻ (toL2Fourier hs F)
  map_add' F G := by rw [toL2Fourier_add, FourierInvAdd.fourierInv_add]
  map_smul' c F := by
    simp only [toL2Fourier_smul, FourierInvSMul.fourierInv_smul, RingHom.id_apply]

theorem toL2_apply (hs : 0 ≤ s) (F : Hs V s) : toL2 V hs F = 𝓕⁻ (toL2Fourier hs F) := rfl

theorem fourier_toL2 (hs : 0 ≤ s) (F : Hs V s) : 𝓕 (toL2 V hs F) = toL2Fourier hs F := by
  rw [toL2_apply]
  exact FourierInvPair.fourier_fourierInv_eq _

theorem fourierFn_toL2 (hs : 0 ≤ s) (F : Hs V s) :
    FourierSobolevL2.fourierFn (toL2 V hs F) =ᵐ[volume] F := by
  show ((𝓕 (toL2 V hs F) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] F
  rw [fourier_toL2]
  exact coeFn_toL2Fourier hs F

/-- `‖𝓕⁻F‖²_{Hˢ} = ‖F‖²`. -/
theorem hsENormSq_toL2 (hs : 0 ≤ s) (F : Hs V s) :
    FourierSobolevL2.hsENormSq s (toL2 V hs F) = ‖F‖ₑ ^ (2 : ℝ) := by
  rw [enorm_sq_eq]
  unfold FourierSobolevL2.hsENormSq
  refine lintegral_congr_ae ?_
  filter_upwards [fourierFn_toL2 hs F] with ξ hξ
  rw [hξ]

/-- `𝓕⁻F ∈ Hˢ` in the sense of `FourierSobolevL2.MemHs`. -/
theorem memHs_toL2 (hs : 0 ≤ s) (F : Hs V s) : FourierSobolevL2.MemHs s (toL2 V hs F) := by
  rw [FourierSobolevL2.MemHs, hsENormSq_toL2]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top

/-- `‖𝓕⁻F‖_{Hˢ} = ‖F‖`. -/
theorem hsENorm_toL2 (hs : 0 ≤ s) (F : Hs V s) :
    FourierSobolevL2.hsENorm s (toL2 V hs F) = ‖F‖ₑ := by
  rw [FourierSobolevL2.hsENorm, hsENormSq_toL2, ← ENNReal.rpow_mul]
  norm_num

/-- `‖u‖_{L²} ≤ ‖u‖_{Hˢ}` for `s ≥ 0`. -/
theorem norm_toL2_le (hs : 0 ≤ s) (F : Hs V s) : ‖toL2 V hs F‖ ≤ ‖F‖ := by
  rw [toL2_apply]
  have h1 : ‖𝓕⁻ (toL2Fourier hs F)‖ = ‖toL2Fourier hs F‖ :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
  rw [h1, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_toL2Fourier hs F)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
    (eLpNorm_mono_measure _ (volume_le_hsMeasure hs))

theorem toL2_injective (hs : 0 ≤ s) : Function.Injective (toL2 V hs) := by
  intro F G h
  rw [toL2_apply, toL2_apply] at h
  have h1 : toL2Fourier hs F = toL2Fourier hs G :=
    (Lp.fourierTransformₗᵢ V ℂ).symm.injective h
  have e1 := coeFn_toL2Fourier hs F
  have e2 := coeFn_toL2Fourier hs G
  rw [h1] at e1
  exact Lp.ext ((hsMeasure_absolutelyContinuous s).ae_eq (e1.symm.trans e2))

theorem memLp_fourierFn {f : Lp ℂ 2 (volume : Measure V)} (hf : FourierSobolevL2.MemHs s f) :
    MemLp (FourierSobolevL2.fourierFn f) 2 (hsMeasure V s) := by
  refine ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_)
  rw [eLpNorm_two_hsMeasure _ ((Lp.aestronglyMeasurable _).mono_ac
    (hsMeasure_absolutelyContinuous s))]
  exact FourierSobolevL2.hsENorm_lt_top hf

/-- The element of `Hˢ(V)` (namely `𝓕f`) of an `L²` function `f` with finite `Hˢ` norm. -/
def ofMemHs {f : Lp ℂ 2 (volume : Measure V)} (hf : FourierSobolevL2.MemHs s f) : Hs V s :=
  (memLp_fourierFn hf).toLp

theorem coeFn_ofMemHs {f : Lp ℂ 2 (volume : Measure V)} (hf : FourierSobolevL2.MemHs s f) :
    (ofMemHs hf : V → ℂ) =ᵐ[hsMeasure V s] FourierSobolevL2.fourierFn f :=
  MemLp.coeFn_toLp _

/-- `‖ofMemHs hf‖ = ‖f‖_{Hˢ}`. -/
theorem enorm_ofMemHs {f : Lp ℂ 2 (volume : Measure V)} (hf : FourierSobolevL2.MemHs s f) :
    ‖ofMemHs hf‖ₑ = FourierSobolevL2.hsENorm s f := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_ofMemHs hf),
    eLpNorm_two_hsMeasure _ (memLp_fourierFn hf).aestronglyMeasurable]
  rfl

theorem toL2_ofMemHs (hs : 0 ≤ s) {f : Lp ℂ 2 (volume : Measure V)}
    (hf : FourierSobolevL2.MemHs s f) : toL2 V hs (ofMemHs hf) = f := by
  rw [toL2_apply]
  have h : toL2Fourier hs (ofMemHs hf) = 𝓕 f := by
    unfold toL2Fourier
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    exact (absolutelyContinuous_hsMeasure s).ae_eq (coeFn_ofMemHs hf)
  rw [h]
  exact FourierPair.fourierInv_fourier_eq f

theorem ofMemHs_toL2 (hs : 0 ≤ s) (F : Hs V s) : ofMemHs (memHs_toL2 hs F) = F := by
  refine Lp.ext ((coeFn_ofMemHs _).trans ?_)
  exact (hsMeasure_absolutelyContinuous s).ae_eq (fourierFn_toL2 hs F)

/-- On Schwartz functions, `toL2` inverts `ofSchwartz`: the `L²` function represented by `𝓕φ`
is `φ`. -/
theorem toL2_ofSchwartz (hs : 0 ≤ s) (φ : 𝓢(V, ℂ)) : toL2 V hs (ofSchwartz s φ) = φ.toLp 2 := by
  rw [toL2_apply]
  have h : toL2Fourier hs (ofSchwartz s φ) = (fourierTransformCLM ℂ φ).toLp 2 := by
    unfold toL2Fourier
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    refine ((absolutelyContinuous_hsMeasure s).ae_eq (coeFn_ofSchwartz s φ)).trans ?_
    exact (SchwartzMap.coeFn_toLp _ two_ne_zero _).symm
  rw [h, fourierTransformCLM_apply, ← SchwartzMap.toLp_fourier_eq,
    FourierPair.fourierInv_fourier_eq]

end Nonneg

/-! ### Integrable functions with finite `Hˢ` norm -/

section Integrable

variable {s : ℝ}

theorem memLp_fourier_of_integrable {g : V → ℂ} (hg : Integrable g)
    (h : HsMultiplication.hsENormSqFn s g < ⊤) : MemLp (𝓕 g) 2 (hsMeasure V s) := by
  refine ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_)
  have hcont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ V) continuous_inner hg
  rw [eLpNorm_two_hsMeasure _ hcont.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne

/-- The element `𝓕g ∈ Hˢ(V)` of an integrable function `g` with finite Fourier-side `Hˢ` norm
(`HsMultiplication.hsENormSqFn`). -/
def ofIntegrable {g : V → ℂ} (hg : Integrable g) (h : HsMultiplication.hsENormSqFn s g < ⊤) :
    Hs V s :=
  (memLp_fourier_of_integrable hg h).toLp

theorem coeFn_ofIntegrable {g : V → ℂ} (hg : Integrable g)
    (h : HsMultiplication.hsENormSqFn s g < ⊤) :
    (ofIntegrable hg h : V → ℂ) =ᵐ[hsMeasure V s] 𝓕 g :=
  MemLp.coeFn_toLp _

theorem enorm_ofIntegrable {g : V → ℂ} (hg : Integrable g)
    (h : HsMultiplication.hsENormSqFn s g < ⊤) :
    ‖ofIntegrable hg h‖ₑ = HsMultiplication.hsENormFn s g := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_ofIntegrable hg h),
    eLpNorm_two_hsMeasure _ (memLp_fourier_of_integrable hg h).aestronglyMeasurable]
  rfl

theorem norm_ofIntegrable {g : V → ℂ} (hg : Integrable g)
    (h : HsMultiplication.hsENormSqFn s g < ⊤) :
    ‖ofIntegrable hg h‖ = (HsMultiplication.hsENormFn s g).toReal := by
  rw [← toReal_eNorm, enorm_ofIntegrable]

theorem ofIntegrable_schwartz (φ : 𝓢(V, ℂ)) (h : HsMultiplication.hsENormSqFn s (φ : V → ℂ) < ⊤) :
    ofIntegrable φ.integrable h = ofSchwartz s φ := by
  have h1 : 𝓕 (φ : V → ℂ) =ᵐ[hsMeasure V s] (fourierTransformCLM ℂ φ : V → ℂ) :=
    Filter.Eventually.of_forall fun ξ ↦ rfl
  exact Lp.ext ((coeFn_ofIntegrable _ h).trans (h1.trans (coeFn_ofSchwartz s φ).symm))

theorem fourier_add_of_integrable {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) :
    𝓕 (g₁ + g₂) = 𝓕 g₁ + 𝓕 g₂ := by
  funext ξ
  rw [FourierL2.fourier_eq_vectorFourier, VectorFourier.fourierIntegral_add
    Real.continuous_fourierChar (L := innerₗ V) continuous_inner hg₁ hg₂]
  rfl

theorem fourier_smul (c : ℂ) (g : V → ℂ) : 𝓕 (c • g) = c • 𝓕 g := by
  funext ξ
  rw [FourierL2.fourier_eq_vectorFourier, VectorFourier.fourierIntegral_const_smul]
  rfl

theorem ofIntegrable_add {g₁ g₂ : V → ℂ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (h₁ : HsMultiplication.hsENormSqFn s g₁ < ⊤) (h₂ : HsMultiplication.hsENormSqFn s g₂ < ⊤)
    (h₁₂ : HsMultiplication.hsENormSqFn s (g₁ + g₂) < ⊤) :
    ofIntegrable (hg₁.add hg₂) h₁₂ = ofIntegrable hg₁ h₁ + ofIntegrable hg₂ h₂ := by
  refine Lp.ext ((coeFn_ofIntegrable _ h₁₂).trans ?_)
  have e := Lp.coeFn_add (ofIntegrable hg₁ h₁) (ofIntegrable hg₂ h₂)
  filter_upwards [e, coeFn_ofIntegrable hg₁ h₁, coeFn_ofIntegrable hg₂ h₂] with ξ e h1 h2
  rw [e, Pi.add_apply, h1, h2, fourier_add_of_integrable hg₁ hg₂, Pi.add_apply]

theorem ofIntegrable_smul (c : ℂ) {g : V → ℂ} (hg : Integrable g)
    (h : HsMultiplication.hsENormSqFn s g < ⊤)
    (hc : HsMultiplication.hsENormSqFn s (c • g) < ⊤) :
    ofIntegrable (hg.smul c) hc = c • ofIntegrable hg h := by
  refine Lp.ext ((coeFn_ofIntegrable _ hc).trans ?_)
  have e := Lp.coeFn_smul c (ofIntegrable hg h)
  filter_upwards [e, coeFn_ofIntegrable hg h] with ξ e h1
  rw [e, Pi.smul_apply, h1, fourier_smul, Pi.smul_apply]

end Integrable

/-! ### The bounded extension principle -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {s : ℝ}

variable (V) in
/-- The (dense) subspace `𝓕(𝓢(V, ℂ)) ⊂ Hˢ(V)`. -/
def schwartzRange (s : ℝ) : Submodule ℂ (Hs V s) :=
  LinearMap.range (ofSchwartz (V := V) s : 𝓢(V, ℂ) →ₗ[ℂ] Hs V s)

variable (V) in
/-- `𝓢(V, ℂ) ≃ 𝓕(𝓢(V, ℂ))`. -/
def schwartzEquiv (s : ℝ) : 𝓢(V, ℂ) ≃ₗ[ℂ] schwartzRange V s :=
  LinearEquiv.ofInjective (ofSchwartz (V := V) s : 𝓢(V, ℂ) →ₗ[ℂ] Hs V s) (ofSchwartz_injective s)

theorem coe_schwartzEquiv (φ : 𝓢(V, ℂ)) : (schwartzEquiv V s φ : Hs V s) = ofSchwartz s φ := rfl

theorem dense_schwartzRange (s : ℝ) : Dense (schwartzRange V s : Set (Hs V s)) := by
  have h := denseRange_ofSchwartz (V := V) s
  rw [schwartzRange, LinearMap.coe_range]
  exact h

theorem denseRange_subtypeL (s : ℝ) : DenseRange (schwartzRange V s).subtypeL :=
  (dense_schwartzRange s).denseRange_subtypeVal

theorem isUniformInducing_subtypeL (s : ℝ) : IsUniformInducing (schwartzRange V s).subtypeL :=
  isUniformEmbedding_subtypeVal.isUniformInducing

/-- A linear map `T : 𝓢(V, ℂ) → F` with `‖T φ‖ ≤ C ‖φ‖_{Hˢ}`, transported to the subspace
`𝓕(𝓢) ⊂ Hˢ(V)` as a continuous linear map. -/
def restrictCLM (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) :
    schwartzRange V s →L[ℂ] F :=
  (T ∘ₗ (schwartzEquiv V s).symm.toLinearMap).mkContinuous C fun x ↦ by
    obtain ⟨φ, rfl⟩ := (schwartzEquiv V s).surjective x
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      ← Submodule.norm_coe, coe_schwartzEquiv]
    exact hT φ

omit [CompleteSpace F] in
theorem restrictCLM_apply (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) (φ : 𝓢(V, ℂ)) :
    restrictCLM T C hT (schwartzEquiv V s φ) = T φ := by
  rw [restrictCLM, LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

omit [CompleteSpace F] in
theorem norm_restrictCLM_le (T : 𝓢(V, ℂ) →ₗ[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) : ‖restrictCLM T C hT‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- **Bounded extension principle.** A linear map `T : 𝓢(V, ℂ) → F` into a complete normed space
with `‖T φ‖ ≤ C ‖φ‖_{Hˢ}` extends to a bounded linear operator `Hˢ(V) → F`. -/
def extend (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) :
    Hs V s →L[ℂ] F :=
  (restrictCLM T C hT).extend (schwartzRange V s).subtypeL

/-- The extension agrees with `T` on Schwartz functions. -/
theorem extend_ofSchwartz (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) (φ : 𝓢(V, ℂ)) :
    extend T C hT (ofSchwartz s φ) = T φ := by
  have h := ContinuousLinearMap.extend_eq (restrictCLM T C hT) (denseRange_subtypeL s)
    (isUniformInducing_subtypeL s) (schwartzEquiv V s φ)
  rw [restrictCLM_apply] at h
  exact h

/-- `‖extend T‖ ≤ C`. -/
theorem norm_extend_le (T : 𝓢(V, ℂ) →ₗ[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) : ‖extend T C hT‖ ≤ C := by
  have h1 := ContinuousLinearMap.opNorm_extend_le (restrictCLM T C hT) (N := 1)
    (denseRange_subtypeL s) (fun x ↦ by rw [NNReal.coe_one, one_mul]; exact le_rfl)
  calc ‖extend T C hT‖ ≤ ((1 : NNReal) : ℝ) * ‖restrictCLM T C hT‖ := h1
    _ ≤ C := by rw [NNReal.coe_one, one_mul]; exact norm_restrictCLM_le T hC hT

theorem norm_extend_apply_le (T : 𝓢(V, ℂ) →ₗ[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) (u : Hs V s) : ‖extend T C hT u‖ ≤ C * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_extend_le T hC hT) (norm_nonneg _))

/-- Uniqueness: any bounded operator agreeing with `T` on Schwartz functions is the extension. -/
theorem extend_unique (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ) (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖)
    (g : Hs V s →L[ℂ] F) (hg : ∀ φ, g (ofSchwartz s φ) = T φ) : g = extend T C hT := by
  refine ContinuousLinearMap.ext_on (s := Set.range (ofSchwartz (V := V) s)) ?_ ?_
  · exact (denseRange_ofSchwartz s).mono Submodule.subset_span
  · rintro _ ⟨φ, rfl⟩
    rw [hg, extend_ofSchwartz]

/-- **Bounded extension principle, existence-and-uniqueness form.** -/
theorem existsUnique_extension (T : 𝓢(V, ℂ) →ₗ[ℂ] F) (C : ℝ)
    (hT : ∀ φ, ‖T φ‖ ≤ C * ‖ofSchwartz s φ‖) :
    ∃! T' : Hs V s →L[ℂ] F, ∀ φ, T' (ofSchwartz s φ) = T φ :=
  ⟨extend T C hT, extend_ofSchwartz T C hT, fun g hg ↦ extend_unique T C hT g hg⟩

/-- Converting an `ℝ≥0∞` estimate `‖ψ‖_{Hʳ} ≤ C ‖φ‖_{Hˢ}` between Schwartz functions (on possibly
different spaces) into the real estimate on `Hˢ` norms needed by `extend`. -/
theorem norm_ofSchwartz_le_of_hsENorm_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {r : ℝ} (ψ : 𝓢(W, ℂ)) (φ : 𝓢(V, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (h : SchwartzHs.hsENorm r ψ ≤ ENNReal.ofReal C * SchwartzHs.hsENorm s φ) :
    ‖ofSchwartz r ψ‖ ≤ C * ‖ofSchwartz s φ‖ := by
  rw [norm_ofSchwartz, norm_ofSchwartz]
  have hfin : ENNReal.ofReal C * SchwartzHs.hsENorm s φ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hsENorm_ne_top s φ)
  calc (SchwartzHs.hsENorm r ψ).toReal ≤ (ENNReal.ofReal C * SchwartzHs.hsENorm s φ).toReal :=
        ENNReal.toReal_mono hfin h
    _ = C * (SchwartzHs.hsENorm s φ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

end Extension

end HsSpace

end

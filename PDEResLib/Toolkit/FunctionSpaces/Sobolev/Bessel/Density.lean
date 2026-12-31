import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion

/-!
# Density of Schwartz functions in `H^{s,p}` and the bounded extension principle

Schwartz functions lie in every Bessel potential space `H^{s,p}(E; F)`
(`PDEResLib.BesselPotentialSpace.ofSchwartz`, from Mathlib's `SchwartzMap.memSobolev`). This file
shows that they are dense for `p ≠ ∞`, and derives the bounded extension principle.

## Main definitions

* `BesselPotentialSpace.ofSchwartzCLM E F s p : 𝓢(E, F) →L[ℂ] H^{s,p}(E; F)`: the embedding of the
  Schwartz space, `ofSchwartzCLM E F s p f = ofSchwartz f`.
* `BesselPotentialSpace.extendOfSchwartz s p T : H^{s,p}(E; F) →L[ℂ] G`: the extension of a linear
  map `T : 𝓢(E, F) → G` into a Banach space `G` bounded by the `H^{s,p}` norm.

## Main results

* `BesselPotentialSpace.besselLp_ofSchwartz`: `J^s f` is the Schwartz function
  `SchwartzMap.fourierMultiplierCLM F ⟨ξ⟩^s f`.
* `BesselPotentialSpace.denseRange_ofSchwartz`: **Schwartz functions are dense in `H^{s,p}`** for
  every real `s` and `1 ≤ p < ∞`; `BesselPotentialSpace.ofSchwartz_injective`.
* `BesselPotentialSpace.ext_ofSchwartz`: continuous linear maps on `H^{s,p}` agreeing on Schwartz
  functions are equal.
* **Bounded extension principle**: `extendOfSchwartz_ofSchwartz`, `norm_extendOfSchwartz_le`,
  `extendOfSchwartz_unique`, `existsUnique_extension_ofSchwartz`.
* For `p = 2` and a complex Hilbert space `F`: `BesselPotentialSpace.fourierRep_ofSchwartz`
  (the Fourier transform of `f ∈ 𝓢` in `L²((1 + ‖ξ‖²)^s dξ)` is `𝓕f`) and
  `BesselPotentialSpace.enorm_sq_ofSchwartz`: `‖f‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ`.
* The measure `hsMeasure E s = (1 + ‖ξ‖²)^s dξ` is locally finite, positive on open sets and of
  temperate growth (`PDEResLib.hsMeasure.instIsLocallyFiniteMeasure`, ..., in
  `Sobolev/Bessel/Fourier.lean`), so Schwartz functions are dense in
  `L²((1 + ‖ξ‖²)^s dξ)` (`PDEResLib.denseRange_toLp_hsMeasure`).

## Implementation notes

`H^{s,p} ≃ Lᵖ` by `u ↦ J^s u` (`besselLpₗᵢ`), and `J^s` restricts to a bijection of the Schwartz
space with inverse `J^{-s}`. Hence the density of `𝓢` in `H^{s,p}` is the density of `𝓢` in `Lᵖ`
(`SchwartzMap.denseRange_toLpCLM`). The extension principle is Mathlib's
`LinearMap.extendOfNorm`.
-/

open MeasureTheory TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The measure `(1 + ‖ξ‖²)^s dξ` -/

section HsMeasure

/-- Schwartz functions are dense in `Lᵖ((1 + ‖ξ‖²)^s dξ)`, `p ≠ ∞`. -/
theorem denseRange_toLp_hsMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange fun f : 𝓢(E, F) ↦ f.toLp p (hsMeasure E s) :=
  SchwartzMap.denseRange_toLpCLM (μ := hsMeasure E s) hp

end HsMeasure

namespace BesselPotentialSpace

/-! ### Schwartz functions in `H^{s,p}` -/

section Schwartz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `J^s f` for a Schwartz function `f`: the Schwartz function
`𝓕⁻ ((1 + ‖ξ‖²)^{s/2} 𝓕f)`. -/
theorem besselLp_ofSchwartz (f : 𝓢(E, F)) :
    besselLp (ofSchwartz f : BesselPotentialSpace E F s p) =
      (SchwartzMap.fourierMultiplierCLM F
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp p := by
  rw [besselLp_eq_iff, toDistribution_ofSchwartz, Lp.toTemperedDistribution_toLp_eq,
    besselPotential, fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]

/-- `J^s J^{-s} = id` on the Schwartz space. -/
theorem fourierMultiplierCLM_bessel_neg (s : ℝ) (f : 𝓢(E, F)) :
    SchwartzMap.fourierMultiplierCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (SchwartzMap.fourierMultiplierCLM F
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) f) = f := by
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  have h : ((fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
    funext ξ
    rw [Pi.mul_apply, ← Complex.ofReal_mul, one_add_norm_sq_rpow_mul_rpow,
      show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [h, SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply]

/-- The element `J^{-s} f` of `H^{s,p}` of a Schwartz function `f ∈ Lᵖ` is a Schwartz function. -/
theorem ofLp_toLp_eq_ofSchwartz (f : 𝓢(E, F)) :
    (ofLp (f.toLp p) : BesselPotentialSpace E F s p) =
      ofSchwartz (SchwartzMap.fourierMultiplierCLM F
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) f) := by
  refine besselLp_injective ?_
  rw [besselLp_ofLp, besselLp_ofSchwartz, fourierMultiplierCLM_bessel_neg]

variable (E F s p) in
/-- The embedding `𝓢(E, F) → H^{s,p}(E; F)` as a continuous linear map:
`f ↦ J^{-s} (J^s f)`, with `J^s` continuous on `𝓢` and `𝓢 ⊂ Lᵖ` continuously. -/
def ofSchwartzCLM : 𝓢(E, F) →L[ℂ] BesselPotentialSpace E F s p :=
  (besselLpₗᵢ E F s p).symm.toLinearIsometry.toContinuousLinearMap ∘L
    SchwartzMap.toLpCLM ℂ F p volume ∘L
      SchwartzMap.fourierMultiplierCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))

/-- `ofSchwartzCLM E F s p f` equals `ofSchwartz f`. -/
@[simp]
theorem ofSchwartzCLM_apply (f : 𝓢(E, F)) : ofSchwartzCLM E F s p f = ofSchwartz f := by
  refine besselLp_injective ?_
  rw [besselLp_ofSchwartz]
  exact besselLp_ofLp _

/-- The underlying function of `ofSchwartzCLM E F s p` equals `(ofSchwartz : 𝓢(E, F) →
BesselPotentialSpace E F s p)`. -/
theorem coe_ofSchwartzCLM :
    ⇑(ofSchwartzCLM E F s p) = (ofSchwartz : 𝓢(E, F) → BesselPotentialSpace E F s p) :=
  funext ofSchwartzCLM_apply

/-- The embedding of Schwartz functions into the Bessel potential space is continuous. -/
theorem continuous_ofSchwartz :
    Continuous (ofSchwartz : 𝓢(E, F) → BesselPotentialSpace E F s p) :=
  coe_ofSchwartzCLM (E := E) (F := F) (s := s) (p := p) ▸ (ofSchwartzCLM E F s p).continuous

/-- `ofSchwartz` is injective. -/
theorem ofSchwartz_injective :
    Function.Injective (ofSchwartz : 𝓢(E, F) → BesselPotentialSpace E F s p) := fun f g h ↦ by
  have h' := congrArg toDistribution h
  rw [toDistribution_ofSchwartz, toDistribution_ofSchwartz,
    ← Lp.toTemperedDistribution_toLp_eq (p := 1) (μ := volume),
    ← Lp.toTemperedDistribution_toLp_eq (p := 1) (μ := volume)] at h'
  exact SchwartzMap.injective_toLp one_ne_zero volume (injective_lp_toTemperedDistribution h')

/-- **Density of Schwartz functions in `H^{s,p}`** for every real `s` and `1 ≤ p < ∞`. -/
theorem denseRange_ofSchwartz (hp : p ≠ ⊤) :
    DenseRange (ofSchwartz : 𝓢(E, F) → BesselPotentialSpace E F s p) := by
  have h1 : DenseRange fun f : 𝓢(E, F) ↦ (ofLp (f.toLp p) : BesselPotentialSpace E F s p) := by
    have h := (besselLpₗᵢ E F s p).symm.surjective.denseRange.comp
      (SchwartzMap.denseRange_toLpCLM (F := F) (μ := volume) hp)
      (besselLpₗᵢ E F s p).symm.continuous
    simpa only [Function.comp_def, SchwartzMap.toLpCLM_apply, besselLpₗᵢ_symm_apply] using h
  refine h1.mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨_, (ofLp_toLp_eq_ofSchwartz f).symm⟩

/-- If `p ≠ ⊤`, then `ofSchwartzCLM E F s p` has dense range. -/
theorem denseRange_ofSchwartzCLM (hp : p ≠ ⊤) : DenseRange (ofSchwartzCLM E F s p) := by
  rw [coe_ofSchwartzCLM]
  exact denseRange_ofSchwartz hp

/-- Two continuous linear maps on `H^{s,p}`, `p ≠ ∞`, which agree on Schwartz functions are
equal. -/
theorem ext_ofSchwartz {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (hp : p ≠ ⊤)
    {T₁ T₂ : BesselPotentialSpace E F s p →L[ℂ] G} (h : ∀ f : 𝓢(E, F), T₁ (ofSchwartz f) =
      T₂ (ofSchwartz f)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦
    (denseRange_ofSchwartz hp).induction_on u (isClosed_eq T₁.continuous T₂.continuous) h

/-- An induction principle: a closed property of elements of `H^{s,p}`, `p ≠ ∞`, holding for all
Schwartz functions holds everywhere. -/
theorem induction_on_ofSchwartz (hp : p ≠ ⊤) {P : BesselPotentialSpace E F s p → Prop}
    (u : BesselPotentialSpace E F s p) (hP : IsClosed {u | P u})
    (h : ∀ f : 𝓢(E, F), P (ofSchwartz f)) : P u :=
  (denseRange_ofSchwartz hp).induction_on u hP h

end Schwartz

/-! ### The bounded extension principle -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

variable (s p) in
/-- **Bounded extension principle.** The extension of a linear map `T : 𝓢(E, F) → G` into a
Banach space to `H^{s,p}(E; F)`; if `‖T f‖ ≤ C ‖f‖_{H^{s,p}}` and `p ≠ ∞`, it agrees with `T` on
Schwartz functions (`extendOfSchwartz_ofSchwartz`) and has norm at most `C`
(`norm_extendOfSchwartz_le`). -/
def extendOfSchwartz (T : 𝓢(E, F) →ₗ[ℂ] G) : BesselPotentialSpace E F s p →L[ℂ] G :=
  T.extendOfNorm (ofSchwartzCLM E F s p).toLinearMap

/-- If `p ≠ ⊤` and `∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖`, then
`extendOfSchwartz s p T (ofSchwartz f)` equals `T f`. -/
theorem extendOfSchwartz_ofSchwartz (hp : p ≠ ⊤) (T : 𝓢(E, F) →ₗ[ℂ] G) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖) (f : 𝓢(E, F)) :
    extendOfSchwartz s p T (ofSchwartz f) = T f := by
  have h := LinearMap.extendOfNorm_eq (f := T) (e := (ofSchwartzCLM E F s p).toLinearMap)
    (denseRange_ofSchwartzCLM hp) ⟨C, fun f ↦ by simpa using hT f⟩ f
  rwa [ContinuousLinearMap.coe_coe, ofSchwartzCLM_apply] at h

/-- If `p ≠ ⊤` and `∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖`, then the
norm of `extendOfSchwartz s p T u` is bounded above by `C * ‖u‖`. -/
theorem norm_extendOfSchwartz_apply_le (hp : p ≠ ⊤) (T : 𝓢(E, F) →ₗ[ℂ] G) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖)
    (u : BesselPotentialSpace E F s p) : ‖extendOfSchwartz s p T u‖ ≤ C * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_ofSchwartzCLM hp) C
    (fun f ↦ by simpa using hT f) u

/-- Assume `p ≠ ⊤`, `0 ≤ C`, and `∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s
p)‖`. Then the norm of `extendOfSchwartz s p T` is bounded above by `C`. -/
theorem norm_extendOfSchwartz_le (hp : p ≠ ⊤) (T : 𝓢(E, F) →ₗ[ℂ] G) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖) :
    ‖extendOfSchwartz s p T‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_ofSchwartzCLM hp) hC (fun f ↦ by simpa using hT f)

/-- Uniqueness: a bounded operator agreeing with `T` on Schwartz functions is the extension. -/
theorem extendOfSchwartz_unique (hp : p ≠ ⊤) (T : 𝓢(E, F) →ₗ[ℂ] G) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖)
    (g : BesselPotentialSpace E F s p →L[ℂ] G) (hg : ∀ f, g (ofSchwartz f) = T f) :
    extendOfSchwartz s p T = g :=
  ext_ofSchwartz hp fun f ↦ by rw [extendOfSchwartz_ofSchwartz hp T hT, hg]

/-- **Bounded extension principle, existence-and-uniqueness form.** -/
theorem existsUnique_extension_ofSchwartz (hp : p ≠ ⊤) (T : 𝓢(E, F) →ₗ[ℂ] G) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ‖(ofSchwartz f : BesselPotentialSpace E F s p)‖) :
    ∃! T' : BesselPotentialSpace E F s p →L[ℂ] G, ∀ f, T' (ofSchwartz f) = T f :=
  ⟨extendOfSchwartz s p T, extendOfSchwartz_ofSchwartz hp T hT,
    fun g hg ↦ (extendOfSchwartz_unique hp T hT g hg).symm⟩

end Extension

/-! ### The Fourier side of Schwartz functions in `H^s` -/

section FourierSchwartz

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

/-- The Fourier transform of a Schwartz function `f ∈ H^s` is the Schwartz function `𝓕f`. -/
theorem coeFn_fourierRep_ofSchwartz (f : 𝓢(E, F)) :
    (fourierRep (ofSchwartz f : BesselPotentialSpace E F s 2) : E → F) =ᵐ[volume]
      ((𝓕 f : 𝓢(E, F)) : E → F) := by
  have e : (ofSchwartz f : BesselPotentialSpace E F s 2).toDistribution =
      ((f.toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
    (Lp.toTemperedDistribution_toLp_eq f).symm
  have h := fourierRep_ae_eq_fourier_lp _ e
  rw [SchwartzMap.toLp_fourier_eq] at h
  exact h.trans ((𝓕 f).coeFn_toLp two_ne_zero volume)

/-- The Fourier transform of a Schwartz function `f ∈ H^s`, as an element of
`L²((1 + ‖ξ‖²)^s dξ)`, is the Schwartz function `𝓕f`. -/
theorem fourierRep_ofSchwartz (f : 𝓢(E, F)) :
    fourierRep (ofSchwartz f : BesselPotentialSpace E F s 2) = (𝓕 f).toLp 2 (hsMeasure E s) := by
  refine Lp.ext ((hsMeasure_absolutelyContinuous s).ae_le ?_)
  filter_upwards [coeFn_fourierRep_ofSchwartz f,
    (absolutelyContinuous_hsMeasure s).ae_le ((𝓕 f).coeFn_toLp two_ne_zero (hsMeasure E s))] with ξ
    h₁ h₂
  rw [h₁, h₂]

/-- `‖f‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s ‖𝓕f(ξ)‖² dξ` for a Schwartz function `f`. -/
theorem enorm_sq_ofSchwartz (f : 𝓢(E, F)) :
    ‖(ofSchwartz f : BesselPotentialSpace E F s 2)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 f : 𝓢(E, F)) ξ‖ₑ ^ 2 :=
  enorm_sq_eq_lintegral_of_ae_eq _ (coeFn_fourierRep_ofSchwartz f)

/-- Schwartz functions are dense in `H^s` on the Fourier side: `{𝓕f : f ∈ 𝓢}` is dense in
`L²((1 + ‖ξ‖²)^s dξ)`. -/
theorem denseRange_fourierRep_ofSchwartz :
    DenseRange fun f : 𝓢(E, F) ↦ fourierRep (ofSchwartz f : BesselPotentialSpace E F s 2) :=
  (fourierRepₗᵢ E F s).surjective.denseRange.comp (denseRange_ofSchwartz (by simp))
    (fourierRepₗᵢ E F s).continuous

end FourierSchwartz

end BesselPotentialSpace

end PDEResLib

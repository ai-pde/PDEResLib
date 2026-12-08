import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Functions as tempered distributions

Throughout, `E` is a finite-dimensional real normed space with a measure `μ` (Lebesgue measure
`volume` on an inner-product space for the Fourier statements) and `F` a complex Banach space.
A locally integrable `g : E → F` acts on Schwartz functions by `φ ↦ ∫ φ • g`; Mathlib's
`MeasureTheory.Lp.toTemperedDistribution` is this map on `Lᵖ`. This file collects general facts
on it, used throughout `Sobolev/Bessel` and `Sobolev/Basic/Distribution/Basic`.

## Main results

* `PDEResLib.ae_eq_of_integral_schwartz_smul_eq`: two locally integrable functions defining the
  same functional on Schwartz functions agree a.e.; corollaries
  `ae_eq_of_lp_toTemperedDistribution_eq` and `ae_eq_of_fourier_apply_eq_integral` (uniqueness of
  Fourier representatives).
* `PDEResLib.toTemperedDistribution_toLp_apply`: `(f ∈ Lᵖ)(φ) = ∫ φ • f`;
  `PDEResLib.coe_lp_eq_of_ae_eq`: `Lᵖ` and `L^q` functions which agree a.e. define the same
  tempered distribution; `PDEResLib.injective_lp_toTemperedDistribution` and the additivity
  lemmas `coe_lp_add`, `coe_lp_smul`, `coe_lp_neg`, `coe_lp_sub`.
* `PDEResLib.smulLeftCLM_toTemperedDistribution_eq_of_ae_eq` and its converse
  `ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq`: for `k ∈ Lᵖ`, `h ∈ L^q` and `c` of
  temperate growth, `c • k = h` as distributions iff `h = c • k` a.e.
-/

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Uniqueness of function representatives**: two locally integrable functions defining the same
functional on Schwartz functions (`∫ φ • g = ∫ φ • h` for every `φ ∈ 𝓢(E, ℂ)`) agree almost
everywhere. -/
theorem ae_eq_of_integral_schwartz_smul_eq {g h : E → F} (hg : LocallyIntegrable g μ)
    (hh : LocallyIntegrable h μ) (H : ∀ φ : 𝓢(E, ℂ), ∫ x, φ x • g x ∂μ = ∫ x, φ x • h x ∂μ) :
    g =ᵐ[μ] h := by
  refine ae_eq_of_integral_contDiff_smul_eq hg hh fun ψ hψs hψc => ?_
  let φ : 𝓢(E, ℂ) := (hψc.comp_left (g := Complex.ofRealCLM) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψs)
  have e : ∀ f : E → F, ∫ x, ψ x • f x ∂μ = ∫ x, φ x • f x ∂μ := fun f =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [φ, Complex.coe_smul])
  rw [e, e, H]

variable [μ.HasTemperateGrowth] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [FiniteDimensional ℝ E] in
/-- The tempered distribution defined by `f ∈ Lᵖ`, evaluated on a Schwartz function. -/
theorem toTemperedDistribution_toLp_apply {f : E → F} (hf : MemLp f p μ) (φ : 𝓢(E, ℂ)) :
    (hf.toLp f : 𝓢'(E, F)) φ = ∫ x, φ x • f x ∂μ := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

omit [FiniteDimensional ℝ E] in
/-- Two `Lᵖ` functions (possibly for different exponents) which agree almost everywhere define the
same tempered distribution. -/
theorem coe_lp_eq_of_ae_eq {f : Lp F p μ} {g : Lp F q μ} (h : (f : E → F) =ᵐ[μ] g) :
    (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) := by
  ext ψ
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- An `Lᵖ` function `f` which, as a tempered distribution, is given by a locally integrable
function `g` (`f(φ) = ∫ φ • g` for all Schwartz `φ`) agrees with `g` almost everywhere. -/
theorem ae_eq_of_lp_toTemperedDistribution_eq [IsLocallyFiniteMeasure μ] (f : Lp F p μ)
    {g : E → F} (hg : LocallyIntegrable g μ)
    (h : ∀ φ : 𝓢(E, ℂ), (f : 𝓢'(E, F)) φ = ∫ x, φ x • g x ∂μ) :
    (f : E → F) =ᵐ[μ] g :=
  ae_eq_of_integral_schwartz_smul_eq ((Lp.memLp f).locallyIntegrable Fact.out) hg fun φ => by
    rw [← h, Lp.toTemperedDistribution_apply]

omit [FiniteDimensional ℝ E] in
/-- If `h = c • k` a.e. for `k ∈ Lᵖ`, `h ∈ L^q` and `c` of temperate growth, then `c • k = h` as
tempered distributions. -/
theorem smulLeftCLM_toTemperedDistribution_eq_of_ae_eq {c : E → ℂ} (hc : c.HasTemperateGrowth)
    {h : Lp F q μ} {k : Lp F p μ} (H : (h : E → F) =ᵐ[μ] fun x => c x • k x) :
    smulLeftCLM F c (k : 𝓢'(E, F)) = (h : 𝓢'(E, F)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (H.mono fun x hx => ?_)
  simp only [hx, SchwartzMap.smulLeftCLM_apply_apply hc, smul_smul, smul_eq_mul, mul_comm]

/-- Conversely, if `c • k = h` as tempered distributions for `k ∈ Lᵖ`, `h ∈ L^q` and `c` of
temperate growth, then `h = c • k` a.e. -/
theorem ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq [IsLocallyFiniteMeasure μ]
    {c : E → ℂ} (hc : c.HasTemperateGrowth) {h : Lp F q μ} {k : Lp F p μ}
    (H : smulLeftCLM F c (k : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    (h : E → F) =ᵐ[μ] fun x => c x • k x := by
  have hk : LocallyIntegrable (k : E → F) μ := (Lp.memLp k).locallyIntegrable Fact.out
  have hck : LocallyIntegrable (fun x => c x • k x) μ := by
    rw [locallyIntegrable_iff]
    exact fun K hK => (hk.integrableOn_isCompact hK).continuousOn_smul
      hc.1.continuous.continuousOn hK
  refine ae_eq_of_lp_toTemperedDistribution_eq h hck fun φ => ?_
  rw [← H, smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply hc, smul_smul, smul_eq_mul, mul_comm]

end Representatives

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- An `Lᵖ` function is determined by the tempered distribution it defines. -/
theorem injective_lp_toTemperedDistribution {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Injective fun f : Lp F p (volume : Measure E) => (f : 𝓢'(E, F)) := by
  have h := MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := p)
  exact LinearMap.ker_eq_bot.mp h

/-- `((f + g : Lp F p volume) : 𝓢'(E, F))` equals `(f : 𝓢'(E, F)) + (g : 𝓢'(E, F))`. -/
theorem coe_lp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp F p (volume : Measure E)) :
    ((f + g : Lp F p volume) : 𝓢'(E, F)) = (f : 𝓢'(E, F)) + (g : 𝓢'(E, F)) :=
  map_add (MeasureTheory.Lp.toTemperedDistributionCLM F volume p) f g

/-- `((c • f : Lp F p volume) : 𝓢'(E, F))` equals `c • (f : 𝓢'(E, F))`. -/
theorem coe_lp_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) (f : Lp F p (volume : Measure E)) :
    ((c • f : Lp F p volume) : 𝓢'(E, F)) = c • (f : 𝓢'(E, F)) :=
  map_smul (MeasureTheory.Lp.toTemperedDistributionCLM F volume p) c f

/-- `((-f : Lp F p volume) : 𝓢'(E, F))` equals `-(f : 𝓢'(E, F))`. -/
theorem coe_lp_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)) :
    ((-f : Lp F p volume) : 𝓢'(E, F)) = -(f : 𝓢'(E, F)) :=
  map_neg (Lp.toTemperedDistributionCLM F volume p) f

/-- `((f - g : Lp F p volume) : 𝓢'(E, F))` equals `(f : 𝓢'(E, F)) - (g : 𝓢'(E, F))`. -/
theorem coe_lp_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp F p (volume : Measure E)) :
    ((f - g : Lp F p volume) : 𝓢'(E, F)) = (f : 𝓢'(E, F)) - (g : 𝓢'(E, F)) :=
  map_sub (Lp.toTemperedDistributionCLM F volume p) f g

open FourierTransform in
/-- **Uniqueness of Fourier representatives**: two locally integrable functions representing the
Fourier transform of the same tempered distribution agree almost everywhere. -/
theorem ae_eq_of_fourier_apply_eq_integral {u : 𝓢'(E, F)} {g h : E → F}
    (hg : LocallyIntegrable g volume) (hh : LocallyIntegrable h volume)
    (Hg : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ) (Hh : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • h ξ) :
    g =ᵐ[volume] h :=
  ae_eq_of_integral_schwartz_smul_eq hg hh fun φ => (Hg φ).symm.trans (Hh φ)

end PDEResLib

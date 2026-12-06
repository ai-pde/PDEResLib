import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.MeasureTheory.Library.LpInequalities
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.IntegralOperatorsL2
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SobolevCalculus

/-! ## L163: Fourier-side Sobolev spaces `Hˢ(ℝⁿ)` of `L²` functions: norms in Mathlib's and the unitary convention, interpolation, Schwartz density, the embedding `Hˢ ⊂ C_b ∩ L^∞` for `s > n/2` -/

/-!
# Fourier-side Sobolev spaces `Hˢ(V)` of `L²` functions

Let `V` be a finite-dimensional real inner product space (`ℝⁿ`, `n = dim V`). The base vocabulary
lives in `Library/Domains/SmoothDomains.lean` (namespace `FourierSobolevL2`), in Mathlib's Fourier
convention `𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx` extended to `L²` by Plancherel: `fourierFn f = 𝓕f`,
the weight `SchwartzHs.weight s ξ = (1 + |ξ|²)ˢ`, the squared norm `hsENormSq`, membership
`MemHs`, `lintegral_weight_neg_lt_top` (`∫ (1+|ξ|²)^{−s} < ∞` for `s > n/2`) and
`exists_smooth_rep`. This file adds:

* the norm `hsENorm s f = (hsENormSq s f)^{1/2}`: `hsENormSq_eq_lintegral`, `hsENorm_zero`
  (`H⁰ = L²`), `hsENorm_add_le`, `enorm_le_hsENorm`, `hsENormSq_toLp_eq` (Schwartz functions);
* interpolation `hsENorm_interpolate_of_mem_Icc`;
* the `L¹` bound of the Fourier transform `lintegral_enorm_fourierFn_le`, Fourier inversion with
  integrable transform `exists_continuous_rep_of_lintegral_lt_top`, `eLpNorm_top_le_lintegral_enorm`,
  and the Sobolev embedding `eLpNorm_top_le` (`Hˢ ⊂ L^∞`, `s > n/2`);
* density of Schwartz functions: `exists_schwartz_lintegral_weight_fourier_sub_lt` (weighted `L²`)
  and `exists_tendsto_hsENorm_toLp_sub` (`Hˢ`);
* `Hˢ` is an algebra for `s > n/2`: `weight_half_le_add`, the Schwartz product estimate
  `lintegral_weight_fourier_mul_le_schwartz` and `exists_memHs_mul`;
* the unitary convention: `lintegral_comp_smul` (dilation of lower integrals),
  `unitaryFourierL2`, `hsENormSqU`, `hsENormU`, `MemHsU`, the bridges
  `hsENormSqU_eq_lintegral_fourierFn`, `memHsU_iff_memHs`, `unitaryFourierL2_ae_eq_unitaryFT`,
  `lintegral_enorm_fourierFn_eq`, and `lintegral_enorm_unitaryFourierL2_le`,
  `integrable_unitaryFourierL2`, `exists_continuous_rep_of_memHsU`, `eLpNorm_top_le_hsENormU`,
  `schwartz_enorm_le`;
* Peetre's inequality `Peetre.peetre` (with `Peetre.one_add_norm_sq_le`, `Peetre.peetre_of_nonneg`).
* the Hilbert space `Hs V s = L²(V, (1 + |ξ|²)ˢ dξ)` for every real `s` (`hsMeasure`, its
  instances, `ofSchwartz`, `enorm_ofSchwartz`, `denseRange_ofSchwartz`), the defining formula
  `memHsU_iff` and the complex weighted Cauchy–Schwarz `lintegral_enorm_le_weighted`.

The Sobolev constant is written out as
`C_{n,s} = (∫ (1 + |ξ|²)^{−s} dξ)^{1/2} = (∫⁻ ξ, SchwartzHs.weight (-s) ξ) ^ (1/2 : ℝ)`; the unitary
constant is `(2π)^{−n/2} C_{n,s}`. Mathlib's `TemperedDistribution.MemSobolev` is the
distribution-side membership predicate; it has no norm, which is why the Library keeps the
`L²`-function encoding.
-/

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform Filter Topology Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The norm `‖f‖_{Hˢ}` (Mathlib's Fourier convention) -/

/-- The **Fourier-side Sobolev norm** `‖f‖_{Hˢ} = (∫ (1 + |ξ|²)ˢ |𝓕f(ξ)|² dξ)^{1/2}` of
`f ∈ L²(V)`, in `ℝ≥0∞` (Mathlib's convention `𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`, extended to `L²`).
Encoding: the square root of the Library's `FourierSobolevL2.hsENormSq`, valued in `ℝ≥0∞` so that
it is defined for every `f ∈ L²` and finiteness is membership (`MemHs s f ↔ hsENorm s f < ⊤`);
callers needing a real number take `.toReal`.
Reference: `FourierSobolevL2.hsENorm` (`PDE/FunctionSpaces/SobolevSpace/FourierSobolevL2.lean`). -/
def hsENorm (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ := hsENormSq s f ^ (1 / 2 : ℝ)

/-! ### The Sobolev constant and the `L¹` bound of the Fourier transform -/

/-! ### Fourier inversion with an integrable transform and the embedding into `L^∞` -/

/-! ### Density of Schwartz functions -/

/-! ### `Hˢ` is an algebra for `s > n/2` -/

/-! ### The unitary convention -/

/-- **Dilation in a lower integral**: on a finite-dimensional real normed space `E` of dimension
`n` with an additive Haar measure `μ`, for `a > 0` and an a.e.-measurable `H : E → ℝ≥0∞`,
`∫⁻ H(a x) dμ(x) = a^{−n} ∫⁻ H dμ`.
The `lintegral` twin of Mathlib's `MeasureTheory.Measure.integral_comp_smul`.
Reference: `DyadicShellBound.lintegral_comp_smul`
(`PDE/Background/MeasureTheory/DyadicShellWeightedBound.lean`, line 173).
Reuse rationale: fills an ambient Mathlib gap (Mathlib states the dilation formula only for
Bochner integrals); every change of Fourier convention `ξ = 2πη` for `ℝ≥0∞`-valued Sobolev norms
passes through it. -/
theorem lintegral_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {H : E → ℝ≥0∞} (hH : AEMeasurable H μ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, H (a • x) ∂μ = ENNReal.ofReal ((a ^ Module.finrank ℝ E)⁻¹) * ∫⁻ y, H y ∂μ := by
  have hmap := Measure.map_addHaar_smul μ ha.ne'
  have hmeas : Measurable (fun x : E => a • x) := measurable_const_smul a
  have hH' : AEMeasurable H (Measure.map (fun x : E => a • x) μ) := by
    rw [hmap]; exact hH.smul_measure _
  rw [← lintegral_map' hH' hmeas.aemeasurable, hmap, lintegral_smul_measure,
    abs_of_pos (by positivity), smul_eq_mul]

end FourierSobolevL2

end

end

/-! ### Peetre's inequality for the Japanese-bracket weights

The weights are written as real powers `(1 + ‖ξ‖ ^ 2) ^ s` (the real-valued form of
`SchwartzHs.weight s ξ = ofReal ((1 + ‖ξ‖²)^s)`, see `FourierSobolevL2.weight_eq_ofReal`), over any
seminormed group. -/

namespace Peetre

variable {V : Type*} [SeminormedAddCommGroup V]

/-- [tbnode: ref:f3cf301af4ef18a4cbea6cfa] **The squared Japanese bracket is submultiplicative up
to `2`**: for `ξ, η` in a seminormed group, `1 + |ξ|² ≤ 2(1 + |η|²)(1 + |ξ − η|²)`. -/
theorem one_add_norm_sq_le (ξ η : V) :
    1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) * (1 + ‖ξ - η‖ ^ 2) := by
  have h1 : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    calc ‖ξ‖ = ‖η + (ξ - η)‖ := by congr 1; abel
    _ ≤ ‖η‖ + ‖ξ - η‖ := norm_add_le _ _
  have h2 : ‖ξ‖ ^ 2 ≤ (‖η‖ + ‖ξ - η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) h1 2
  nlinarith [sq_nonneg (‖η‖ - ‖ξ - η‖), mul_nonneg (sq_nonneg ‖η‖) (sq_nonneg ‖ξ - η‖)]

/-- [tbnode: ref:b12e8af2a96eeff5501174ef] **Peetre's inequality, `s ≥ 0`**: for all `ξ, η` in a
seminormed group and real `s ≥ 0`, `(1 + |ξ|²)^s (1 + |η|²)^{−s} ≤ 2^s (1 + |ξ − η|²)^s`.
[uses: one_add_norm_sq_le] -/
theorem peetre_of_nonneg (ξ η : V) {s : ℝ} (hs : 0 ≤ s) :
    (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ (-s) ≤ 2 ^ s * (1 + ‖ξ - η‖ ^ 2) ^ s := by
  have pos_eta : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
  have hdiv : (1 + ‖ξ‖ ^ 2) / (1 + ‖η‖ ^ 2) ≤ 2 * (1 + ‖ξ - η‖ ^ 2) := by
    rw [div_le_iff₀ pos_eta]
    calc 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) * (1 + ‖ξ - η‖ ^ 2) := one_add_norm_sq_le ξ η
    _ = 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by ring
  have raised := Real.rpow_le_rpow (div_nonneg (by positivity) pos_eta.le) hdiv hs
  rw [Real.div_rpow (by positivity) pos_eta.le, Real.mul_rpow (by norm_num) (by positivity),
    div_eq_mul_inv, ← Real.rpow_neg pos_eta.le] at raised
  exact raised

/-- [tbnode: ref:c1747de0d384280da643d5b6] **Peetre's inequality**: for all `ξ, η` in a
seminormed group (e.g. `ℝᵈ`) and every real `s`,
`(1 + |ξ|²)^s (1 + |η|²)^{−s} ≤ 2^{|s|} (1 + |ξ − η|²)^{|s|}`, i.e.
`⟨ξ⟩^{2s} ≤ 2^{|s|} ⟨η⟩^{2s} ⟨ξ − η⟩^{2|s|}` for the Japanese bracket.
[uses: peetre_of_nonneg] -/
theorem peetre (ξ η : V) (s : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ (-s) ≤ 2 ^ |s| * (1 + ‖ξ - η‖ ^ 2) ^ |s| := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact peetre_of_nonneg ξ η hs
  · rw [abs_of_neg hs]
    have h := peetre_of_nonneg η ξ (neg_nonneg.mpr hs.le)
    rw [neg_neg, norm_sub_rev, mul_comm] at h
    exact h

end Peetre

/-! ### Integrability of `𝓕f` on `Hˢ`, `s > n/2`; `H^{2j}(ℝᵈ) ⊂ C₀(ℝᵈ)` for `4j > d` -/

section
open MeasureTheory Filter Topology FourierTransform
open scoped ENNReal

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSobolevL2

namespace Sobolev.HkFourier

variable {d : ℕ+}

end Sobolev.HkFourier

end

end Library

/-! ### Fourier-side `Hˢ` norm of a function, for every real `s`; interpolation

`hsENormFn s F = (∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}` for a Fourier-side function `F : V → ℂ`
(including `û` for a tempered distribution `u` with `HomogeneousSobolev.IsFourierRep u F`, so
`s < 0` is covered); `hsENorm s f = hsENormFn s (fourierFn f)` on `L²`. Adapted from the reference
snapshot `PDE/FunctionSpaces/SobolevSpace/SchwartzHsNorm.lean` and `HsInterpolation.lean`.
-/

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal

noncomputable section

namespace SchwartzHs

end SchwartzHs

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **Fourier-side `Hˢ` norm of a function** `F : V → ℂ` (playing the role of `û`):
`‖F‖_{Hˢ} = (∫_V (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2} ∈ [0, ∞]`, for every real `s`.
A plain function `F`, so that it applies to the Fourier transform of a tempered distribution with a
function Fourier transform (`HomogeneousSobolev.IsFourierRep u F`, needed for `s < 0`), of a
Schwartz function (`𝓕 ⇑φ`, `hsENorm_toLp_eq`) and of an `L²` function (`fourierFn f`,
`hsENorm_eq_hsENormFn`); membership in `Hˢ` is finiteness (`hsENormFn_lt_top_iff`). -/
def hsENormFn (s : ℝ) (F : V → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, SchwartzHs.weight s ξ * ‖F ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

end FourierSobolevL2

end

end

end Library

namespace Library

open MeasureTheory Set Real
open scoped FourierTransform ENNReal SchwartzMap

namespace Sobolev.HkFourier

variable {d : ℕ+}

end Sobolev.HkFourier

end Library

/-! ### The Hilbert space `Hˢ(V)` on the Fourier side

The Library encodes `Hˢ(V)` through `L²` functions and the norm `FourierSobolevL2.hsENorm`
(Mathlib's Fourier convention). Bounded *operators* into or out of `Hˢ` need a normed type; this
file adds it, for every real `s`:

* `hsMeasure V s = (1 + |ξ|²)ˢ dξ` and `Hs V s = L²(V, (1 + |ξ|²)ˢ dξ)`: an element `F` represents
  `u = 𝓕⁻F`, and `‖F‖ = (∫ (1 + |ξ|²)ˢ |F|²)^{1/2}` is the Fourier-side `Hˢ` norm of `u`;
* `ofSchwartz s : 𝓢(V, ℂ) →L[ℂ] Hs V s`, `φ ↦ 𝓕φ`, with the bridge `enorm_ofSchwartz` to the
  Library norm `hsENorm s (φ.toLp 2)` and density `denseRange_ofSchwartz` (the `DenseRange` form
  consumed by Mathlib's bounded extension `LinearMap.extendOfNorm`);
* the defining formula of the unitary-convention membership `MemHsU` (`memHsU_iff`) and the
  weighted Cauchy–Schwarz inequality for complex functions (`lintegral_enorm_le_weighted`).

The bounded extension principle itself (a linear map bounded on a dense subspace extends uniquely,
with the same bound) is Mathlib's `LinearMap.extendOfNorm` (`extendOfNorm_eq`,
`norm_extendOfNorm_apply_le`, `opNorm_extendOfNorm_le`, `extendOfNorm_unique`); it is not restated.
-/

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The weighted measure `(1 + |ξ|²)ˢ dξ` and the space `Hˢ(V)` -/

variable (V) in
/-- The weighted measure `(1 + |ξ|²)ˢ dξ` on `V`, for every real `s`.
Encoding: `volume.withDensity (SchwartzHs.weight s)`, the Library's Japanese-bracket weight, so
that `∫⁻ g ∂(hsMeasure V s) = ∫⁻ (1 + |ξ|²)ˢ g` is the integrand of `hsENormSq`/`hsENormFn`.
Reference: `HsSpace.hsMeasure` (`PDE/FunctionSpaces/SobolevSpace/HsSpace.lean`, line 104). -/
def hsMeasure (s : ℝ) : Measure V := volume.withDensity (SchwartzHs.weight s)

/-- The weighted measure is locally finite (the weight is continuous and finite).
Basic fact of `hsMeasure` (needed for Schwartz functions to define elements of `Hs V s`).
[uses: hsMeasure, Library.FourierSobolevL2.weight_eq_ofReal] -/
instance isLocallyFiniteMeasure_hsMeasure (s : ℝ) : IsLocallyFiniteMeasure (hsMeasure V s) := by
  have h1 : hsMeasure V s = volume.withDensity (fun ξ : V => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)) := by
    unfold hsMeasure; congr 1; funext ξ; exact weight_eq_ofReal s ξ
  rw [h1]
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
      Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity))

/-- The weighted measure has temperate growth: `(1 + |ξ|)^{−N} (1 + |ξ|²)ˢ` is integrable for
`N > 2 max(s, 0) + dim V`. Basic fact of `hsMeasure` (the instance argument of Mathlib's
`SchwartzMap.toLpCLM`).
Reference: `HsSpace.instHasTemperateGrowth` (`PDE/FunctionSpaces/SobolevSpace/HsSpace.lean`).
[uses: hsMeasure, Library.FourierSobolevL2.weight_eq_ofReal, Library.FourierSobolevL2.measurable_weight] -/
instance hasTemperateGrowth_hsMeasure (s : ℝ) : (hsMeasure V s).HasTemperateGrowth := by
  set n : ℕ := ⌈2 * max s 0⌉₊ + Module.finrank ℝ V + 1 with hn
  have hwlt : ∀ ξ : V, SchwartzHs.weight s ξ < ⊤ := fun ξ => by
    rw [weight_eq_ofReal]; exact ENNReal.ofReal_lt_top
  refine ⟨⟨n, ?_⟩⟩
  rw [hsMeasure, integrable_withDensity_iff (measurable_weight s) (ae_of_all _ hwlt)]
  have hwr : ∀ ξ : V, (SchwartzHs.weight s ξ).toReal = (1 + ‖ξ‖ ^ 2) ^ s := fun ξ => by
    rw [weight_eq_ofReal, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hwr]
  have hle : ∀ ξ : V, (1 + ‖ξ‖ ^ 2) ^ s ≤ (1 + ‖ξ‖) ^ (2 * max s 0) := by
    intro ξ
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
  have hr : (Module.finrank ℝ V : ℝ) < (n : ℝ) - 2 * max s 0 := by
    rw [hn]
    push_cast
    linarith [Nat.le_ceil (2 * max s 0)]
  have hint := integrable_one_add_norm (E := V) (μ := volume) hr
  refine hint.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (((continuous_const.add continuous_norm).rpow_const fun ξ =>
      Or.inl (show (1 : ℝ) + ‖ξ‖ ≠ 0 by positivity)).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
        Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity))).aestronglyMeasurable
  · have h0 : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ s
        ≤ (1 + ‖ξ‖) ^ (-(n : ℝ)) * (1 + ‖ξ‖) ^ (2 * max s 0) :=
          mul_le_mul_of_nonneg_left (hle ξ) (by positivity)
      _ = (1 + ‖ξ‖) ^ (-((n : ℝ) - 2 * max s 0)) := by
          rw [← Real.rpow_add h0]
          congr 1
          ring

variable (V) in
/-- The **Sobolev space `Hˢ(V)`** (every real `s`), realised on the Fourier side as
`L²(V, (1 + |ξ|²)ˢ dξ)`: an element `F` stands for `u = 𝓕⁻F`, and
`‖F‖ = (∫ (1 + |ξ|²)ˢ |F(ξ)|² dξ)^{1/2}` is the Fourier-side `Hˢ` norm of `u` (Mathlib's
convention `𝓕u(ξ) = ∫ e^{−2πi⟨x,ξ⟩} u(x) dx`).
Encoding: a Mathlib `Lp` space, hence a complex Hilbert space for free; it is the normed type on
which bounded operators `Hˢ → Hʳ` (traces, multipliers) are stated. For `s ≥ 0` its elements are
the Fourier transforms `fourierFn f` of the Library's `L²` functions `f` with `MemHs s f`, with
`‖·‖ = hsENorm s f` (on Schwartz functions: `enorm_ofSchwartz`).
Reference: `HsSpace.Hs` (`PDE/FunctionSpaces/SobolevSpace/HsSpace.lean`, line 186). -/
abbrev Hs (s : ℝ) := Lp ℂ 2 (hsMeasure V s)

/-- The canonical map `𝓢(V, ℂ) → Hˢ(V)`, `φ ↦ 𝓕φ` (as an element of `L²((1 + |ξ|²)ˢ dξ)`).
Reference: `HsSpace.ofSchwartz` (`PDE/FunctionSpaces/SobolevSpace/HsSpace.lean`, line 209). -/
def ofSchwartz (s : ℝ) : 𝓢(V, ℂ) →L[ℂ] Hs V s :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (hsMeasure V s)).comp (SchwartzMap.fourierTransformCLM ℂ)

/-! ### The unitary-convention membership and weighted Cauchy–Schwarz -/

end FourierSobolevL2

end

end

end Library

namespace Library

section
open MeasureTheory SchwartzMap FourierTransform Filter Topology Real
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Schwartz functions have finite `Hˢ` norm; the embedding `Hˢ ⊂ C₀` for `s > n/2` -/

end FourierSobolevL2

end

end

end Library

namespace Library

section
open MeasureTheory

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSobolevL2

end

end Library

namespace Library

open MeasureTheory Real
open scoped ENNReal ContDiff

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSobolevL2

end Library

namespace Library

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace SchwartzHs

end SchwartzHs

end

end Library

/-! ### Multiplication operators on `Hˢ`: Fourier inversion for a multiplier with weighted-integrable
unitary transform, the square-root Peetre inequality, the multiplication estimate and its bounded
extension to `Hˢ(V)` -/

namespace Library

open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable section

namespace Peetre

end Peetre

namespace FourierSobolevL2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end FourierSobolevL2

namespace HsMultiplication

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

end HsMultiplication

end

end Library

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Fourier

/-!
# The Laplacian on the Bessel potential spaces `H^s`

With Mathlib's Fourier transform `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, the Laplacian is the Fourier
multiplier with the symbol `laplacianSymbol ξ = -4π²‖ξ‖²`. This file studies Mathlib's
distributional Laplacian `Δ` on `𝓢'(E, F)` acting on the Bessel potential spaces
`H^{s,p}(E; F)` (Mathlib's `MemSobolev`, bundled as `PDEResLib.BesselPotentialSpace`).

## Main definitions

* `PDEResLib.laplacianSymbol ξ = -4π²‖ξ‖²`: the Fourier symbol of `Δ`.
* `PDEResLib.BesselPotentialSpace.laplacian E F h`: for `h : t + 2 ≤ s`, the Laplacian as a bounded
  operator `H^s(E; F) →L[ℂ] H^t(E; F)`, with `(laplacian E F h u).toDistribution = Δ u`.

## Main results

* `PDEResLib.fourier_laplacian_eq_smulLeftCLM`: `𝓕(Δf) = -4π²‖ξ‖² 𝓕f` for `f ∈ 𝓢'(E, F)`.
* `PDEResLib.besselPotential_two_apply`: `J² f = f - (2π)⁻² Δf`.
* `PDEResLib.memSobolev_add_two_of_laplacian` (**regularity of the Laplacian**, every `p`):
  if `u ∈ H^{r,p}` and `Δu ∈ H^{r,p}`, then `u ∈ H^{r+2,p}`; with the estimate
  `BesselPotentialSpace.norm_le_norm_add_norm_laplacian`:
  `‖u‖_{H^{r+2,p}} ≤ ‖u‖_{H^{r,p}} + (2π)⁻² ‖Δu‖_{H^{r,p}}`.
  For `p = 2`: `PDEResLib.memSobolev_add_two_iff`.
* `PDEResLib.memSobolev_two_of_weak_neg_laplacian` (**whole-space `Lᵖ` regularity**): if
  `u, w ∈ Lᵖ` and `-Δu = w` in the sense of distributions, then `u ∈ H^{2,p}`.
* `PDEResLib.fourier_ae_eq_of_weak_neg_laplacian`: for `u, w ∈ L²` with `-Δu = w` weakly,
  `𝓕w = 4π²‖ξ‖² 𝓕u` a.e.
* `PDEResLib.inner_eq_inner_of_laplacian`: the Laplacian is symmetric on `L²`:
  `⟪Δu, u'⟫ = ⟪u, Δu'⟫` whenever `Δu, Δu' ∈ L²`.
* On `H^s` (`p = 2`):
  - `BesselPotentialSpace.fourierRep_laplacian`: `𝓕(Δu) = -4π²‖ξ‖² 𝓕u` a.e.;
  - `BesselPotentialSpace.weightedFourier_laplacian`: the same in the `L²` form;
  - `BesselPotentialSpace.norm_laplacian_le`: `‖Δu‖_{H^t} ≤ 4π² ‖u‖_{H^s}` for `t + 2 ≤ s`;
  - `BesselPotentialSpace.fourierRep_smul_sub_laplacian`: `𝓕(cu - Δu) = (c + 4π²‖ξ‖²) 𝓕u` a.e.
    (the Fourier side of the resolvent equation `(c - Δ)u = f`);
  - `BesselPotentialSpace.laplacian_ofSchwartz`: on Schwartz functions `Δ` is the classical
    Laplacian;
  - `BesselPotentialSpace.fourier_besselLp_laplacian`: for `u ∈ L² ∩ H²`, `Δu ∈ L²` and
    `𝓕(Δu) = -4π²‖ξ‖² 𝓕u` a.e. with the `L²` Fourier transform;
  - `BesselPotentialSpace.inner_besselLp_laplacian_toLp`: for `u ∈ L² ∩ H²`,
    `⟪Δu, φ⟫_{L²} = ⟪u, Δφ⟫_{L²}` for every Schwartz `φ`.

## Implementation notes

All identities on the Fourier side are reduced to the uniqueness statement
`PDEResLib.ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq`: if `m • f = g` as tempered
distributions, for `Lᵖ` functions `f, g` and a multiplier `m` of temperate growth, then `g = m • f`
almost everywhere; on `H^s` they use the Fourier multiplier lemmas
`BesselPotentialSpace.weightedFourier_ae_eq_of_fourier_eq` and
`BesselPotentialSpace.fourierRep_ae_eq_of_fourier_eq` (`Sobolev/Bessel/Fourier.lean`).
-/

open MeasureTheory TemperedDistribution FourierTransform Real
open scoped ENNReal SchwartzMap Laplacian ContDiff ComplexInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### The symbol of the Laplacian -/

section Symbol

variable {E : Type*} [NormedAddCommGroup E]

/-- The Fourier symbol of the Laplacian in Mathlib's normalisation: `-4π²‖ξ‖²`. -/
def laplacianSymbol (ξ : E) : ℝ := -(4 * π ^ 2 * ‖ξ‖ ^ 2)

/-- The symbol of the Laplacian is continuous. -/
theorem continuous_laplacianSymbol : Continuous (laplacianSymbol (E := E)) := by
  unfold laplacianSymbol
  fun_prop

/-- The symbol of the Laplacian is measurable. -/
theorem measurable_laplacianSymbol [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable fun ξ : E ↦ (laplacianSymbol ξ : ℂ) :=
  (Complex.continuous_ofReal.comp continuous_laplacianSymbol).measurable

/-- The complexified Laplacian symbol has temperate growth. -/
theorem hasTemperateGrowth_laplacianSymbol [InnerProductSpace ℝ E] :
    (fun ξ : E ↦ (laplacianSymbol ξ : ℂ)).HasTemperateGrowth := by
  unfold laplacianSymbol
  fun_prop

/-- The norm of `(laplacianSymbol ξ : ℂ)` is bounded above by `4 * π ^ 2 * (1 + ‖ξ‖ ^ 2)`. -/
theorem norm_laplacianSymbol_le (ξ : E) :
    ‖(laplacianSymbol ξ : ℂ)‖ ≤ 4 * π ^ 2 * (1 + ‖ξ‖ ^ 2) := by
  rw [Complex.norm_real, Real.norm_eq_abs, laplacianSymbol, abs_neg,
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos]

/-- For `a ≤ -1`, `|(1 + ‖ξ‖²)^a · (-4π²‖ξ‖²)| ≤ 4π²`. -/
theorem norm_rpow_mul_laplacianSymbol_le {a : ℝ} (ha : a ≤ -1) (ξ : E) :
    ‖((((1 + ‖ξ‖ ^ 2) ^ a : ℝ) : ℂ) * laplacianSymbol ξ)‖ ≤ 4 * π ^ 2 := by
  have h1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h2 : (1 + ‖ξ‖ ^ 2) ^ a ≤ (1 + ‖ξ‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) ha
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, laplacianSymbol, mul_neg,
    abs_neg, abs_of_nonneg (by positivity)]
  calc (1 + ‖ξ‖ ^ 2) ^ a * (4 * π ^ 2 * ‖ξ‖ ^ 2)
      ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * (4 * π ^ 2 * ‖ξ‖ ^ 2) := by gcongr
    _ ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * (4 * π ^ 2 * (1 + ‖ξ‖ ^ 2)) := by gcongr; linarith
    _ = 4 * π ^ 2 := by field_simp

end Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The Laplacian on tempered distributions -/

section Distribution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The Laplacian is the Fourier multiplier `-4π²‖ξ‖²`**: `𝓕(Δf) = -4π²‖ξ‖² 𝓕f`. -/
theorem fourier_laplacian_eq_smulLeftCLM (f : 𝓢'(E, F)) :
    𝓕 (Δ f) = smulLeftCLM F (fun ξ ↦ (laplacianSymbol ξ : ℂ)) (𝓕 f) := by
  have h : (fun ξ : E ↦ (laplacianSymbol ξ : ℂ)) =
      ((-(2 * π) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ
    simp only [laplacianSymbol, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply, ← Complex.coe_smul,
    fourier_smul, fourier_fourierInv_eq, h, smulLeftCLM_smul (by fun_prop), smul_apply]

/-- **`J² = 1 - (2π)⁻² Δ`**: the Bessel potential of order `2` (symbol `1 + ‖ξ‖²`). -/
theorem besselPotential_two_apply (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - ((2 * π) ^ 2)⁻¹ • Δ f := by
  have h : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ ↦ (1 : ℂ)) + fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    simp
  rw [laplacian_eq_fourierMultiplierCLM, besselPotential, h, fourierMultiplierCLM_apply,
    smulLeftCLM_add (by fun_prop) (by fun_prop), add_apply, smulLeftCLM_const, one_smul,
    fourierInv_add, fourierInv_fourier_eq, ← fourierMultiplierCLM_apply, smul_smul, mul_neg,
    inv_mul_cancel₀ (by positivity), neg_smul, one_smul, sub_neg_eq_add]

variable [CompleteSpace F]

/-- **Regularity of the Laplacian on `H^{r,p}`**: if `u ∈ H^{r,p}` and `Δu ∈ H^{r,p}`, then
`u ∈ H^{r+2,p}`, for every `1 ≤ p ≤ ∞`. -/
theorem memSobolev_add_two_of_laplacian {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hu : MemSobolev r p u) (hΔ : MemSobolev r p (Δ u)) : MemSobolev (r + 2) p u := by
  have h := hu.sub (hΔ.smul ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ))
  rw [Complex.coe_smul, ← besselPotential_two_apply, memSobolev_besselPotential_iff] at h
  rwa [add_comm]

/-- `L²`-based form: `u ∈ H^{r+2}` iff `u ∈ H^r` and `Δu ∈ H^r`. -/
theorem memSobolev_add_two_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℝ} {u : 𝓢'(E, F)} :
    MemSobolev (r + 2) 2 u ↔ MemSobolev r 2 u ∧ MemSobolev r 2 (Δ u) := by
  refine ⟨fun h ↦ ⟨h.mono (by linarith), ?_⟩, fun h ↦ memSobolev_add_two_of_laplacian h.1 h.2⟩
  simpa using h.laplacian

/-- The weak formulation of `-Δu = w` for `Lᵖ` functions: `∫ χ • w = ∫ (-Δχ) • u` for every
Schwartz test function `χ`. -/
theorem toTemperedDistribution_eq_neg_laplacian_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : Lp F p (volume : Measure E)} {w : Lp F q (volume : Measure E)} :
    (w : 𝓢'(E, F)) = -Δ (u : 𝓢'(E, F)) ↔
      ∀ χ : 𝓢(E, ℂ), ∫ x, χ x • w x = ∫ x, (-(Δ χ) x) • u x := by
  refine ⟨fun h χ ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun T : 𝓢'(E, F) ↦ T χ) h
    simpa [integral_neg] using this
  · ext χ
    simpa [integral_neg] using h χ

/-- **Whole-space `Lᵖ` regularity of the Laplacian.** If `u, w ∈ Lᵖ` satisfy `∫ χ • w = ∫ (-Δχ) • u`
for every Schwartz `χ` (`-Δu = w` in the sense of distributions), then `u ∈ H^{2,p}`. -/
theorem memSobolev_two_of_weak_neg_laplacian {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u w : Lp F p (volume : Measure E)}
    (hweak : ∀ χ : 𝓢(E, ℂ), ∫ x, χ x • w x = ∫ x, (-(Δ χ) x) • u x) :
    MemSobolev 2 p (u : 𝓢'(E, F)) := by
  have h := toTemperedDistribution_eq_neg_laplacian_iff.2 hweak
  have hΔ : Δ (u : 𝓢'(E, F)) = ((-w : Lp F p volume) : 𝓢'(E, F)) := by
    rw [coe_lp_neg, h, neg_neg]
  simpa using memSobolev_add_two_of_laplacian (r := 0) (memSobolev_zero_iff.2 ⟨u, rfl⟩)
    (memSobolev_zero_iff.2 ⟨-w, hΔ⟩)

end Distribution

/-! ### The Laplacian on `L²` -/

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- If `Δu = w` in the sense of distributions for `u, w ∈ L²`, then `𝓕w = -4π²‖ξ‖² 𝓕u` a.e. -/
theorem fourier_ae_eq_of_laplacian {u w : Lp F 2 (volume : Measure E)}
    (h : (w : 𝓢'(E, F)) = Δ (u : 𝓢'(E, F))) :
    (𝓕 w : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (laplacianSymbol ξ : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  refine ae_eq_smul_of_smulLeftCLM_toTemperedDistribution_eq hasTemperateGrowth_laplacianSymbol
    (Eq.symm ?_)
  rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq, h,
    fourier_laplacian_eq_smulLeftCLM]

/-- **The Laplacian is symmetric on `L²`**: if `Δu = w` and `Δu' = w'` in the sense of
distributions, with `u, w, u', w' ∈ L²`, then `⟪w, u'⟫ = ⟪u, w'⟫`. -/
theorem inner_eq_inner_of_laplacian {u w u' w' : Lp F 2 (volume : Measure E)}
    (h : (w : 𝓢'(E, F)) = Δ (u : 𝓢'(E, F))) (h' : (w' : 𝓢'(E, F)) = Δ (u' : 𝓢'(E, F))) :
    ⟪w, u'⟫ = ⟪u, w'⟫ := by
  rw [← Lp.inner_fourier_eq w, ← Lp.inner_fourier_eq u, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ae_eq_of_laplacian h, fourier_ae_eq_of_laplacian h']
    with ξ hξ hξ'
  rw [hξ, hξ', inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- **Weak Laplacian on the Fourier side.** If `u, w ∈ L²` satisfy `∫ χ • w = ∫ (-Δχ) • u` for
every Schwartz `χ` (`-Δu = w` in the sense of distributions), then `𝓕w = 4π²‖ξ‖² 𝓕u` a.e. -/
theorem fourier_ae_eq_of_weak_neg_laplacian {u w : Lp F 2 (volume : Measure E)}
    (hweak : ∀ χ : 𝓢(E, ℂ), ∫ x, χ x • w x = ∫ x, (-(Δ χ) x) • u x) :
    (𝓕 w : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ := by
  have h := toTemperedDistribution_eq_neg_laplacian_iff.2 hweak
  have hΔ : ((-w : Lp F 2 volume) : 𝓢'(E, F)) = Δ (u : 𝓢'(E, F)) := by
    rw [coe_lp_neg, h, neg_neg]
  filter_upwards [fourier_ae_eq_of_laplacian hΔ, Lp.coeFn_neg (𝓕 w : Lp F 2 volume)]
    with ξ hξ hneg
  rw [FourierTransform.fourier_neg, hneg, Pi.neg_apply] at hξ
  rw [← neg_neg ((𝓕 w : Lp F 2 volume) ξ), hξ, ← neg_smul, laplacianSymbol]
  congr 1
  push_cast
  ring

end L2

namespace BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {s t : ℝ}

/-! ### The Laplacian `H^s → H^t` -/

section Laplacian

/-- If `v ∈ H^t` represents `Δu` for `u ∈ H^s`, then `⟨ξ⟩^t 𝓕v = ⟨ξ⟩^{t-s} (-4π²‖ξ‖²) ⟨ξ⟩^s 𝓕u`
a.e. -/
theorem weightedFourier_ae_eq_of_eq_laplacian {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} (hv : v.toDistribution = Δ u.toDistribution) :
    weightedFourier v =ᵐ[volume] fun ξ ↦
      ((((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) : ℝ) : ℂ) * laplacianSymbol ξ) • weightedFourier u ξ :=
  weightedFourier_ae_eq_of_fourier_eq hasTemperateGrowth_laplacianSymbol
    (by rw [hv, fourier_laplacian_eq_smulLeftCLM])

/-- If `v ∈ H^t` represents `Δu` for `u ∈ H^s`, then `𝓕v = -4π²‖ξ‖² 𝓕u` a.e. -/
theorem fourierRep_ae_eq_of_eq_laplacian {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} (hv : v.toDistribution = Δ u.toDistribution) :
    (fourierRep v : E → F) =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • fourierRep u ξ :=
  fourierRep_ae_eq_of_fourier_eq hasTemperateGrowth_laplacianSymbol
    (by rw [hv, fourier_laplacian_eq_smulLeftCLM])

/-- If `v ∈ H^t` represents `Δu` for `u ∈ H^s` and `t + 2 ≤ s`, then `‖v‖_{H^t} ≤ 4π² ‖u‖_{H^s}`. -/
theorem norm_le_of_eq_laplacian (hts : t + 2 ≤ s) {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} (hv : v.toDistribution = Δ u.toDistribution) :
    ‖v‖ ≤ 4 * π ^ 2 * ‖u‖ := by
  rw [← norm_weightedFourier, ← norm_weightedFourier]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [weightedFourier_ae_eq_of_eq_laplacian hv] with ξ hξ
  rw [hξ, norm_smul]
  gcongr
  exact norm_rpow_mul_laplacianSymbol_le (by linarith) ξ

variable (E F) in
/-- The Laplacian `H^s → H^t` for `t + 2 ≤ s`, as a linear map. -/
def laplacianₗ (h : t + 2 ≤ s) : BesselPotentialSpace E F s 2 →ₗ[ℂ] BesselPotentialSpace E F t 2
    where
  toFun u := ofMemSobolev (u.memSobolev.laplacian.mono (by linarith))
  map_add' u v := by
    ext1
    simpa using map_add (LineDeriv.laplacianCLM ℂ E 𝓢'(E, F)) u.toDistribution v.toDistribution
  map_smul' c u := by
    ext1
    simp only [toDistribution_ofMemSobolev, toDistribution_smul, RingHom.id_apply]
    rw [← laplacianCLM_apply, ← laplacianCLM_apply u.toDistribution, map_smul]

variable (E F) in
/-- **The Laplacian on Bessel potential spaces**: `Δ : H^s(E; F) →L[ℂ] H^t(E; F)` for `t + 2 ≤ s`,
of norm at most `4π²` (`opNorm_laplacian_le`). -/
def laplacian (h : t + 2 ≤ s) : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F t 2 :=
  (laplacianₗ E F h).mkContinuous (4 * π ^ 2) fun _ ↦ norm_le_of_eq_laplacian h rfl

/-- `laplacian` is the distributional Laplacian. -/
@[simp]
theorem toDistribution_laplacian (h : t + 2 ≤ s) (u : BesselPotentialSpace E F s 2) :
    (laplacian E F h u).toDistribution = Δ u.toDistribution :=
  rfl

/-- **`‖Δu‖_{H^t} ≤ 4π² ‖u‖_{H^s}`** for `t + 2 ≤ s`. -/
theorem norm_laplacian_le (h : t + 2 ≤ s) (u : BesselPotentialSpace E F s 2) :
    ‖laplacian E F h u‖ ≤ 4 * π ^ 2 * ‖u‖ :=
  norm_le_of_eq_laplacian h rfl

/-- If `t + 2 ≤ s`, then the norm of `laplacian E F h` is bounded above by `4 * π ^ 2`. -/
theorem opNorm_laplacian_le (h : t + 2 ≤ s) : ‖laplacian E F h‖ ≤ 4 * π ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **`⟨ξ⟩^t 𝓕(Δu) = ⟨ξ⟩^{t-s} (-4π²‖ξ‖²) ⟨ξ⟩^s 𝓕u`** a.e. (the `L²` form). -/
theorem weightedFourier_laplacian (h : t + 2 ≤ s) (u : BesselPotentialSpace E F s 2) :
    weightedFourier (laplacian E F h u) =ᵐ[volume] fun ξ ↦
      ((((1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) : ℝ) : ℂ) * laplacianSymbol ξ) • weightedFourier u ξ :=
  weightedFourier_ae_eq_of_eq_laplacian rfl

/-- **`𝓕(Δu) = -4π²‖ξ‖² 𝓕u`** a.e., for `u ∈ H^s`. -/
theorem fourierRep_laplacian (h : t + 2 ≤ s) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (laplacian E F h u) : E → F) =ᵐ[volume]
      fun ξ ↦ (laplacianSymbol ξ : ℂ) • fourierRep u ξ :=
  fourierRep_ae_eq_of_eq_laplacian rfl

/-- For `u ∈ H^s` and `t + 2 ≤ s`, `-4π²‖ξ‖² 𝓕u ∈ L²((1 + ‖ξ‖²)^t dξ)`. -/
theorem memLp_laplacianSymbol_smul_fourierRep (h : t + 2 ≤ s) (u : BesselPotentialSpace E F s 2) :
    MemLp (fun ξ ↦ (laplacianSymbol ξ : ℂ) • fourierRep u ξ) 2 (hsMeasure E t) :=
  (Lp.memLp (fourierRep (laplacian E F h u))).ae_eq
    ((hsMeasure_absolutelyContinuous t).ae_le (fourierRep_laplacian h u))

/-- **The Fourier side of the resolvent equation**: if `v ∈ H^t` represents `c u - Δu` for
`u ∈ H^s`, then `𝓕v = (c + 4π²‖ξ‖²) 𝓕u` a.e. -/
theorem fourierRep_smul_sub_laplacian (c : ℂ) {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2}
    (hv : v.toDistribution = c • u.toDistribution - Δ u.toDistribution) :
    (fourierRep v : E → F) =ᵐ[volume]
      fun ξ ↦ (c - (laplacianSymbol ξ : ℂ)) • fourierRep u ξ := by
  refine fourierRep_ae_eq_of_fourier_eq (g := fun ξ ↦ c - (laplacianSymbol ξ : ℂ))
    ((Function.HasTemperateGrowth.const c).sub hasTemperateGrowth_laplacianSymbol) ?_
  have hc : (fun ξ : E ↦ c - (laplacianSymbol ξ : ℂ)) =
      (fun _ ↦ c) - fun ξ ↦ (laplacianSymbol ξ : ℂ) := rfl
  rw [hc, smulLeftCLM_sub (by fun_prop) hasTemperateGrowth_laplacianSymbol, sub_apply,
    smulLeftCLM_const, hv, sub_eq_add_neg, FourierTransform.fourier_add,
    FourierTransform.fourier_neg, fourier_smul, fourier_laplacian_eq_smulLeftCLM, ← sub_eq_add_neg]

/-- On Schwartz functions, `laplacian` is the classical Laplacian. -/
@[simp]
theorem laplacian_ofSchwartz (h : t + 2 ≤ s) (φ : 𝓢(E, F)) :
    laplacian E F h (ofSchwartz φ) = ofSchwartz (Δ φ) := by
  ext1
  simp

end Laplacian

/-! ### The Laplacian `H² → L²` -/

section L2

/-- For `u ∈ H²`, `-4π²‖ξ‖² 𝓕u ∈ L²`. -/
theorem memLp_laplacianSymbol_smul_fourierRep_two (u : BesselPotentialSpace E F 2 2) :
    MemLp (fun ξ ↦ (laplacianSymbol ξ : ℂ) • fourierRep u ξ) 2 volume := by
  simpa [hsMeasure_zero] using
    memLp_laplacianSymbol_smul_fourierRep (t := 0) (by norm_num) u

/-- On Schwartz functions, the Laplacian `H^s → L²` (`s ≥ 2`) is the classical Laplacian. -/
theorem besselLp_laplacian_ofSchwartz (h : (0 : ℝ) + 2 ≤ s) (φ : 𝓢(E, F)) :
    besselLp (laplacian E F h (ofSchwartz φ)) = (Δ φ).toLp 2 := by
  refine injective_lp_toTemperedDistribution ?_
  beta_reduce
  rw [← toDistribution_eq_besselLp_of_zero, laplacian_ofSchwartz, toDistribution_ofSchwartz,
    Lp.toTemperedDistribution_toLp_eq]

/-- **`𝓕(Δu) = -4π²‖ξ‖² 𝓕u`** for `u ∈ L² ∩ H^s` (`s ≥ 2`), with `Δu ∈ L²` and the `L²` Fourier
transform. -/
theorem fourier_besselLp_laplacian (h : (0 : ℝ) + 2 ≤ s) {u : Lp F 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, F))) :
    (𝓕 (besselLp (laplacian E F h (ofMemSobolev hu))) : Lp F 2 (volume : Measure E))
      =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • (𝓕 u : Lp F 2 (volume : Measure E)) ξ :=
  fourier_ae_eq_of_laplacian (by rw [← toDistribution_eq_besselLp_of_zero]; rfl)

/-- **The Laplacian is the weak Laplacian**: for `u ∈ L² ∩ H^s` (`s ≥ 2`) and every Schwartz
function `φ`, `⟪Δu, φ⟫_{L²} = ⟪u, Δφ⟫_{L²}`. -/
theorem inner_besselLp_laplacian_toLp (h : (0 : ℝ) + 2 ≤ s) {u : Lp F 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, F))) (φ : 𝓢(E, F)) :
    ⟪besselLp (laplacian E F h (ofMemSobolev hu)), φ.toLp 2⟫ = ⟪u, (Δ φ).toLp 2⟫ := by
  refine inner_eq_inner_of_laplacian (by rw [← toDistribution_eq_besselLp_of_zero]; rfl) ?_
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
    laplacian_toTemperedDistributionCLM_eq]

end L2

/-! ### The estimate `‖u‖_{H^{r+2,p}} ≤ ‖u‖_{H^{r,p}} + (2π)⁻² ‖Δu‖_{H^{r,p}}` -/

section Estimate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {r : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `J^{r+2} u = J^r u - (2π)⁻² J^r Δu`, in terms of the `Lᵖ` functions `besselLp`. -/
theorem besselLp_eq_sub_laplacian {u : BesselPotentialSpace E F (r + 2) p}
    {u₁ w : BesselPotentialSpace E F r p} (hu₁ : u₁.toDistribution = u.toDistribution)
    (hw : w.toDistribution = Δ u.toDistribution) :
    besselLp u = besselLp u₁ - ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) • besselLp w := by
  rw [besselLp_eq_iff, coe_lp_sub, coe_lp_smul, ← besselPotential_toDistribution,
    ← besselPotential_toDistribution, hu₁, hw, ← map_smul, ← map_sub, Complex.coe_smul,
    ← besselPotential_two_apply, besselPotential_besselPotential_apply, add_comm 2 r]

/-- **The `H^{r+2,p}` norm is controlled by `u` and `Δu` in `H^{r,p}`**:
`‖u‖_{H^{r+2,p}} ≤ ‖u‖_{H^{r,p}} + (2π)⁻² ‖Δu‖_{H^{r,p}}`. -/
theorem norm_le_norm_add_norm_laplacian {u : BesselPotentialSpace E F (r + 2) p}
    {u₁ w : BesselPotentialSpace E F r p} (hu₁ : u₁.toDistribution = u.toDistribution)
    (hw : w.toDistribution = Δ u.toDistribution) :
    ‖u‖ ≤ ‖u₁‖ + ((2 * π) ^ 2)⁻¹ * ‖w‖ := by
  rw [norm_def, besselLp_eq_sub_laplacian hu₁ hw, norm_def, norm_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end Estimate

end BesselPotentialSpace

end PDEResLib

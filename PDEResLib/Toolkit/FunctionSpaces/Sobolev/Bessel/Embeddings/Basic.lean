import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.FourierL2Integrable

/-!
# Sobolev embeddings `H^s ⊂ C₀` (`s > d/2`) and `H^s ⊂ Cⁿ` (`s > n + d/2`)

Let `F` be a complex Hilbert space, `d = dim E`, and `u ∈ H^s = H^{s,2}(E; F)`
(`PDEResLib.BesselPotentialSpace`, built on Mathlib's `MemSobolev`), with Fourier transform
`fourierRep u ∈ L²((1 + ‖ξ‖²)^s dξ)` (Mathlib's normalization `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`).
By Cauchy–Schwarz,

`∫ ‖ξ‖^k ‖𝓕u(ξ)‖ dξ ≤ (∫ (1 + ‖ξ‖²)^{k - s} dξ)^{1/2} ‖u‖_{H^s}`,

which is finite for `d < 2(s - k)`. Hence the inverse Fourier integral `𝓕⁻ (fourierRep u)` is a
continuous function vanishing at infinity (Riemann–Lebesgue), of class `Cⁿ` when `d < 2(s - n)`, and
it represents `u`.

## Main definitions

* `PDEResLib.sobolevEmbeddingConst E s = (∫ (1 + ‖ξ‖²)^{-s} dξ)^{1/2}`, finite for `d < 2s`
  (`sobolevEmbeddingConst_lt_top`).
* `BesselPotentialSpace.toZeroAtInfty hs : H^s →L[ℂ] C₀(E, F)` for `d < 2s`: the Sobolev embedding
  as a continuous linear map, `u ↦ 𝓕⁻ (fourierRep u)`, with `‖toZeroAtInfty hs‖ ≤ C_{E,s}`.

## Main results

* `PDEResLib.lintegral_pow_mul_enorm_le`: the Cauchy–Schwarz inequality above, for any `G : E → F`;
  `PDEResLib.integrable_pow_mul_of_lintegral_lt_top`: the moments `‖ξ‖^k ‖G(ξ)‖` are integrable if
  `∫ (1 + ‖ξ‖²)^s ‖G‖² < ∞` and `d < 2(s - k)`.
* `BesselPotentialSpace.integrable_pow_mul_fourierRep`, `integrable_fourierRep`,
  `lintegral_enorm_fourierRep_le` (`‖𝓕u‖_{L¹} ≤ C_{E,s} ‖u‖_{H^s}`).
* `BesselPotentialSpace.toDistribution_apply_eq_integral`: if `𝓕u` is integrable, then `u` is the
  function `𝓕⁻ (fourierRep u)`.
* **Sobolev embedding `H^s ⊂ C₀ ∩ L^∞`, `s > d/2`**: `BesselPotentialSpace.exists_continuous_rep`
  (a continuous representative vanishing at infinity with `‖g(x)‖ ≤ C_{E,s} ‖u‖_{H^s}`),
  `toZeroAtInfty`, `norm_toZeroAtInfty_le`, `ae_eq_fourierInv_fourierRep` (an `Lᵖ` function in
  `H^s` agrees a.e. with the continuous representative), `eLpNorm_top_le`, and for Schwartz
  functions `enorm_apply_le_enorm_ofSchwartz` (`‖f(x)‖ ≤ C_{E,s} ‖f‖_{H^s}`).
* **Sobolev embedding `H^s ⊂ Cⁿ`, `s > n + d/2`**: `BesselPotentialSpace.contDiff_fourierInv` and
  `exists_contDiff_rep`; `contDiff_fourier_fourierRep` (`𝓕(𝓕u) ∈ Cⁿ`).
* **`⋂ₛ H^s ⊂ C^∞`**: `BesselPotentialSpace.exists_smooth_rep`, and for `Lᵖ` functions
  `exists_smooth_ae_eq`.

The continuous representative is compared with `Lᵖ` functions through
`PDEResLib.ae_eq_of_lp_toTemperedDistribution_eq` (`Sobolev/Basic/Distribution/Tempered.lean`).
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap ContDiff ZeroAtInfty
open FourierL2 (continuous_fourierInv_of_integrable)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The Sobolev embedding constant -/

section Constant

variable (E) in
/-- The **Sobolev embedding constant** `C_{E,s} = (∫ (1 + ‖ξ‖²)^{-s} dξ)^{1/2}`, finite for
`dim E < 2s` (`sobolevEmbeddingConst_lt_top`). -/
def sobolevEmbeddingConst (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s))) ^ (1 / 2 : ℝ)

/-- `∫ (1 + ‖ξ‖²)^{-s} dξ < ∞` for `dim E < 2s`. -/
theorem lintegral_one_add_norm_sq_rpow_neg_lt_top {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s)) < ⊤ := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) hs
  rw [show -(2 * s) / 2 = -s by ring] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- If `(Module.finrank ℝ E : ℝ) < 2 * s`, then `sobolevEmbeddingConst E s` is finite. -/
theorem sobolevEmbeddingConst_lt_top {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    sobolevEmbeddingConst E s < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_one_add_norm_sq_rpow_neg_lt_top hs).ne

end Constant

/-! ### Cauchy–Schwarz on the Fourier side -/

section CauchySchwarz

variable {F : Type*} [NormedAddCommGroup F]

/-- **Cauchy–Schwarz on the Fourier side, with a moment**:
`∫ ‖ξ‖^k ‖G‖ ≤ (∫ (1 + ‖ξ‖²)^{k - s})^{1/2} (∫ (1 + ‖ξ‖²)^s ‖G‖²)^{1/2}`. -/
theorem lintegral_pow_mul_enorm_le (s : ℝ) (k : ℕ) {G : E → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫⁻ ξ, ‖ξ‖ₑ ^ k * ‖G ξ‖ₑ ≤
      (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) - s))) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  set a : E → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (‖ξ‖ ^ k * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) with ha
  set b : E → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) * ‖G ξ‖ₑ with hb
  have hab : ∀ ξ, ‖ξ‖ₑ ^ k * ‖G ξ‖ₑ = (a * b) ξ := fun ξ ↦ by
    simp only [ha, hb, Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      one_add_norm_sq_rpow_mul_rpow, show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, mul_one,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have haM : AEMeasurable a volume := by fun_prop
  have hbM : AEMeasurable b volume := (by fun_prop : Measurable fun ξ : E ↦
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2))).aemeasurable.mul hG.enorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two haM hbM
  have ha2 : ∀ ξ, a ξ ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) - s)) := fun ξ ↦ by
    simp only [ha, ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have h1 : (‖ξ‖ ^ k) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) := by
      rw [Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    calc (‖ξ‖ ^ k * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ 2
        = (‖ξ‖ ^ k) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-s) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hpos.le]
          congr 2
          push_cast
          ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-s) := by gcongr
      _ = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) - s) := by
          rw [one_add_norm_sq_rpow_mul_rpow, sub_eq_add_neg]
  have hb2 : ∀ ξ, b ξ ^ (2 : ℝ) = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2 := fun ξ ↦ by
    simp only [hb, ENNReal.rpow_two]
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 3
    push_cast
    ring
  rw [lintegral_congr hab]
  refine h.trans ?_
  simp only [hb2, one_div]
  gcongr
  exact ha2 _

/-- **Moments of functions in `L²((1 + ‖ξ‖²)^s dξ)` are integrable**: if
`∫ (1 + ‖ξ‖²)^s ‖G‖² < ∞` and `dim E < 2(s - k)`, then `‖ξ‖^k ‖G(ξ)‖` is integrable. -/
theorem integrable_pow_mul_of_lintegral_lt_top {s : ℝ} {G : E → F}
    (hG : AEStronglyMeasurable G volume)
    (hfin : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2 < ⊤) {k : ℕ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - k)) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖G ξ‖) := by
  refine ⟨((continuous_norm.pow k).aestronglyMeasurable).mul hG.norm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he : ∀ ξ, ‖‖ξ‖ ^ k * ‖G ξ‖‖ₑ = ‖ξ‖ₑ ^ k * ‖G ξ‖ₑ := fun ξ ↦ by
    rw [enorm_mul, enorm_pow, enorm_norm, enorm_norm]
  simp_rw [he]
  refine (lintegral_pow_mul_enorm_le s k hG).trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have := lintegral_one_add_norm_sq_rpow_neg_lt_top (E := E) (s := s - k) hs
    rw [show -(s - (k : ℝ)) = (k : ℝ) - s by ring] at this
    exact this.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

end CauchySchwarz

section FourierInv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Riemann–Lebesgue**: the inverse Fourier integral tends to zero at infinity. -/
theorem tendsto_fourierInv_cocompact (G : E → F) :
    Tendsto (𝓕⁻ G) (cocompact E) (𝓝 0) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

/-- `‖𝓕⁻ G (x)‖ ≤ ∫ ‖G‖`. -/
theorem enorm_fourierInv_le (G : E → F) (x : E) : ‖𝓕⁻ G x‖ₑ ≤ ∫⁻ ξ, ‖G ξ‖ₑ := by
  rw [Real.fourierInv_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ ↦ ?_)
  rw [Circle.smul_def, enorm_smul, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one, one_mul]

/-- The inverse Fourier transform of `G₁` equals the inverse Fourier transform of `G₂`. -/
theorem fourierInv_congr_ae {G₁ G₂ : E → F} (h : G₁ =ᵐ[volume] G₂) : 𝓕⁻ G₁ = 𝓕⁻ G₂ := by
  funext x
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  rw [hξ]

/-- If `G₁` is integrable and `G₂` is integrable, then the inverse Fourier transform of `G₁ + G₂`
equals `𝓕⁻ G₁ + 𝓕⁻ G₂`. -/
theorem fourierInv_add_of_integrable {G₁ G₂ : E → F} (h₁ : Integrable G₁) (h₂ : Integrable G₂) :
    𝓕⁻ (G₁ + G₂) = 𝓕⁻ G₁ + 𝓕⁻ G₂ :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop) h₁ h₂

/-- The inverse Fourier transform of `c • G` equals `c • 𝓕⁻ G`. -/
theorem fourierInv_const_smul (c : ℂ) (G : E → F) : 𝓕⁻ (c • G) = c • 𝓕⁻ G :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ _

end FourierInv

namespace BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

/-! ### Integrability of the Fourier transform -/

section Integrability

/-- **Moments of the Fourier transform**: `‖ξ‖^k ‖𝓕u(ξ)‖ ∈ L¹` for `u ∈ H^s`, `d < 2(s - k)`. -/
theorem integrable_pow_mul_fourierRep (u : BesselPotentialSpace E F s 2) {k : ℕ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - k)) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖fourierRep u ξ‖) :=
  integrable_pow_mul_of_lintegral_lt_top (aestronglyMeasurable_fourierRep u)
    (lintegral_fourierRep_lt_top u) hs

/-- The Fourier transform of `u ∈ H^s` is integrable for `s > d/2`. -/
theorem integrable_fourierRep (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) : Integrable (fourierRep u : E → F) := by
  have h := integrable_pow_mul_fourierRep u (k := 0) (by simpa using hs)
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff (aestronglyMeasurable_fourierRep u)).1 h

/-- `‖𝓕u‖_{L¹} ≤ C_{E,s} ‖u‖_{H^s}`. -/
theorem lintegral_enorm_fourierRep_le (u : BesselPotentialSpace E F s 2) :
    ∫⁻ ξ, ‖fourierRep u ξ‖ₑ ≤ sobolevEmbeddingConst E s * ‖u‖ₑ := by
  have h := lintegral_pow_mul_enorm_le s 0 (aestronglyMeasurable_fourierRep u)
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub] at h
  refine h.trans_eq ?_
  rw [sobolevEmbeddingConst, ← enorm_sq_eq_lintegral, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end Integrability

/-! ### The continuous representative -/

section Continuous

/-- If the Fourier transform of `u ∈ H^s` is integrable, then `u` is the function
`𝓕⁻ (fourierRep u)`: `u(φ) = ∫ φ(x) • 𝓕⁻ (fourierRep u) (x) dx`. -/
theorem toDistribution_apply_eq_integral (u : BesselPotentialSpace E F s 2)
    (hu : Integrable (fourierRep u : E → F)) (φ : 𝓢(E, ℂ)) :
    u.toDistribution φ = ∫ x, φ x • 𝓕⁻ (fourierRep u : E → F) x := by
  calc u.toDistribution φ = 𝓕⁻ (𝓕 u.toDistribution) φ := by rw [fourierInv_fourier_eq]
    _ = ∫ ξ, 𝓕⁻ φ ξ • fourierRep u ξ := by
        rw [fourierInv_apply, fourier_apply_eq_integral]
    _ = _ := integral_fourierInv_smul_eq φ hu

/-- `‖𝓕⁻ (fourierRep u) (x)‖ ≤ C_{E,s} ‖u‖_{H^s}` (in `ℝ≥0∞`; the constant is finite for
`s > d/2`). -/
theorem enorm_fourierInv_fourierRep_le (u : BesselPotentialSpace E F s 2) (x : E) :
    ‖𝓕⁻ (fourierRep u : E → F) x‖ₑ ≤ sobolevEmbeddingConst E s * ‖u‖ₑ :=
  (enorm_fourierInv_le _ x).trans (lintegral_enorm_fourierRep_le u)

/-- If `(Module.finrank ℝ E : ℝ) < 2 * s`, then the norm of `𝓕⁻ (fourierRep u : E → F) x` is
bounded above by `(sobolevEmbeddingConst E s).toReal * ‖u‖`. -/
theorem norm_fourierInv_fourierRep_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) (x : E) :
    ‖𝓕⁻ (fourierRep u : E → F) x‖ ≤ (sobolevEmbeddingConst E s).toReal * ‖u‖ := by
  rw [← toReal_enorm, ← toReal_enorm u, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (sobolevEmbeddingConst_lt_top hs).ne
    enorm_ne_top) (enorm_fourierInv_fourierRep_le u x)

/-- **Sobolev embedding `H^s ⊂ C₀ ∩ L^∞` for `s > d/2`**: `u ∈ H^s` is given by a continuous
function `g` vanishing at infinity, with `‖g(x)‖ ≤ C_{E,s} ‖u‖_{H^s}` for all `x`; namely
`g = 𝓕⁻ (fourierRep u)`. -/
theorem exists_continuous_rep (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) :
    ∃ g : E → F, Continuous g ∧ Tendsto g (cocompact E) (𝓝 0) ∧
      (∀ x, ‖g x‖ ≤ (sobolevEmbeddingConst E s).toReal * ‖u‖) ∧
      ∀ φ : 𝓢(E, ℂ), u.toDistribution φ = ∫ x, φ x • g x :=
  ⟨_, continuous_fourierInv_of_integrable (integrable_fourierRep hs u),
    tendsto_fourierInv_cocompact _, norm_fourierInv_fourierRep_le hs u,
    toDistribution_apply_eq_integral u (integrable_fourierRep hs u)⟩

/-- For `s > d/2`, an `Lᵖ` function `f` which is the element `u` of `H^s` agrees a.e. with the
continuous representative `𝓕⁻ (fourierRep u)`. -/
theorem ae_eq_fourierInv_fourierRep (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp F p (volume : Measure E)} (h : u.toDistribution = (f : 𝓢'(E, F))) :
    (f : E → F) =ᵐ[volume] 𝓕⁻ (fourierRep u : E → F) :=
  ae_eq_of_lp_toTemperedDistribution_eq _
    (continuous_fourierInv_of_integrable (integrable_fourierRep hs u)).locallyIntegrable
    fun φ ↦ by rw [← h, toDistribution_apply_eq_integral u (integrable_fourierRep hs u)]

/-- **Sobolev embedding, `L^∞` bound**: `‖f‖_{L^∞} ≤ C_{E,s} ‖f‖_{H^s}` for `s > d/2` and an
`Lᵖ` function `f` which is the element `u` of `H^s`. -/
theorem eLpNorm_top_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp F p (volume : Measure E)} (h : u.toDistribution = (f : 𝓢'(E, F))) :
    eLpNorm (f : E → F) ⊤ volume ≤ sobolevEmbeddingConst E s * ‖u‖ₑ := by
  rw [eLpNorm_exponent_top (f := (f : E → F)) (Lp.aestronglyMeasurable f)]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_eq_fourierInv_fourierRep hs u h] with x hx
  rw [hx]
  exact enorm_fourierInv_fourierRep_le u x

/-- The Sobolev embedding for Schwartz functions: `‖f(x)‖ ≤ C_{E,s} ‖f‖_{H^s}` for every `x`
(in `ℝ≥0∞`; the constant is finite for `s > d/2`). -/
theorem enorm_apply_le_enorm_ofSchwartz (f : 𝓢(E, F)) (x : E) :
    ‖f x‖ₑ ≤ sobolevEmbeddingConst E s * ‖(ofSchwartz f : BesselPotentialSpace E F s 2)‖ₑ := by
  have h : f x = 𝓕⁻ (fourierRep (ofSchwartz f : BesselPotentialSpace E F s 2) : E → F) x := by
    rw [fourierInv_congr_ae (coeFn_fourierRep_ofSchwartz f), ← SchwartzMap.fourierInv_coe,
      fourierInv_fourier_eq]
  rw [h]
  exact enorm_fourierInv_fourierRep_le _ x

/-- The Sobolev embedding for Schwartz functions: `‖f(x)‖ ≤ C_{E,s} ‖f‖_{H^s}`, `s > d/2`. -/
theorem norm_apply_le_norm_ofSchwartz (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (f : 𝓢(E, F))
    (x : E) :
    ‖f x‖ ≤ (sobolevEmbeddingConst E s).toReal *
      ‖(ofSchwartz f : BesselPotentialSpace E F s 2)‖ := by
  rw [← toReal_enorm, ← toReal_enorm (ofSchwartz f : BesselPotentialSpace E F s 2),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (sobolevEmbeddingConst_lt_top hs).ne
    enorm_ne_top) (enorm_apply_le_enorm_ofSchwartz f x)

variable (F) in
/-- The Sobolev embedding `H^s ⊂ C₀`, `s > d/2`, as a linear map `u ↦ 𝓕⁻ (fourierRep u)`. -/
def toZeroAtInftyₗ (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    BesselPotentialSpace E F s 2 →ₗ[ℂ] C₀(E, F) where
  toFun u := ⟨⟨𝓕⁻ (fourierRep u : E → F),
    continuous_fourierInv_of_integrable (integrable_fourierRep hs u)⟩,
    tendsto_fourierInv_cocompact _⟩
  map_add' u v := by
    ext x
    have h : (fourierRep (u + v) : E → F) =ᵐ[volume] (fourierRep u : E → F) + fourierRep v := by
      rw [← fourierRepₗᵢ_apply, map_add]
      exact (absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_add _ _)
    simp only [ZeroAtInftyContinuousMap.coe_add, ZeroAtInftyContinuousMap.coe_mk,
      Pi.add_apply]
    rw [fourierInv_congr_ae h, fourierInv_add_of_integrable (integrable_fourierRep hs u)
      (integrable_fourierRep hs v), Pi.add_apply]
  map_smul' c u := by
    ext x
    have h : (fourierRep (c • u) : E → F) =ᵐ[volume] c • (fourierRep u : E → F) := by
      rw [← fourierRepₗᵢ_apply, map_smul]
      exact (absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_smul _ _)
    simp only [ZeroAtInftyContinuousMap.coe_smul, ZeroAtInftyContinuousMap.coe_mk,
      Pi.smul_apply, RingHom.id_apply]
    rw [fourierInv_congr_ae h, fourierInv_const_smul, Pi.smul_apply]

variable (F) in
/-- **Sobolev embedding `H^s ⊂ C₀`, `s > d/2`**, as a continuous linear map
`H^s(E; F) →L[ℂ] C₀(E, F)`, `u ↦ 𝓕⁻ (fourierRep u)`, of norm at most `C_{E,s}`
(`norm_toZeroAtInfty_le`); `toZeroAtInfty hs u` represents `u` (`toDistribution_apply_eq`). -/
def toZeroAtInfty (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    BesselPotentialSpace E F s 2 →L[ℂ] C₀(E, F) :=
  (toZeroAtInftyₗ F hs).mkContinuous (sobolevEmbeddingConst E s).toReal fun u ↦ by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    exact norm_fourierInv_fourierRep_le hs u x

/-- If `(Module.finrank ℝ E : ℝ) < 2 * s`, then `toZeroAtInfty F hs u x` equals `𝓕⁻ (fourierRep u
: E → F) x`. -/
theorem toZeroAtInfty_apply (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) (x : E) :
    toZeroAtInfty F hs u x = 𝓕⁻ (fourierRep u : E → F) x :=
  rfl

/-- `toZeroAtInfty hs u` is the function `u`. -/
theorem toDistribution_apply_eq (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) (φ : 𝓢(E, ℂ)) :
    u.toDistribution φ = ∫ x, φ x • toZeroAtInfty F hs u x :=
  toDistribution_apply_eq_integral u (integrable_fourierRep hs u) φ

/-- `‖u‖_{C₀} ≤ C_{E,s} ‖u‖_{H^s}`. -/
theorem norm_toZeroAtInfty_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    ‖toZeroAtInfty F (E := E) hs‖ ≤ (sobolevEmbeddingConst E s).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end Continuous

/-! ### `H^s ⊂ Cⁿ` for `s > n + d/2` and `⋂ H^s ⊂ C^∞` -/

section ContDiff

/-- **Sobolev embedding, Fourier side**: `𝓕(𝓕u) ∈ Cⁿ` for `u ∈ H^s` with `d < 2(s - n)`. -/
theorem contDiff_fourier_fourierRep (u : BesselPotentialSpace E F s 2) {n : ℕ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - n)) :
    ContDiff ℝ n (𝓕 (fourierRep u : E → F)) :=
  Real.contDiff_fourier (N := (n : ℕ∞)) fun k hk ↦ integrable_pow_mul_fourierRep u <| by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith

/-- **Sobolev embedding `H^s ⊂ Cⁿ`**: the representative `𝓕⁻ (fourierRep u)` of `u ∈ H^s` is `Cⁿ`
when `d < 2(s - n)`, i.e. `s > n + d/2`. -/
theorem contDiff_fourierInv (u : BesselPotentialSpace E F s 2) {n : ℕ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - n)) :
    ContDiff ℝ n (𝓕⁻ (fourierRep u : E → F)) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine Real.contDiff_fourier (N := (n : ℕ∞)) fun k hk ↦ ?_
  have := (integrable_pow_mul_fourierRep u (k := k) (by
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith)).comp_neg
  simpa only [norm_neg] using this

/-- **Sobolev embedding `H^s ⊂ Cⁿ`, `s > n + d/2`**: `u ∈ H^s` is given by a `Cⁿ` function. -/
theorem exists_contDiff_rep (u : BesselPotentialSpace E F s 2) {n : ℕ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * (s - n)) :
    ∃ g : E → F, ContDiff ℝ n g ∧ ∀ φ : 𝓢(E, ℂ), u.toDistribution φ = ∫ x, φ x • g x :=
  ⟨_, contDiff_fourierInv u hs, toDistribution_apply_eq_integral u
    (integrable_fourierRep (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) u)⟩

/-- **`⋂ₛ H^s ⊂ C^∞`**: a tempered distribution lying in every `H^s` is a `C^∞` function. -/
theorem exists_smooth_rep {u : 𝓢'(E, F)} (h : ∀ s : ℝ, MemSobolev s 2 u) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x • g x := by
  set u₀ : BesselPotentialSpace E F 0 2 := ofMemSobolev (h 0)
  have hrep : ∀ n : ℕ, ContDiff ℝ n (𝓕⁻ (fourierRep u₀ : E → F)) := fun n ↦ by
    set t : ℝ := n + Module.finrank ℝ E + 1
    set v : BesselPotentialSpace E F t 2 := ofMemSobolev (h t)
    rw [fourierInv_congr_ae (fourierRep_ae_eq u₀ v
      ((toDistribution_ofMemSobolev _).trans (toDistribution_ofMemSobolev _).symm))]
    exact contDiff_fourierInv v (by simp only [t]; linarith)
  have hint : Integrable (fourierRep u₀ : E → F) := by
    set v : BesselPotentialSpace E F (Module.finrank ℝ E + 1) 2 := ofMemSobolev (h _)
    exact (integrable_fourierRep (by linarith) v).congr (fourierRep_ae_eq v u₀
      ((toDistribution_ofMemSobolev _).trans (toDistribution_ofMemSobolev _).symm))
  exact ⟨_, contDiff_infty.2 hrep, toDistribution_apply_eq_integral u₀ hint⟩

/-- **`⋂ₛ H^s ⊂ C^∞` for `Lᵖ` functions**: an `Lᵖ` function lying in every `H^s` has a `C^∞`
representative. -/
theorem exists_smooth_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp F p (volume : Measure E)}
    (h : ∀ s : ℝ, MemSobolev s 2 (f : 𝓢'(E, F))) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (f : E → F) =ᵐ[volume] g := by
  obtain ⟨g, hg, hfg⟩ := exists_smooth_rep h
  exact ⟨g, hg, ae_eq_of_lp_toTemperedDistribution_eq f (hg.continuous.locallyIntegrable) hfg⟩

end ContDiff

end BesselPotentialSpace

end PDEResLib

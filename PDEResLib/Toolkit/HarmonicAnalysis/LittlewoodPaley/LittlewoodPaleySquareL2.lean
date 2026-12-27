import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleySquareFunction
import PDEResLib.Toolkit.HarmonicAnalysis.LittlewoodPaley.LittlewoodPaleyLinftyCounterexample
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Data.Int.Log
import Mathlib.Data.Int.Interval

/-!
# The `L²` bound for the smooth Littlewood–Paley square function

For a smooth Littlewood–Paley decomposition `ψ` (`LittlewoodPaleySquare.IsSmoothDecomposition ψ`:
`ψ̂` supported in the annulus `r₁ ≤ |ξ| ≤ r₂`) and an integrable `f` we prove

  `∫ (Sf)² = ∑_k ‖P_k f‖₂² ≤ A ‖f‖₂²`   (`IsSmoothDecomposition.lintegral_squareFunction_sq_le`),

in `ℝ≥0∞` (so no `L²` hypothesis on `f` is needed: for `f ∉ L²` the right side is `∞`). The route is
Plancherel on `L¹ ∩ L²`: `P_k f = ψ_k ⋆ f` is integrable (`integrable_proj`), its Fourier transform is
`ψ̂(2^{−k}ξ) f̂(ξ)` (`fourier_proj`, from `Real.fourier_mul_convolution_eq`), `‖P_k f‖₂ = ‖𝓕(P_k f)‖₂`
(`eLpNorm_fourier_eq_of_integrable`, from the library's `eLpNorm_fourierInv_eq_of_integrable`), and the
**bounded overlap** of the dilated annuli: for every `ξ` at most `⌊log₂(r₂/r₁)⌋ + 2` of the numbers
`ψ̂(2^{−k}ξ)`, `k ∈ ℤ`, are nonzero, so `∑_k |ψ̂(2^{−k}ξ)|² ≤ A := (⌊log₂(r₂/r₁)⌋ + 2) ‖ψ̂‖_∞²`
(`IsSmoothDecomposition.exists_tsum_fourier_sq_le`).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal Convolution

noncomputable section

namespace LittlewoodPaleySquare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Bounded overlap of the dilated annuli -/

/-- If `ψ̂(2^{−k} ξ) ≠ 0` then `k` lies in `[log₂(‖ξ‖/r₂), log₂(‖ξ‖/r₁)]`. -/
theorem IsSmoothDecomposition.mem_Icc_of_fourier_ne_zero {ψ : 𝓢(V, ℂ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : r₁ < r₂) (hsupp : ∀ ξ : V, 𝓕 ψ ξ ≠ 0 → r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂) {ξ : V} (hξ : ξ ≠ 0)
    {k : ℤ} (hk : 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ) ≠ 0) :
    k ∈ Finset.Icc (Int.log 2 (‖ξ‖ / r₂)) (Int.log 2 (‖ξ‖ / r₁)) := by
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hr₂' : 0 < r₂ := hr₁.trans hr₂
  obtain ⟨h1, h2⟩ := hsupp _ hk
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos _), zpow_neg] at h1 h2
  have hk2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
  rw [Finset.mem_Icc]
  constructor
  · -- `‖ξ‖ / r₂ ≤ 2^k`
    have : ‖ξ‖ / r₂ ≤ (2 : ℝ) ^ k := by
      rw [div_le_iff₀ hr₂']
      rw [inv_mul_eq_div, div_le_iff₀ hk2] at h2
      linarith
    calc Int.log 2 (‖ξ‖ / r₂) ≤ Int.log 2 ((2 : ℝ) ^ k) :=
          Int.log_mono_right (by positivity) this
      _ = k := Int.log_zpow one_lt_two k
  · -- `2^k ≤ ‖ξ‖ / r₁`
    rw [← Int.zpow_le_iff_le_log one_lt_two (by positivity), le_div_iff₀ hr₁]
    rw [le_inv_mul_iff₀ hk2] at h1
    push_cast
    linarith

/-- `log₂(‖ξ‖/r₁) − log₂(‖ξ‖/r₂) ≤ log₂(r₂/r₁) + 1`. -/
theorem log_div_sub_log_div_le {a r₁ r₂ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂) :
    Int.log 2 (a / r₁) - Int.log 2 (a / r₂) ≤ Int.log 2 (r₂ / r₁) + 1 := by
  have hr₂' : 0 < r₂ := hr₁.trans hr₂
  have hq : 0 < r₂ / r₁ := by positivity
  have h1 : (2 : ℝ) ^ Int.log 2 (a / r₁) ≤ a / r₁ := Int.zpow_log_le_self one_lt_two (by positivity)
  have h2 : a / r₂ < (2 : ℝ) ^ (Int.log 2 (a / r₂) + 1) := Int.lt_zpow_succ_log_self one_lt_two _
  have h3 : r₂ / r₁ < (2 : ℝ) ^ (Int.log 2 (r₂ / r₁) + 1) := Int.lt_zpow_succ_log_self one_lt_two _
  have key : (2 : ℝ) ^ Int.log 2 (a / r₁) <
      (2 : ℝ) ^ (Int.log 2 (a / r₂) + 1 + (Int.log 2 (r₂ / r₁) + 1)) := by
    rw [zpow_add₀ two_ne_zero]
    calc (2 : ℝ) ^ Int.log 2 (a / r₁) ≤ a / r₁ := h1
      _ = (a / r₂) * (r₂ / r₁) := by field_simp
      _ < (2 : ℝ) ^ (Int.log 2 (a / r₂) + 1) * (2 : ℝ) ^ (Int.log 2 (r₂ / r₁) + 1) :=
          mul_lt_mul'' h2 h3 (by positivity) hq.le
  have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp key
  omega

/-- **Bounded overlap**: for a smooth Littlewood–Paley decomposition,
`∑_k ‖ψ̂(2^{−k} ξ)‖² ≤ A` uniformly in `ξ`. -/
theorem IsSmoothDecomposition.exists_tsum_fourier_sq_le {ψ : 𝓢(V, ℂ)}
    (h : IsSmoothDecomposition ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ξ : V,
      ∑' k : ℤ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 ≤ ENNReal.ofReal A := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hsupp⟩ := h.annular
  set M : ℝ := SchwartzMap.seminorm ℂ 0 0 (𝓕 ψ)
  have hM : 0 ≤ M := apply_nonneg _ _
  set L : ℕ := (Int.log 2 (r₂ / r₁) + 2).toNat
  refine ⟨L * M ^ 2, by positivity, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have : ∀ k : ℤ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • (0 : V))‖ₑ ^ 2 = 0 := fun k => by
      rw [smul_zero, h.fourier_zero]; simp
    rw [tsum_congr this, tsum_zero]
    exact bot_le
  · set s := Finset.Icc (Int.log 2 (‖ξ‖ / r₂)) (Int.log 2 (‖ξ‖ / r₁))
    have hvan : ∀ k ∉ s, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 = 0 := by
      intro k hk
      by_contra hne
      refine hk (IsSmoothDecomposition.mem_Icc_of_fourier_ne_zero hr₁ hr₂ hsupp hξ ?_)
      intro h0
      exact hne (by rw [h0]; simp)
    have hcard : s.card ≤ L := by
      rw [Int.card_Icc]
      have := log_div_sub_log_div_le (norm_pos_iff.mpr hξ) hr₁ hr₂
      omega
    have hterm : ∀ k ∈ s, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
      intro k _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℂ (𝓕 ψ) _) 2)
    calc ∑' k : ℤ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2
        = ∑ k ∈ s, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 := tsum_eq_sum hvan
      _ ≤ s.card • ENNReal.ofReal (M ^ 2) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal (M ^ 2) := nsmul_eq_mul _ _
      _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal (M ^ 2) := by gcongr
      _ = ENNReal.ofReal (L * M ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-! ### Fourier transform of the pieces on `L¹` -/

/-- `P_k f = ψ_k ⋆ f` is integrable for integrable `f`. -/
theorem integrable_proj (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) :
    Integrable (proj ψ k f) := by
  rw [proj_eq_convolution]
  exact (dilatedKernel ψ k).integrable.integrable_convolution _ hf

/-- `𝓕(P_k f)(ξ) = ψ̂(2^{−k} ξ) f̂(ξ)` for integrable `f`. -/
theorem fourier_proj (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) (ξ : V) :
    𝓕 (proj ψ k f) ξ = 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ) * 𝓕 f ξ := by
  rw [proj_eq_convolution, Real.fourier_mul_convolution_eq (dilatedKernel ψ k).integrable hf]
  exact congrArg (· * 𝓕 f ξ) (fourier_dilatedKernel ψ k ξ)

/-- **Plancherel on `L¹`**: `‖𝓕 H‖₂ = ‖H‖₂` (in `ℝ≥0∞`) for integrable `H`. -/
theorem eLpNorm_fourier_eq_of_integrable {H : V → ℂ} (hH : Integrable H) :
    eLpNorm (𝓕 H) 2 volume = eLpNorm H 2 volume := by
  have hneg : MeasurePreserving (fun x : V => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hG : Integrable (fun x : V => H (-x)) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hH).comp_measurePreserving hneg)
  have e : 𝓕 H = 𝓕⁻ (fun x : V => H (-x)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext x
    rw [neg_neg]
  rw [e, ConvolutionL2.eLpNorm_fourierInv_eq_of_integrable hG]
  exact eLpNorm_comp_measurePreserving hH.aestronglyMeasurable hneg

/-- `∫ ‖g‖² = ∫ ‖𝓕 g‖²` for integrable `g`, as an identity of lower Lebesgue integrals. -/
theorem lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq {H : V → ℂ} (hH : Integrable H) :
    ∫⁻ x, ‖H x‖ₑ ^ 2 = ∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2 := by
  have h := eLpNorm_fourier_eq_of_integrable hH
  have hc : Continuous (𝓕 H) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner (𝕜 := ℝ) (E := V)) hH
  rw [ConvolutionL2.eLpNorm_two_eq hc.aestronglyMeasurable,
    ConvolutionL2.eLpNorm_two_eq hH.aestronglyMeasurable] at h
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have := congrArg (fun a : ℝ≥0∞ => a ^ (2 : ℝ)) h
  simp only [h2] at this
  simp only [ENNReal.rpow_two] at this
  exact this.symm

/-- `‖P_k f‖₂² = ∫ |ψ̂(2^{−k}ξ)|² |f̂(ξ)|² dξ` for integrable `f`. -/
theorem lintegral_enorm_proj_sq (ψ : 𝓢(V, ℂ)) (k : ℤ) {f : V → ℂ} (hf : Integrable f) :
    ∫⁻ x, ‖proj ψ k f x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 := by
  rw [lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq (integrable_proj ψ k hf)]
  refine lintegral_congr fun ξ => ?_
  rw [fourier_proj ψ k hf, enorm_mul, mul_pow]

/-! ### The `L²` bound -/

/-- **The `L²` bound**: `∫ (Sf)² ≤ A ∫ |f|²` for every integrable `f` (in `ℝ≥0∞`). -/
theorem IsSmoothDecomposition.lintegral_squareFunction_sq_le {ψ : 𝓢(V, ℂ)}
    (h : IsSmoothDecomposition ψ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : V → ℂ, Integrable f →
      ∫⁻ x, squareFunction ψ f x ^ 2 ≤ ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := h.exists_tsum_fourier_sq_le
  refine ⟨A, hA0, fun f hf => ?_⟩
  have hmeas₁ : ∀ k : ℤ, AEMeasurable (fun x => ‖proj ψ k f x‖ₑ ^ 2) volume := fun k =>
    ((continuous_proj_of_integrable ψ k hf).measurable.enorm.pow_const 2).aemeasurable
  have hmeas₂ : ∀ k : ℤ,
      AEMeasurable (fun ξ => ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2) volume := fun k => by
    have h1 : Continuous fun ξ : V => 𝓕 ψ ((2 : ℝ) ^ (-k) • ξ) :=
      (𝓕 ψ).continuous.comp (continuous_const_smul _)
    have h2 : Continuous (𝓕 f) := FourierL2.continuous_fourier_of_integrable hf
    exact ((h1.measurable.enorm.pow_const 2).mul (h2.measurable.enorm.pow_const 2)).aemeasurable
  calc ∫⁻ x, squareFunction ψ f x ^ 2
      = ∫⁻ x, ∑' k : ℤ, ‖proj ψ k f x‖ₑ ^ 2 := by
        refine lintegral_congr fun x => ?_
        exact squareFunction_sq ψ f x
    _ = ∑' k : ℤ, ∫⁻ x, ‖proj ψ k f x‖ₑ ^ 2 := lintegral_tsum hmeas₁
    _ = ∑' k : ℤ, ∫⁻ ξ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 := by
        refine tsum_congr fun k => ?_
        exact lintegral_enorm_proj_sq ψ k hf
    _ = ∫⁻ ξ, ∑' k : ℤ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2 * ‖𝓕 f ξ‖ₑ ^ 2 :=
        (lintegral_tsum hmeas₂).symm
    _ = ∫⁻ ξ, (∑' k : ℤ, ‖𝓕 ψ ((2 : ℝ) ^ (-k) • ξ)‖ₑ ^ 2) * ‖𝓕 f ξ‖ₑ ^ 2 := by
        refine lintegral_congr fun ξ => ?_
        exact ENNReal.tsum_mul_right
    _ ≤ ∫⁻ ξ, ENNReal.ofReal A * ‖𝓕 f ξ‖ₑ ^ 2 := by
        refine lintegral_mono fun ξ => ?_
        gcongr
        exact hA ξ
    _ = ENNReal.ofReal A * ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        rw [lintegral_enorm_sq_eq_lintegral_enorm_fourier_sq hf]

end LittlewoodPaleySquare

end

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Homogeneous
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel

/-!
# `W^{s,2}(E) = H^s(E)`: the fractional seminorm on the Fourier side

Let `E` be a finite-dimensional real inner-product space of dimension `n` with Lebesgue measure,
`F` a complex Hilbert space, and `s ≥ 0` a real order, `s = k + σ` with `k = ⌊s⌋₊` and
`σ = Int.fract s`. For noninteger `s`, the homogeneous seminorm of real order
(`PDEResLib.homogeneousWspENorm`, the Gagliardo seminorm of `D^k f` in the Frobenius norm) is a
Fourier multiplier norm: for every `f ∈ L²(E; F)`,

`[D^k f]_{W^{σ,2}(E)} = c_{n,σ}^{1/2} (2π)^k ‖f‖_{Ḣˢ}`,  `c_{n,σ} = fracFourierConst n σ`,

as extended reals (both sides are infinite together). Consequently the fractional Sobolev space
`W^{s,2}(E; F)` (`PDEResLib.MemWsp volume ⊤ 2 s`) is Mathlib's Bessel potential space
`H^s = H^{s,2}` (`TemperedDistribution.MemSobolev s 2`). These are theorems about the single
definition of `H^s`; nothing here defines a second one.

## Main results

* `fracDiffENorm_two_sq_eq`: `[f]²_{W^{σ,2}(E)} = c_{n,σ} ‖f‖²_{Ḣ^σ}` for `f ∈ L²(E; F)` and every
  real `σ` (the Gagliardo seminorm of `f` itself).
* `MemWkp.fracDiffENorm_two_sq_eq`: `[D^k f]²_{W^{σ,2}} = c_{n,σ} (2π)^{2k} ‖f‖²_{Ḣ^{k+σ}}` for
  `f ∈ W^{k,2}(E; F)` and `σ ≥ 0`.
* `homogeneousWspENorm_two_eq_of_mem_Ioo` (order `0 < s < 1`, `f ∈ L²`),
  `MemWkp.homogeneousWspENorm_two_eq` (`f ∈ W^{k,2}`) and **`homogeneousWspENorm_two_eq`**
  (every `f ∈ L²`, every noninteger `s ≥ 0`):
  `homogeneousWspENorm volume ⊤ 2 s f = c_{n,σ}^{1/2} (2π)^k ‖f‖_{Ḣˢ}`.
* **`memWsp_two_iff_memSobolev`**: `W^{s,2}(E; F) = H^s(E; F)` for `f ∈ L²` and every real `s ≥ 0`
  (integer or not), `memWsp_two_iff_memSobolev_ofReal` for real functions (through
  `memWsp_ofReal_iff`), and `memWsp_two_iff_homogeneousWspENorm_lt_top`
  (`W^{s,2} = L² ∩ Ẇ^{s,2}`: only the top-order seminorm needs to be finite).
* Linear isometries `L` of the values (any measure, open set and exponent):
  `MemWkp.linearIsometry_comp` and `MemWsp.linearIsometry_comp` (`L ∘ f` is in the same space as
  `f`), `MemWkp.weakIteratedFDeriv_linearIsometry_comp` (`D^j (L ∘ f) = L ∘ D^j f`).
* Mollification (any additive Haar measure, `1 ≤ p < ∞`):
  `homogeneousWspENorm_normed_convolution_le` (mollifying does not increase the seminorm, from
  `fracDiffENorm_normed_convolution_le`). The lower semicontinuity of `‖·‖_{Ḣᵗ}` along `L²`
  convergence (`homogeneousSobolevENorm_le_of_tendsto`) and `L² ∩ Ḣˢ ⊆ Hᵏ`
  (`memWkp_of_homogeneousSobolevENorm_lt_top`) are in `Sobolev/Bessel/Homogeneous/Basic.lean`.

## Implementation notes

* The case `k = 0` is the translation form of the Gagliardo seminorm
  (`fracDiffENorm_rpow_eq_lintegral_translation`) combined with the Fourier formula
  `lintegral_lintegral_enorm_sub_comp_add_right_sq` (`Sobolev/Fractional/Fourier/Kernel.lean`).
* For `k ≥ 1`, `D^k f` takes values in `FrobeniusMultilinear E F k`, which is only a real
  inner-product space, so the Fourier side cannot be applied to it directly. Instead the
  Frobenius norm is expanded in the basis `b = stdOrthonormalBasis ℝ E`
  (`‖A‖² = Σ_t ‖A (b ∘ t)‖²`), and each component `D^k f (b ∘ t)`, an `F`-valued `L²` function with
  Fourier transform `∏ᵢ 2πi⟪ξ, b_{tᵢ}⟫ 𝓕f`, is handled by the case `k = 0`. Summing,
  `Σ_t ∏ᵢ (2π⟪ξ, b_{tᵢ}⟫)² = (2π‖ξ‖)^{2k}`.
* If `f ∈ L²` has weak differentials up to order `k` but `D^k f ∉ L²`, then `‖f‖_{Ḣˢ} = ∞`, and
  the seminorm is infinite too: the mollifications `ρ_n ⋆ f` are in `W^{k,2}`, have seminorm at
  most that of `f`, and converge to `f` in `L²`, where `‖·‖_{Ḣˢ}` is lower semicontinuous.
* The constant is `(2π)^k` because Mathlib's Fourier transform is `2π`-normalized; it is
  `ENNReal.ofReal ((2 * π) ^ k)`, as in `homogeneousWkpENorm_eq_two_pi_pow_mul`.
* For integer `s` the seminorm is `homogeneousWkpENorm` and the corresponding identity is
  `homogeneousWkpENorm_eq_two_pi_pow_mul` (`c_{n,0} = ∞` for `n ≥ 1`, so the formula above does
  not apply).
-/

open MeasureTheory TopologicalSpace Filter Set TemperedDistribution FourierTransform
open scoped ENNReal SchwartzMap Real RealInnerProductSpace Convolution ContDiff Topology

noncomputable section

namespace PDEResLib

open FrobeniusMultilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : E → F}

/-! ### The Gagliardo seminorm of order `σ` on the Fourier side -/

section Seminorm

/-- **The Gagliardo seminorm on the Fourier side**: for `f ∈ L²(E; F)` and every real `σ`,
`[f]²_{W^{σ,2}(E)} = c_{n,σ} ‖f‖²_{Ḣ^σ}` with `c_{n,σ} = fracFourierConst n σ` (both sides may be
infinite). -/
theorem fracDiffENorm_two_sq_eq (hf : MemLp f 2 volume) (σ : ℝ) :
    fracDiffENorm volume univ 2 σ f ^ 2 =
      fracFourierConst (Module.finrank ℝ E) σ *
        homogeneousSobolevENorm σ (hf.toLp f : 𝓢'(E, F)) ^ 2 := by
  have h := fracDiffENorm_rpow_eq_lintegral_translation (μ := (volume : Measure E)) (s := σ)
    two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
  rw [h, ← lintegral_lintegral_enorm_sub_comp_add_right_sq hf σ]
  refine lintegral_congr fun h ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ f (x + h) - f x) volume :=
    (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume h)).sub
      hf.aestronglyMeasurable
  rw [eLpNorm_two_sq (by fun_prop), div_eq_mul_inv, mul_comm σ 2]

end Seminorm

/-! ### Elementary facts -/

section Aux

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- `Σ_t |∏ᵢ 2πi⟪ξ, b_{tᵢ}⟫|² = ((2π)^k)² ‖ξ‖^{2k}`, `b = stdOrthonormalBasis ℝ E`. -/
private theorem sum_enorm_prod_fourierSymbol_sq (ξ : E) (k : ℕ) :
    ∑ t : Fin k → Fin (Module.finrank ℝ E),
      ‖∏ i, (2 * π * Complex.I * ⟪ξ, stdOrthonormalBasis ℝ E (t i)⟫ : ℂ)‖ₑ ^ 2 =
        ENNReal.ofReal ((2 * π) ^ k) ^ 2 * ‖ξ‖ₑ ^ (2 * (k : ℝ)) := by
  simp_rw [enorm_prod_fourierSymbol_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, sum_prod_inner_sq, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, ← pow_mul,
    mul_pow, mul_comm 2 k]

/-- `⌊s⌋₊ + Int.fract s = s` for `s ≥ 0`. -/
private theorem natFloor_add_fract {s : ℝ} (hs : 0 ≤ s) : (⌊s⌋₊ : ℝ) + Int.fract s = s := by
  rw [natCast_floor_eq_intCast_floor hs, Int.floor_add_fract]

/-- A nonzero fractional part lies in `(0, 1)`. -/
private theorem fract_mem_Ioo {s : ℝ} (hσ : Int.fract s ≠ 0) : Int.fract s ∈ Ioo (0 : ℝ) 1 :=
  ⟨(Int.fract_nonneg s).lt_of_ne' hσ, Int.fract_lt_one s⟩

/-- Squaring is injective on `ℝ≥0∞`. -/
private theorem eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← ENNReal.pow_rpow_inv_natCast two_ne_zero a, h, ENNReal.pow_rpow_inv_natCast two_ne_zero]

/-- The square of the square root is the number, in `ℝ≥0∞`. -/
private theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  simpa using ENNReal.rpow_inv_natCast_pow two_ne_zero a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
omit [InnerProductSpace ℝ E] in
/-- The constant `c_{n,σ}^{1/2} (2π)^k` is finite for noninteger `s`. -/
private theorem fourierConst_mul_ne_top [NormedSpace ℝ E] {s : ℝ} (hσ : Int.fract s ≠ 0) :
    fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (fracFourierConst_ne_top _ (fract_mem_Ioo hσ).1 (fract_mem_Ioo hσ).2)) ENNReal.ofReal_ne_top

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F] [CompleteSpace F] in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The constant `c_{n,σ}^{1/2} (2π)^k` is nonzero for noninteger `s` and `E ≠ 0`. -/
private theorem fourierConst_mul_ne_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {s : ℝ} (hσ : Int.fract s ≠ 0) :
    fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) ≠ 0 :=
  mul_ne_zero (ENNReal.rpow_pos (fracFourierConst_pos Module.finrank_pos.ne' _)
      (fracFourierConst_ne_top _ (fract_mem_Ioo hσ).1 (fract_mem_Ioo hσ).2)).ne'
    (by positivity)

end Aux

/-! ### The identity on `W^{k,2}` -/

section Sobolev

/-- **The Gagliardo seminorm of `D^k f` on the Fourier side**: for `f ∈ W^{k,2}(E; F)` and
`σ ≥ 0`, `[D^k f]²_{W^{σ,2}(E)} = c_{n,σ} ((2π)^k)² ‖f‖²_{Ḣ^{k+σ}}`, `D^k f` measured pointwise in
the Frobenius norm. -/
theorem MemWkp.fracDiffENorm_two_sq_eq {k : ℕ} (h : MemWkp volume ⊤ 2 k f) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    fracDiffENorm volume univ 2 σ
        (fun x ↦ toFrobenius (weakIteratedFDeriv volume ⊤ k f x)) ^ 2 =
      fracFourierConst (Module.finrank ℝ E) σ * ENNReal.ofReal ((2 * π) ^ k) ^ 2 *
        homogeneousSobolevENorm (k + σ) (h.memLp_top.toLp f : 𝓢'(E, F)) ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hDp : ∀ j ≤ k, MemLp (weakIteratedFDeriv volume ⊤ j f) 2 :=
    fun _ hj ↦ h.memLp_weakIteratedFDeriv_top hj
  have hg : ∀ t : Fin k → Fin (Module.finrank ℝ E),
      MemLp (fun x ↦ weakIteratedFDeriv volume ⊤ k f x fun i ↦ b (t i)) 2 :=
    fun t ↦ memLp_apply_const (hDp k le_rfl) _
  rw [fracDiffENorm_two_toFrobenius_sq
    (by rw [Measure.restrict_univ]; exact (hDp k le_rfl).aestronglyMeasurable),
    Finset.sum_congr rfl fun t _ ↦ PDEResLib.fracDiffENorm_two_sq_eq (hg t) σ,
    ← Finset.mul_sum, mul_assoc]
  congr 1
  simp_rw [homogeneousSobolevENorm_lp_sq]
  rw [← lintegral_finsetSum' _ fun t _ ↦ ?_, ← lintegral_const_mul' _ _ (by simp)]
  swap
  · fun_prop
  have hF := Filter.eventually_all.2 fun t : Fin k → Fin (Module.finrank ℝ E) ↦
    h.hasWeakFTaylorSeriesUpTo.fourier_apply_ae_eq hDp h.memLp_top le_rfl fun i ↦ b (t i)
  refine lintegral_congr_ae (hF.mono fun ξ hξ ↦ ?_)
  simp only [hξ, eNorm_smul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_enorm_prod_fourierSymbol_sq, mul_comm (2 : ℝ) (k + σ), add_mul,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), ← mul_pow (2 : ℝ) π k,
    mul_comm (k : ℝ) 2, mul_comm σ 2]
  ring

/-- **The homogeneous seminorm of noninteger order on `W^{k,2}`**: for `s ≥ 0` noninteger,
`k = ⌊s⌋₊`, `σ = Int.fract s` and `f ∈ W^{k,2}(E; F)`,
`homogeneousWspENorm volume ⊤ 2 s f = c_{n,σ}^{1/2} (2π)^k ‖f‖_{Ḣˢ}`. -/
theorem MemWkp.homogeneousWspENorm_two_eq {s : ℝ} (hs : 0 ≤ s) (hσ : Int.fract s ≠ 0)
    (h : MemWkp volume ⊤ 2 ⌊s⌋₊ f) :
    homogeneousWspENorm volume ⊤ 2 s f =
      fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) *
          homogeneousSobolevENorm s (h.memLp_top.toLp f : 𝓢'(E, F)) := by
  rw [homogeneousWspENorm_of_fract_ne_zero hσ ⟨_, h.hasWeakFTaylorSeriesUpTo⟩, Opens.coe_top]
  refine eq_of_sq_eq ?_
  rw [h.fracDiffENorm_two_sq_eq (Int.fract_nonneg s), natFloor_add_fract hs,
    mul_pow _ (homogeneousSobolevENorm _ _), mul_pow (fracFourierConst _ _ ^ (1 / 2 : ℝ)),
    rpow_half_sq]

/-- **Order `0 < s < 1`**: for `f ∈ L²(E; F)`, `[f]_{W^{s,2}(E)} = c_{n,s}^{1/2} ‖f‖_{Ḣˢ}`. -/
theorem homogeneousWspENorm_two_eq_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hf : MemLp f 2) :
    homogeneousWspENorm volume ⊤ 2 s f =
      fracFourierConst (Module.finrank ℝ E) s ^ (1 / 2 : ℝ) *
        homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) := by
  rw [homogeneousWspENorm_of_mem_Ioo hs, Opens.coe_top]
  refine eq_of_sq_eq ?_
  rw [fracDiffENorm_two_sq_eq hf, mul_pow, rpow_half_sq]

end Sobolev

/-! ### Mollification -/

section Mollification

/-- **Mollification does not increase the homogeneous seminorm of noninteger order** on the
whole space: for an additive Haar measure `μ`, `1 ≤ p < ∞` and a locally integrable `g`,
`homogeneousWspENorm μ ⊤ p s (φ.normed μ ⋆ g) ≤ homogeneousWspENorm μ ⊤ p s g`. -/
theorem homogeneousWspENorm_normed_convolution_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {μ : Measure E} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {s : ℝ}
    (hσ : Int.fract s ≠ 0) {g : E → G} (hg : LocallyIntegrable g μ) :
    homogeneousWspENorm μ ⊤ p s (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ≤
      homogeneousWspENorm μ ⊤ p s g := by
  by_cases hD : ∃ D, HasWeakFTaylorSeriesUpTo μ ⊤ ⌊s⌋₊ g D
  swap
  · rw [homogeneousWspENorm_of_not hD]
    exact le_top
  obtain ⟨D, hD⟩ := hD
  set k := ⌊s⌋₊
  set T := ((FrobeniusMultilinear.continuousLinearEquiv E G k).symm :
    (E [×k]→L[ℝ] G) ≃L[ℝ] FrobeniusMultilinear E G k)
  have hsm : ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ φ.contDiff_normed hg
  have hloc : LocallyIntegrable (D k) μ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have e : D 0 = fun x ↦ (continuousMultilinearCurryFin0 ℝ E G).symm (g x) := funext hD.1
      rw [hk, e]
      intro x
      obtain ⟨t, ht, hi⟩ := hg x
      exact ⟨t, ht, ((continuousMultilinearCurryFin0 ℝ E G).symm :
        G →L[ℝ] E [×0]→L[ℝ] G).integrable_comp hi⟩
    · simpa [locallyIntegrableOn_univ] using hD.locallyIntegrableOn_top hk
  rw [(hasWeakFTaylorSeriesUpTo_iteratedFDeriv (hsm.of_le (by exact_mod_cast le_top)).contDiffOn
    (μ := μ) (Ω := ⊤)).homogeneousWspENorm_eq hσ, hD.homogeneousWspENorm_eq hσ, Opens.coe_top]
  have heq : (fun x ↦ toFrobenius (iteratedFDeriv ℝ k
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x)) =
      φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun x ↦ toFrobenius (D k x) :=
    hD.comp_iteratedFDeriv_normed_convolution φ T
  rw [heq]
  refine fracDiffENorm_normed_convolution_le φ hp hp' (fun x ↦ ?_) _
  obtain ⟨t, ht, hi⟩ := hloc x
  exact ⟨t, ht, T.toContinuousLinearMap.integrable_comp hi⟩

end Mollification

/-! ### Linear isometries of the values -/

section Membership

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]
  [CompleteSpace G] in
/-- `‖L ∘ A - L ∘ B‖ = ‖A - B‖` for a linear isometry `L` (operator norm). -/
private theorem norm_compContinuousMultilinearMap_sub {j : ℕ} (L : F →ₗᵢ[ℝ] G)
    (A B : E [×j]→L[ℝ] F) :
    ‖L.toContinuousLinearMap.compContinuousMultilinearMap A -
      L.toContinuousLinearMap.compContinuousMultilinearMap B‖ = ‖A - B‖ := by
  have e : L.toContinuousLinearMap.compContinuousMultilinearMap A -
      L.toContinuousLinearMap.compContinuousMultilinearMap B =
        L.toContinuousLinearMap.compContinuousMultilinearMap (A - B) := by
    ext m
    simp
  simpa [e] using L.norm_compContinuousMultilinearMap _

omit [FiniteDimensional ℝ E] in
/-- `L ∘ f ∈ W^{k,p}` for `f ∈ W^{k,p}` and a linear isometry `L` of the values. -/
theorem MemWkp.linearIsometry_comp {k : ℕ} (L : F →ₗᵢ[ℝ] G) (hf : MemWkp μ Ω p k f) :
    MemWkp μ Ω p k (fun x ↦ L (f x)) :=
  hf.continuousLinearMap_comp L.toContinuousLinearMap

/-- The weak differentials of `L ∘ f` are `L ∘ D^j f`, a.e. on `Ω`. -/
theorem MemWkp.weakIteratedFDeriv_linearIsometry_comp {k j : ℕ} (L : F →ₗᵢ[ℝ] G)
    (hf : MemWkp μ Ω p k f) (hj : j ≤ k) :
    weakIteratedFDeriv μ Ω j (fun x ↦ L (f x)) =ᵐ[μ.restrict Ω]
      fun x ↦
        L.toContinuousLinearMap.compContinuousMultilinearMap (weakIteratedFDeriv μ Ω j f x) :=
  hf.weakIteratedFDeriv_continuousLinearMap_comp L.toContinuousLinearMap hj

/-- The Gagliardo seminorm of `D^k (L ∘ f)` is that of `D^k f`, for `f ∈ W^{k,p}`. -/
private theorem fracDiffENorm_weakIteratedFDeriv_linearIsometry_comp (L : F →ₗᵢ[ℝ] G)
    {k : ℕ} (hf : MemWkp μ Ω p k f) (σ : ℝ) :
    fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k fun x ↦ L (f x)) =
      fracDiffENorm μ Ω p σ (weakIteratedFDeriv μ Ω k f) :=
  (fracDiffENorm_congr_ae (hf.weakIteratedFDeriv_linearIsometry_comp L le_rfl)).trans
    (fracDiffENorm_congr_norm
      (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F G
        L.toContinuousLinearMap).continuous.comp_aestronglyMeasurable
        (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable).fracDiffQuot _ _)
      ((hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable.fracDiffQuot _ _) fun _ _ ↦
        norm_compContinuousMultilinearMap_sub L _ _)

/-- `W^{s,p}` is stable under postcomposition with a linear isometry of the values. -/
theorem MemWsp.linearIsometry_comp (L : F →ₗᵢ[ℝ] G) (h : MemWsp μ Ω p s f) :
    MemWsp μ Ω p s (fun x ↦ L (f x)) :=
  ⟨h.1.linearIsometry_comp L, fun hσ ↦
    (fracDiffENorm_weakIteratedFDeriv_linearIsometry_comp L h.1 _).symm ▸ h.2 hσ⟩

end Membership

/-! ### The identity for `L²` functions and `W^{s,2} = H^s` -/

section Identity

/-- **The homogeneous seminorm of noninteger order on the Fourier side**: for every
`f ∈ L²(E; F)` and every noninteger `s ≥ 0`, `k = ⌊s⌋₊`, `σ = Int.fract s`,
`homogeneousWspENorm volume ⊤ 2 s f = c_{n,σ}^{1/2} (2π)^k ‖f‖_{Ḣˢ}`, with
`c_{n,σ} = fracFourierConst n σ`, as extended reals: both sides are finite iff `f ∈ Hˢ`. -/
theorem homogeneousWspENorm_two_eq {s : ℝ} (hs : 0 ≤ s) (hσ : Int.fract s ≠ 0)
    (hf : MemLp f 2) :
    homogeneousWspENorm volume ⊤ 2 s f =
      fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) * homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) := by
  by_cases hk : MemWkp volume ⊤ 2 ⌊s⌋₊ f
  · exact hk.homogeneousWspENorm_two_eq hs hσ
  have hE : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    exact hk (memWkp_of_homogeneousSobolevENorm_lt_top le_rfl hf
      (homogeneousSobolevENorm_lt_top_of_subsingleton (Nat.cast_nonneg _) hf))
  have hH : homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) = ⊤ := not_lt_top_iff.1 fun h ↦
    hk (memWkp_of_homogeneousSobolevENorm_lt_top (Nat.floor_le hs) hf h)
  have hA := fourierConst_mul_ne_zero (E := E) hσ
  rw [hH, ENNReal.mul_top hA, ← not_lt_top_iff]
  intro hlt
  -- the mollifications are in `W^{k,2}`, where the identity holds, with smaller seminorm
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_bumpOfRadius_one_div_rOut E
  set fn : ℕ → E → F := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hW : ∀ n, MemWkp volume ⊤ 2 ⌊s⌋₊ (fn n) := fun n ↦
    memWkp_normed_convolution (φ n) one_le_two hf _
  have hbound : ∀ n, homogeneousSobolevENorm s ((hW n).memLp_top.toLp (fn n) : 𝓢'(E, F)) ≤
      homogeneousWspENorm volume ⊤ 2 s f /
        (fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊)) := fun n ↦ by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hA) (Or.inr hlt.ne), mul_comm,
      ← (hW n).homogeneousWspENorm_two_eq hs hσ]
    exact homogeneousWspENorm_normed_convolution_le _ one_le_two (by norm_num) hσ
      (hf.locallyIntegrable one_le_two)
  have htend : Tendsto (fun n ↦ (hW n).memLp_top.toLp (fn n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn (fun n ↦ (hW n).memLp_top) f hf).2
      (tendsto_eLpNorm_normed_convolution_sub hφ one_le_two (by norm_num) hf)
  exact ((homogeneousSobolevENorm_le_of_tendsto hs htend hbound).trans_lt
    (ENNReal.div_lt_top hlt.ne hA)).ne hH

/-- For `f ∈ L²` and `s ≥ 0` with fractional part `≠ 0`, `[f]_{W^{s,2}} < ∞` if and only if
`‖|ξ|^s 𝓕f‖_{L²} < ∞`. -/
theorem homogeneousWspENorm_two_lt_top_iff {s : ℝ} (hs : 0 ≤ s) (hσ : Int.fract s ≠ 0)
    (hf : MemLp f 2) : homogeneousWspENorm volume ⊤ 2 s f < ⊤ ↔
      homogeneousSobolevENorm s (hf.toLp f : 𝓢'(E, F)) < ⊤ := by
  rw [homogeneousWspENorm_two_eq hs hσ hf]
  refine ⟨fun h ↦ ?_, ENNReal.mul_lt_top (fourierConst_mul_ne_top hσ).lt_top⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact homogeneousSobolevENorm_lt_top_of_subsingleton hs hf
  · exact ENNReal.lt_top_of_mul_ne_top_right h.ne (fourierConst_mul_ne_zero hσ)

/-- **`W^{s,2}(E; F) = H^s(E; F)`**: for `f ∈ L²(E; F)` and every real `s ≥ 0`, `f` lies in the
fractional Sobolev space `W^{s,2}` iff it lies in Mathlib's Bessel potential space
`H^s = H^{s,2}`. -/
theorem memWsp_two_iff_memSobolev {s : ℝ} (hs : 0 ≤ s) (hf : MemLp f 2) :
    MemWsp volume ⊤ 2 s f ↔ MemSobolev s 2 (hf.toLp f : 𝓢'(E, F)) := by
  by_cases hσ : Int.fract s = 0
  · have hk : (⌊s⌋₊ : ℝ) = s := by simpa [hσ] using natFloor_add_fract hs
    rw [memWsp_iff_of_fract_eq_zero hσ, memWkp_two_iff_memSobolev hf, hk]
  rw [memWsp_iff_memWkp_and_homogeneousWspENorm_lt_top,
    memSobolev_two_iff_homogeneousSobolevENorm hs, homogeneousSobolevENorm_zero_lp,
    homogeneousWspENorm_two_lt_top_iff hs hσ hf]
  exact ⟨fun h ↦ ⟨eNorm_lt_top, h.2⟩, fun h ↦
    ⟨memWkp_of_homogeneousSobolevENorm_lt_top (Nat.floor_le hs) hf h.2, h.2⟩⟩

/-- **`W^{s,2} = L² ∩ Ẇ^{s,2}`**: for `f ∈ L²(E; F)` and `s ≥ 0`, `f ∈ W^{s,2}` iff
`homogeneousWspENorm volume ⊤ 2 s f < ∞` (no condition on the derivatives of order `< s` beyond
their existence). -/
theorem memWsp_two_iff_homogeneousWspENorm_lt_top {s : ℝ} (hs : 0 ≤ s) (hf : MemLp f 2) :
    MemWsp volume ⊤ 2 s f ↔ homogeneousWspENorm volume ⊤ 2 s f < ⊤ := by
  refine ⟨MemWsp.homogeneousWspENorm_lt_top, fun h ↦ ?_⟩
  by_cases hσ : Int.fract s = 0
  · rw [homogeneousWspENorm_of_fract_eq_zero hσ] at h
    exact (memWsp_iff_of_fract_eq_zero hσ).2 ((memWkp_two_iff_homogeneousWkpENorm_lt_top hf).2 h)
  rw [memWsp_two_iff_memSobolev hs hf, memSobolev_two_iff_homogeneousSobolevENorm hs,
    homogeneousSobolevENorm_zero_lp]
  exact ⟨eNorm_lt_top, (homogeneousWspENorm_two_lt_top_iff hs hσ hf).1 h⟩

omit [InnerProductSpace ℂ F] [CompleteSpace F] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A real function is in `W^{s,p}` iff its complexification is (any measure, open set,
exponent and order). -/
theorem memWsp_ofReal_iff [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {s : ℝ} {g : E → ℝ} :
    MemWsp μ Ω p s (fun x ↦ (g x : ℂ)) ↔ MemWsp μ Ω p s g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.linearIsometry_comp Complex.ofRealLI⟩
  have hg := memWkp_ofReal_iff.1 h.1
  refine ⟨hg, fun hσ ↦ ?_⟩
  rw [← fracDiffENorm_weakIteratedFDeriv_linearIsometry_comp Complex.ofRealLI hg]
  exact h.2 hσ

/-- **`W^{s,2}(E) = H^s(E)` for real functions**: a real `L²` function `g` on `E` is in
`W^{s,2}(E)` (`s ≥ 0`) iff its complexification lies in Mathlib's `H^s = H^{s,2}`. -/
theorem memWsp_two_iff_memSobolev_ofReal {s : ℝ} (hs : 0 ≤ s) {g : E → ℝ} (hg : MemLp g 2) :
    MemWsp volume ⊤ 2 s g ↔
      MemSobolev s 2 (hg.ofReal.toLp (fun x ↦ (g x : ℂ)) : 𝓢'(E, ℂ)) := by
  rw [← memWsp_ofReal_iff, memWsp_two_iff_memSobolev hs]

end Identity

end PDEResLib

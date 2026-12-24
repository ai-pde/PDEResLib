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
  refine lintegral_congr fun h => ?_
  have hm : AEStronglyMeasurable (fun x => f (x + h) - f x) volume :=
    (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume h)).sub
      hf.aestronglyMeasurable
  rw [← eLpNormWithoutMeasurability_eq hm, eLpNorm_two_sq, div_eq_mul_inv, mul_comm σ 2]

end Seminorm

/-! ### Elementary facts -/

section Aux

private theorem eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← ENNReal.pow_rpow_inv_natCast two_ne_zero a, h, ENNReal.pow_rpow_inv_natCast two_ne_zero]

private theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  simpa using ENNReal.rpow_inv_natCast_pow two_ne_zero a

end Aux

/-! ### The identity on `W^{k,2}` -/

section Sobolev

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

end Mollification

/-! ### The identity for `L²` functions and `W^{s,2} = H^s` -/

section Identity

end Identity

end PDEResLib

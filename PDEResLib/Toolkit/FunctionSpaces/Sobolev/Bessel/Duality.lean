import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Density

/-!
# The pairing of `H^s` and `H^{−s}`

For `s + t = 0` the pairing `H^s × H^t → ℂ` extends the pairing `∫ ⟪f(x), g(x)⟫ dx` of Schwartz
functions.

## Main definitions

* `BesselPotentialSpace.dualPairing u v`: the pairing `⟪J^s u, J^t v⟫_{L²}` of `u ∈ H^s` and
  `v ∈ H^t`.

## Main results

* `BesselPotentialSpace.norm_dualPairing_le`: **the pairing is bounded**:
  `|⟨u, v⟩| ≤ ‖u‖_{H^s} ‖v‖_{H^t}`.
* `BesselPotentialSpace.dualPairing_ofSchwartz`: the pairing of Schwartz functions is
  `∫ ⟪f(x), g(x)⟫ dx`, if `s + t = 0`.

## Implementation notes

The definition allows any orders `s` and `t`, so that the condition `t = −s` need not hold by
definition. The pairing has the stated meaning only for `s + t = 0`. For the weighted spaces see
`WeightedBesselPotentialSpace.dualPairing`.
-/

open MeasureTheory FourierTransform
open scoped SchwartzMap

noncomputable section

namespace PDEResLib

namespace BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {s t : ℝ}

/-- The **pairing** `⟪J^s u, J^t v⟫_{L²}` of `u ∈ H^s` and `v ∈ H^t`, for `s + t = 0`. It is
conjugate-linear in `u`. -/
def dualPairing (u : BesselPotentialSpace E F s 2) (v : BesselPotentialSpace E F t 2) : ℂ :=
  inner ℂ (besselLp u) (besselLp v)

/-- **The pairing is bounded**: `|⟨u, v⟩| ≤ ‖u‖_{H^s} ‖v‖_{H^t}`. -/
theorem norm_dualPairing_le (u : BesselPotentialSpace E F s 2) (v : BesselPotentialSpace E F t 2) :
    ‖dualPairing u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm _ _

/-- The pairing is continuous. -/
theorem continuous_dualPairing : Continuous fun p : BesselPotentialSpace E F s 2 ×
    BesselPotentialSpace E F t 2 ↦ dualPairing p.1 p.2 := by
  have h1 : Continuous (besselLp : BesselPotentialSpace E F s 2 → _) :=
    (besselLpₗᵢ E F s 2).continuous
  have h2 : Continuous (besselLp : BesselPotentialSpace E F t 2 → _) :=
    (besselLpₗᵢ E F t 2).continuous
  exact (h1.comp continuous_fst).inner (h2.comp continuous_snd)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
/-- The weights `(1 + ‖ξ‖²)^{s/2}` and `(1 + ‖ξ‖²)^{t/2}` cancel in the inner product. -/
private theorem inner_weight_smul_weight_smul (h : s + t = 0) (ξ : E) (v w : F) :
    inner ℂ ((((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • v) ((((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • w)
      = inner ℂ v w := by
  have h0 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add h0, ← add_div, h, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The Fourier transform of `J^s f`. -/
private theorem fourier_fourierMultiplierCLM_weight (s : ℝ) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (SchwartzMap.fourierMultiplierCLM F
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) ξ
      = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]

/-- **The pairing of Schwartz functions** is `∫ ⟪f(x), g(x)⟫ dx`. -/
theorem dualPairing_ofSchwartz (h : s + t = 0) (f g : 𝓢(E, F)) :
    dualPairing (ofSchwartz f : BesselPotentialSpace E F s 2)
      (ofSchwartz g : BesselPotentialSpace E F t 2) = ∫ x, inner ℂ (f x) (g x) := by
  rw [dualPairing, besselLp_ofSchwartz, besselLp_ofSchwartz, ← SchwartzMap.inner_fourier_toL2_eq,
    SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← SchwartzMap.integral_inner_fourier_fourier f g]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  beta_reduce
  rw [fourier_fourierMultiplierCLM_weight, fourier_fourierMultiplierCLM_weight,
    inner_weight_smul_weight_smul h]

end BesselPotentialSpace

end PDEResLib

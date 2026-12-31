import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The compact multiplier kernel estimate `‖𝓕⁻ m‖_{L¹} ≤ C Σ_{|β| ≤ d+1} ‖∂^β m‖_{L¹}`

For a Schwartz function `m : 𝓢(V, ℂ)` on a `d`-dimensional real inner product space `V` we prove
the elementary kernel estimate used to bound `L¹` norms of Fourier multiplier kernels:

* `norm_fourier_le_derivSum`: `|𝓕m(x)| ≤ ‖m‖_{L¹} ≤ S(m)`, where
  `S(m) = Σ_{j ≤ d+1} ∫ ‖D^j m‖` (`derivSum`);
* `pow_mul_norm_fourier_le`: `|x|^{d+1} |𝓕m(x)| ≤ 2^{d+1} S(m)` — the integration by parts
  `d+1` times in the frequency variable (Mathlib's `Real.pow_mul_norm_iteratedFDeriv_fourier_le`);
* `norm_fourier_le_weight`: hence `|𝓕m(x)| ≤ 2^{d+1}(1 + 2^{d+1}) S(m) (1 + |x|)^{-(d+1)}`;
* `eLpNorm_fourier_one_le`, `eLpNorm_fourierInv_one_le`: integrating the (integrable) weight
  `(1 + |x|)^{-(d+1)}` gives `‖𝓕 m‖_{L¹}, ‖𝓕⁻ m‖_{L¹} ≤ kernelConst V · S(m)` with
  `kernelConst V = 2^{d+1}(1 + 2^{d+1}) ∫ (1 + |x|)^{-(d+1)} dx` depending only on `d`.

The constant does not depend on `m`, so the estimate applies uniformly to families of multipliers
(e.g. `m_τ(η) = χ(η) e^{-τ|η|²}`), where it reduces `L¹` bounds of the kernels to `L¹` bounds of
derivatives of the symbols.
-/

open MeasureTheory SchwartzMap Real
open scoped FourierTransform ENNReal

noncomputable section

namespace FourierL1Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The derivative sum `S(m) = Σ_{j ≤ d+1} ∫ ‖D^j m‖` -/

/-- `S(m) = Σ_{j ≤ d+1} ∫ ‖D^j m‖`, the sum of the `L¹` norms of the derivatives of `m` of order
at most `d + 1`. -/
def derivSum (m : 𝓢(V, ℂ)) : ℝ :=
  ∑ j ∈ Finset.range (Module.finrank ℝ V + 2), ∫ v, ‖iteratedFDeriv ℝ j (m : V → ℂ) v‖

/-- `‖D^j m‖` is integrable for a Schwartz function `m`. -/
theorem integrable_norm_iteratedFDeriv (m : 𝓢(V, ℂ)) (j : ℕ) :
    Integrable (fun v ↦ ‖iteratedFDeriv ℝ j (m : V → ℂ) v‖) volume := by
  have h := integrable_pow_mul_iteratedFDeriv volume m 0 j
  simpa only [pow_zero, one_mul] using h

/-- The sum of the `L¹` norms of the derivatives is nonnegative. -/
theorem derivSum_nonneg (m : 𝓢(V, ℂ)) : 0 ≤ derivSum m :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

/-- The `L¹` norm of each derivative up to order `n + 1` is bounded by the sum. -/
theorem integral_norm_iteratedFDeriv_le_derivSum (m : 𝓢(V, ℂ)) {j : ℕ}
    (hj : j ≤ Module.finrank ℝ V + 1) :
    ∫ v, ‖iteratedFDeriv ℝ j (m : V → ℂ) v‖ ≤ derivSum m :=
  Finset.single_le_sum (f := fun j ↦ ∫ v, ‖iteratedFDeriv ℝ j (m : V → ℂ) v‖)
    (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_range.mpr (by omega))

/-! ### Pointwise bounds on `𝓕 m` -/

/-- `|𝓕m(x)| ≤ ‖m‖_{L¹} ≤ S(m)`. -/
theorem norm_fourier_le_derivSum (m : 𝓢(V, ℂ)) (x : V) : ‖𝓕 (m : V → ℂ) x‖ ≤ derivSum m := by
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  have h := integral_norm_iteratedFDeriv_le_derivSum m (j := 0) (Nat.zero_le _)
  simpa only [norm_iteratedFDeriv_zero] using h

/-- **Integration by parts `d+1` times**: `|x|^{d+1} |𝓕m(x)| ≤ 2^{d+1} S(m)`. -/
theorem pow_mul_norm_fourier_le (m : 𝓢(V, ℂ)) (x : V) :
    ‖x‖ ^ (Module.finrank ℝ V + 1) * ‖𝓕 (m : V → ℂ) x‖ ≤
      2 ^ (Module.finrank ℝ V + 1) * derivSum m := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (m.smooth ⊤)
    (fun k n _ _ ↦ integrable_pow_mul_iteratedFDeriv volume m k n) (k := 0)
    (n := Module.finrank ℝ V + 1) le_top le_top x
  rw [Finset.sum_product, Finset.sum_range_one] at h
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add] at h
  exact h

/-- `(1 + r)^m ≤ 2^m (1 + r^m)` for `r ≥ 0`. -/
theorem one_add_pow_le_two_pow_mul {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (1 + r) ^ m ≤ 2 ^ m * (1 + r ^ m) := by
  rcases le_or_gt r 1 with h | h
  · calc (1 + r) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + r ^ m) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr m])
  · calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * r ^ m := mul_pow 2 r m
      _ ≤ 2 ^ m * (1 + r ^ m) := by gcongr; linarith

/-- The dimensional factor `2^{d+1}(1 + 2^{d+1})`. -/
def weightConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ℝ :=
  2 ^ (Module.finrank ℝ V + 1) * (1 + 2 ^ (Module.finrank ℝ V + 1))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The integral of the weight is positive. -/
theorem weightConst_pos : 0 < weightConst V := by unfold weightConst; positivity

/-- `|𝓕m(x)| (1 + |x|)^{d+1} ≤ 2^{d+1}(1 + 2^{d+1}) S(m)`. -/
theorem norm_fourier_mul_one_add_pow_le (m : 𝓢(V, ℂ)) (x : V) :
    ‖𝓕 (m : V → ℂ) x‖ * (1 + ‖x‖) ^ (Module.finrank ℝ V + 1) ≤ weightConst V * derivSum m := by
  set d := Module.finrank ℝ V
  have h1 := norm_fourier_le_derivSum m x
  have h2 := pow_mul_norm_fourier_le m x
  have h3 := one_add_pow_le_two_pow_mul (norm_nonneg x) (d + 1)
  have h0 : 0 ≤ ‖𝓕 (m : V → ℂ) x‖ := norm_nonneg _
  calc ‖𝓕 (m : V → ℂ) x‖ * (1 + ‖x‖) ^ (d + 1)
      ≤ ‖𝓕 (m : V → ℂ) x‖ * (2 ^ (d + 1) * (1 + ‖x‖ ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left h3 h0
    _ = 2 ^ (d + 1) * (‖𝓕 (m : V → ℂ) x‖ + ‖x‖ ^ (d + 1) * ‖𝓕 (m : V → ℂ) x‖) := by ring
    _ ≤ 2 ^ (d + 1) * (derivSum m + 2 ^ (d + 1) * derivSum m) := by gcongr
    _ = weightConst V * derivSum m := by unfold weightConst; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
/-- `(1 + |x|)^{d+1}` as a real power equals the natural power. -/
theorem one_add_norm_rpow_eq [NormedSpace ℝ V] (x : V) :
    (1 + ‖x‖) ^ ((Module.finrank ℝ V : ℝ) + 1) = (1 + ‖x‖) ^ (Module.finrank ℝ V + 1) := by
  rw [← Real.rpow_natCast]
  push_cast
  rfl

/-- **Weighted pointwise bound**: `|𝓕m(x)| ≤ 2^{d+1}(1 + 2^{d+1}) S(m) (1 + |x|)^{-(d+1)}`. -/
theorem norm_fourier_le_weight (m : 𝓢(V, ℂ)) (x : V) :
    ‖𝓕 (m : V → ℂ) x‖ ≤
      weightConst V * derivSum m * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
  have hpos : 0 < (1 + ‖x‖) ^ (Module.finrank ℝ V + 1) := by positivity
  rw [Real.rpow_neg (by positivity), one_add_norm_rpow_eq, le_mul_inv_iff₀ hpos]
  exact norm_fourier_mul_one_add_pow_le m x

/-- The same bound for the inverse transform (`𝓕⁻m(x) = 𝓕m(−x)`). -/
theorem norm_fourierInv_le_weight (m : 𝓢(V, ℂ)) (x : V) :
    ‖𝓕⁻ (m : V → ℂ) x‖ ≤
      weightConst V * derivSum m * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
  rw [Real.fourierInv_eq_fourier_neg]
  have h := norm_fourier_le_weight m (-x)
  rwa [norm_neg] at h

/-! ### Integration of the weight -/

/-- The weight `(1 + |x|)^{-(d+1)}` is integrable. -/
theorem integrable_weight :
    Integrable (fun x : V ↦ (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) volume :=
  integrable_one_add_norm (by linarith)

/-- **`L¹` bound from a weighted pointwise bound**: if `‖g(x)‖ ≤ A (1 + |x|)^{-(d+1)}` for all
`x`, then `‖g‖_{L¹} ≤ A ∫ (1 + |x|)^{-(d+1)} dx`. -/
theorem eLpNorm_one_le_of_norm_le_weight {g : V → ℂ} (hg : AEStronglyMeasurable g volume)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, ‖g x‖ ≤ A * (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) :
    eLpNorm g 1 volume ≤
      ENNReal.ofReal (A * ∫ x : V, (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) := by
  have hint := integrable_weight (V := V)
  rw [eLpNorm_one_eq_lintegral_eNorm hg, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul A)
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg hA (by positivity))]
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h x)

/-- The kernel constant `C_d = 2^{d+1}(1 + 2^{d+1}) ∫ (1 + |x|)^{-(d+1)} dx` (depends only on
the dimension `d` of `V`). -/
def kernelConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ℝ :=
  weightConst V * ∫ x : V, (1 + ‖x‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))

/-- The constant of the kernel bound is nonnegative. -/
theorem kernelConst_nonneg : 0 ≤ kernelConst V :=
  mul_nonneg (weightConst_pos (V := V)).le (integral_nonneg fun _ ↦ by positivity)

/-- **Compact multiplier kernel estimate**: `‖𝓕 m‖_{L¹} ≤ C_d Σ_{j ≤ d+1} ‖D^j m‖_{L¹}`. -/
theorem eLpNorm_fourier_one_le (m : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 (m : V → ℂ)) 1 volume ≤ ENNReal.ofReal (kernelConst V * derivSum m) := by
  refine (eLpNorm_one_le_of_norm_le_weight
    (𝓕 m : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
    (mul_nonneg (weightConst_pos (V := V)).le (derivSum_nonneg m))
    (norm_fourier_le_weight m)).trans (le_of_eq ?_)
  congr 1
  unfold kernelConst
  ring

/-- **Compact multiplier kernel estimate, inverse transform**:
`‖𝓕⁻ m‖_{L¹} ≤ C_d Σ_{j ≤ d+1} ‖D^j m‖_{L¹}`. -/
theorem eLpNorm_fourierInv_one_le (m : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (m : V → ℂ)) 1 volume ≤ ENNReal.ofReal (kernelConst V * derivSum m) := by
  have hm : AEStronglyMeasurable (𝓕⁻ (m : V → ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ m : 𝓢(V, ℂ)).continuous.aestronglyMeasurable
  refine (eLpNorm_one_le_of_norm_le_weight hm
    (mul_nonneg (weightConst_pos (V := V)).le (derivSum_nonneg m))
    (norm_fourierInv_le_weight m)).trans (le_of_eq ?_)
  congr 1
  unfold kernelConst
  ring

end FourierL1Kernel

end

import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungENNReal

/-!
# Young's inequality for Volterra integrals: `‖∫₀ᵗ k(t−s) H(s) ds‖_{L²(0,T)} ≤ ‖k‖_{L¹(0,T)}
‖H‖_{L²(0,T)}`

For a nonnegative kernel `k` and a nonnegative function `H` (both `ℝ≥0∞`-valued, Lebesgue
integrals), the Volterra integral `V(t) = ∫₀ᵗ k(t − s) H(s) ds` satisfies

  `∫₀ᵀ V(t)² dt ≤ (∫₀ᵀ k)² · ∫₀ᵀ H(s)² ds`   (`VolterraKernel.lintegral_sq_volterra_le`).

This is Young's convolution inequality `L¹ ∗ L² ⊂ L²` on the interval, deduced from the
inequality on `ℝ` (`YoungConvolution.lintegral_rpow_lintegral_mul_le`) by cutting `k` and `H` off to
`(0, T)`. The file also has the weighted Cauchy–Schwarz inequality `lintegral_mul_sq_le` and the
changes of variables `lintegral_Ioo_sub_left`, `lintegral_Ioo_sub_right`. The main estimate is
the time-integrability estimate behind Duhamel formulas with a singular but integrable kernel, e.g.
the gradient estimate `‖∇S(τ)‖ ≲ τ^{−1/2}` of the heat semigroup, which
gives `∫₀ᵀ ‖∇ ∫₀ᵗ S(t−s)F(s) ds‖² dt ≤ (∫₀ᵀ τ^{−1/2} dτ)² ‖F‖²_{L²(0,T;L²)}`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace VolterraKernel

/-- Change of variables `s ↦ t − s` on `(0, t)`. -/
theorem lintegral_Ioo_sub_left (k : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioo 0 t, k (t - s) = ∫⁻ τ in Ioo 0 t, k τ := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self (fun τ ↦ (Ioo 0 t).indicator k τ) t]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Ioo 0 t
  · have hs' : t - s ∈ Ioo 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp [indicator_of_mem hs, indicator_of_mem hs']
  · have hs' : t - s ∉ Ioo 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hs']

/-- Change of variables `t ↦ t − s` on `(s, T)`. -/
theorem lintegral_Ioo_sub_right (k : ℝ → ℝ≥0∞) (s T : ℝ) :
    ∫⁻ t in Ioo s T, k (t - s) = ∫⁻ τ in Ioo 0 (T - s), k τ := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_right_eq_self (fun τ ↦ (Ioo 0 (T - s)).indicator k τ) s]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Ioo s T
  · have ht' : t - s ∈ Ioo 0 (T - s) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [indicator_of_mem ht, indicator_of_mem ht']
  · have ht' : t - s ∉ Ioo 0 (T - s) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [indicator_of_notMem ht, indicator_of_notMem ht']

/-- `(x ^ (1 / 2 : ℝ)) ^ 2` equals `x`. -/
theorem rpow_half_pow_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Cauchy–Schwarz for a weighted Lebesgue integral**: `(∫⁻ k H)² ≤ (∫⁻ k) (∫⁻ k H²)`. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {k H : α → ℝ≥0∞}
    (hk : AEMeasurable k μ) (hH : AEMeasurable H μ) :
    (∫⁻ x, k x * H x ∂μ) ^ 2 ≤ (∫⁻ x, k x ∂μ) * ∫⁻ x, k x * H x ^ 2 ∂μ := by
  have h := PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul hk hH one_le_two
  norm_num [ENNReal.rpow_two] at h
  exact h

/-- **Young's inequality for Volterra integrals** (`L¹ ∗ L² ⊂ L²` on `(0,T)`): for a measurable
kernel `k : ℝ → ℝ≥0∞` and an a.e.-measurable `H : ℝ → ℝ≥0∞`,
`∫₀ᵀ (∫₀ᵗ k(t−s) H(s) ds)² dt ≤ (∫₀ᵀ k)² ∫₀ᵀ H²`. -/
theorem lintegral_sq_volterra_le {T : ℝ} (k : ℝ → ℝ≥0∞) (hk : Measurable k)
    {H : ℝ → ℝ≥0∞}
    (hH : AEMeasurable H (volume.restrict (Ioo 0 T))) :
    ∫⁻ t in Ioo 0 T, (∫⁻ s in Ioo 0 t, k (t - s) * H s) ^ 2 ≤
      (∫⁻ τ in Ioo 0 T, k τ) ^ 2 * ∫⁻ s in Ioo 0 T, H s ^ 2 := by
  let K := (Ioo 0 T).indicator H
  let J := (Ioo 0 T).indicator k
  have hK : AEMeasurable K := (aemeasurable_indicator_iff measurableSet_Ioo).2 hH
  have hJ : AEMeasurable J := (hk.indicator measurableSet_Ioo).aemeasurable
  have hle (t) (ht : t ∈ Ioo 0 T) :
      ∫⁻ s in Ioo 0 t, k (t - s) * H s ≤ ∫⁻ s, K s * J (t - s) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono (indicator_le fun s hs ↦ ?_)
    have h1 : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h2 : t - s ∈ Ioo 0 T := ⟨sub_pos.2 hs.2, by linarith [hs.1, ht.2]⟩
    simp [K, J, h1, h2, mul_comm]
  have hy := YoungConvolution.lintegral_rpow_lintegral_mul_le volume hK hJ (p := 1) (r := 2)
    (q := 2) le_rfl one_le_two two_pos (by norm_num)
  calc _ ≤ ∫⁻ t, (∫⁻ s, K s * J (t - s)) ^ 2 :=
        (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ pow_le_pow_left (hle t ht) 2).trans
          (setLIntegral_le_lintegral _ _)
    _ ≤ _ := by
        have e : ∀ s, K s ^ 2 = (Ioo 0 T).indicator (fun s ↦ H s ^ 2) s := fun s ↦ by
          by_cases hs : s ∈ Ioo 0 T <;> simp [K, hs]
        simpa [ENNReal.rpow_two, e, J, lintegral_indicator measurableSet_Ioo, mul_comm] using hy

end VolterraKernel

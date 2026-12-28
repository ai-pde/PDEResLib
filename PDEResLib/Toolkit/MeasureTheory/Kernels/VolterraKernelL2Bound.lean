import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Young's inequality for Volterra integrals: `‖∫₀ᵗ k(t−s) H(s) ds‖_{L²(0,T)} ≤ ‖k‖_{L¹(0,T)} ‖H‖_{L²(0,T)}`

For a nonnegative kernel `k` and a nonnegative function `H` (both `ℝ≥0∞`-valued, Lebesgue
integrals), the Volterra integral `V(t) = ∫₀ᵗ k(t − s) H(s) ds` satisfies

  `∫₀ᵀ V(t)² dt ≤ (∫₀ᵀ k)² · ∫₀ᵀ H(s)² ds`   (`VolterraKernel.lintegral_sq_volterra_le`).

This is Young's convolution inequality `L¹ ∗ L² ⊂ L²` on the interval, proved directly: the
Cauchy–Schwarz inequality `V(t)² ≤ (∫₀ᵗ k(t−s) ds) (∫₀ᵗ k(t−s) H(s)² ds)`, the translation
invariance of Lebesgue measure (`lintegral_Ioo_sub_left`, `lintegral_Ioo_sub_right`) and Tonelli's
theorem. It is the time-integrability estimate behind Duhamel formulas with a singular but
integrable kernel, e.g. the gradient estimate `‖∇S(τ)‖ ≲ τ^{−1/2}` of the heat semigroup, which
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
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x ↦ k x ^ (1 / 2 : ℝ)) (g := fun x ↦ k x ^ (1 / 2 : ℝ) * H x)
    (hk.pow_const _) ((hk.pow_const _).mul hH)
  have e1 : ∀ x, (k x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k x := fun x ↦ by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ x, (k x ^ (1 / 2 : ℝ) * H x) ^ (2 : ℝ) = k x * H x ^ 2 := fun x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1, ENNReal.rpow_two]
  have e3 : ∀ x, ((fun x ↦ k x ^ (1 / 2 : ℝ)) * fun x ↦ k x ^ (1 / 2 : ℝ) * H x) x
      = k x * H x := fun x ↦ by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← sq, rpow_half_pow_two]
  simp only [e1, e2, e3] at h
  calc (∫⁻ x, k x * H x ∂μ) ^ 2
      ≤ ((∫⁻ x, k x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, k x * H x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (∫⁻ x, k x ∂μ) * ∫⁻ x, k x * H x ^ 2 ∂μ := by
        rw [mul_pow, rpow_half_pow_two, rpow_half_pow_two]

/-- **Young's inequality for Volterra integrals** (`L¹ ∗ L² ⊂ L²` on `(0,T)`): for a measurable
kernel `k : ℝ → ℝ≥0∞` with `∫₀ᵀ k < ∞` and an a.e.-measurable `H : ℝ → ℝ≥0∞`,
`∫₀ᵀ (∫₀ᵗ k(t−s) H(s) ds)² dt ≤ (∫₀ᵀ k)² ∫₀ᵀ H²`. -/
theorem lintegral_sq_volterra_le {T : ℝ} (k : ℝ → ℝ≥0∞) (hk : Measurable k)
    (hkT : ∫⁻ τ in Ioo 0 T, k τ ≠ ⊤) {H : ℝ → ℝ≥0∞}
    (hH : AEMeasurable H (volume.restrict (Ioo 0 T))) :
    ∫⁻ t in Ioo 0 T, (∫⁻ s in Ioo 0 t, k (t - s) * H s) ^ 2 ≤
      (∫⁻ τ in Ioo 0 T, k τ) ^ 2 * ∫⁻ s in Ioo 0 T, H s ^ 2 := by
  set K := ∫⁻ τ in Ioo 0 T, k τ with hK
  -- the restricted-measurability of `H` on subintervals
  have hHt : ∀ t ∈ Ioo 0 T, AEMeasurable H (volume.restrict (Ioo 0 t)) := fun t ht ↦
    hH.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
  -- Step 1: Cauchy–Schwarz pointwise in `t`
  have step1 : ∀ t ∈ Ioo 0 T, (∫⁻ s in Ioo 0 t, k (t - s) * H s) ^ 2 ≤
      K * ∫⁻ s in Ioo 0 t, k (t - s) * H s ^ 2 := by
    intro t ht
    have hkm : AEMeasurable (fun s ↦ k (t - s)) (volume.restrict (Ioo 0 t)) :=
      (hk.comp (measurable_const.sub measurable_id)).aemeasurable
    refine (lintegral_mul_sq_le _ hkm (hHt t ht)).trans (mul_le_mul_left ?_ _)
    rw [lintegral_Ioo_sub_left]
    exact lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)
  -- Step 2: the inner integral as an indicator integral over `(0,T)`
  have step2 : ∀ t ∈ Ioo 0 T, ∫⁻ s in Ioo 0 t, k (t - s) * H s ^ 2 =
      ∫⁻ s in Ioo 0 T, (Ioo 0 t).indicator (fun s ↦ k (t - s) * H s ^ 2) s := by
    intro t ht
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le)]
  -- Step 3: Tonelli
  set G : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ (Ioo 0 t).indicator (fun s ↦ k (t - s) * H s ^ 2) s with hG
  have hGm : AEMeasurable (Function.uncurry G)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1} := by
      have : {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1} = {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1} := by
        ext p; simp [Ioo]
      rw [this]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have hf : AEMeasurable (fun p : ℝ × ℝ ↦ k (p.1 - p.2) * H p.2 ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
      (hk.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
        ((hH.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const 2)
    have : Function.uncurry G =
        {p : ℝ × ℝ | p.2 ∈ Ioo 0 p.1}.indicator (fun p : ℝ × ℝ ↦ k (p.1 - p.2) * H p.2 ^ 2) := by
      funext p
      simp only [Function.uncurry, hG, indicator, mem_setOf_eq]
    rw [this]
    exact hf.indicator hset
  have step3 : ∫⁻ t in Ioo 0 T, ∫⁻ s in Ioo 0 T, G t s =
      ∫⁻ s in Ioo 0 T, ∫⁻ t in Ioo 0 T, G t s :=
    lintegral_lintegral_swap hGm
  -- Step 4: the `t`-integral for fixed `s`
  have step4 : ∀ s ∈ Ioo 0 T, ∫⁻ t in Ioo 0 T, G t s ≤ K * H s ^ 2 := by
    intro s hs
    have e : ∀ t, G t s = (Ioi s).indicator (fun t ↦ k (t - s)) t * H s ^ 2 := by
      intro t
      simp only [hG, indicator, mem_Ioo, mem_Ioi]
      by_cases hts : s < t
      · simp [hs.1, hts]
      · simp [hts]
    simp_rw [e]
    have hm : Measurable fun t ↦ (Ioi s).indicator (fun t ↦ k (t - s)) t :=
      (hk.comp (measurable_id.sub measurable_const)).indicator measurableSet_Ioi
    rw [lintegral_mul_const _ hm, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Ioi s ∩ Ioo 0 T = Ioo s T := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hs.1.trans h1, h2⟩
    rw [hinter, lintegral_Ioo_sub_right]
    refine mul_le_mul_left ?_ _
    exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [hs.1]))
  -- assemble
  calc ∫⁻ t in Ioo 0 T, (∫⁻ s in Ioo 0 t, k (t - s) * H s) ^ 2
      ≤ ∫⁻ t in Ioo 0 T, K * ∫⁻ s in Ioo 0 T, G t s := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [← step2 t ht]
        exact step1 t ht
    _ = K * ∫⁻ s in Ioo 0 T, ∫⁻ t in Ioo 0 T, G t s := by
        rw [lintegral_const_mul' _ _ hkT, step3]
    _ ≤ K * ∫⁻ s in Ioo 0 T, K * H s ^ 2 := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact step4 s hs
    _ = K ^ 2 * ∫⁻ s in Ioo 0 T, H s ^ 2 := by
        rw [lintegral_const_mul' _ _ hkT, ← mul_assoc, sq]

end VolterraKernel

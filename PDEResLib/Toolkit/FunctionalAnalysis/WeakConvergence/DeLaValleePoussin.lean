import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# The de la Vallée-Poussin criterion

A sequence (or any family) of functions on a finite measure space, bounded in `L¹`, is uniformly
integrable if and only if the integrals `∫ Φ(|fᵢ|)` are bounded for some convex increasing function
`Φ` with superlinear growth, `Φ(t) / t → ∞`.

## Main results

* `PDEResLib.unifIntegrable_of_lintegral_superlinear`: superlinear bounds imply uniform
  integrability.
* `PDEResLib.exists_superlinear_of_unifIntegrable`: the construction of `Φ`.
* `PDEResLib.uniformIntegrable_iff_exists_superlinear`: **the de la Vallée-Poussin criterion**.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {α F ι : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  {f : ι → α → F}

/-- A tail bound: if `Φ(t) ≥ K t` for `t ≥ C` and `∫ Φ(|f|) ≤ M`, then
`K ∫_{|f| ≥ C} |f| ≤ M`. -/
theorem mul_eLpNorm_indicator_le {g : α → F} (hg : AEStronglyMeasurable g μ) {Φ : ℝ → ℝ} {K C : ℝ≥0}
    (hΦ : ∀ t : ℝ, C ≤ t → K * t ≤ Φ t) :
    K * eLpNorm ({x | C ≤ ‖g x‖₊}.indicator g) 1 μ ≤ ∫⁻ x, ENNReal.ofReal (Φ ‖g x‖) ∂μ := by
  have hA : NullMeasurableSet {x | C ≤ ‖g x‖₊} μ :=
    nullMeasurableSet_le aemeasurable_const hg.nnNorm.aemeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hg.indicator₀ hA),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : C ≤ ‖g x‖₊
  · rw [indicator_of_mem (by exact hx), ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    exact ENNReal.ofReal_le_ofReal (hΦ _ hx)
  · rw [indicator_of_notMem (by exact hx)]
    simp

/-- **Superlinear bounds imply uniform integrability.** -/
theorem unifIntegrable_of_lintegral_superlinear (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {Φ : ℝ → ℝ} (hΦ : Tendsto (fun t ↦ Φ t / t) atTop atTop) {M : ℝ≥0}
    (hM : ∀ i, ∫⁻ x, ENNReal.ofReal (Φ ‖f i x‖) ∂μ ≤ M) : UnifIntegrable f 1 μ := by
  refine unifIntegrable_of le_rfl ENNReal.one_ne_top hf fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hη' : 0 < η := ENNReal.coe_pos.1 hη
  set K : ℝ≥0 := M / η + 1
  have hK : 0 < K := by positivity
  obtain ⟨C₀, hC₀⟩ := eventually_atTop.1 (hΦ.eventually_ge_atTop (K : ℝ))
  refine ⟨max C₀.toNNReal 1, fun i ↦ ?_⟩
  have h1 := mul_eLpNorm_indicator_le (hf i) (Φ := Φ) (K := K) (C := max C₀.toNNReal 1)
    fun t ht ↦ by
      rw [NNReal.coe_max, NNReal.coe_one] at ht
      have h1 : 1 ≤ t := (le_max_right _ _).trans ht
      have h2 : C₀ ≤ t := (Real.le_coe_toNNReal C₀).trans ((le_max_left _ _).trans ht)
      exact (le_div_iff₀ (by linarith)).1 (hC₀ t h2)
  have h2 := h1.trans (hM i)
  refine le_trans ?_ hηε.le
  have h3 : (M : ℝ≥0∞) ≤ K * η := by
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ?_
    rw [add_mul, div_mul_cancel₀ _ hη'.ne', one_mul]
    exact le_self_add
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hK.ne') ENNReal.coe_ne_top).1
    (h2.trans h3)

/-! ### The construction of the function -/

/-- The function `Φ(t) = ∑ₖ (t - Cₖ)⁺` for a sequence `Cₖ ≥ k`. -/
def vpFunction (C : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, max (t - C k) 0

variable {C : ℕ → ℝ}

/-- For `t ≤ n` only the first `n` terms contribute. -/
theorem vpFunction_eq_sum (hC : ∀ k : ℕ, (k : ℝ) ≤ C k) {t : ℝ} {n : ℕ} (ht : t ≤ n) :
    vpFunction C t = ∑ k ∈ Finset.range n, max (t - C k) 0 :=
  tsum_eq_sum fun k hk ↦ max_eq_right <| by
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hk)
    linarith [hC k]

/-- The function `Φ` is nonnegative. -/
theorem vpFunction_nonneg (t : ℝ) : 0 ≤ vpFunction C t := tsum_nonneg fun _ ↦ le_max_right _ _

/-- The function `Φ` is monotone. -/
theorem monotone_vpFunction (hC : ∀ k : ℕ, (k : ℝ) ≤ C k) : Monotone (vpFunction C) := by
  intro s t hst
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [vpFunction_eq_sum hC hn, vpFunction_eq_sum hC (hst.trans hn)]
  exact Finset.sum_le_sum fun k _ ↦ max_le_max (by linarith) le_rfl

/-- The function `Φ` is convex. -/
theorem convexOn_vpFunction (hC : ∀ k : ℕ, (k : ℝ) ≤ C k) : ConvexOn ℝ univ (vpFunction C) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max (max s t) (a • s + b • t))
  rw [vpFunction_eq_sum hC ((le_max_right _ _).trans hn),
    vpFunction_eq_sum hC ((le_max_left s t).trans ((le_max_left _ _).trans hn)),
    vpFunction_eq_sum hC ((le_max_right s t).trans ((le_max_left _ _).trans hn)),
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [smul_eq_mul]
  refine max_le ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (s - C k) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (t - C k) 0) hb
  have h3 : a * s + b * t - C k = a * (s - C k) + b * (t - C k) := by
    linear_combination (C k) * hab
  linarith

/-- The function `Φ` grows faster than every linear function. -/
theorem tendsto_vpFunction_div (hC : ∀ k : ℕ, (k : ℝ) ≤ C k) :
    Tendsto (fun t ↦ vpFunction C t / t) atTop atTop := by
  refine tendsto_atTop.2 fun K ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * K)
  filter_upwards [eventually_ge_atTop (2 * ∑ k ∈ Finset.range n, |C k| + 1)] with t ht
  have hS : 0 ≤ ∑ k ∈ Finset.range n, |C k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  obtain ⟨m, hm⟩ := exists_nat_ge (max t n)
  have hnm : n ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  rw [vpFunction_eq_sum hC ((le_max_left _ _).trans hm)]
  have h1 : ∑ k ∈ Finset.range n, (t / 2) ≤ ∑ k ∈ Finset.range n, max (t - C k) 0 := by
    refine Finset.sum_le_sum fun k hk ↦ le_trans ?_ (le_max_left _ _)
    have h2 : |C k| ≤ ∑ k ∈ Finset.range n, |C k| :=
      Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) hk
    linarith [le_abs_self (C k)]
  have h3 : ∑ k ∈ Finset.range n, max (t - C k) 0 ≤ ∑ k ∈ Finset.range m, max (t - C k) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ ↦ le_max_right _ _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  nlinarith

/-- **Uniformly integrable families have superlinear bounds**: there is a nonnegative convex
increasing function `Φ` with `Φ(t) / t → ∞` and `∫ Φ(|fᵢ|) ≤ 2` for all `i`. -/
theorem exists_superlinear_of_unifIntegrable (hf : UniformIntegrable f 1 μ) :
    ∃ Φ : ℝ → ℝ, (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
      Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
        ∀ i, ∫⁻ x, ENNReal.ofReal (Φ ‖f i x‖) ∂μ ≤ 2 := by
  have hfm (i : ι) : AEStronglyMeasurable (f i) μ := (hf.memLp one_ne_zero i).aestronglyMeasurable
  choose C₀ hC₀ using fun k : ℕ ↦ hf.spec one_ne_zero ENNReal.one_ne_top
    (ENNReal.pow_pos (show (0 : ℝ≥0∞) < 2⁻¹ by norm_num) k)
  let C : ℕ → ℝ := fun k ↦ max (C₀ k) k
  have hC (k : ℕ) : (k : ℝ) ≤ C k := le_max_right _ _
  refine ⟨vpFunction C, vpFunction_nonneg, monotone_vpFunction hC, convexOn_vpFunction hC,
    tendsto_vpFunction_div hC, fun i ↦ ?_⟩
  have h1 (t : ℝ) : ENNReal.ofReal (vpFunction C t) = ∑' k, ENNReal.ofReal (max (t - C k) 0) := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    rw [vpFunction_eq_sum hC hn, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_right _ _]
    refine (tsum_eq_sum fun k hk ↦ ?_).symm
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hk)
    rw [max_eq_right (by linarith [hC k]), ENNReal.ofReal_zero]
  simp only [h1]
  rw [lintegral_tsum fun k ↦ ((((hfm i).norm.aemeasurable.sub_const _).max
    aemeasurable_const).ennreal_ofReal)]
  calc ∑' k, ∫⁻ x, ENNReal.ofReal (max (‖f i x‖ - C k) 0) ∂μ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
        refine tsum_le_tsum fun k ↦ le_trans ?_ (hC₀ k i)
        have hA : NullMeasurableSet {x | C₀ k ≤ ‖f i x‖₊} μ :=
          nullMeasurableSet_le aemeasurable_const (hfm i).nnNorm.aemeasurable
        rw [eLpNorm_one_eq_lintegral_eNorm ((hfm i).indicator₀ hA)]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : C₀ k ≤ ‖f i x‖₊
        · rw [indicator_of_mem (by exact hx), ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal (max_le ?_ (norm_nonneg _))
          have h3 : (0 : ℝ) ≤ C k := (Nat.cast_nonneg k).trans (hC k)
          linarith
        · have h4 : ‖f i x‖ ≤ C₀ k := (not_le.1 hx).le
          have h3 : ‖f i x‖ ≤ C k := h4.trans (le_max_left _ _)
          rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
          exact zero_le
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- **The de la Vallée-Poussin criterion** on a finite measure space: a family of functions is
bounded in `L¹` and uniformly integrable if and only if `∫ Φ(|fᵢ|)` is bounded for some nonnegative
convex increasing function `Φ` with `Φ(t) / t → ∞`. -/
theorem uniformIntegrable_iff_exists_superlinear [IsFiniteMeasure μ]
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    UniformIntegrable f 1 μ ↔ ∃ Φ : ℝ → ℝ, (∀ t, 0 ≤ Φ t) ∧ Monotone Φ ∧ ConvexOn ℝ univ Φ ∧
      Tendsto (fun t ↦ Φ t / t) atTop atTop ∧
        ∃ M : ℝ≥0, ∀ i, ∫⁻ x, ENNReal.ofReal (Φ ‖f i x‖) ∂μ ≤ M := by
  constructor
  · intro h
    obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_superlinear_of_unifIntegrable h
    exact ⟨Φ, h1, h2, h3, h4, 2, by simpa using h5⟩
  · rintro ⟨Φ, -, -, -, h4, M, h5⟩
    refine ⟨unifIntegrable_of_lintegral_superlinear hf h4 h5, ?_⟩
    obtain ⟨C₀, hC₀⟩ := eventually_atTop.1 (h4.eventually_ge_atTop 1)
    set C : ℝ≥0 := max C₀.toNNReal 1
    refine lt_of_le_of_lt (iSup_le fun i ↦ ?_) (b := C * μ univ + M)
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _),
        ENNReal.coe_lt_top⟩)
    rw [eLpNorm_one_eq_lintegral_eNorm (hf i), ← lintegral_const]
    refine le_trans ?_ (add_le_add le_rfl (h5 i))
    rw [← lintegral_add_left measurable_const]
    refine lintegral_mono fun x ↦ ?_
    rcases le_total ‖f i x‖₊ C with hx | hx
    · exact (ENNReal.coe_le_coe.2 hx).trans le_self_add
    · refine le_trans ?_ le_add_self
      have hx' : (C : ℝ) ≤ ‖f i x‖ := hx
      have h6 : (1 : ℝ) ≤ C := by exact_mod_cast le_max_right C₀.toNNReal 1
      have h7 : C₀ ≤ C := (Real.le_coe_toNNReal C₀).trans (by exact_mod_cast le_max_left _ _)
      have h8 := (le_div_iff₀ (by linarith)).1 (hC₀ _ (h7.trans hx'))
      rw [one_mul] at h8
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h8

end PDEResLib

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Comparison of a measure with a Hausdorff measure by densities

Let `μ` be a measure on a metric space and `s > 0`. If the upper `s`-dimensional density of `μ` is
bounded on a set `S`, then `μ` is bounded by the Hausdorff measure `μH[s]` on `S`; if it is bounded
from below on `S`, then `μH[s]` is bounded by `μ` on `S` (Ambrosio–Fusco–Pallara, Theorem 2.56;
Evans–Gariepy, Section 2.4). The measure `μH[s]` is the one of Mathlib, normalised by `diam ^ s`.

## Main results

* `PDEResLib.measure_le_mul_hausdorffMeasure`: if `μ(B_r(x)) ≤ C r ^ s` for all small `r`, at every
  `x ∈ S`, then `μ(S) ≤ C μH[s](S)`.
* `PDEResLib.hausdorffMeasure_le_mul_measure`: if `c r ^ s ≤ μ(B_r(x))` for arbitrarily small `r`,
  at every `x ∈ S`, then `μH[s](S) ≤ 10 ^ s c⁻¹ μ(S)`.
* `PDEResLib.hausdorffMeasure_eq_zero_of_frequently_le`: the corresponding null set criterion.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace PDEResLib

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} {S : Set α}
  {s : ℝ} {C c : ℝ≥0∞}

/-- The version of `measure_le_mul_hausdorffMeasure` with a uniform bound on the radii. -/
private theorem measure_le_mul_hausdorffMeasure_aux (hC0 : C ≠ 0) (hC : C ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ r ∈ Ioo 0 δ, μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    μ S ≤ C * μH[s] S := by
  have h1 : C⁻¹ • μ.restrict S ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (δ / 2)) (by simpa using hδ)
      fun t ht ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul' ?_
    refine (measure_mono (subset_closure (s := t))).trans ?_
    rw [Measure.restrict_apply isClosed_closure.measurableSet]
    rcases (closure t ∩ S).eq_empty_or_nonempty with he | ⟨x, hxt, hxS⟩
    · rw [he, measure_empty]
      exact zero_le
    have hfin : ediam t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    have hd : (ediam t).toReal < δ :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) ht).trans_lt (by linarith)
    -- the bound for all radii larger than the diameter
    have hr : ∀ r ∈ Ioo (ediam t).toReal δ, μ (closure t ∩ S) ≤ C * ENNReal.ofReal r ^ s := by
      intro r hr
      refine le_trans (measure_mono fun y hy ↦ ?_)
        (h x hxS r ⟨ENNReal.toReal_nonneg.trans_lt hr.1, hr.2⟩)
      rw [mem_closedBall, dist_edist]
      refine le_trans (ENNReal.toReal_mono hfin ?_) hr.1.le
      rw [← ediam_closure t]
      exact edist_le_ediam_of_mem hy.1 hxt
    have hlim : Tendsto (fun r ↦ C * ENNReal.ofReal r ^ s) (𝓝[>] (ediam t).toReal)
        (𝓝 (C * ediam t ^ s)) := by
      have h2 : ContinuousAt (fun r ↦ C * ENNReal.ofReal r ^ s) (ediam t).toReal :=
        ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.comp
          ENNReal.continuous_ofReal).tendsto _) (.inr hC)
      have h3 := h2.tendsto
      rw [ENNReal.ofReal_toReal hfin] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr' using hr r hr'
  have h2 := h1 S
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_self, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC), mul_comm] at h2
  exact h2

/-- **Upper density bound**: if at every point `x` of `S` one has `μ(B_r(x)) ≤ C r ^ s` for all
small `r`, then `μ(S) ≤ C μH[s](S)`. -/
theorem measure_le_mul_hausdorffMeasure (hC0 : C ≠ 0) (hC : C ≠ ⊤)
    (h : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s) :
    μ S ≤ C * μH[s] S := by
  let T : ℕ → Set α := fun k ↦
    {x ∈ S | ∀ r ∈ Ioo 0 (1 / (k + 1 : ℝ)), μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s}
  have hT : Monotone T := fun j k hjk x hx ↦ ⟨hx.1, fun r hr ↦ hx.2 r ⟨hr.1, hr.2.trans_le
    (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩⟩
  have hU : S = ⋃ k, T k := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun k x hx ↦ hx.1)
    obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h x hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
    exact mem_iUnion.2 ⟨k, hx, fun r hr ↦ h1 ⟨hr.1, hr.2.trans hk⟩⟩
  nth_rewrite 1 [hU]
  rw [hT.measure_iUnion]
  refine iSup_le fun k ↦ (measure_le_mul_hausdorffMeasure_aux hC0 hC
    (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)
    fun x (hx : x ∈ T k) ↦ hx.2).trans ?_
  gcongr
  exact fun x hx ↦ hx.1

/-- The version of `hausdorffMeasure_le_mul_measure` with an open set on the right. -/
theorem hausdorffMeasure_le_mul_measure_of_isOpen [SecondCountableTopology α] (hs : 0 < s)
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) {U : Set α} (hU : IsOpen U) (hSU : S ⊆ U)
    (h : ∀ x ∈ S, ∃ᶠ r in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal r ^ s ≤ μ (closedBall x r)) :
    μH[s] S ≤ 10 ^ s * c⁻¹ * μ U := by
  let t : ℕ → Set (α × ℝ) := fun n ↦ {p | p.1 ∈ S ∧ p.2 ∈ Ioc 0 (1 / (n + 1 : ℝ)) ∧
    closedBall p.1 p.2 ⊆ U ∧ c * ENNReal.ofReal p.2 ^ s ≤ μ (closedBall p.1 p.2)}
  have hex (n : ℕ) := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (t n)
    (fun p ↦ p.1) (fun p ↦ p.2) (1 / (n + 1 : ℝ)) (fun p hp ↦ hp.2.1.2) 5 (by norm_num)
  choose u hut hdisj hcov using hex
  have hcount (n : ℕ) : (u n).Countable := (hdisj n).countable_of_nonempty_interior fun p hp ↦
    ⟨p.1, ball_subset_interior_closedBall (mem_ball_self (hut n hp).2.1.1)⟩
  have (n : ℕ) : Countable (u n) := (hcount n).to_subtype
  have hdiam (p : α × ℝ) (hp : 0 < p.2) :
      ediam (closedBall p.1 (5 * p.2)) ≤ 10 * ENNReal.ofReal p.2 := by
    refine ediam_closedBall_le.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ENNReal.ofReal_ofNat]
    norm_num
  have h0 : Tendsto (fun n : ℕ ↦ 10 * ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul (a := 10) h1 (.inr (by norm_num))
  refine (Measure.hausdorffMeasure_le_liminf_tsum s S _ h0
    (fun n (p : u n) ↦ closedBall p.val.1 (5 * p.val.2)) (.of_forall fun n p ↦ ?_)
    (.of_forall fun n x hx ↦ ?_)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
  · refine (hdiam _ (hut n p.property).2.1.1).trans ?_
    gcongr
    exact (hut n p.property).2.1.2
  · -- the balls cover `S`
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hU x (hSU hx)
    obtain ⟨r, h2, hr⟩ := ((h x hx).and_eventually (Ioo_mem_nhdsGT
      (show 0 < min δ (1 / (n + 1 : ℝ)) by positivity))).exists
    obtain ⟨q, hq, hsub⟩ := hcov n (x, r) ⟨hx, ⟨hr.1, (hr.2.trans_le (min_le_right _ _)).le⟩,
      (closedBall_subset_ball (hr.2.trans_le (min_le_left _ _))).trans h1, h2⟩
    exact mem_iUnion.2 ⟨⟨q, hq⟩, hsub (mem_closedBall_self hr.1.le)⟩
  · -- the sum of the diameters
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    calc ∑' p : u n, ediam (closedBall p.val.1 (5 * p.val.2)) ^ s
        ≤ ∑' p : u n, 10 ^ s * c⁻¹ * μ (closedBall p.val.1 p.val.2) := by
          refine tsum_le_tsum fun p ↦ ?_
          refine (ENNReal.rpow_le_rpow (hdiam _ (hut n p.property).2.1.1) hs.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, mul_assoc]
          gcongr
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hc), mul_comm]
          exact (hut n p.property).2.2.2
      _ = 10 ^ s * c⁻¹ * μ (⋃ p : u n, closedBall p.val.1 p.val.2) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (f := fun p : u n ↦ closedBall p.val.1 p.val.2)
            (fun p q hpq ↦ hdisj n p.property q.property (Subtype.coe_injective.ne hpq))
            fun p ↦ isClosed_closedBall.measurableSet]
      _ ≤ 10 ^ s * c⁻¹ * μ U := by
          gcongr
          exact iUnion_subset fun p ↦ (hut n p.property).2.2.1

/-- **Lower density bound**: if at every point `x` of `S` one has `c r ^ s ≤ μ(B_r(x))` for
arbitrarily small `r`, then `μH[s](S) ≤ 10 ^ s c⁻¹ μ(S)`. -/
theorem hausdorffMeasure_le_mul_measure [SecondCountableTopology α] [μ.OuterRegular] (hs : 0 < s)
    (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : ∀ x ∈ S, ∃ᶠ r in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal r ^ s ≤ μ (closedBall x r)) :
    μH[s] S ≤ 10 ^ s * c⁻¹ * μ S := by
  have hK : (10 : ℝ≥0∞) ^ s * c⁻¹ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hs.le (by norm_num)) (ENNReal.inv_ne_top.2 hc0)
  have hK0 : (10 : ℝ≥0∞) ^ s * c⁻¹ ≠ 0 := mul_ne_zero
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne' (ENNReal.inv_ne_zero.2 hc)
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hK0) (.inl hK)]
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨U, hSU, hU, hUb⟩ := S.exists_isOpen_lt_of_lt b hb
  refine lt_of_le_of_lt ?_ hUb
  rw [ENNReal.div_le_iff_le_mul (.inl hK0) (.inl hK), mul_comm]
  exact hausdorffMeasure_le_mul_measure_of_isOpen hs hc0 hc hU hSU h

/-- If `μ(S) = 0` and the upper `s`-dimensional density of `μ` is positive at every point of `S`,
then `μH[s](S) = 0`. -/
theorem hausdorffMeasure_eq_zero_of_frequently_le [SecondCountableTopology α] [μ.OuterRegular]
    (hs : 0 < s) (h0 : μ S = 0)
    (h : ∀ x ∈ S, ∃ c : ℝ≥0∞, c ≠ 0 ∧
      ∃ᶠ r in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal r ^ s ≤ μ (closedBall x r)) :
    μH[s] S = 0 := by
  let T : ℕ → Set α := fun k ↦
    {x ∈ S | ∃ᶠ r in 𝓝[>] (0 : ℝ), (k + 1 : ℝ≥0∞)⁻¹ * ENNReal.ofReal r ^ s ≤ μ (closedBall x r)}
  have hU : S ⊆ ⋃ k, T k := fun x hx ↦ by
    obtain ⟨c, hc, h1⟩ := h x hx
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hc
    refine mem_iUnion.2 ⟨k, hx, h1.mono fun r hr ↦ le_trans ?_ hr⟩
    gcongr
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hk.le
  refine measure_mono_null hU (measure_iUnion_null fun k ↦ le_antisymm ?_ zero_le)
  refine (hausdorffMeasure_le_mul_measure (μ := μ) (c := (k + 1 : ℝ≥0∞)⁻¹) hs
    (ENNReal.inv_ne_zero.2 (by finiteness)) (ENNReal.inv_ne_top.2 (by positivity))
    fun x (hx : x ∈ T k) ↦ hx.2).trans ?_
  rw [measure_mono_null (fun x (hx : x ∈ T k) ↦ hx.1) h0, mul_zero]

end PDEResLib

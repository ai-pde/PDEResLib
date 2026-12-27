import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Differentiability a.e. of `W^{1,p}(Ω; F)` functions, `p > n`

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure
`μ`, `Ω ⊆ E` open (no boundedness or regularity) and `F` a real Banach space. If
`f ∈ W^{1,p}(Ω; F)` with `n < p ≤ ∞`, `1 ≤ p`, then every representative `g` of `f` which is
continuous on `Ω` is (Fréchet) differentiable at almost every point `x ∈ Ω`, with derivative the
weak differential `Df x` (Evans §5.8.3, Theorem 5).

## Main results

* `PDEResLib.ae_tendsto_lintegral_enorm_sub_rpow_div`: Lebesgue points in the `Lᵠ` sense. For
  `G ∈ Lᵠ(E; H)`, `1 ≤ q < ∞`, a.e. `x` satisfies
  `μ(B̄(x, r))⁻¹ ∫_{B̄(x, r)} ‖G y - G x‖^q → 0` as `r → 0⁺`.
* `PDEResLib.MemWkp.ae_hasFDerivAt`: `HasFDerivAt g (Df x) x` for a.e. `x ∈ Ω`.
* `PDEResLib.MemWkp.ae_differentiableAt_fderiv_eq`: the same in Evans' form, `g` is
  differentiable a.e. in `Ω` and `fderiv ℝ g = Df` a.e. in `Ω`.

## Implementation notes

* Mathlib's Lebesgue differentiation theorem is stated for `L¹` averages
  (`VitaliFamily.ae_tendsto_lintegral_enorm_sub_div`). The `Lᵠ` version follows its proof: apply
  `VitaliFamily.ae_tendsto_lintegral_div` to `‖G - c‖^q` (cut off to a ball) for `c` in a
  countable set dense in the range of `G`, and use `(a + b)^q ≤ 2^{q-1} (a^q + b^q)`.
* At a Lebesgue point `x ∈ Ω` of `Df` of exponent `q` (`n < q < ∞`, `q = p` if `p < ∞`), the local
  Morrey estimate (`PDEResLib.MemWkp.enorm_sub_le_of_closedBall_subset`) for
  `w y = f y - Df x (y - x)` on a ball around `x` gives
  `‖g (x + h) - g x - Df x h‖ ≤ C ‖h‖ (μ(B̄(x, 2‖h‖))⁻¹ ∫_{B̄(x, 2‖h‖)} ‖Df - Df x‖^q)^{1/q}`,
  which is `o(‖h‖)`. No basis of `E` and no rational approximation of the gradient is used.
* For `p = ∞` the exponent is lowered to `q = n + 1` on balls (`PDEResLib.MemWkp.mono_exponent`),
  and the local statements are patched together over a countable cover
  (`PDEResLib.ae_restrict_of_forall_exists_ball`).
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Lebesgue points in the `Lᵠ` sense -/

/-- **Lebesgue points in the `Lᵠ` sense**: for `G ∈ Lᵠ(E; H)`, `1 ≤ q < ∞`, almost every `x` is
a Lebesgue point of `G` of exponent `q`:
`μ(B̄(x, r))⁻¹ ∫_{B̄(x, r)} ‖G y - G x‖^q dμ(y) → 0` as `r → 0⁺`. -/
theorem ae_tendsto_lintegral_enorm_sub_rpow_div {H : Type*} [NormedAddCommGroup H] {G : E → H}
    {q : ℝ} (hq : 1 ≤ q) (hG : MemLp G (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => (∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q ∂μ) /
      μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  set G' := hG.aestronglyMeasurable.mk G
  have hG' : StronglyMeasurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hGG' : G =ᵐ[μ] G' := hG.aestronglyMeasurable.ae_eq_mk
  obtain ⟨t, htc, ht⟩ := hG'.isSeparable_range
  set v := IsUnifLocDoublingMeasure.vitaliFamily μ 1
  set φ : ℕ → H → E → ℝ≥0∞ := fun N c => (ball (0 : E) N).indicator fun y => ‖G' y - c‖ₑ ^ q
  have main : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ c ∈ t, Tendsto (fun a => (∫⁻ y in a, φ N c y ∂μ) / μ a)
      (v.filterAt x) (𝓝 (φ N c x)) := by
    rw [ae_all_iff]
    intro N
    rw [ae_ball_iff htc]
    intro c _
    refine v.ae_tendsto_lintegral_div ?_ ?_
    · exact (((hG'.sub stronglyMeasurable_const).enorm.pow_const q).indicator
        measurableSet_ball).aemeasurable
    · haveI : IsFiniteMeasure (μ.restrict (ball (0 : E) N)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have hm : MemLp (fun y => G' y - c) (ENNReal.ofReal q) (μ.restrict (ball (0 : E) N)) :=
        ((hG.ae_eq hGG').restrict _).sub (memLp_const c)
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simpa using hq0) (by simp)
        hm.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hq0.le] at this
      simp only [φ, lintegral_indicator measurableSet_ball]
      exact this.ne
  filter_upwards [main, hGG'] with x hx hxG
  -- the convergence for each `c ∈ t`
  have M : ∀ c ∈ t, Tendsto (fun r => (∫⁻ y in closedBall x r, ‖G' y - c‖ₑ ^ q ∂μ) /
      μ (closedBall x r)) (𝓝[>] 0) (𝓝 (‖G' x - c‖ₑ ^ q)) := by
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hxN : x ∈ ball (0 : E) N := mem_ball_zero_iff.2 hN
    have h1 := (hx N c hc).comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ
      (fun _ => x) id tendsto_id (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
        simpa using hr.le))
    simp only [φ, indicator_of_mem hxN] at h1
    refine h1.congr' ?_
    obtain ⟨δ, hδ, hδN⟩ := isOpen_ball.mem_nhds hxN |> Metric.nhds_basis_closedBall.mem_iff.mp
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    simp only [Function.comp_apply, id]
    congr 1
    refine setLIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    exact indicator_of_mem (hδN (closedBall_subset_closedBall hr.2.le hy)) _
  -- the estimate
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set K : ℝ≥0∞ := 2 ^ (q - 1) * 2
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.rpow_pos two_pos (by simp)).ne' two_ne_zero
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (by simp)
  set η := ε / K
  have hη : 0 < η := ENNReal.div_pos hε.ne' hKt
  obtain ⟨c, hct, hc⟩ : ∃ c ∈ t, ‖G' x - c‖ₑ ^ q < η := by
    have hx' : G' x ∈ closure t := ht (mem_range_self x)
    obtain ⟨c, hct, hc⟩ := EMetric.mem_closure_iff.1 hx' (η ^ q⁻¹)
      (ENNReal.rpow_pos_of_nonneg hη (by positivity))
    refine ⟨c, hct, ?_⟩
    rw [← edist_eq_enorm_sub]
    calc edist (G' x) c ^ q < (η ^ q⁻¹) ^ q := ENNReal.rpow_lt_rpow hc hq0
      _ = η := ENNReal.rpow_inv_rpow hq0.ne' η
  filter_upwards [(tendsto_order.1 (M c hct)).2 η hc, self_mem_nhdsWithin] with r hr hr0
  have hμ0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
  have hμt : μ (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [ENNReal.div_lt_iff (Or.inl hμ0) (Or.inl hμt)] at hr
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q ∂μ
      = ∫⁻ y in closedBall x r, ‖G' y - G' x‖ₑ ^ q ∂μ :=
        lintegral_congr_ae (ae_restrict_of_ae (hGG'.mono fun y hy => by simp only [hy, hxG]))
    _ ≤ ∫⁻ y in closedBall x r, 2 ^ (q - 1) * (‖G' y - c‖ₑ ^ q + ‖G' x - c‖ₑ ^ q) ∂μ := by
        refine lintegral_mono fun y => ?_
        refine (ENNReal.rpow_le_rpow ?_ hq0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
        simp only [← edist_eq_enorm_sub]
        exact edist_triangle_right _ _ _
    _ = 2 ^ (q - 1) * ((∫⁻ y in closedBall x r, ‖G' y - c‖ₑ ^ q ∂μ) +
          ‖G' x - c‖ₑ ^ q * μ (closedBall x r)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ 2 ^ (q - 1) * (η * μ (closedBall x r) + η * μ (closedBall x r)) := by
        gcongr
    _ = K * η * μ (closedBall x r) := by ring
    _ ≤ ε * μ (closedBall x r) := by
        gcongr
        exact ENNReal.mul_div_le

/-! ### Differentiability a.e. -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {f : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Exponent bookkeeping: `s^{1 - n/q} ((2 s)^n)^{1/q} = 2^{n/q} s`. -/
private theorem ofReal_rpow_mul_rpow_eq {n : ℕ} {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    ENNReal.ofReal (s ^ (1 - n / q)) * ENNReal.ofReal ((2 * s) ^ n) ^ (1 / q) =
      ENNReal.ofReal (2 ^ ((n : ℝ) / q)) * ENNReal.ofReal s := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul
    (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hs.le,
    ← div_eq_mul_one_div]
  rw [show s ^ (1 - n / q) * (2 ^ ((n : ℝ) / q) * s ^ ((n : ℝ) / q)) =
    2 ^ ((n : ℝ) / q) * (s ^ (1 - n / q) * s ^ ((n : ℝ) / q)) by ring, ← Real.rpow_add hs,
    sub_add_cancel, Real.rpow_one]

/-- Differentiability a.e. on a bounded open set, for a finite exponent `n < q`. -/
private theorem MemWkp.ae_hasFDerivAt_of_isBounded {B : Opens E}
    (hB : Bornology.IsBounded (B : Set E)) {q : ℝ≥0∞} (hf : MemWkp μ B q 1 f) (hq1 : 1 ≤ q)
    (hqt : q ≠ ⊤) (hnq : (finrank ℝ E : ℝ≥0∞) < q) {g : E → F} (hgc : ContinuousOn g B)
    (hgf : g =ᵐ[μ.restrict B] f) :
    ∀ᵐ x ∂μ.restrict B, HasFDerivAt g (weakFDeriv μ B f x) x := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set D := weakFDeriv μ B f
  set G : E → E →L[ℝ] F := (B : Set E).indicator D
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hqt
  have hq1' : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqt hq1
  have hD : MemLp D q (μ.restrict B) := hf.memLp_weakFDeriv le_rfl
  have hG : MemLp G (ENNReal.ofReal q.toReal) μ := by
    rw [ENNReal.ofReal_toReal hqt]
    exact (memLp_indicator_iff_restrict (f := D) (p := q) (μ := μ)
      B.isOpen.measurableSet.nullMeasurableSet).2 hD
  filter_upwards [ae_restrict_of_ae (ae_tendsto_lintegral_enorm_sub_rpow_div hq1' hG),
    ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
  set L := D x
  have hGx : G x = L := indicator_of_mem hxB D
  -- the affine function `a y = L y - L x` and `w = f - a`
  set a : E → F := fun y => L y - L x
  have ha : ContDiff ℝ ⊤ a := L.contDiff.sub contDiff_const
  have hfa : ∀ y, fderiv ℝ a y = L := fun y => (L.hasFDerivAt.sub_const (L x)).fderiv
  have hwa : MemWkp μ B q 1 a :=
    memWkp_of_contDiffOn_of_isCompact (Ω := ⊤) (ha.of_le (by exact_mod_cast le_top)).contDiffOn
      hB.isCompact_closure subset_closure (subset_univ _)
  have hw : MemWkp μ B q 1 (f - a) := hf.sub hwa
  have hDw : weakFDeriv μ B (f - a) =ᵐ[μ.restrict B] fun y => G y - L := by
    have h1 := ((hf.hasWeakFDeriv_weakFDeriv le_rfl).sub (hasWeakFDeriv_of_contDiffOn (μ := μ)
      (ha.of_le (by exact_mod_cast le_top)).contDiffOn)).weakFDeriv_ae_eq
    filter_upwards [h1, ae_restrict_mem B.isOpen.measurableSet] with y hy hyB
    rw [hy, Pi.sub_apply, hfa, show G y = D y from indicator_of_mem hyB D]
  have hgw : ContinuousOn (g - a) B := hgc.sub ha.continuous.continuousOn
  have hgwf : g - a =ᵐ[μ.restrict B] f - a := hgf.mono fun y hy => by simp [hy]
  -- the constants
  set C₀ : ℝ≥0∞ := 3 * μ (ball 0 1) ^ (-(1 / q.toReal)) * ENNReal.ofReal (1 - n / q.toReal)⁻¹
  set C₁ : ℝ≥0∞ := C₀ * μ (ball (0 : E) 1) ^ (1 / q.toReal) * ENNReal.ofReal (2 ^ (n / q.toReal))
  have hC₁ : C₁ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (by simp) ?_) ENNReal.ofReal_ne_top) ?_) ENNReal.ofReal_ne_top
    · exact ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos μ 0 one_pos).ne'
        measure_ball_lt_top.ne
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  set R : ℝ → ℝ≥0∞ := fun r => (∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q.toReal ∂μ) /
    μ (closedBall x r)
  -- the estimate for small `h`
  obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.mp (B.isOpen.mem_nhds hxB)
  have key : ∀ h : E, h ≠ 0 → 2 * ‖h‖ ≤ δ →
      ‖g (x + h) - g x - L h‖ₑ ≤ C₁ * R (2 * ‖h‖) ^ (1 / q.toReal) * ‖h‖ₑ := by
    intro h hh0 hhδ
    have hh : 0 < ‖h‖ := norm_pos_iff.2 hh0
    set m := midpoint ℝ (x + h) x
    have hmx : ball m ‖x + h - x‖ ⊆ closedBall x (2 * ‖h‖) := by
      intro y hy
      rw [add_sub_cancel_left] at hy
      have h1 : dist m x = ‖h‖ / 2 := by
        rw [dist_comm, dist_right_midpoint, Real.norm_two, dist_eq_norm, add_sub_cancel_left]
        ring
      rw [mem_closedBall]
      linarith [dist_triangle y m x, (mem_ball.1 hy).le]
    have hsub : closedBall m ‖x + h - x‖ ⊆ B := by
      intro y hy
      refine hδB (closedBall_subset_closedBall hhδ ?_)
      rw [add_sub_cancel_left] at hy
      have h1 : dist m x = ‖h‖ / 2 := by
        rw [dist_comm, dist_right_midpoint, Real.norm_two, dist_eq_norm, add_sub_cancel_left]
        ring
      rw [mem_closedBall]
      linarith [dist_triangle y m x, mem_closedBall.1 hy]
    have hM := hw.enorm_sub_le_of_closedBall_subset hq1 hqt hnq hgw hgwf hsub
    have e1 : (g - a) (x + h) - (g - a) x = g (x + h) - g x - L h := by
      simp only [a, Pi.sub_apply, map_add, sub_self]; abel
    rw [e1, add_sub_cancel_left] at hM
    refine hM.trans ?_
    -- the `Lᵠ` norm of the weak differential of `w` on the small ball
    have hball : ball m ‖h‖ ⊆ B := ball_subset_closedBall.trans (by
      simpa only [add_sub_cancel_left] using hsub)
    have hN : eLpNorm (weakFDeriv μ B (f - a)) q (μ.restrict (ball m ‖h‖)) ≤
        (R (2 * ‖h‖) * (ENNReal.ofReal ((2 * ‖h‖) ^ finrank ℝ E) * μ (ball (0 : E) 1))) ^
          (1 / q.toReal) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hball hDw)]
      calc eLpNorm (fun y => G y - L) q (μ.restrict (ball m ‖h‖))
          ≤ eLpNorm (fun y => G y - G x) q (μ.restrict (closedBall x (2 * ‖h‖))) := by
            rw [hGx]
            exact eLpNorm_mono_measure _ (Measure.restrict_mono
              (by simpa only [add_sub_cancel_left] using hmx) le_rfl)
        _ = (∫⁻ y in closedBall x (2 * ‖h‖), ‖G y - G x‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) :=
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) hqt
              (hG.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const)
        _ = _ := by
            rw [← Measure.addHaar_closedBall μ x (by positivity)]
            congr 1
            simp only [R]
            rw [ENNReal.div_mul_cancel (measure_closedBall_pos μ x (by positivity)).ne'
              measure_closedBall_lt_top.ne]
    calc C₀ * ENNReal.ofReal (‖h‖ ^ (1 - n / q.toReal)) *
          eLpNorm (weakFDeriv μ B (f - a)) q (μ.restrict (ball m ‖h‖))
        ≤ C₀ * ENNReal.ofReal (‖h‖ ^ (1 - n / q.toReal)) *
          (R (2 * ‖h‖) * (ENNReal.ofReal ((2 * ‖h‖) ^ finrank ℝ E) * μ (ball (0 : E) 1))) ^
            (1 / q.toReal) := by
          gcongr
      _ = C₀ * μ (ball (0 : E) 1) ^ (1 / q.toReal) * R (2 * ‖h‖) ^ (1 / q.toReal) *
          (ENNReal.ofReal (‖h‖ ^ (1 - n / q.toReal)) *
            ENNReal.ofReal ((2 * ‖h‖) ^ finrank ℝ E) ^ (1 / q.toReal)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          ring
      _ = C₁ * R (2 * ‖h‖) ^ (1 / q.toReal) * ‖h‖ₑ := by
          rw [ofReal_rpow_mul_rpow_eq hq0 hh, ofReal_norm]
          simp only [C₁]
          ring
  -- the limit
  have hlim : Tendsto (fun r => C₁ * R r ^ (1 / q.toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0 |>.comp hx) (Or.inr hC₁)
    rwa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity), mul_zero] at h1
  have h2 : Tendsto (fun h : E => 2 * ‖h‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : E => 2 * ‖h‖) (𝓝 0) (𝓝 (2 * ‖(0 : E)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact mul_pos two_pos (norm_pos_iff.2 hh)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hev := (hlim.comp h2).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc))
  have hev2 : ∀ᶠ h : E in 𝓝[≠] 0, 2 * ‖h‖ ≤ δ := by
    have : ∀ᶠ h : E in 𝓝 0, ‖h‖ < δ / 2 := by
      filter_upwards [ball_mem_nhds (0 : E) (half_pos hδ)] with h hh
      simpa using hh
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with h hh
    linarith
  rw [eventually_nhdsWithin_iff] at hev hev2
  filter_upwards [hev, hev2] with h hh1 hh2
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  have hk := (key h hh0 (hh2 hh0)).trans
    (mul_le_mul_of_nonneg_right (hh1 hh0).le (zero_le))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hk
  exact hk

/-- **Differentiability a.e. of Sobolev functions** (Evans §5.8.3, Theorem 5): if
`f ∈ W^{1,p}(Ω; F)` with `n < p ≤ ∞`, `1 ≤ p`, `Ω` any open set, then every representative `g` of
`f` continuous on `Ω` is differentiable at a.e. point `x ∈ Ω`, with derivative the weak
differential `Df x`. -/
theorem MemWkp.ae_hasFDerivAt (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : ContinuousOn g Ω)
    (hgf : g =ᵐ[μ.restrict Ω] f) :
    ∀ᵐ x ∂μ.restrict Ω, HasFDerivAt g (weakFDeriv μ Ω f x) x := by
  refine ae_restrict_of_forall_exists_ball fun z hz => ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hz)
  set B : Opens E := ⟨ball z r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hrΩ
  obtain ⟨q, hq1, hqt, hnq, hqp⟩ : ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧
      (finrank ℝ E : ℝ≥0∞) < q ∧ q ≤ p := by
    by_cases hpt : p = ⊤
    · refine ⟨finrank ℝ E + 1, le_add_self, by simp, ?_, by simp [hpt]⟩
      exact ENNReal.lt_add_right (by simp) one_ne_zero
    · exact ⟨p, hp1, hpt, hnp, le_rfl⟩
  have hfB : MemWkp μ B q 1 f := (hf.mono_set hBΩ).mono_exponent hqp measure_ball_lt_top.ne
  have hD : weakFDeriv μ B f =ᵐ[μ.restrict B] weakFDeriv μ Ω f :=
    (hfB.hasWeakFDeriv_weakFDeriv le_rfl).ae_eq
      ((hf.hasWeakFDeriv_weakFDeriv le_rfl).mono hBΩ)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hfB.ae_hasFDerivAt_of_isBounded isBounded_ball hq1 hqt hnq (hgc.mono hBΩ)
    (ae_restrict_of_ae_restrict_of_subset hBΩ hgf), hD] with x hx hxD
  rwa [← hxD]

/-- **Differentiability a.e. of Sobolev functions**, in the form of Evans §5.8.3, Theorem 5: for
`f ∈ W^{1,p}(Ω; F)`, `n < p ≤ ∞`, `1 ≤ p`, every representative `g` continuous on `Ω` is
differentiable a.e. in `Ω`, and its derivative is the weak differential a.e. -/
theorem MemWkp.ae_differentiableAt_fderiv_eq (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : ContinuousOn g Ω)
    (hgf : g =ᵐ[μ.restrict Ω] f) :
    ∀ᵐ x ∂μ.restrict Ω, DifferentiableAt ℝ g x ∧ fderiv ℝ g x = weakFDeriv μ Ω f x := by
  filter_upwards [hf.ae_hasFDerivAt hp1 hnp hgc hgf] with x hx
  exact ⟨hx.differentiableAt, hx.fderiv⟩

end PDEResLib

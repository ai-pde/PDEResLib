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
* `PDEResLib.hasFDerivAt_of_enorm_sub_le`: differentiability from a bound of the remainder by
  `‖h‖` times a quantity tending to `0`.
* `PDEResLib.MemWkp.ae_hasFDerivAt`: `HasFDerivAt g (Df x) x` for a.e. `x ∈ Ω`.
* `PDEResLib.MemWkp.ae_differentiableAt_fderiv_eq`: the same in Evans' form, `g` is
  differentiable a.e. in `Ω` and `fderiv ℝ g = Df` a.e. in `Ω`.

## Implementation notes

* The `Lᵠ` version of Lebesgue's differentiation theorem follows from the convergence of averages
  (`IsUnifLocDoublingMeasure.ae_tendsto_average`) of the locally integrable functions `‖G - c‖^q`,
  for `c` in a countable set dense in the essential range of `G`, and from
  `(a + b)^q ≤ 2^{q-1} (a^q + b^q)`.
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
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ (∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q ∂μ) /
      μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨S, ⟨t, htc, hSt⟩, hGS⟩ := hG.aestronglyMeasurable.isSeparable_ae_range
  have hint (c : H) : LocallyIntegrable (fun y ↦ ‖G y - c‖ ^ q) μ :=
    locallyIntegrable_iff.2 fun K hK ↦ by
      have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      simpa [IntegrableOn, ENNReal.toReal_ofReal hq0.le] using
        ((hG.restrict K).sub (memLp_const c)).integrable_norm_rpow (by simpa using hq0) (by simp)
  have hconv := (ae_ball_iff htc).2 fun c _ ↦
    IsUnifLocDoublingMeasure.ae_tendsto_average μ (hint c) 1
  filter_upwards [hconv, hGS] with x hx hxS
  -- the convergence for each `c ∈ t`
  have hM (c) (hc : c ∈ t) : Tendsto (fun r ↦ (∫⁻ y in closedBall x r, ‖G y - c‖ₑ ^ q ∂μ) /
      μ (closedBall x r)) (𝓝[>] 0) (𝓝 (‖G x - c‖ₑ ^ q)) := by
    have he (y) : ENNReal.ofReal (‖G y - c‖ ^ q) = ‖G y - c‖ₑ ^ q := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have h := ENNReal.tendsto_ofReal (hx c hc (fun _ ↦ x) (fun r ↦ r) tendsto_id
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by simpa using hr.le))
    rw [he] at h
    refine h.congr fun r ↦ ?_
    rw [ofReal_setAverage ((hint c).integrableOn_isCompact (isCompact_closedBall x r))
      (.of_forall fun y ↦ by positivity)]
    simp only [he]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set K : ℝ≥0∞ := 2 ^ (q - 1)
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  -- a point `c ∈ t` close to `G x`
  obtain ⟨c, hct, hc⟩ : ∃ c ∈ t, K * (‖G x - c‖ₑ ^ q + ‖G x - c‖ₑ ^ q) < ε := by
    have h0 : Tendsto (fun c ↦ K * (‖G x - c‖ₑ ^ q + ‖G x - c‖ₑ ^ q)) (𝓝 (G x)) (𝓝 0) := by
      have h1 : Tendsto (fun c ↦ ‖G x - c‖ₑ ^ q) (𝓝 (G x)) (𝓝 0) := by
        have h2 : Tendsto (fun c ↦ ‖G x - c‖ₑ) (𝓝 (G x)) (𝓝 ‖G x - G x‖ₑ) :=
          (continuous_const.sub continuous_id).eNorm.tendsto (G x)
        simpa [hq0] using h2.ennrpow_const q
      simpa using ENNReal.Tendsto.const_mul (h1.add h1) (.inr hKt)
    exact ((mem_closure_iff_frequently.1 (hSt hxS)).and_eventually
      (h0.eventually (gt_mem_nhds hε))).exists
  have hlim := ENNReal.Tendsto.const_mul ((hM c hct).add_const (‖G x - c‖ₑ ^ q)) (.inr hKt)
  filter_upwards [hlim.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r hr hr0
  refine le_trans ?_ hr.le
  have hμ0 : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
  have hμt : μ (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q ∂μ
      ≤ ∫⁻ y in closedBall x r, K * (‖G y - c‖ₑ ^ q + ‖G x - c‖ₑ ^ q) ∂μ :=
        lintegral_mono fun y ↦ (ENNReal.rpow_le_rpow (by
          simpa only [eDist_eq_eNorm_sub] using edist_triangle_right (G y) (G x) c) hq0.le).trans
            (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
    _ = _ := by
        rw [lintegral_const_mul' _ _ hKt, lintegral_add_right _ measurable_const,
          setLIntegral_const, mul_assoc, add_mul, ENNReal.div_mul_cancel hμ0 hμt]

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- If `‖g (x + h) - g x - L h‖ ≤ φ(h) ‖h‖` for small `h ≠ 0`, with `φ(h) → 0` as `h → 0`, then `L`
is the derivative of `g` at `x`. -/
theorem hasFDerivAt_of_enorm_sub_le {g : E → F} {x : E} {L : E →L[ℝ] F} {φ : E → ℝ≥0∞}
    (hφ : Tendsto φ (𝓝[≠] 0) (𝓝 0))
    (h : ∀ᶠ h in 𝓝[≠] 0, ‖g (x + h) - g x - L h‖ₑ ≤ φ h * ‖h‖ₑ) : HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := h.and (hφ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc)))
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have h2 := (hy hy0).1.trans (mul_le_mul' (hy hy0).2.le le_rfl)
  rwa [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

/-- **Morrey's estimate for the remainder of an affine approximation**: if `f ∈ W^{1,q}(B; F)`,
`n < q < ∞`, `B` bounded and open, `g` is the representative of `f` continuous on `B` and
`L : E →L[ℝ] F`, then `‖g x - g y - L (x - y)‖` is bounded as in
`MemWkp.enorm_sub_le_of_closedBall_subset`, with `Df - L` in place of `Df`. -/
theorem MemWkp.enorm_sub_sub_le_of_closedBall_subset {B : Opens E}
    (hB : Bornology.IsBounded (B : Set E)) {q : ℝ≥0∞} (hf : MemWkp μ B q 1 f) (hq1 : 1 ≤ q)
    (hqt : q ≠ ⊤) (hnq : (finrank ℝ E : ℝ≥0∞) < q) {g : E → F} (hgc : ContinuousOn g B)
    (hgf : g =ᵐ[μ.restrict B] f) (L : E →L[ℝ] F) {x y : E}
    (hxy : closedBall (midpoint ℝ x y) ‖x - y‖ ⊆ B) :
    ‖g x - g y - L (x - y)‖ₑ ≤ 3 * μ (ball 0 1) ^ (-(1 / q.toReal)) *
      ENNReal.ofReal (1 - finrank ℝ E / q.toReal)⁻¹ *
        ENNReal.ofReal (‖x - y‖ ^ (1 - finrank ℝ E / q.toReal)) *
          eLpNorm (fun z ↦ weakFDeriv μ B f z - L) q
            (μ.restrict (ball (midpoint ℝ x y) ‖x - y‖)) := by
  have hL : ContDiffOn ℝ 1 L (B : Set E) := L.contDiff.contDiffOn
  have hw : MemWkp μ B q 1 (f - ⇑L) := hf.sub (memWkp_of_contDiffOn_of_isCompact (Ω := ⊤)
    L.contDiff.contDiffOn hB.isCompact_closure subset_closure (subset_univ _))
  have hDw : weakFDeriv μ B (f - ⇑L) =ᵐ[μ.restrict B] fun z ↦ weakFDeriv μ B f z - L :=
    ((hf.hasWeakFDeriv_weakFDeriv le_rfl).sub
      (hasWeakFDeriv_of_contDiffOn (μ := μ) hL)).weakFDeriv_ae_eq.trans
        (.of_forall fun z ↦ by simp)
  rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (ball_subset_closedBall.trans hxy) hDw)]
  refine le_of_eq_of_le ?_ (hw.enorm_sub_le_of_closedBall_subset hq1 hqt hnq
    (hgc.sub L.continuous.continuousOn) (hgf.mono fun z hz ↦ by simp [hz]) hxy)
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]

/-- Differentiability a.e. on a bounded open set, for a finite exponent `n < q`. -/
private theorem MemWkp.ae_hasFDerivAt_of_isBounded {B : Opens E}
    (hB : Bornology.IsBounded (B : Set E)) {q : ℝ≥0∞} (hf : MemWkp μ B q 1 f) (hq1 : 1 ≤ q)
    (hqt : q ≠ ⊤) (hnq : (finrank ℝ E : ℝ≥0∞) < q) {g : E → F} (hgc : ContinuousOn g B)
    (hgf : g =ᵐ[μ.restrict B] f) :
    ∀ᵐ x ∂μ.restrict B, HasFDerivAt g (weakFDeriv μ B f x) x := by
  set D := weakFDeriv μ B f
  set G : E → E →L[ℝ] F := (B : Set E).indicator D
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hqt
  have hBm : MeasurableSet (B : Set E) := B.isOpen.measurableSet
  have hG : MemLp G (ENNReal.ofReal q.toReal) μ := by
    rw [ENNReal.ofReal_toReal hqt]
    exact (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 (hf.memLp_weakFDeriv le_rfl)
  filter_upwards [ae_restrict_of_ae (ae_tendsto_lintegral_enorm_sub_rpow_div
    (by simpa using ENNReal.toReal_mono hqt hq1) hG), ae_restrict_mem hBm] with x hx hxB
  set R : ℝ → ℝ≥0∞ := fun r ↦ (∫⁻ y in closedBall x r, ‖G y - G x‖ₑ ^ q.toReal ∂μ) /
    μ (closedBall x r)
  set ω := μ (ball (0 : E) 1)
  have hω : ω ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  set C₀ : ℝ≥0∞ := 3 * ω ^ (-(1 / q.toReal)) * ENNReal.ofReal (1 - finrank ℝ E / q.toReal)⁻¹
  set C₁ : ℝ≥0∞ := C₀ * ω ^ (1 / q.toReal) * ENNReal.ofReal (2 ^ (finrank ℝ E / q.toReal))
  have hC₁ : C₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_ne_zero hω hωt)) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hωt)) ENNReal.ofReal_ne_top
  have h2 : Tendsto (fun h : E ↦ 2 * ‖h‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const.mul continuous_norm).tendsto (0 : E)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)) (f := fun h : E ↦ 2 * ‖h‖)
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      exact mul_pos two_pos (norm_pos_iff.2 hh)
  refine hasFDerivAt_of_enorm_sub_le (φ := fun h ↦ C₁ * R (2 * ‖h‖) ^ (1 / q.toReal)) ?_ ?_
  · simpa [hq0] using ENNReal.Tendsto.const_mul
      ((hx.comp h2).ennrpow_const (1 / q.toReal)) (.inr hC₁)
  obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.mp (B.isOpen.mem_nhds hxB)
  filter_upwards [self_mem_nhdsWithin, h2.eventually (nhdsWithin_le_nhds (Iic_mem_nhds hδ))]
    with h hh0 (hhδ : 2 * ‖h‖ ≤ δ)
  have hh : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hm : closedBall (midpoint ℝ (x + h) x) ‖x + h - x‖ ⊆ closedBall x (2 * ‖h‖) := by
    refine closedBall_subset_closedBall' ?_
    have := mem_closedBall'.1 (mem_closedBall_midpoint_right (x + h) x)
    rw [add_sub_cancel_left] at this ⊢
    linarith
  have hsub := hm.trans ((closedBall_subset_closedBall hhδ).trans hδB)
  have hM := hf.enorm_sub_sub_le_of_closedBall_subset hB hq1 hqt hnq hgc hgf (D x) hsub
  rw [add_sub_cancel_left] at hM hm hsub
  refine hM.trans ?_
  -- the `Lᵠ` norm of `Df - Df x` on the small ball
  have hN : eLpNorm (fun z ↦ D z - D x) q (μ.restrict (ball (midpoint ℝ (x + h) x) ‖h‖)) ≤
      (R (2 * ‖h‖) * (ENNReal.ofReal ((2 * ‖h‖) ^ finrank ℝ E) * ω)) ^ (1 / q.toReal) := by
    have hDG : (fun z ↦ D z - D x) =ᵐ[μ.restrict (ball (midpoint ℝ (x + h) x) ‖h‖)]
        fun z ↦ G z - G x := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      simp only [G, indicator_of_mem (hsub (ball_subset_closedBall hz)), indicator_of_mem hxB]
    rw [eLpNorm_congr_ae hDG, ← Measure.addHaar_closedBall μ x (by positivity),
      ENNReal.div_mul_cancel (measure_closedBall_pos μ x (by positivity)).ne'
        measure_closedBall_lt_top.ne]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hm)
      le_rfl)).trans_eq (eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) hqt
        (hG.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const))
  refine (mul_le_mul' le_rfl hN).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _
    (by positivity), ← ofReal_norm]
  calc _ = C₀ * ω ^ (1 / q.toReal) * R (2 * ‖h‖) ^ (1 / q.toReal) *
        (ENNReal.ofReal (‖h‖ ^ (1 - finrank ℝ E / q.toReal)) *
          ENNReal.ofReal ((2 * ‖h‖) ^ finrank ℝ E) ^ (1 / q.toReal)) := by ring
    _ = _ := by rw [ofReal_rpow_mul_rpow_eq hq0 hh]; ring

/-- **Differentiability a.e. of Sobolev functions** (Evans §5.8.3, Theorem 5): if
`f ∈ W^{1,p}(Ω; F)` with `n < p ≤ ∞`, `1 ≤ p`, `Ω` any open set, then every representative `g` of
`f` continuous on `Ω` is differentiable at a.e. point `x ∈ Ω`, with derivative the weak
differential `Df x`. -/
theorem MemWkp.ae_hasFDerivAt (hf : MemWkp μ Ω p 1 f) (hp1 : 1 ≤ p)
    (hnp : (finrank ℝ E : ℝ≥0∞) < p) {g : E → F} (hgc : ContinuousOn g Ω)
    (hgf : g =ᵐ[μ.restrict Ω] f) :
    ∀ᵐ x ∂μ.restrict Ω, HasFDerivAt g (weakFDeriv μ Ω f x) x := by
  refine ae_restrict_of_forall_exists_ball fun z hz ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hz)
  set B : Opens E := ⟨ball z r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hrΩ
  obtain ⟨q, hq1, hqt, hnq, hqp⟩ := ENNReal.exists_natCast_lt_ne_top_le hp1 hnp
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

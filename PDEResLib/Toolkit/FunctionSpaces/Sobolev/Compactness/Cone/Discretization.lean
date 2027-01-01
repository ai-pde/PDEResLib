import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp

/-!
# Equicontinuity of cone averages

This file bounds the modulus of continuity of cone averages. With the piecewise discrete
Arzelà–Ascoli lemma (`PDEResLib.totallyBounded_of_forall_exists_equicontinuousOn`) this gives the
Rellich–Kondrachov theorem on domains with the cone condition
(`Sobolev/Compactness/Cone/Rellich.lean`).

## Main results

* `PDEResLib.tendsto_measure_ball_diff_ball`: `μ(B(0, R) \ B(0, R - t)) → 0` as `t → 0⁺`.
* `PDEResLib.enorm_coneAverage_sub_le`: **modulus of continuity of cone averages**: if
  `x + B_ρ, x' + B_ρ ⊆ U` and `dist x x' ≤ t`, then
  `‖A_ρ g (x) - A_ρ g (x')‖ ≤ μ(B_ρ)⁻¹ · 2 ‖g‖_{L^q(U)} · μ(B(0, ρr) \ B(0, ρr - t))^{1 - 1/q}`,
  `1 ≤ q ≤ ∞`.

## Implementation notes

* For `q > 1` the right-hand side of the modulus tends to `0` with `t`, uniformly over bounded
  sets of `L^q(U)`. For `W^{1,p}` functions, `1 ≤ p < ∞`, such a bound in `L^q`, `q > p ≥ 1`, comes
  from the Sobolev embedding on cone-condition domains, so the case `p = 1` is included.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Shells of balls -/

section Shell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- **Thin shells have small measure**: `μ(B(0, R) \ B(0, R - t)) → 0` as `t → 0⁺`. -/
theorem tendsto_measure_ball_diff_ball [IsFiniteMeasureOnCompacts μ] (R : ℝ) :
    Tendsto (fun t ↦ μ (ball (0 : E) R \ ball 0 (R - t))) (𝓝[>] 0) (𝓝 0) := by
  set S : ℕ → Set E := fun k ↦ ball (0 : E) R \ ball 0 (R - 1 / ((k : ℝ) + 1))
  have hanti : Antitone S := by
    intro k l hkl
    refine sdiff_subset_sdiff_right (ball_subset_ball ?_)
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hinter : (⋂ k, S k) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    have h0 := (mem_iInter.1 hz 0).1
    rw [mem_ball, dist_zero_right] at h0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h0)
    have := (mem_iInter.1 hz k).2
    rw [mem_ball, dist_zero_right] at this
    exact this (by linarith)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun k ↦ (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet) hanti
    ⟨0, (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne⟩
  rw [hinter, measure_empty] at hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) η hη).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)] with t ht
  refine (measure_mono (sdiff_subset_sdiff_right (ball_subset_ball ?_))).trans hk
  linarith [ht.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Shells of balls are translation invariant:
`μ(B(z, R) \ B(z, R')) = μ(B(0, R) \ B(0, R'))`. -/
theorem measure_ball_diff_ball_eq [μ.IsAddLeftInvariant] (z : E) (R R' : ℝ) :
    μ (ball z R \ ball z R') = μ (ball (0 : E) R \ ball 0 R') := by
  have e : ball z R \ ball z R' = (fun w ↦ -z + w) ⁻¹' (ball (0 : E) R \ ball 0 R') := by
    ext w
    simp [mem_ball, dist_eq_norm, neg_add_eq_sub]
  rw [e, measure_preimage_add]

end Shell

/-! ### Modulus of continuity of cone averages -/

section Modulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- A cone average is the average over the translated ball:
`∫_{B_ρ} g (x + y) dy = ∫_{B(x + ρ c, ρ r)} g`. -/
theorem setIntegral_coneBall_comp_add [μ.IsAddLeftInvariant] (g : E → F) (c : E) (r ρ : ℝ) (x : E) :
    ∫ y in coneBall c r ρ, g (x + y) ∂μ = ∫ z in ball (x + ρ • c) (ρ * r), g z ∂μ := by
  rw [← integral_indicator (isOpen_coneBall c r ρ).measurableSet,
    ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (μ := μ) ((ball (x + ρ • c) (ρ * r)).indicator g) x]
  congr 1
  funext y
  have hiff : y ∈ coneBall c r ρ ↔ x + y ∈ ball (x + ρ • c) (ρ * r) := by
    rw [coneBall, mem_ball, mem_ball, dist_add_left]
  by_cases hy : y ∈ coneBall c r ρ
  · rw [indicator_of_mem hy, indicator_of_mem (hiff.1 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.2 hy)]

omit [CompleteSpace F] in
/-- **Modulus of continuity of cone averages**: let `g` be strongly measurable with
`g ∈ L^q(U)`, `1 ≤ q ≤ ∞`, and let `x + B_ρ ⊆ U`, `x' + B_ρ ⊆ U`, `B_ρ = coneBall c r ρ`,
`dist x x' ≤ t`. Then
`‖A_ρ g (x) - A_ρ g (x')‖ ≤ μ(B_ρ)⁻¹ · 2 ‖g‖_{L^q(U)} · μ(B(0, ρr) \ B(0, ρr - t))^{1 - 1/q}`. -/
theorem enorm_coneAverage_sub_le {g : E → F} (hg : StronglyMeasurable g) {c : E} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {U : Set E} {x x' : E}
    (hxU : ∀ y ∈ coneBall c r ρ, x + y ∈ U) (hx'U : ∀ y ∈ coneBall c r ρ, x' + y ∈ U)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hgq : MemLp g q (μ.restrict U)) {t : ℝ} (ht : dist x x' ≤ t) :
    ‖coneAverage μ g c r ρ x - coneAverage μ g c r ρ x'‖ₑ ≤
      (μ (coneBall c r ρ))⁻¹ * (2 * eLpNorm g q (μ.restrict U) *
        μ (ball (0 : E) (ρ * r) \ ball 0 (ρ * r - t)) ^ (1 - 1 / q.toReal)) := by
  set B := coneBall c r ρ
  set R := ρ * r
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  have hBt := measure_coneBall_ne_top μ c r ρ
  have hreal : μ.real B ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hB0, hBt⟩
  have hinv : ‖(μ.real B)⁻¹‖ₑ = (μ B)⁻¹ := by
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
      ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hreal)),
      ofReal_measureReal hBt]
  -- the translated balls lie in `U`
  have hsub : ∀ w : E, (∀ y ∈ B, w + y ∈ U) → ball (w + ρ • c) R ⊆ U := by
    intro w hw z hz
    have hz' : z - w ∈ B := by
      simp only [B, coneBall, mem_ball, dist_eq_norm] at hz ⊢
      rwa [show z - w - ρ • c = z - (w + ρ • c) by abel]
    simpa using hw _ hz'
  have hint : ∀ w : E, (∀ y ∈ B, w + y ∈ U) → IntegrableOn g (ball (w + ρ • c) R) μ := by
    intro w hw
    have : IsFiniteMeasure (μ.restrict (ball (w + ρ • c) R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hgq.mono_measure (Measure.restrict_mono (hsub w hw) le_rfl)).integrable hq
  set X := ball (x + ρ • c) R
  set X' := ball (x' + ρ • c) R
  set Sh := X \ ball (x + ρ • c) (R - t)
  set Sh' := X' \ ball (x' + ρ • c) (R - t)
  -- the difference of the averages
  have hdiff : coneAverage μ g c r ρ x - coneAverage μ g c r ρ x' =
      (μ.real B)⁻¹ • ∫ z, (X.indicator g z - X'.indicator g z) ∂μ := by
    simp only [coneAverage, setAverage_eq]
    rw [setIntegral_coneBall_comp_add, setIntegral_coneBall_comp_add, ← smul_sub,
      integral_sub ((integrable_indicator_iff measurableSet_ball).2 (hint x hxU))
        ((integrable_indicator_iff measurableSet_ball).2 (hint x' hx'U)),
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  -- pointwise, the difference of the indicators is carried by two shells
  have hptw : ∀ z, ‖X.indicator g z - X'.indicator g z‖ₑ ≤
      Sh.indicator (fun z ↦ ‖g z‖ₑ) z + Sh'.indicator (fun z ↦ ‖g z‖ₑ) z := by
    intro z
    have hd : dist (x + ρ • c) (x' + ρ • c) ≤ t := by rwa [dist_add_right]
    by_cases hX : z ∈ X <;> by_cases hX' : z ∈ X'
    · simp [indicator_of_mem hX, indicator_of_mem hX']
    · have hSh : z ∈ Sh := ⟨hX, fun h ↦ hX' (by
        rw [mem_ball] at h ⊢
        linarith [dist_triangle z (x + ρ • c) (x' + ρ • c)])⟩
      rw [indicator_of_mem hX, indicator_of_notMem hX', sub_zero, indicator_of_mem hSh]
      exact le_self_add
    · have hSh : z ∈ Sh' := ⟨hX', fun h ↦ hX (by
        rw [mem_ball] at h ⊢
        linarith [dist_triangle z (x' + ρ • c) (x + ρ • c), dist_comm (x + ρ • c) (x' + ρ • c)])⟩
      rw [indicator_of_notMem hX, indicator_of_mem hX', zero_sub, eNorm_neg,
        indicator_of_mem hSh]
      exact le_add_self
    · simp [indicator_of_notMem hX, indicator_of_notMem hX']
  -- each shell contributes `‖g‖_{L^q(U)} μ(shell)^{1 - 1/q}`
  have hshell : ∀ w : E, (∀ y ∈ B, w + y ∈ U) →
      ∫⁻ z in ball (w + ρ • c) R \ ball (w + ρ • c) (R - t), ‖g z‖ₑ ∂μ ≤
        eLpNorm g q (μ.restrict U) *
          μ (ball (0 : E) R \ ball 0 (R - t)) ^ (1 - 1 / q.toReal) := by
    intro w hw
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict
      (ball (w + ρ • c) R \ ball (w + ρ • c) (R - t))) hq hg.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, Measure.restrict_apply_univ,
      measure_ball_diff_ball_eq, ENNReal.toReal_one, div_one] at h
    refine h.trans (mul_le_mul' ?_ le_rfl)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (sdiff_subset.trans (hsub w hw)) le_rfl)
  have hmeas : Measurable (Sh.indicator fun z ↦ ‖g z‖ₑ) :=
    hg.eNorm.indicator (measurableSet_ball.diff measurableSet_ball)
  rw [hdiff, eNorm_smul, hinv]
  refine mul_le_mul' le_rfl ?_
  calc ‖∫ z, (X.indicator g z - X'.indicator g z) ∂μ‖ₑ
      ≤ ∫⁻ z, ‖X.indicator g z - X'.indicator g z‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, (Sh.indicator (fun z ↦ ‖g z‖ₑ) z + Sh'.indicator (fun z ↦ ‖g z‖ₑ) z) ∂μ :=
        lintegral_mono hptw
    _ = ∫⁻ z in Sh, ‖g z‖ₑ ∂μ + ∫⁻ z in Sh', ‖g z‖ₑ ∂μ := by
        rw [lintegral_add_left hmeas, lintegral_indicator (measurableSet_ball.diff
          measurableSet_ball), lintegral_indicator (measurableSet_ball.diff measurableSet_ball)]
    _ ≤ _ := by
        rw [mul_assoc, two_mul]
        exact add_le_add (hshell x hxU) (hshell x' hx'U)

end Modulus

end PDEResLib

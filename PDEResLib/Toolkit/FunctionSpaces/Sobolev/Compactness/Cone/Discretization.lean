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

/-- **Integrals over two sets** differ at most by the integrals of the norm over the two
differences: `‖∫_A g - ∫_B g‖ ≤ ∫_{A \ B} ‖g‖ + ∫_{B \ A} ‖g‖`. -/
theorem enorm_setIntegral_sub_setIntegral_le {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : α → F} {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hgA : IntegrableOn g A ν) (hgB : IntegrableOn g B ν) :
    ‖∫ z in A, g z ∂ν - ∫ z in B, g z ∂ν‖ₑ ≤
      ∫⁻ z in A \ B, ‖g z‖ₑ ∂ν + ∫⁻ z in B \ A, ‖g z‖ₑ ∂ν := by
  rw [← integral_inter_add_sdiff hB hgA, ← integral_inter_add_sdiff hA hgB, inter_comm B A,
    add_sub_add_left_eq_sub]
  exact eNorm_sub_le.trans (add_le_add (eNorm_integral_le_lintegral_eNorm _)
    (eNorm_integral_le_lintegral_eNorm _))

/-! ### Shells of balls -/

section Shell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- **Thin shells have small measure**: `μ(B(0, R) \ B(0, R - t)) → 0` as `t → 0⁺`. -/
theorem tendsto_measure_ball_diff_ball [IsFiniteMeasureOnCompacts μ] (R : ℝ) :
    Tendsto (fun t ↦ μ (ball (0 : E) R \ ball 0 (R - t))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := μ) (a := 0)
    (s := fun t ↦ ball (0 : E) R \ ball 0 (R - t))
    (fun t _ ↦ (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet)
    (fun t t' _ htt' ↦ sdiff_subset_sdiff_right (ball_subset_ball (by linarith)))
    ⟨1, one_pos, ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne⟩
  rwa [show ⋂ t > 0, ball (0 : E) R \ ball 0 (R - t) = ∅ from
    eq_empty_of_forall_notMem fun z hz ↦ ?_, measure_empty] at h
  have hz1 := (mem_iInter₂.1 hz 1 one_pos).1
  rw [mem_ball_zero_iff] at hz1
  have hz2 := (mem_iInter₂.1 hz ((R - ‖z‖) / 2) (by linarith : 0 < (R - ‖z‖) / 2)).2
  rw [mem_ball_zero_iff] at hz2
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Shells of balls are translation invariant:
`μ(B(z, R) \ B(z, R')) = μ(B(0, R) \ B(0, R'))`. -/
theorem measure_ball_diff_ball_eq [μ.IsAddLeftInvariant] (z : E) (R R' : ℝ) :
    μ (ball z R \ ball z R') = μ (ball (0 : E) R \ ball 0 R') := by
  have e : ball z R \ ball z R' = (fun w ↦ -z + w) ⁻¹' (ball (0 : E) R \ ball 0 R') := by simp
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
  set R := ρ * r
  have hB0 := measure_coneBall_ne_zero μ c hr hρ
  -- the translated balls lie in `U`
  have hsub (w : E) (hw : ∀ y ∈ coneBall c r ρ, w + y ∈ U) : ball (w + ρ • c) R ⊆ U := fun z hz ↦ by
    simpa using hw (z - w) (by simpa [coneBall, dist_eq_norm, sub_sub] using hz)
  have hint (w : E) (hw : ∀ y ∈ coneBall c r ρ, w + y ∈ U) :
      IntegrableOn g (ball (w + ρ • c) R) μ :=
    hgq.integrableOn_of_subset hq (hsub w hw) measure_ball_lt_top.ne
  -- each difference of balls lies in a shell and contributes `‖g‖_{L^q(U)} μ(shell)^{1 - 1/q}`
  have hshell (w w' : E) (hw : ∀ y ∈ coneBall c r ρ, w + y ∈ U) (hww' : dist w w' ≤ t) :
      ∫⁻ z in ball (w + ρ • c) R \ ball (w' + ρ • c) R, ‖g z‖ₑ ∂μ ≤
        eLpNorm g q (μ.restrict U) *
          μ (ball (0 : E) R \ ball 0 (R - t)) ^ (1 - 1 / q.toReal) := by
    have hss : ball (w + ρ • c) R \ ball (w' + ρ • c) R ⊆
        ball (w + ρ • c) R \ ball (w + ρ • c) (R - t) :=
      sdiff_subset_sdiff_right (ball_subset_ball' (by rw [dist_add_right]; linarith))
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict
      (ball (w + ρ • c) R \ ball (w + ρ • c) (R - t))) hq hg.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, Measure.restrict_apply_univ,
      measure_ball_diff_ball_eq, ENNReal.toReal_one, div_one] at h
    refine ((lintegral_mono_set hss).trans h).trans (mul_le_mul' ?_ le_rfl)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (sdiff_subset.trans (hsub w hw)) le_rfl)
  simp only [coneAverage, setAverage_eq]
  rw [← smul_sub, eNorm_smul, setIntegral_coneBall_comp_add, setIntegral_coneBall_comp_add,
    measureReal_def, ← ENNReal.toReal_inv, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hB0), mul_assoc, two_mul]
  exact mul_le_mul' le_rfl ((enorm_setIntegral_sub_setIntegral_le measurableSet_ball
    measurableSet_ball (hint x hxU) (hint x' hx'U)).trans
    (add_le_add (hshell x x' hxU ht) (hshell x' x hx'U (by rwa [dist_comm]))))

end Modulus

end PDEResLib

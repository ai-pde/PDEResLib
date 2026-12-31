import PDEResLib.Toolkit.Calculus.Integration.ParametricIntervalIntegralSmooth
import PDEResLib.Toolkit.FunctionSpaces.Holder.SegmentAverage
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.DifferenceQuotients.Segment

/-!
# Continuous weak derivatives are classical derivatives

If a continuous function has a continuous weak derivative along one direction `v` on an open set,
then it is differentiable along `v` at every point. No differentiability in other directions is
assumed, so the result applies to functions with different regularity in different variables. The
converse is `PDEResLib.hasWeakLineDeriv_of_hasLineDerivAt`.

## Main results

* `PDEResLib.HasWeakLineDeriv.hasLineDerivAt`: continuous weak derivatives are classical.
* `PDEResLib.continuousOn_segmentAverage`, `PDEResLib.tendsto_segmentAverage`: averages over
  segments of continuous functions.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology

noncomputable section

namespace PDEResLib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The averages over short segments converge to the value at the end point. -/
theorem tendsto_segmentAverage {g : E → F} {x : E} (v : E) {U : Set E} (hU : IsOpen U)
    (hx : x ∈ U) (hg : ContinuousOn g U) :
    Tendsto (fun t : ℝ ↦ segmentAverage (t • v) g x) (𝓝 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx)
    ((hg.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds (g x) (half_pos hε))))
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < δ := by
    have h2 : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • v‖) :=
      (by fun_prop : Continuous fun t : ℝ ↦ ‖t • v‖).tendsto 0
    rw [zero_smul, norm_zero] at h2
    exact h2.eventually_lt_const hδ
  filter_upwards [h1] with t ht
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ ball x δ := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt ht
  have hcont : ContinuousOn (fun s : ℝ ↦ g (x + s • t • v)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hg.comp (by fun_prop) fun s hs ↦ (hδU (hmem s hs)).1
  have h3 : segmentAverage (t • v) g x - g x =
      ∫ s in (0 : ℝ)..1, (g (x + s • t • v) - g x) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable (by simp)]
    simp [segmentAverage]
  rw [dist_eq_norm, h3]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ ?_).trans_lt
    (by simp [hε])
  rw [uIoc_of_le zero_le_one] at hs
  have h4 := (hδU (hmem s ⟨hs.1.le, hs.2⟩)).2
  rw [mem_preimage, mem_ball, dist_eq_norm] at h4
  exact h4.le

omit [CompleteSpace F] in
/-- Averages over segments of a continuous function are continuous. -/
theorem continuousOn_segmentAverage [FiniteDimensional ℝ E] {g : E → F} {S T : Set E} {w : E}
    (hT : IsOpen T) (hg : ContinuousOn g S)
    (hTS : ∀ y ∈ T, ∀ s ∈ Icc (0 : ℝ) 1, y + s • w ∈ S) : ContinuousOn (segmentAverage w g) T := by
  have h1 : ContinuousOn (fun p : E × ℝ ↦ g (p.1 + max 0 (min 1 p.2) • w)) (T ×ˢ univ) :=
    hg.comp (by fun_prop) fun p hp ↦ hTS p.1 hp.1 _ ⟨le_max_left _ _, by simp⟩
  refine (ParametricIntervalIntegral.continuousOn_intervalIntegral hT h1 0 1).congr
    fun y _ ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp [hs.1, hs.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **A continuous weak derivative along `v` is a classical derivative along `v`.** -/
theorem HasWeakLineDeriv.hasLineDerivAt {Ω : Opens E} {f g : E → F} {v : E}
    (h : HasWeakLineDeriv μ Ω f v g) (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) {x : E}
    (hx : x ∈ Ω) : HasLineDerivAt ℝ f (g x) x v := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < r / 2 := by
    have h2 : Tendsto (fun t : ℝ ↦ ‖t • v‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • v‖) :=
      (by fun_prop : Continuous fun t : ℝ ↦ ‖t • v‖).tendsto 0
    rw [zero_smul, norm_zero] at h2
    exact h2.eventually_lt_const (half_pos hr)
  have key : ∀ᶠ t : ℝ in 𝓝[≠] 0, segmentAverage (t • v) g x = t⁻¹ • (f (x + t • v) - f x) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
    have hseg : ∀ y ∈ ball x (r / 2), ∀ s ∈ Icc (0 : ℝ) 1, y + s • t • v ∈ (Ω : Set E) :=
      fun y hy s hs ↦ hrΩ (by
        have h1 : ‖s • t • v‖ < r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt ht
        rw [mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y + s • t • v - x‖ = ‖(y - x) + s • t • v‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖s • t • v‖ := norm_add_le _ _
          _ < r := by linarith)
    have h1 := h.ae_restrict_slope_eq_intervalIntegral ht0 hseg
    have hc1 : ContinuousOn (fun y ↦ t⁻¹ • (f (y + t • v) - f y)) (ball x (r / 2)) := by
      refine ContinuousOn.const_smul ((hf.comp (by fun_prop) fun y hy ↦ ?_).sub
        (hf.mono fun y hy ↦ ?_)) _
      · simpa using hseg y hy 1 (by simp)
      · simpa using hseg y hy 0 (by simp)
    have hc2 := continuousOn_segmentAverage isOpen_ball hg hseg
    exact (Measure.eqOn_open_of_ae_eq h1 isOpen_ball hc1 hc2 (mem_ball_self (half_pos hr))).symm
  have h3 := (tendsto_segmentAverage v Ω.isOpen hx hg).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  simpa using h3.congr' key

end PDEResLib

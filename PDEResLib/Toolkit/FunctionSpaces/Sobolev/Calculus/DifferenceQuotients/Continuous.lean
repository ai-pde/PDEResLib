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

omit [NormedSpace ℝ F] [NormedAddCommGroup F] [CompleteSpace F] in
/-- Short segments starting at `x` stay in a given neighbourhood `W` of `x`. -/
theorem eventually_forall_add_smul_mem {x : E} (v : E) {W : Set E} (hW : W ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t • v ∈ W :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦
    (Continuous.tendsto' (by fun_prop : Continuous fun z : ℝ × ℝ ↦ x + z.2 • z.1 • v) (0, s) x
      (by simp)).eventually hW

/-- The averages over short segments converge to the value at the end point. -/
theorem tendsto_segmentAverage {g : E → F} {x : E} (v : E) {U : Set E} (hU : IsOpen U)
    (hx : x ∈ U) (hg : ContinuousOn g U) :
    Tendsto (fun t : ℝ ↦ segmentAverage (t • v) g x) (𝓝 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_forall_add_smul_mem v (inter_mem (hU.mem_nhds hx)
    ((hg.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
      (ball_mem_nhds (g x) (half_pos hε))))] with t ht
  have hcont : ContinuousOn (fun s : ℝ ↦ g (x + s • t • v)) (uIcc 0 1) :=
    hg.comp (by fun_prop) fun s hs ↦ (ht s (by simpa using hs)).1
  have h3 : segmentAverage (t • v) g x - g x =
      ∫ s in (0 : ℝ)..1, (g (x + s • t • v) - g x) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable (by simp)]
    simp [segmentAverage]
  rw [dist_eq_norm, h3]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ ?_).trans_lt
    (by simp [hε])
  exact (mem_ball_iff_norm.1 (ht s ⟨hs.1.le, hs.2⟩).2).le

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
  -- `x` lies in the open set `T t` of the points whose segment along `t • v` lies in `Ω`
  have hev := eventually_forall_add_smul_mem v (Ω.isOpen.mem_nhds hx)
  have key : ∀ᶠ t : ℝ in 𝓝[≠] 0, segmentAverage (t • v) g x = t⁻¹ • (f (x + t • v) - f x) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
    set T : Set E := {y | ∀ s ∈ Icc (0 : ℝ) 1, y + s • t • v ∈ (Ω : Set E)}
    have hT : IsOpen T := isOpen_setOf_forall_add_smul_mem Ω.isOpen (t • v)
    have hc1 : ContinuousOn (fun y ↦ t⁻¹ • (f (y + t • v) - f y)) T :=
      ((hf.comp (by fun_prop) fun y hy ↦ by simpa using hy 1 (by simp)).sub
        (hf.mono fun y hy ↦ by simpa using hy 0 (by simp))).const_smul _
    exact (Measure.eqOn_open_of_ae_eq (h.ae_restrict_slope_eq_intervalIntegral ht0 fun _ hy ↦ hy) hT
      hc1 (continuousOn_segmentAverage hT hg fun _ hy ↦ hy) ht).symm
  have h3 := (tendsto_segmentAverage v Ω.isOpen hx hg).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  simpa using h3.congr' key

end PDEResLib

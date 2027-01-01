import PDEResLib.Toolkit.ODE.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Carathéodory existence theorem

The whole development in one file (sections: Aux, Measurability, Existence, Limit, Main). The
hypotheses are bundled in the structure `IsCaratheodory` (after Mathlib's `IsPicardLindelof`);
the proof's helpers live in the namespace `CaratheodoryExistence`.

Headline result — `IsCaratheodory.exists_eq_add_integral_and_ae_hasDerivAt`: let `E` be a
finite-dimensional real normed space and `f : ℝ → E → E` be measurable in `t`
for each `x` in `closedBall x0 b`, continuous in `x` on the ball for a.e. `t ∈ [t0-a, t0+a]`,
and dominated by an integrable `m`.  Then there are `0 < h ≤ a` and a
continuous `x : ℝ → E` with `x t0 = x0`, ball-valued on `[t0-h, t0+h]`,
satisfying the integral equation `x t = x0 + ∫ s in t0..t, f s (x s)` there
(absolute continuity) and `HasDerivAt x (f t (x t)) t` for a.e. `t`.

Since Schauder's fixed-point theorem is not in Mathlib, the proof uses the
Tonelli delayed-approximation scheme: the delayed integral operator with
delay `δ` reaches a genuine fixed point after finitely many iterations
(shell-by-shell bootstrap), the approximations are uniformly bounded and
equicontinuous, Arzelà–Ascoli extracts a uniform subsequential limit,
dominated convergence passes the fixed-point identity to the limit, and the
a.e. derivative comes from the Lebesgue differentiation theorem.
-/

open Set Filter Metric MeasureTheory BoundedContinuousFunction
open scoped Topology Interval

/-! ## Assumptions of the Carathéodory existence theorem -/

/-- Prop structure holding the assumptions of the Carathéodory existence theorem.
`IsCaratheodory f t0 x0 a b m` means that, on the cylinder `[t0 - a, t0 + a] × closedBall x0 b`
(with `0 < a` and `0 < b`), the time-dependent vector field `f` is measurable in `t`, continuous
in `x` for a.e. `t`, and dominated by the integrable function `m`. Compare `IsPicardLindelof`. -/
structure IsCaratheodory {E : Type*} [NormedAddCommGroup E] (f : ℝ → E → E) (t0 : ℝ) (x0 : E)
    (a b : ℝ) (m : ℝ → ℝ) : Prop where
  /-- The time half-width is positive. -/
  time_pos : 0 < a
  /-- The radius of the ball is positive. -/
  radius_pos : 0 < b
  /-- `t ↦ f t x` is a.e. strongly measurable on the time interval, for each `x` in the ball. -/
  aestronglyMeasurable : ∀ x ∈ closedBall x0 b, AEStronglyMeasurable (fun t ↦ f t x)
    (volume.restrict (Icc (t0 - a) (t0 + a)))
  /-- For a.e. `t`, `f t` is continuous on the ball. -/
  ae_continuousOn : ∀ᵐ t ∂volume.restrict (Icc (t0 - a) (t0 + a)),
    ContinuousOn (f t) (closedBall x0 b)
  /-- The dominating function is integrable on the time interval. -/
  integrableOn : IntegrableOn m (Icc (t0 - a) (t0 + a))
  /-- `m` dominates `‖f t x‖` on the ball, for a.e. `t`. -/
  ae_norm_le : ∀ᵐ t ∂volume.restrict (Icc (t0 - a) (t0 + a)),
    ∀ x ∈ closedBall x0 b, ‖f t x‖ ≤ m t

namespace CaratheodoryExistence

/-
== MODULE ==

Auxiliary real-valued functions for the Tonelli approximation scheme:

* `clampI t0 h` : the 1-Lipschitz retraction of `ℝ` onto `[t0 - h, t0 + h]`;
* `pull t0 δ`   : the 1-Lipschitz map moving a point towards `t0` by distance
  (at most) `δ`, stopping at `t0`;
* `delayedProj t0 h δ = pull t0 δ ∘ clampI t0 h` : the delayed projection used
  to define the delayed integral operator.
-/

section

/-- Clamp a real number into the interval `[t0 - h, t0 + h]`. -/
def clampI (t0 h t : ℝ) : ℝ := max (t0 - h) (min (t0 + h) t)

/-- Move `τ` towards `t0` by distance at most `δ`, stopping at `t0`. -/
def pull (t0 δ τ : ℝ) : ℝ := max (τ - δ) (min (τ + δ) t0)

/-- The delayed projection: clamp into `[t0 - h, t0 + h]`, then pull towards
`t0` by `δ`. -/
def delayedProj (t0 h δ t : ℝ) : ℝ := pull t0 δ (clampI t0 h t)

section Lemmas

variable {t0 h δ t τ : ℝ}

/-- `clampI t0 h` is Lipschitz with constant `1`. -/
lemma lipschitzWith_clampI (t0 h : ℝ) : LipschitzWith 1 (clampI t0 h) :=
  (LipschitzWith.id.const_min _).const_max _

/-- `pull t0 δ` is Lipschitz with constant `1`. -/
lemma lipschitzWith_pull (t0 δ : ℝ) : LipschitzWith 1 (pull t0 δ) := by
  have h1 : LipschitzWith 1 fun τ : ℝ ↦ τ - δ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [Real.dist_eq]
  have h2 : LipschitzWith 1 fun τ : ℝ ↦ min (τ + δ) t0 := by
    have ha : LipschitzWith 1 fun τ : ℝ ↦ τ + δ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp [Real.dist_eq]
    simpa using ha.min (LipschitzWith.const' (K := 1) t0)
  have h3 := h1.max h2
  rwa [max_self] at h3

/-- `delayedProj t0 h δ` is Lipschitz with constant `1`. -/
lemma lipschitzWith_delayedProj (t0 h δ : ℝ) :
    LipschitzWith 1 (delayedProj t0 h δ) := by
  have h3 := (lipschitzWith_pull t0 δ).comp (lipschitzWith_clampI t0 h)
  rwa [mul_one] at h3

/-- `delayedProj t0 h δ` is continuous. -/
lemma continuous_delayedProj (t0 h δ : ℝ) : Continuous (delayedProj t0 h δ) :=
  (lipschitzWith_delayedProj t0 h δ).continuous

/-- On `ℝ`, `LipschitzWith 1` gives the plain distance bound. -/
lemma abs_delayedProj_sub_delayedProj (t0 h δ s t : ℝ) :
    |delayedProj t0 h δ s - delayedProj t0 h δ t| ≤ |s - t| := by
  have := (lipschitzWith_delayedProj t0 h δ).dist_le_mul s t
  simpa [Real.dist_eq] using this

/-- If `0 ≤ h`, then `clampI t0 h t` belongs to `Icc (t0 - h) (t0 + h)`. -/
lemma clampI_mem (hh : 0 ≤ h) (t : ℝ) : clampI t0 h t ∈ Icc (t0 - h) (t0 + h) := by
  unfold clampI
  refine ⟨le_max_left _ _, ?_⟩
  rw [max_le_iff]
  exact ⟨by linarith, min_le_left _ _⟩

/-- If `t ∈ Icc (t0 - h) (t0 + h)`, then `clampI t0 h t` equals `t`. -/
lemma clampI_of_mem (ht : t ∈ Icc (t0 - h) (t0 + h)) : clampI t0 h t = t := by
  obtain ⟨h1, h2⟩ := ht
  unfold clampI
  rw [min_eq_right h2, max_eq_right h1]

/-- If `0 ≤ h`, then the absolute value of `clampI t0 h t - t0` is bounded above by `h`. -/
lemma abs_clampI_sub_center (hh : 0 ≤ h) (t : ℝ) : |clampI t0 h t - t0| ≤ h := by
  have := clampI_mem (t0 := t0) hh t
  rw [abs_le]
  constructor
  · linarith [this.1]
  · linarith [this.2]

/-- If `0 ≤ δ` and `τ ≤ t0`, then `pull t0 δ τ` equals `min (τ + δ) t0`. -/
lemma pull_eq_of_le (hδ : 0 ≤ δ) (hτ : τ ≤ t0) : pull t0 δ τ = min (τ + δ) t0 := by
  unfold pull
  exact max_eq_right (le_min (by linarith) (by linarith))

/-- If `0 ≤ δ` and `t0 ≤ τ`, then `pull t0 δ τ` equals `max (τ - δ) t0`. -/
lemma pull_eq_of_ge (hδ : 0 ≤ δ) (hτ : t0 ≤ τ) : pull t0 δ τ = max (τ - δ) t0 := by
  unfold pull
  rw [min_eq_right (show t0 ≤ τ + δ by linarith)]

/-- The pulled point is closer to the center: `|pull t0 δ τ - t0| = max (|τ - t0| - δ) 0`. -/
lemma abs_pull_sub_center (hδ : 0 ≤ δ) (τ : ℝ) :
    |pull t0 δ τ - t0| = max (|τ - t0| - δ) 0 := by
  rcases le_total τ t0 with hτ | hτ
  · rw [pull_eq_of_le hδ hτ, abs_of_nonpos (by simp), abs_of_nonpos (by linarith)]
    rcases le_total (τ + δ) t0 with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]; ring
    · rw [min_eq_right h', max_eq_right (by linarith)]; ring
  · rw [pull_eq_of_ge hδ hτ, abs_of_nonneg (by linarith [le_max_right (τ - δ) t0]),
      abs_of_nonneg (show (0:ℝ) ≤ τ - t0 by linarith)]
    rcases le_total (τ - δ) t0 with h' | h'
    · rw [max_eq_right h', max_eq_right (by linarith)]; ring
    · rw [max_eq_left h', max_eq_left (by linarith)]; ring

/-- Pulling moves a point by at most `δ`. -/
lemma abs_pull_sub_self (hδ : 0 ≤ δ) (τ : ℝ) : |pull t0 δ τ - τ| ≤ δ := by
  rcases le_total τ t0 with hτ | hτ
  · rw [pull_eq_of_le hδ hτ, abs_le]
    rcases le_total (τ + δ) t0 with h' | h'
    · rw [min_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h']; constructor <;> linarith
  · rw [pull_eq_of_ge hδ hτ, abs_le]
    rcases le_total (τ - δ) t0 with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith

/-- If `0 ≤ δ`, then the absolute value of `delayedProj t0 h δ t - t0` equals `max (|clampI t0 h t
- t0| - δ) 0`. -/
lemma abs_delayedProj_sub_center (hδ : 0 ≤ δ) (t : ℝ) :
    |delayedProj t0 h δ t - t0| = max (|clampI t0 h t - t0| - δ) 0 :=
  abs_pull_sub_center hδ _

/-- If `0 ≤ h` and `0 ≤ δ`, then the absolute value of `delayedProj t0 h δ t - t0` is bounded
above by `h`. -/
lemma abs_delayedProj_sub_center_le (hh : 0 ≤ h) (hδ : 0 ≤ δ) (t : ℝ) :
    |delayedProj t0 h δ t - t0| ≤ h := by
  rw [abs_delayedProj_sub_center hδ]
  have := abs_clampI_sub_center (t0 := t0) hh t
  rw [max_le_iff]
  exact ⟨by linarith, hh⟩

/-- If `0 ≤ h` and `0 ≤ δ`, then `delayedProj t0 h δ t` belongs to `Icc (t0 - h) (t0 + h)`. -/
lemma delayedProj_mem (hh : 0 ≤ h) (hδ : 0 ≤ δ) (t : ℝ) :
    delayedProj t0 h δ t ∈ Icc (t0 - h) (t0 + h) := by
  have := abs_delayedProj_sub_center_le (t0 := t0) hh hδ t
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- On the interval itself, the delayed projection moves points by at most `δ`. -/
lemma abs_delayedProj_sub_self (hδ : 0 ≤ δ) (ht : t ∈ Icc (t0 - h) (t0 + h)) :
    |delayedProj t0 h δ t - t| ≤ δ := by
  rw [delayedProj, clampI_of_mem ht]
  exact abs_pull_sub_self hδ t

/-- Points of `uIcc t0 c` lie in `Icc (t0 - h) (t0 + h)` whenever `|c - t0| ≤ h`. -/
lemma mem_Icc_of_mem_uIcc {c s : ℝ} (hc : |c - t0| ≤ h) (hs : s ∈ uIcc t0 c) :
    s ∈ Icc (t0 - h) (t0 + h) := by
  have := Set.abs_sub_left_of_mem_uIcc hs
  have habs : |s - t0| ≤ h := le_trans this hc
  rw [abs_le] at habs
  constructor <;> linarith [habs.1, habs.2]

end Lemmas

end

/-
== MODULE ==

The Carathéodory composition lemma: if `f t x` is (a.e.-strongly-)measurable in
`t` for each fixed `x` in a closed ball, and continuous in `x` on that ball for
a.e. `t`, then for every continuous `u` taking values in the ball, the map
`s ↦ f s (u s)` is a.e. strongly measurable.

The proof approximates `u` by the countably-valued functions
`s ↦ u (⌊s * (n + 1)⌋ / (n + 1))` and passes to the limit.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The grid-snap map used to approximate the identity from a countable set. -/
private noncomputable def snap (n : ℕ) (s : ℝ) : ℝ := (⌊s * ((n : ℝ) + 1)⌋ : ℤ) / ((n : ℝ) + 1)

/-- The absolute value of `snap n s - s` is bounded above by `1 / ((n : ℝ) + 1)`. -/
private lemma abs_snap_sub_le (n : ℕ) (s : ℝ) : |snap n s - s| ≤ 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (⌊s * ((n : ℝ) + 1)⌋ : ℝ) ≤ s * ((n : ℝ) + 1) := Int.floor_le _
  have h2 : s * ((n : ℝ) + 1) < (⌊s * ((n : ℝ) + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have : snap n s - s = ((⌊s * ((n : ℝ) + 1)⌋ : ℝ) - s * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
    rw [snap]
    field_simp
  rw [this, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn]
  rw [abs_le]
  constructor <;> linarith

/-- The map `fun n ↦ snap n s` converges to `s` at infinity. -/
private lemma tendsto_snap (s : ℝ) : Tendsto (fun n ↦ snap n s) atTop (𝓝 s) := by
  have h0 : Tendsto (fun n : ℕ ↦ snap n s - s) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ abs_snap_sub_le n s)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := h0.add_const s
  simpa using this

/-- **Carathéodory composition lemma.** If `f t x` is a.e. strongly measurable in `t`
for each `x` in the closed ball, continuous in `x` on the ball for a.e. `t`, and
`u` is continuous with values in the ball, then `s ↦ f s (u s)` is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_comp_of_continuous (μ : Measure ℝ) {x0 : E} {b : ℝ}
    {f : ℝ → E → F}
    (hf_meas : ∀ x ∈ closedBall x0 b, AEStronglyMeasurable (fun t ↦ f t x) μ)
    (hf_cont : ∀ᵐ t ∂μ, ContinuousOn (f t) (closedBall x0 b))
    {u : ℝ → E} (hu : Continuous u) (hub : ∀ s, u s ∈ closedBall x0 b) :
    AEStronglyMeasurable (fun s ↦ f s (u s)) μ := by
  -- the countably-valued approximations `⌊(n + 1) s⌋ / (n + 1)` of `s`
  let c (n : ℕ) (s : ℝ) : ℤ := ⌊s * ((n : ℝ) + 1)⌋
  have hc (n : ℕ) : Measurable (c n) := (measurable_id.mul_const _).floor
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s ↦ f s (u ((c n s : ℝ) / ((n : ℝ) + 1)))) (fun n ↦ ?_) ?_
  · have hU : ⋃ j, c n ⁻¹' {j} = univ := by simp [← preimage_iUnion, iUnion_of_singleton]
    rw [← Measure.restrict_univ (μ := μ), ← hU, aestronglyMeasurable_iUnion_iff]
    exact fun j ↦ (hf_meas _ (hub (j / ((n : ℝ) + 1)))).restrict.congr
      ((ae_restrict_mem (hc n (measurableSet_singleton j))).mono fun s hs ↦ by
        simp only [mem_preimage, mem_singleton_iff] at hs; simp only [hs])
  · filter_upwards [hf_cont] with s hs
    exact (hs (u s) (hub s)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hu.tendsto s).comp (tendsto_snap s), .of_forall fun n ↦ hub _⟩)

end

/-
== MODULE ==

The Tonelli approximation scheme for the Carathéodory existence theorem.

Given Carathéodory data `f` on `[t0 - h, t0 + h] × closedBall x0 b` with
`∫_{[t0-h,t0+h]} m ≤ b`, we construct for each `k` the delayed approximation
`tonelli k` solving
  `tonelli k t = x0 + ∫_{t0}^{ρ_k t} f (s, tonelli k s) ds`,
where `ρ_k` is the delayed projection with delay `h / (k + 1)`.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Carathéodory data on the interval `[t0 - h, t0 + h]`, together with the
smallness condition `∫ m ≤ b` making the closed ball invariant. -/
structure IsSetup (t0 h b : ℝ) (x0 : E) (f : ℝ → E → E) (m : ℝ → ℝ) : Prop where
  /-- The half-length of the time interval is positive. -/
  h_pos : 0 < h
  /-- The radius of the ball is nonnegative. -/
  b_nonneg : 0 ≤ b
  /-- `f` is a.e. strongly measurable in time for each fixed state in the ball. -/
  meas : ∀ x ∈ closedBall x0 b,
    AEStronglyMeasurable (fun t ↦ f t x) (volume.restrict (Icc (t0 - h) (t0 + h)))
  /-- For almost every time, `f` is continuous in the state on the ball. -/
  cont : ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)),
    ContinuousOn (f t) (closedBall x0 b)
  /-- The dominating function is nonnegative. -/
  m_nonneg : ∀ s, 0 ≤ m s
  /-- The dominating function is integrable on the time interval. -/
  m_int : IntegrableOn m (Icc (t0 - h) (t0 + h))
  /-- For almost every time, `‖f t x‖ ≤ m t` on the ball. -/
  bound : ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)),
    ∀ x ∈ closedBall x0 b, ‖f t x‖ ≤ m t
  /-- The integral of the dominating function is at most the radius `b`. -/
  small : ∫ s in Icc (t0 - h) (t0 + h), m s ≤ b

/-- A candidate curve: continuous and valued in the closed ball. -/
def GoodFun (x0 : E) (b : ℝ) (u : ℝ → E) : Prop :=
  Continuous u ∧ ∀ t, u t ∈ closedBall x0 b

variable {t0 h b δ : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

namespace IsSetup

section Basic

variable (S : IsSetup t0 h b x0 f m)
include S

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `t0` belongs to `Icc (t0 - h) (t0 + h)`. -/
lemma t0_mem : t0 ∈ Icc (t0 - h) (t0 + h) := by
  have := S.h_pos
  constructor <;> linarith

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Composition with a good curve is integrable on the base interval. -/
lemma integrableOn_comp {u : ℝ → E} (hu : GoodFun x0 b u) :
    IntegrableOn (fun s ↦ f s (u s)) (Icc (t0 - h) (t0 + h)) := by
  have hm : AEStronglyMeasurable (fun s ↦ f s (u s))
      (volume.restrict (Icc (t0 - h) (t0 + h))) :=
    aestronglyMeasurable_comp_of_continuous _ S.meas S.cont hu.1 hu.2
  refine Integrable.mono' S.m_int hm ?_
  filter_upwards [S.bound] with s hs
  exact hs _ (hu.2 s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Assume `c ∈ Icc (t0 - h) (t0 + h)`, `d ∈ Icc (t0 - h) (t0 + h)`, and `GoodFun x0 b u`. Then
the map `fun s ↦ f s (u s)` is integrable between `c` and `d` with respect to `volume`. -/
lemma intervalIntegrable_comp {u : ℝ → E} (hu : GoodFun x0 b u) {c d : ℝ}
    (hc : c ∈ Icc (t0 - h) (t0 + h)) (hd : d ∈ Icc (t0 - h) (t0 + h)) :
    IntervalIntegrable (fun s ↦ f s (u s)) volume c d := by
  rw [intervalIntegrable_iff]
  exact (S.integrableOn_comp hu).mono_set
    (le_trans uIoc_subset_uIcc (Set.uIcc_subset_Icc hc hd))

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If `c ∈ Icc (t0 - h) (t0 + h)` and `d ∈ Icc (t0 - h) (t0 + h)`, then `m` is integrable between
`c` and `d` with respect to `volume`. -/
lemma intervalIntegrable_m {c d : ℝ}
    (hc : c ∈ Icc (t0 - h) (t0 + h)) (hd : d ∈ Icc (t0 - h) (t0 + h)) :
    IntervalIntegrable m volume c d := by
  rw [intervalIntegrable_iff]
  exact S.m_int.mono_set (le_trans uIoc_subset_uIcc (Set.uIcc_subset_Icc hc hd))

end Basic

end IsSetup

/-- The primitive (from `t0`) of the zero-extension of `m` outside the base
interval. This is the modulus of continuity for all approximations. -/
noncomputable def prim (t0 h : ℝ) (m : ℝ → ℝ) : ℝ → ℝ :=
  fun τ ↦ ∫ s in t0..τ, (Icc (t0 - h) (t0 + h)).indicator m s

namespace IsSetup

section Prim

variable (S : IsSetup t0 h b x0 f m)
include S

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `(Icc (t0 - h) (t0 + h)).indicator m` is integrable with respect to `volume`. -/
lemma integrable_indicator_m :
    Integrable ((Icc (t0 - h) (t0 + h)).indicator m) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr S.m_int

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `prim t0 h m` is continuous. -/
lemma continuous_prim : Continuous (prim t0 h m) :=
  S.integrable_indicator_m.continuous_primitive t0

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `prim t0 h m d - prim t0 h m c` is the integral `∫ s in c..d, (Icc (t0 - h) (t0 +
h)).indicator m s`. -/
lemma prim_sub_eq {c d : ℝ} :
    prim t0 h m d - prim t0 h m c =
      ∫ s in c..d, (Icc (t0 - h) (t0 + h)).indicator m s := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (S.integrable_indicator_m.intervalIntegrable (a := t0) (b := c))
    (S.integrable_indicator_m.intervalIntegrable (a := c) (b := d))
  unfold prim
  linarith [h1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- On the base interval, the primitive increments compute `∫ m`. -/
lemma integral_m_eq_prim {c d : ℝ} (hc : c ∈ Icc (t0 - h) (t0 + h))
    (hd : d ∈ Icc (t0 - h) (t0 + h)) :
    (∫ s in c..d, m s) = prim t0 h m d - prim t0 h m c := by
  rw [S.prim_sub_eq]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  exact (indicator_of_mem (Set.uIcc_subset_Icc hc hd hs) m).symm

omit [CompleteSpace E] in
/-- The core estimate: interval integrals of `f (s, u s)` against a good curve
are controlled by increments of the primitive of `m`. -/
lemma norm_integral_comp_le {u : ℝ → E} (hu : GoodFun x0 b u) {c d : ℝ}
    (hc : c ∈ Icc (t0 - h) (t0 + h)) (hd : d ∈ Icc (t0 - h) (t0 + h)) :
    ‖∫ s in c..d, f s (u s)‖ ≤ |prim t0 h m d - prim t0 h m c| := by
  have hsub : Ι c d ⊆ Icc (t0 - h) (t0 + h) :=
    uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hc hd)
  rw [← S.integral_m_eq_prim hc hd]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ (S.intervalIntegrable_m hc hd)
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) S.bound] with s hs
  exact hs _ (hu.2 s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The primitive is bounded by the total mass, hence by `b`. -/
lemma abs_prim_le (τ : ℝ) : |prim t0 h m τ| ≤ ∫ s in Icc (t0 - h) (t0 + h), m s := by
  have hnn : ∀ s, 0 ≤ (Icc (t0 - h) (t0 + h)).indicator m s :=
    indicator_nonneg fun s _ ↦ S.m_nonneg s
  rw [← integral_indicator measurableSet_Icc]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (E := ℝ)).trans ?_
  simp only [Real.norm_of_nonneg (hnn _)]
  exact setIntegral_le_integral S.integrable_indicator_m (Eventually.of_forall hnn)

end Prim

end IsSetup

/-- The delayed integral operator of the Tonelli scheme. -/
noncomputable def delayOp (t0 h δ : ℝ) (x0 : E) (f : ℝ → E → E) (u : ℝ → E) : ℝ → E :=
  fun t ↦ x0 + ∫ s in t0..(delayedProj t0 h δ t), f s (u s)

/-- Iterates of the delayed operator, starting from the constant curve. -/
noncomputable def delayIter (t0 h δ : ℝ) (x0 : E) (f : ℝ → E → E) (k : ℕ) : ℝ → E :=
  (delayOp t0 h δ x0 f)^[k] (fun _ ↦ x0)

omit [CompleteSpace E] in
/-- `delayIter t0 h δ x0 f (k + 1)` equals `delayOp t0 h δ x0 f (delayIter t0 h δ x0 f k)`. -/
lemma delayIter_succ (t0 h δ : ℝ) (x0 : E) (f : ℝ → E → E) (k : ℕ) :
    delayIter t0 h δ x0 f (k + 1) = delayOp t0 h δ x0 f (delayIter t0 h δ x0 f k) := by
  rw [delayIter, delayIter, Function.iterate_succ_apply']

namespace IsSetup

section Iterates

variable (S : IsSetup t0 h b x0 f m)
include S

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If `0 ≤ δ`, then `delayedProj t0 h δ t` belongs to `Icc (t0 - h) (t0 + h)`. -/
lemma delayedProj_mem_Icc (hδ : 0 ≤ δ) (t : ℝ) :
    delayedProj t0 h δ t ∈ Icc (t0 - h) (t0 + h) :=
  delayedProj_mem S.h_pos.le hδ t

omit [CompleteSpace E] in
/-- The operator preserves good curves. -/
lemma goodFun_delayOp (hδ : 0 ≤ δ) {u : ℝ → E} (hu : GoodFun x0 b u) :
    GoodFun x0 b (delayOp t0 h δ x0 f u) := by
  have hcont : Continuous (delayOp t0 h δ x0 f u) := by
    have hind : Integrable ((Icc (t0 - h) (t0 + h)).indicator fun s ↦ f s (u s)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (S.integrableOn_comp hu)
    have heq : delayOp t0 h δ x0 f u = fun t ↦
        x0 + ∫ s in t0..(delayedProj t0 h δ t),
          (Icc (t0 - h) (t0 + h)).indicator (fun s' ↦ f s' (u s')) s := by
      funext t
      unfold delayOp
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      exact (indicator_of_mem
        (Set.uIcc_subset_Icc S.t0_mem (S.delayedProj_mem_Icc hδ t) hs)
        (fun s' ↦ f s' (u s'))).symm
    rw [heq]
    exact continuous_const.add
      ((hind.continuous_primitive t0).comp (continuous_delayedProj t0 h δ))
  refine ⟨hcont, fun t ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have h1 : ‖delayOp t0 h δ x0 f u t - x0‖ =
      ‖∫ s in t0..(delayedProj t0 h δ t), f s (u s)‖ := by
    unfold delayOp; congr 1; abel
  rw [h1]
  calc ‖∫ s in t0..(delayedProj t0 h δ t), f s (u s)‖
      ≤ |prim t0 h m (delayedProj t0 h δ t) - prim t0 h m t0| :=
        S.norm_integral_comp_le hu S.t0_mem (S.delayedProj_mem_Icc hδ t)
    _ = |prim t0 h m (delayedProj t0 h δ t)| := by
        rw [show prim t0 h m t0 = 0 from intervalIntegral.integral_same, sub_zero]
    _ ≤ ∫ s in Icc (t0 - h) (t0 + h), m s := S.abs_prim_le _
    _ ≤ b := S.small

omit [CompleteSpace E] in
/-- Each delayed iterate stays in the admissible path class under the delay and growth hypotheses.
-/
lemma goodFun_delayIter (hδ : 0 ≤ δ) (k : ℕ) : GoodFun x0 b (delayIter t0 h δ x0 f k) := by
  induction k with
  | zero =>
    exact ⟨continuous_const, fun t ↦ mem_closedBall_self S.b_nonneg⟩
  | succ k ih =>
    rw [delayIter, Function.iterate_succ_apply']
    exact S.goodFun_delayOp hδ ih

omit [CompleteSpace E] in
/-- The bootstrap: successive iterates agree on the region where the delayed
projection has already stabilized. -/
lemma delayIter_agree (hδ : 0 ≤ δ) (j : ℕ) :
    ∀ t, |clampI t0 h t - t0| ≤ j * δ →
      delayIter t0 h δ x0 f (j + 1) t = delayIter t0 h δ x0 f j t := by
  induction j with
  | zero =>
    intro t ht
    have hc : clampI t0 h t = t0 := by
      have h0 : |clampI t0 h t - t0| ≤ 0 := by push_cast at ht; linarith
      have := abs_nonneg (clampI t0 h t - t0)
      have habs : |clampI t0 h t - t0| = 0 := le_antisymm h0 this
      rw [abs_eq_zero] at habs
      linarith [habs]
    have hproj : delayedProj t0 h δ t = t0 := by
      rw [delayedProj, hc, pull_eq_of_ge hδ le_rfl]
      simpa using max_eq_right (by linarith : t0 - δ ≤ t0)
    rw [delayIter_succ]
    change delayOp t0 h δ x0 f (fun _ ↦ x0) t = x0
    unfold delayOp
    rw [hproj]
    simp
  | succ j ih =>
    intro t ht
    have hmemρ : delayedProj t0 h δ t ∈ Icc (t0 - h) (t0 + h) :=
      S.delayedProj_mem_Icc hδ t
    -- every point of the integration range satisfies the inductive smallness
    have hrange : ∀ s ∈ uIcc t0 (delayedProj t0 h δ t),
        |clampI t0 h s - t0| ≤ j * δ := by
      intro s hs
      have h1 : |s - t0| ≤ |delayedProj t0 h δ t - t0| :=
        Set.abs_sub_left_of_mem_uIcc hs
      have h2 : |delayedProj t0 h δ t - t0| = max (|clampI t0 h t - t0| - δ) 0 :=
        abs_delayedProj_sub_center hδ t
      have h3 : |s - t0| ≤ j * δ := by
        rw [h2] at h1
        have hjδ : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ
        have hmax : max (|clampI t0 h t - t0| - δ) 0 ≤ (j : ℝ) * δ := by
          rw [max_le_iff]
          refine ⟨?_, hjδ⟩
          push_cast at ht
          linarith
        exact le_trans h1 hmax
      have hsI : s ∈ Icc (t0 - h) (t0 + h) := by
        have hρh : |delayedProj t0 h δ t - t0| ≤ h :=
          abs_delayedProj_sub_center_le S.h_pos.le hδ t
        exact mem_Icc_of_mem_uIcc hρh hs
      rw [clampI_of_mem hsI]
      exact h3
    have hcongr : (∫ s in t0..(delayedProj t0 h δ t),
          f s (delayIter t0 h δ x0 f (j + 1) s)) =
        ∫ s in t0..(delayedProj t0 h δ t), f s (delayIter t0 h δ x0 f j s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [ih s (hrange s hs)]
    rw [delayIter_succ t0 h δ x0 f (j + 1)]
    conv_rhs => rw [delayIter_succ]
    unfold delayOp
    rw [hcongr]

end Iterates

end IsSetup

/-- The `k`-th Tonelli approximation: delay `h / (k + 1)`, iterated to
stabilization. -/
noncomputable def tonelli (t0 h : ℝ) (x0 : E) (f : ℝ → E → E) (k : ℕ) : ℝ → E :=
  delayIter t0 h (h / ((k : ℝ) + 1)) x0 f (k + 2)

namespace IsSetup

section Tonelli

variable (S : IsSetup t0 h b x0 f m)
include S

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- `h / ((k : ℝ) + 1)` is positive. -/
lemma delta_pos (k : ℕ) : 0 < h / ((k : ℝ) + 1) :=
  div_pos S.h_pos (by positivity)

omit [CompleteSpace E] in
/-- Each Tonelli approximation satisfies the path bounds in the delayed existence construction. -/
lemma goodFun_tonelli (k : ℕ) : GoodFun x0 b (tonelli t0 h x0 f k) :=
  S.goodFun_delayIter (S.delta_pos k).le (k + 2)

omit [CompleteSpace E] in
/-- The Tonelli approximation is a genuine fixed point of the delayed operator:
`tonelli k t = x0 + ∫_{t0}^{ρ_k t} f (s, tonelli k s) ds` for every `t`. -/
lemma tonelli_eq (k : ℕ) (t : ℝ) :
    tonelli t0 h x0 f k t =
      x0 + ∫ s in t0..(delayedProj t0 h (h / ((k : ℝ) + 1)) t),
        f s (tonelli t0 h x0 f k s) := by
  have hδ : 0 ≤ h / ((k : ℝ) + 1) := (S.delta_pos k).le
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hall : ∀ s, delayIter t0 h (h / ((k : ℝ) + 1)) x0 f (k + 2) s
      = delayIter t0 h (h / ((k : ℝ) + 1)) x0 f (k + 1) s := by
    intro s
    refine S.delayIter_agree hδ (k + 1) s ?_
    have h1 : |clampI t0 h s - t0| ≤ h := abs_clampI_sub_center S.h_pos.le s
    have heq : ((k + 1 : ℕ) : ℝ) * (h / ((k : ℝ) + 1)) = h := by
      push_cast
      rw [mul_comm, div_mul_cancel₀ _ hne]
    rw [heq]
    exact h1
  have h1 : tonelli t0 h x0 f k t = delayOp t0 h (h / ((k : ℝ) + 1)) x0 f
      (delayIter t0 h (h / ((k : ℝ) + 1)) x0 f (k + 1)) t := by
    rw [tonelli, delayIter_succ]
  rw [h1]
  unfold delayOp
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show delayIter t0 h (h / ((k : ℝ) + 1)) x0 f (k + 1) s
      = tonelli t0 h x0 f k s from (hall s).symm]

omit [CompleteSpace E] in
/-- Differences of the Tonelli approximation are integrals between the delayed
projections. -/
lemma tonelli_sub (k : ℕ) (t1 t2 : ℝ) :
    tonelli t0 h x0 f k t2 - tonelli t0 h x0 f k t1 =
      ∫ s in (delayedProj t0 h (h / ((k : ℝ) + 1)) t1)..(delayedProj t0 h
        (h / ((k : ℝ) + 1)) t2), f s (tonelli t0 h x0 f k s) := by
  have hδ : 0 ≤ h / ((k : ℝ) + 1) := (S.delta_pos k).le
  have hint : ∀ t : ℝ, IntervalIntegrable (fun s ↦ f s (tonelli t0 h x0 f k s))
      volume t0 (delayedProj t0 h (h / ((k : ℝ) + 1)) t) :=
    fun t ↦ S.intervalIntegrable_comp (S.goodFun_tonelli k) S.t0_mem
      (S.delayedProj_mem_Icc hδ t)
  rw [S.tonelli_eq k t1, S.tonelli_eq k t2]
  have := intervalIntegral.integral_interval_sub_left (hint t2) (hint t1)
  rw [add_sub_add_left_eq_sub, this]

omit [CompleteSpace E] in
/-- The uniform modulus of continuity for all Tonelli approximations. -/
lemma norm_tonelli_sub_le (k : ℕ) (t1 t2 : ℝ) :
    ‖tonelli t0 h x0 f k t2 - tonelli t0 h x0 f k t1‖ ≤
      |prim t0 h m (delayedProj t0 h (h / ((k : ℝ) + 1)) t2) -
        prim t0 h m (delayedProj t0 h (h / ((k : ℝ) + 1)) t1)| := by
  rw [S.tonelli_sub k t1 t2]
  exact S.norm_integral_comp_le (S.goodFun_tonelli k)
    (S.delayedProj_mem_Icc (S.delta_pos k).le t1)
    (S.delayedProj_mem_Icc (S.delta_pos k).le t2)

end Tonelli

end IsSetup

end

/-
== MODULE ==

Extraction of a solution from the Tonelli approximations.

The approximations `tonelli k` are uniformly bounded (values in the closed
ball) and equicontinuous (their oscillation is controlled by increments of the
primitive of `m`). By Arzelà–Ascoli, a subsequence converges uniformly on
`[t0 - h, t0 + h]`; the delayed fixed-point identity passes to the limit by
dominated convergence, giving a solution of the integral equation.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {t0 h b : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

namespace IsSetup

/-- **Solution of the integral equation on the base interval.** A uniform
subsequential limit of the Tonelli approximations solves
`x t = x0 + ∫_{t0}^t f (s, x s) ds` on `[t0 - h, t0 + h]`. -/
theorem exists_solution (S : IsSetup t0 h b x0 f m) :
    ∃ x : ℝ → E, Continuous x ∧ (∀ t, x t ∈ closedBall x0 b) ∧
      ∀ t ∈ Icc (t0 - h) (t0 + h), x t = x0 + ∫ s in t0..t, f s (x s) := by
  let δ (k : ℕ) : ℝ := h / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 ≤ δ k := (S.delta_pos k).le
  -- restrict the approximations to the compact base interval
  let F (k : ℕ) : Icc (t0 - h) (t0 + h) →ᵇ E := BoundedContinuousFunction.mkOfCompact
    ⟨fun τ ↦ tonelli t0 h x0 f k τ, (S.goodFun_tonelli k).1.comp continuous_subtypeVal⟩
  -- equicontinuity of the family, from the uniform modulus `prim`, and Arzelà–Ascoli
  have hEqui : Equicontinuous fun k ↦ (F k : Icc (t0 - h) (t0 + h) → E) := fun τ0 ↦ by
    refine Metric.equicontinuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨d, hd, hdε⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous S.continuous_prim.continuousOn) ε hε
    refine ⟨d, hd, fun τ hτ k ↦ (dist_eq_norm _ _).trans_lt
      ((S.norm_tonelli_sub_le k τ τ0).trans_lt (hdε _ (S.delayedProj_mem_Icc (hδ k) _) _
        (S.delayedProj_mem_Icc (hδ k) _) ?_))⟩
    exact (abs_delayedProj_sub_delayedProj t0 h _ _ _).trans_lt (by rwa [dist_comm] at hτ)
  have hcomp : IsCompact (closure (Set.range F)) := by
    refine arzela_ascoli (closedBall x0 b) (isCompact_closedBall x0 b) _ ?_ fun τ0 U hU ↦ ?_
    · rintro _ τ ⟨k, rfl⟩
      exact (S.goodFun_tonelli k).2 τ
    · filter_upwards [hEqui τ0 U hU] with τ hτ
      rintro ⟨_, k, rfl⟩
      exact hτ k
  obtain ⟨y, -, φ, hφ, hy⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  -- the limit curve, extended to `ℝ` by clamping
  let x (t : ℝ) : E := y ⟨clampI t0 h t, clampI_mem S.h_pos.le t⟩
  have hx : Continuous x := y.continuous.comp ((lipschitzWith_clampI t0 h).continuous.subtype_mk _)
  have hlim (τ : Icc (t0 - h) (t0 + h)) :
      Tendsto (fun k ↦ tonelli t0 h x0 f (φ k) τ) atTop (𝓝 (y τ)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hy).tendsto_at τ
  have hxb (t : ℝ) : x t ∈ closedBall x0 b := isClosed_closedBall.mem_of_tendsto (hlim _)
    (.of_forall fun k ↦ (S.goodFun_tonelli (φ k)).2 _)
  have hxlim (t : ℝ) (ht : t ∈ Icc (t0 - h) (t0 + h)) :
      Tendsto (fun k ↦ tonelli t0 h x0 f (φ k) t) atTop (𝓝 (x t)) := by
    simpa only [x, clampI_of_mem ht] using hlim ⟨t, ht⟩
  refine ⟨x, hx, hxb, fun t ht ↦ tendsto_nhds_unique (hxlim t ht) ?_⟩
  have hsub : Ι t0 t ⊆ Icc (t0 - h) (t0 + h) :=
    uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc S.t0_mem ht)
  -- dominated convergence for the integrals up to `t`
  have hmain : Tendsto (fun k ↦ ∫ s in t0..t, f s (tonelli t0 h x0 f (φ k) s)) atTop
      (𝓝 (∫ s in t0..t, f s (x s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence m
      (.of_forall fun k ↦ (aestronglyMeasurable_comp_of_continuous _ S.meas S.cont
        (S.goodFun_tonelli (φ k)).1 (S.goodFun_tonelli (φ k)).2).mono_measure
          (Measure.restrict_mono hsub le_rfl)) (.of_forall fun k ↦ ?_)
      (S.intervalIntegrable_m S.t0_mem ht) ?_
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 S.bound] with s hs hst
      exact hs (hsub hst) _ ((S.goodFun_tonelli (φ k)).2 s)
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 S.cont] with s hs hst
      exact (hs (hsub hst) (x s) (hxb s)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxlim s (hsub hst), .of_forall fun k ↦ (S.goodFun_tonelli (φ k)).2 s⟩)
  -- the integrals from the delayed time to `t` vanish
  have hρ : Tendsto (fun k ↦ delayedProj t0 h (δ (φ k)) t) atTop (𝓝 t) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ abs_delayedProj_sub_self (hδ (φ k)) ht) ?_)
    simpa [Function.comp_def, δ] using (tendsto_const_div_atTop_nhds_zero_nat h).comp
      ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  refine (hmain.const_add x0).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (by simpa using (((S.continuous_prim.tendsto t).comp hρ).const_sub (prim t0 h m t)).abs))
  have hmem := S.delayedProj_mem_Icc (hδ (φ k)) t
  rw [S.tonelli_eq, dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left
    (S.intervalIntegrable_comp (S.goodFun_tonelli _) S.t0_mem ht)
    (S.intervalIntegrable_comp (S.goodFun_tonelli _) S.t0_mem hmem)]
  exact S.norm_integral_comp_le (S.goodFun_tonelli _) hmem ht

end IsSetup

end

/-
== MODULE ==

# The Carathéodory existence theorem

Let `f : [t0 - a, t0 + a] × closedBall x0 b → ℝ^n` satisfy

1. for every fixed `x` in the ball, `t ↦ f t x` is measurable;
2. for almost every fixed `t`, `x ↦ f t x` is continuous on the ball;
3. `‖f t x‖ ≤ m t` for a.e. `t` and every `x` in the ball, with `m` integrable.

Then there is `0 < h ≤ a` and an absolutely continuous
`x : [t0 - h, t0 + h] → ℝ^n` with `x t0 = x0`, satisfying the integral
equation `x t = x0 + ∫_{t0}^t f (s, x s) ds` (this is the absolute-continuity
statement) and hence `x' t = f t (x t)` for almost every `t`.

The solution is obtained as a uniform subsequential limit of the Tonelli
delayed approximations (`Caratheodory.Limit`); the almost-everywhere
derivative comes from the Lebesgue differentiation theorem applied
coordinatewise in a basis of `E`.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {t0 h b : ℝ} {x0 : E} {f : ℝ → E → E} {m : ℝ → ℝ}

/-- Any solution of the integral equation is differentiable almost everywhere
with derivative `f t (x t)`, by the Lebesgue differentiation theorem. -/
theorem IsSetup.ae_hasDerivAt (S : IsSetup t0 h b x0 f m) {x : ℝ → E}
    (hxcont : Continuous x) (hxball : ∀ t, x t ∈ closedBall x0 b)
    (hxeq : ∀ t ∈ Icc (t0 - h) (t0 + h), x t = x0 + ∫ s in t0..t, f s (x s)) :
    ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)), HasDerivAt x (f t (x t)) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hle : t0 - h ≤ t0 + h := by linarith [S.h_pos]
  have hint := S.intervalIntegrable_comp ⟨hxcont, hxball⟩ (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral, volume.ae_ne (t0 - h), volume.ae_ne (t0 + h)]
    with τ hτ h1 h2 hτI
  rw [uIcc_of_le hle] at hτ
  refine ((hτ hτI t0 S.t0_mem).const_add x0).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (hτI.1.lt_of_ne' h1) (hτI.2.lt_of_ne h2)] with u hu using hxeq u hu

/-- Shrinking the time interval makes the mass of `m` as small as desired. -/
lemma exists_shrink (t0 : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℝ → ℝ}
    (hm : IntegrableOn m (Icc (t0 - a) (t0 + a))) :
    ∃ h : ℝ, 0 < h ∧ h ≤ a ∧ ∫ s in Icc (t0 - h) (t0 + h), |m s| ≤ b := by
  have hv : Tendsto (fun h : ℝ ↦ volume.restrict (Icc (t0 - a) (t0 + a)) (Icc (t0 - h) (t0 + h)))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun h ↦ ENNReal.ofReal (t0 + h - (t0 - h))) ?_ (fun _ ↦ zero_le)
      fun h ↦ (Measure.restrict_apply_le _ _).trans_eq Real.volume_Icc
    have : Continuous fun h : ℝ ↦ ENNReal.ofReal (t0 + h - (t0 - h)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨h, hh, h0, hha⟩ := (((hm.abs.tendsto_setIntegral_nhds_zero hv).eventually_lt_const hb).and
    (Ioc_mem_nhdsGT ha)).exists
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left
    (Icc_subset_Icc (by linarith) (by linarith))] at hh
  exact ⟨h, h0, hha, hh.le⟩

/-- **Carathéodory existence theorem.** Let `f` be defined on
`[t0 - a, t0 + a] × closedBall x0 b` with values in a finite-dimensional real
normed space, such that (`IsCaratheodory f t0 x0 a b m`)

* `t ↦ f t x` is (a.e. strongly) measurable for every `x` in the ball,
* `x ↦ f t x` is continuous on the ball for a.e. `t`,
* `‖f t x‖ ≤ m t` for a.e. `t` and all `x` in the ball, with `m` integrable.

Then there are `0 < h ≤ a` and a continuous curve `x` with `x t0 = x0`,
taking values in the closed ball on `[t0 - h, t0 + h]`, satisfying the
integral equation `x t = x0 + ∫_{t0}^t f (s, x s) ds` there (in particular `x`
is absolutely continuous), and hence `x' t = f t (x t)` for almost every
`t ∈ [t0 - h, t0 + h]`. -/
theorem _root_.IsCaratheodory.exists_eq_add_integral_and_ae_hasDerivAt {a : ℝ}
    (hf : IsCaratheodory f t0 x0 a b m) :
    ∃ h : ℝ, 0 < h ∧ h ≤ a ∧ ∃ x : ℝ → E, Continuous x ∧ x t0 = x0 ∧
      (∀ t ∈ Icc (t0 - h) (t0 + h), x t ∈ closedBall x0 b) ∧
      (∀ t ∈ Icc (t0 - h) (t0 + h), x t = x0 + ∫ s in t0..t, f s (x s)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (t0 - h) (t0 + h)), HasDerivAt x (f t (x t)) t := by
  obtain ⟨ha, hb, hf_meas, hf_cont, hm_int, hf_bound⟩ := hf
  obtain ⟨h, hh_pos, hha, hsmall⟩ := exists_shrink t0 ha hb hm_int
  have hsub : Icc (t0 - h) (t0 + h) ⊆ Icc (t0 - a) (t0 + a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hmono : volume.restrict (Icc (t0 - h) (t0 + h)) ≤
      volume.restrict (Icc (t0 - a) (t0 + a)) :=
    Measure.restrict_mono hsub le_rfl
  have S : IsSetup t0 h b x0 f (fun s ↦ |m s|) :=
    { h_pos := hh_pos
      b_nonneg := hb.le
      meas := fun x hx ↦ (hf_meas x hx).mono_measure hmono
      cont := ae_mono hmono hf_cont
      m_nonneg := fun s ↦ abs_nonneg _
      m_int := (hm_int.mono_set hsub).abs
      bound := by
        filter_upwards [ae_mono hmono hf_bound] with t ht x hx
        exact le_trans (ht x hx) (le_abs_self _)
      small := hsmall }
  obtain ⟨x, hxcont, hxball, hxeq⟩ := S.exists_solution
  refine ⟨h, hh_pos, hha, x, hxcont, ?_, fun t _ ↦ hxball t, hxeq,
    S.ae_hasDerivAt hxcont hxball hxeq⟩
  have := hxeq t0 S.t0_mem
  simpa using this

end

/-! ## Second-order equations as first-order phase-space systems -/

section SecondOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The phase-space vector field for `u'' = F(t,u,u')`. -/
def secondOrderField (F : ℝ → E → E → E) (t : ℝ) (w : E × E) : E × E :=
  (w.2, F t w.1 w.2)

/-- Problem 102, classical reduction lemma. The velocity `v` is explicit, with
`hu'` identifying it as the derivative of `u` on the open interval. The two
`ContDiffOn` assumptions express the regularity of a classical second-order
solution without imposing differentiability outside the time interval.
The phase curve is `C¹`, solves the first-order equation, and has the given data. -/
theorem secondOrder_to_firstOrder {F : ℝ → E → E → E}
    {u v : ℝ → E} {T : ℝ} {u₀ v₀ : E}
    (hu : ContDiffOn ℝ 1 u (Icc 0 T)) (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hu' : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t)
    (hv' : ∀ t ∈ Ioo 0 T, HasDerivAt v (F t (u t) (v t)) t)
    (hu₀ : u 0 = u₀) (hv₀ : v 0 = v₀) :
    ContDiffOn ℝ 1 (fun t ↦ (u t, v t)) (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (u s, v s))
      (secondOrderField F t (u t, v t)) t) ∧ (u 0, v 0) = (u₀, v₀) := by
  exact ⟨hu.prodMk hv, fun t ht ↦ (hu' t ht).prodMk (hv' t ht), by rw [hu₀, hv₀]⟩

/-- An integral curve `y t = y a + ∫ₐᵗ g` is absolutely continuous: its increments are bounded by
those of `∫ₐᵗ ‖g‖`. -/
private theorem absolutelyContinuousOnInterval_of_eq_integral
    {g y : ℝ → E} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hy : ∀ t ∈ uIcc a b, y t = y a + ∫ s in a..t, g s) :
    AbsolutelyContinuousOnInterval y a b := by
  refine (hg.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).of_dist_le_mul
    zero_le_one fun s hs t ht ↦ ?_
  have hi {u : ℝ} (hu : u ∈ uIcc a b) := hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hu)
  rw [hy s hs, hy t ht, dist_add_left, dist_eq_norm, dist_eq_norm, one_mul, Real.norm_eq_abs,
    intervalIntegral.integral_interval_sub_left (hi hs) (hi ht),
    intervalIntegral.integral_interval_sub_left (hi hs).norm (hi ht).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

variable [CompleteSpace E]

/-- Problem 102, integral reduction lemma, for any finite-dimensional real
normed space (in particular `Fin n → ℝ`). Continuity of position and velocity,
together with `u' = v` in the interior, is the interval-local `C¹` hypothesis.
`hF` is the integrability assumption on the acceleration; the endpoints do not
affect it. No continuity of `F` is required.

The conclusions include the phase-space integral equation at every time,
absolute continuity on the closed interval, the initial data, and the
first-order differential equation almost everywhere in the interior. -/
theorem secondOrder_integral_to_firstOrder [FiniteDimensional ℝ E]
    {F : ℝ → E → E → E} {u v : ℝ → E} {T : ℝ} {u₀ v₀ : E}
    (hT : 0 ≤ T) (hu : ContinuousOn u (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T))
    (hu' : ∀ t ∈ Ioo 0 T, HasDerivAt u (v t) t)
    (hF : IntervalIntegrable (fun s ↦ F s (u s) (v s)) volume 0 T)
    (hv_eq : ∀ t ∈ Icc 0 T, v t = v₀ + ∫ s in 0..t, F s (u s) (v s))
    (hu₀ : u 0 = u₀) :
    (∀ t ∈ Icc 0 T, (u t, v t) = (u₀, v₀) +
      ∫ s in 0..t, secondOrderField F s (u s, v s)) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ (u t, v t)) 0 T ∧
    (u 0, v 0) = (u₀, v₀) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt (fun s ↦ (u s, v s))
      (secondOrderField F t (u t, v t)) t := by
  have hvint : IntervalIntegrable v volume 0 T :=
    (by simpa [uIcc_of_le hT] using hv : ContinuousOn v (uIcc 0 T)).intervalIntegrable
  let g := fun s ↦ secondOrderField F s (u s, v s)
  have hg : IntervalIntegrable g volume 0 T := by
    constructor
    · exact hvint.1.prodMk hF.1
    · exact hvint.2.prodMk hF.2
  have hinit : (u 0, v 0) = (u₀, v₀) := by
    have := hv_eq 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, add_zero] at this
    rw [hu₀, this]
  have heq : ∀ t ∈ Icc 0 T, (u t, v t) = (u₀, v₀) + ∫ s in 0..t, g s := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    have hgt := hg.mono_set hsub
    have hvt := hvint.mono_set hsub
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ hu' s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hvt
    apply Prod.ext
    · have hc := (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hgt
      change (∫ s in 0..t, v s) = (∫ s in 0..t, g s).1 at hc
      change u t = u₀ + (∫ s in 0..t, g s).1
      rw [← hc]
      rw [hfund, hu₀, add_sub_cancel]
    · have hc := (ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hgt
      change (∫ s in 0..t, F s (u s) (v s)) = (∫ s in 0..t, g s).2 at hc
      change v t = v₀ + (∫ s in 0..t, g s).2
      rw [← hc]
      exact hv_eq t ht
  refine ⟨heq, absolutelyContinuousOnInterval_of_eq_integral hg ?_, hinit, ?_⟩
  · intro t ht
    rw [hinit]
    exact heq t (by simpa [uIcc_of_le hT] using ht)
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg.ae_hasDerivAt_integral] with t ht htI
    have hd := (ht (by simpa [uIcc_of_le hT] using Ioo_subset_Icc_self htI)
      0 left_mem_uIcc).const_add (u₀, v₀)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    exact heq s (Ioo_subset_Icc_self hs)
end SecondOrder

end CaratheodoryExistence

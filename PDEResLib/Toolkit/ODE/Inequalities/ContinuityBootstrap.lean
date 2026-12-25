import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The continuity (bootstrap / first-hitting) argument on an interval

The standard "continuous induction" step used for a-priori bounds of solutions of evolution
equations: if `q : ℝ → E` is continuous on `[a, b]`, starts inside the ball `dist (q a) c ≤ r`,
and whenever `dist (q τ) c ≤ R` holds on an initial segment `[a, t]` the *improved* bound
`dist (q t) c ≤ r` with `r < R` holds at its endpoint, then `dist (q t) c ≤ r` on all of `[a, b]`
(`Bootstrap.forall_dist_le_of_continuousOn`).

This is the rigorous form of the textbook argument "if the solution first reached the boundary
`dist = R` at a time `τ`, the bound `≤ R` on `[0, τ]` would give `dist < R` at `τ`, a
contradiction": the set of times up to which the bound `≤ R` holds is closed (by continuity) and
relatively open to the right (by the strict improvement), hence it is the whole interval
(`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`).
-/

open Set Filter Topology Metric

namespace Bootstrap

variable {E : Type*} [PseudoMetricSpace E]

/-- **Bootstrap (continuity) argument.**  Let `q` be continuous on `[a, b]` with
`dist (q a) c ≤ r < R`.  If, for every `t ∈ [a, b]`, the bound `dist (q τ) c ≤ R` on `[a, t]`
implies the improved bound `dist (q t) c ≤ r` at `t`, then `dist (q t) c ≤ r` on `[a, b]`. -/
theorem forall_dist_le_of_continuousOn {q : ℝ → E} {a b : ℝ} {c : E} {r R : ℝ} (hrR : r < R)
    (hq : ContinuousOn q (Icc a b)) (ha : dist (q a) c ≤ r)
    (hstep : ∀ t ∈ Icc a b, (∀ τ ∈ Icc a t, dist (q τ) c ≤ R) → dist (q t) c ≤ r) :
    ∀ t ∈ Icc a b, dist (q t) c ≤ r := by
  -- the set of times up to which the weak bound `≤ R` holds (inside `[a, b]`)
  set s : Set ℝ := {t | ∀ τ ∈ Icc a b, τ ≤ t → dist (q τ) c ≤ R} with hs_def
  have hsub : Icc a b ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · -- `s ∩ [a, b]` is closed, by continuity of `q`
      rw [← closure_subset_iff_isClosed]
      intro t ht
      have htI : t ∈ Icc a b :=
        isClosed_Icc.closure_subset (closure_mono inter_subset_right ht)
      refine ⟨fun τ hτ hτt => ?_, htI⟩
      rcases hτt.lt_or_eq with hlt | heq
      · obtain ⟨t', ht'τ, ht's, -⟩ := mem_closure_iff_nhds.1 ht (Ioi τ) (Ioi_mem_nhds hlt)
        exact ht's τ hτ (le_of_lt ht'τ)
      · subst heq
        have h1 : q τ ∈ closure (q '' (s ∩ Icc a b)) :=
          ((hq τ htI).mono inter_subset_right).mem_closure_image ht
        have h2 : q '' (s ∩ Icc a b) ⊆ closedBall c R := by
          rintro _ ⟨t', ht', rfl⟩
          exact ht'.1 t' ht'.2 le_rfl
        exact (isClosed_closedBall.closure_subset_iff.2 h2) h1
    · -- `a ∈ s`
      intro τ hτ hτa
      have : τ = a := le_antisymm hτa hτ.1
      rw [this]
      exact ha.trans hrR.le
    · -- relative openness to the right: the improved bound `< R` persists a little longer
      rintro x ⟨hxs, hxab⟩
      have hxI : x ∈ Icc a b := ⟨hxab.1, hxab.2.le⟩
      have hx : dist (q x) c ≤ r := hstep x hxI fun τ hτ => hxs τ ⟨hτ.1, hτ.2.trans hxI.2⟩ hτ.2
      have hev : {τ | dist (q τ) c < R} ∈ 𝓝[Icc a b] x := by
        have hball : ball c R ∈ 𝓝 (q x) := isOpen_ball.mem_nhds (by rw [mem_ball]; linarith)
        exact (hq x hxI) hball
      obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      rw [mem_nhdsGT_iff_exists_Ioo_subset]
      refine ⟨x + ε, by simp [hε], fun t ht τ hτ hτt => ?_⟩
      rcases le_or_gt τ x with hτx | hτx
      · exact hxs τ hτ hτx
      · have hτball : τ ∈ ball x ε := by
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        exact (hεsub ⟨hτball, hτ⟩).le
  intro t ht
  exact hstep t ht fun τ hτ => hsub ht τ ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.2

/-- Real-valued form of the bootstrap argument, with `|q t − c| ≤ r`. -/
theorem forall_abs_sub_le_of_continuousOn {q : ℝ → ℝ} {a b c r R : ℝ} (hrR : r < R)
    (hq : ContinuousOn q (Icc a b)) (ha : |q a - c| ≤ r)
    (hstep : ∀ t ∈ Icc a b, (∀ τ ∈ Icc a t, |q τ - c| ≤ R) → |q t - c| ≤ r) :
    ∀ t ∈ Icc a b, |q t - c| ≤ r := by
  simp only [← Real.dist_eq] at ha hstep ⊢
  exact forall_dist_le_of_continuousOn hrR hq ha hstep

end Bootstrap

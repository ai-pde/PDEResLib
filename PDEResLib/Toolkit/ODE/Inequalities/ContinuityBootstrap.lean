import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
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
  have hd : ContinuousOn (fun t ↦ dist (q t) c) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn hq
  suffices ∀ t ∈ Icc a b, dist (q t) c ≤ R from fun t ht ↦
    hstep t ht fun τ hτ ↦ this τ ⟨hτ.1, hτ.2.trans ht.2⟩
  by_contra! ⟨t, ht, hRt⟩
  -- the first time at which the distance is `R`
  have hK : IsCompact (Icc a b ∩ (fun t ↦ dist (q t) c) ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset (hd.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hex {s : ℝ} (hs : s ∈ Icc a b) (h : R < dist (q s) c) :
      ∃ u ∈ Icc a s, dist (q u) c = R :=
    intermediate_value_Icc hs.1 (hd.mono (Icc_subset_Icc_right hs.2)) ⟨ha.trans hrR.le, h.le⟩
  obtain ⟨u, hu, huR⟩ := hex ht hRt
  obtain ⟨m, ⟨hm, hmR⟩, hmin⟩ := hK.exists_isLeast ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, huR⟩
  refine (hstep m hm fun τ hτ ↦ ?_).not_gt (hrR.trans_eq hmR.symm)
  by_contra! h
  have hτb : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans hm.2⟩
  obtain ⟨v, hv, hvR⟩ := hex hτb h
  have : m ≤ v := hmin ⟨⟨hv.1, hv.2.trans hτb.2⟩, hvR⟩
  obtain rfl : τ = m := le_antisymm hτ.2 (this.trans hv.2)
  exact h.ne' hmR

/-- Real-valued form of the bootstrap argument, with `|q t − c| ≤ r`. -/
theorem forall_abs_sub_le_of_continuousOn {q : ℝ → ℝ} {a b c r R : ℝ} (hrR : r < R)
    (hq : ContinuousOn q (Icc a b)) (ha : |q a - c| ≤ r)
    (hstep : ∀ t ∈ Icc a b, (∀ τ ∈ Icc a t, |q τ - c| ≤ R) → |q t - c| ≤ r) :
    ∀ t ∈ Icc a b, |q t - c| ≤ r := by
  simp only [← Real.dist_eq] at ha hstep ⊢
  exact forall_dist_le_of_continuousOn hrR hq ha hstep

end Bootstrap

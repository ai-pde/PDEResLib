import PDEResearchLib.Toolkit.PDE.Continuation.SegmentFamily
import PDEResearchLib.Toolkit.ODE.Existence.ContinuationCriterion

/-!
# Classical solutions of ordinary differential equations as a segment family

For a time-dependent vector field `F : ℝ → E → E` on a normed space, a classical solution segment
`IsClassicalSegment F a b x u y` is a trajectory `u` on `[a, b]` (`a ≤ b`) with `u a = x`,
`u b = y` and `u' = F t u` on `[a, b]` (one-sided derivatives at the end points). These segments
form a segment family (`isSegmentFamily_isClassicalSegment`): locality is the congruence of
derivatives within `[a, b]`, and concatenation is `ODEContinuation.glue_Icc`.

## Main definitions and results

* `PDEResLib.IsClassicalSegment`
* `PDEResLib.isSegmentFamily_isClassicalSegment`
-/

open Set

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **classical solution segment** of `x' = F t x`: on `[a, b]`, `a ≤ b`, the trajectory `u`
starts at `x`, ends at `y`, and has derivative `F t (u t)` within `[a, b]` at every `t ∈ [a, b]`. -/
def IsClassicalSegment (F : ℝ → E → E) (a b : ℝ) (x : E) (u : ℝ → E) (y : E) : Prop :=
  a ≤ b ∧ u a = x ∧ u b = y ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (F t (u t)) (Icc a b) t

/-- Classical solution segments of an ordinary differential equation form a segment family. -/
theorem isSegmentFamily_isClassicalSegment (F : ℝ → E → E) :
    IsSegmentFamily (IsClassicalSegment F) where
  congr a b x y u v h huv := by
    obtain ⟨hab, ha, hb, hd⟩ := h
    refine ⟨hab, (huv ⟨le_rfl, hab⟩).symm.trans ha, (huv ⟨hab, le_rfl⟩).symm.trans hb,
      fun t ht => ?_⟩
    rw [← huv ht]
    exact (hd t ht).congr (fun s hs => (huv hs).symm) (huv ht).symm
  glue a b c x y z u v hab hbc h₁ h₂ := by
    obtain ⟨γ, hγu, hγv, hγ⟩ := ODEContinuation.glue_Icc hab.le hbc.le h₁.2.2.2 h₂.2.2.2
      (h₁.2.2.1.trans h₂.2.1.symm)
    have heq : EqOn ((Iic b).piecewise u v) γ (Icc a c) := fun t ht => by
      by_cases htb : t ≤ b
      · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.2 htb), hγu ⟨ht.1, htb⟩]
      · have hbt := not_le.1 htb
        rw [piecewise_eq_of_notMem _ _ _ (notMem_Iic.2 hbt), hγv ⟨hbt.le, ht.2⟩]
    have hac : a ≤ c := (hab.trans hbc).le
    refine ⟨hac, ?_, ?_, fun t ht => ?_⟩
    · rw [heq ⟨le_rfl, hac⟩, hγu ⟨le_rfl, hab.le⟩, h₁.2.1]
    · rw [heq ⟨hac, le_rfl⟩, hγv ⟨hbc.le, le_rfl⟩, h₂.2.2.1]
    · rw [heq ht]
      exact (hγ t ht).congr heq (heq ht)

end PDEResLib

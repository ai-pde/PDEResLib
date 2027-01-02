import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The method of continuity

Let `L₀, L₁ : X → Y` be linear, where `Y` is a Banach space. If the operators
`L_t = L₀ + t (L₁ − L₀)`, `t ∈ [0, 1]`, control the difference `L₁ − L₀` uniformly, then `L₁` is
surjective if `L₀` is. The space `X` needs no norm: only the a-priori estimate
`‖(L₁ − L₀) u‖ ≤ K ‖L_t u‖` is used.

## Main results

* `surjective_add_smul_of_norm_le`: surjectivity is stable under small changes of the parameter.
* `surjective_of_continuity_method`: the **method of continuity**.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Theorem 5.2.
-/

open Set Function

namespace PDEResLib

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] {L D : X →ₗ[ℝ] Y} {K s : ℝ}

/-- **Stability of surjectivity.** If `‖D u‖ ≤ K ‖L u‖` and `|s| K < 1`, then `L + s D` is
surjective if `L` is. -/
theorem surjective_add_smul_of_norm_le (hK : ∀ u, ‖D u‖ ≤ K * ‖L u‖) (hs : |s| * K < 1)
    (hL : Surjective L) : Surjective (L + s • D) := by
  intro f
  choose S hS using hL
  have hc : ContractingWith (|s| * K).toNNReal fun g ↦ f - s • D (S g) := by
    refine ⟨max_lt hs one_pos, LipschitzWith.of_dist_le_mul fun g h ↦ ?_⟩
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_eq_abs]
    have h2 := hK (S g - S h)
    rw [map_sub L, hS, hS] at h2
    calc |s| * ‖D (S g - S h)‖ ≤ |s| * (K * ‖g - h‖) := by gcongr
      _ = |s| * K * ‖g - h‖ := by ring
      _ ≤ _ := by
        gcongr
        exact Real.le_coe_toNNReal _
  refine ⟨S (ContractingWith.fixedPoint _ hc), ?_⟩
  simpa [LinearMap.add_apply, LinearMap.smul_apply, hS] using
    (sub_eq_iff_eq_add.1 hc.fixedPoint_isFixedPt).symm

/-- **The method of continuity.** If `‖D u‖ ≤ K ‖L u + t D u‖` for all `t ∈ [0, 1]`, then `L + D` is
surjective if `L` is. -/
theorem surjective_of_continuity_method (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ‖D u‖ ≤ K * ‖(L + t • D) u‖)
    (hL : Surjective L) : Surjective (L + D) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max K 1)
  have hn0 : (0 : ℝ) < n := one_pos.trans ((le_max_right _ _).trans_lt hn)
  have h1 : ∀ m : ℕ, m ≤ n → Surjective (L + ((m : ℝ) / n) • D) := by
    intro m
    induction m with
    | zero => simpa using hL
    | succ m ih =>
      intro hm
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ m).trans hm
      have h2 := surjective_add_smul_of_norm_le (s := 1 / (n : ℝ))
        (hK ((m : ℝ) / n) ⟨by positivity, (div_le_one hn0).2 hm'⟩) ?_
        (ih ((Nat.le_succ m).trans hm))
      · have h3 : L + ((m : ℝ) / n) • D + (1 / (n : ℝ)) • D =
            L + (((m + 1 : ℕ) : ℝ) / n) • D := by
          module
        rwa [h3] at h2
      · rw [abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_one hn0]
        exact (le_max_left _ _).trans_lt hn
  simpa [div_self hn0.ne', one_smul] using h1 n le_rfl

end PDEResLib

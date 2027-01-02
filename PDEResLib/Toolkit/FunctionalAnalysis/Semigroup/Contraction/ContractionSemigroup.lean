import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Contraction semigroups of bounded operators (Evans §7.4.1)

A family `S : ℝ → (X →L[ℝ] X)` of bounded linear operators on a normed space `X`, indexed by
`t ≥ 0` (values at `t < 0` are irrelevant), is a **contraction semigroup** if

* `S 0 = I`,
* `S (t + s) = S t ∘ S s` for `t, s ≥ 0` (semigroup law),
* `‖S t‖ ≤ 1` for `t ≥ 0` (contraction),
* `t ↦ S t x` is continuous on `[0, ∞)` for every `x ∈ X` (strong continuity).

This is `IsContractionSemigroup`. The module also records the immediate consequences used when
checking or refuting the definition for concrete families: `‖S t x‖ ≤ ‖x‖`, and
`S t x → x` as `t → 0⁺` (`tendsto_nhdsWithin_zero`, `tendsto_nhdsGT_zero`).
-/

open Filter Topology Set

namespace ContractionSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Contraction semigroup** (Evans §7.4.1) of bounded operators on `X`, indexed by `t ≥ 0`. -/
structure IsContractionSemigroup (S : ℝ → X →L[ℝ] X) : Prop where
  /-- `S(0) = I`. -/
  map_zero : S 0 = ContinuousLinearMap.id ℝ X
  /-- Semigroup law `S(t + s) = S(t) S(s)` for `t, s ≥ 0`. -/
  map_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)
  /-- Contraction: `‖S(t)‖ ≤ 1` for `t ≥ 0`. -/
  norm_le : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ 1
  /-- Strong continuity: `t ↦ S(t) x` is continuous on `[0, ∞)`. -/
  continuousOn : ∀ x : X, ContinuousOn (fun t ↦ S t x) (Ici 0)

namespace IsContractionSemigroup

variable {S : ℝ → X →L[ℝ] X}

/-- `‖S(t) x‖ ≤ ‖x‖` for `t ≥ 0`. -/
theorem norm_apply_le (h : IsContractionSemigroup S) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖S t x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h.norm_le t ht))

/-- `S(t) x = x` at `t = 0`. -/
theorem apply_zero (h : IsContractionSemigroup S) (x : X) : S 0 x = x := by
  rw [h.map_zero, ContinuousLinearMap.id_apply]

/-- Strong continuity at `t = 0`: `S(t) x → x` as `t → 0` within `[0, ∞)`. -/
theorem tendsto_nhdsWithin_zero (h : IsContractionSemigroup S) (x : X) :
    Tendsto (fun t ↦ S t x) (𝓝[≥] 0) (𝓝 x) := by
  simpa [ContinuousWithinAt, h.apply_zero] using h.continuousOn x 0 (mem_Ici.mpr le_rfl)

/-- Strong continuity at `t = 0` from the right: `S(t) x → x` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero (h : IsContractionSemigroup S) (x : X) :
    Tendsto (fun t ↦ S t x) (𝓝[>] 0) (𝓝 x) :=
  (h.tendsto_nhdsWithin_zero x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- **Joint continuity** of `(t, x) ↦ S(t) x` on `[0, ∞) × X`: strong continuity plus the uniform
bound `‖S(t)‖ ≤ 1` (via `‖S(t) x − S(t) x₀‖ ≤ ‖x − x₀‖`). -/
theorem continuousOn_prod (h : IsContractionSemigroup S) :
    ContinuousOn (fun q : ℝ × X ↦ S q.1 q.2) (Ici 0 ×ˢ univ) :=
   continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun q : ℝ × X ↦ S q.1 q.2) 1
    (fun t ht ↦ ((S t).lipschitzWith.weaken (h.norm_le t ht)).lipschitzOnWith)
    fun x _ ↦ h.continuousOn x

end IsContractionSemigroup

end ContractionSemigroup

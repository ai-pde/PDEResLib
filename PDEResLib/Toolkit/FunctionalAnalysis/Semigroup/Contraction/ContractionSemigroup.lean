import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.LeftRight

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
  continuousOn : ∀ x : X, ContinuousOn (fun t => S t x) (Ici 0)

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
    Tendsto (fun t => S t x) (𝓝[≥] 0) (𝓝 x) := by
  have := h.continuousOn x 0 (mem_Ici.mpr le_rfl)
  rwa [ContinuousWithinAt, h.apply_zero] at this

/-- Strong continuity at `t = 0` from the right: `S(t) x → x` as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero (h : IsContractionSemigroup S) (x : X) :
    Tendsto (fun t => S t x) (𝓝[>] 0) (𝓝 x) :=
  (h.tendsto_nhdsWithin_zero x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- **Joint continuity** of `(t, x) ↦ S(t) x` on `[0, ∞) × X`: strong continuity plus the uniform
bound `‖S(t)‖ ≤ 1` (via `‖S(t) x − S(t) x₀‖ ≤ ‖x − x₀‖`). -/
theorem continuousOn_prod (h : IsContractionSemigroup S) :
    ContinuousOn (fun q : ℝ × X => S q.1 q.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  have h1 : ContinuousWithinAt (fun q : ℝ × X => S q.1 x₀) (Ici 0 ×ˢ univ) (t₀, x₀) :=
    ContinuousWithinAt.comp (f := Prod.fst) (g := fun t => S t x₀) (s := Ici 0 ×ˢ univ)
      (t := Ici 0) (h.continuousOn x₀ t₀ ht₀) continuousWithinAt_fst
      (fun q (hq : q ∈ Ici (0 : ℝ) ×ˢ (univ : Set X)) => hq.1)
  have h2 : Tendsto (fun q : ℝ × X => S q.1 q.2 - S q.1 x₀) (𝓝[Ici 0 ×ˢ univ] (t₀, x₀)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun q : ℝ × X => ‖q.2 - x₀‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [← map_sub]
      exact h.norm_apply_le hq.1 _
    · have hs : Tendsto (fun q : ℝ × X => q.2) (𝓝[Ici 0 ×ˢ univ] (t₀, x₀)) (𝓝 x₀) :=
        (continuous_snd.tendsto (t₀, x₀)).mono_left nhdsWithin_le_nhds
      simpa using (hs.sub_const x₀).norm
  have h3 := h1.tendsto.add h2
  rw [add_zero] at h3
  exact h3.congr fun q => by abel

end IsContractionSemigroup

end ContractionSemigroup

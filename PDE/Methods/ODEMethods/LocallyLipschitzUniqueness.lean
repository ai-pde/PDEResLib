import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniqueness for autonomous ODEs with a `C¹` (hence locally Lipschitz) field

For a `C¹` vector field `f : E → E` on a proper (e.g. finite-dimensional) space, solutions of
`x' = f(x)` are bounded on compact time intervals, so they live in a closed ball on which `f` is
Lipschitz; Mathlib's Grönwall-based uniqueness (`ODE_solution_unique_of_mem_Icc_right`,
`ODE_solution_unique_of_mem_Icc`) then applies.

* `LocallyLipschitzODE.exists_lipschitzOnWith_closedBall` — a `C¹` field is Lipschitz on every closed ball.
* `LocallyLipschitzODE.eqOn_Icc_of_contDiff` — **forward uniqueness** on `[a, b]`: two solutions (continuous on
  `[a, b]`, right-differentiable on `[a, b)`) with the same value at `a` agree on `[a, b]`.
* `LocallyLipschitzODE.eqOn_Icc_of_contDiff_two_sided` — uniqueness on `[a, b]` from a common value at an
  interior time.
* `LocallyLipschitzODE.eq_of_contDiff_forward` — two forward solutions on `[0, ∞)` with the same initial value
  agree on `[0, ∞)`.
* `LocallyLipschitzODE.eq_of_contDiff_global` — two global solutions agreeing at one time are equal.
-/

open Set Metric
open scoped NNReal

namespace LocallyLipschitzODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A `C¹` field is Lipschitz on every closed ball. -/
theorem exists_lipschitzOnWith_closedBall {f : E → E} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall 0 R) :=
  hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- The images of `[a, b]` under two continuous curves lie in a common closed ball. -/
theorem exists_forall_mem_closedBall_of_continuousOn {x y : ℝ → E} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b)) :
    ∃ R : ℝ, ∀ t ∈ Icc a b, x t ∈ closedBall 0 R ∧ y t ∈ closedBall 0 R := by
  obtain ⟨R₁, hR₁⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  obtain ⟨R₂, hR₂⟩ := (isBounded_iff_subset_closedBall (0 : E)).1
    (isCompact_Icc.image_of_continuousOn hy).isBounded
  refine ⟨max R₁ R₂, fun t ht => ⟨?_, ?_⟩⟩
  · exact closedBall_subset_closedBall (le_max_left _ _) (hR₁ ⟨t, ht, rfl⟩)
  · exact closedBall_subset_closedBall (le_max_right _ _) (hR₂ ⟨t, ht, rfl⟩)

/-- **Forward uniqueness on `[a, b]`** for a `C¹` field. -/
theorem eqOn_Icc_of_contDiff {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (f (y t)) (Ici t) t)
    (hxy : x a = y a) : EqOn x y (Icc a b) := by
  obtain ⟨R, hR⟩ := exists_forall_mem_closedBall_of_continuousOn hx hy
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf R
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) hx hx' (fun t ht => (hR t (Ico_subset_Icc_self ht)).1) hy hy'
    (fun t ht => (hR t (Ico_subset_Icc_self ht)).2) hxy

/-- **Two-sided uniqueness on `[a, b]`** for a `C¹` field, from a common value at an interior
time `t₀ ∈ (a, b)`. -/
theorem eqOn_Icc_of_contDiff_two_sided {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ioo a b, HasDerivAt x (f (x t)) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t)
    (hxy : x t₀ = y t₀) : EqOn x y (Icc a b) := by
  obtain ⟨R, hR⟩ := exists_forall_mem_closedBall_of_continuousOn hx hy
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf R
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) ht₀ hx hx' (fun t ht => (hR t (Ioo_subset_Icc_self ht)).1) hy hy'
    (fun t ht => (hR t (Ioo_subset_Icc_self ht)).2) hxy

/-- **Uniqueness of forward solutions on `[0, ∞)`** for a `C¹` field. -/
theorem eq_of_contDiff_forward {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) (hy : ∀ t, 0 ≤ t → HasDerivAt y (f (y t)) t)
    (hxy : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs => (hx s hs.1).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  exact eqOn_Icc_of_contDiff hf hxc (fun s hs => (hx s hs.1).hasDerivWithinAt) hyc
    (fun s hs => (hy s hs.1).hasDerivWithinAt) hxy ⟨ht, le_rfl⟩

/-- **Uniqueness of global solutions** for a `C¹` field: two solutions on `ℝ` agreeing at one
time agree everywhere. -/
theorem eq_of_contDiff_global {f : E → E} (hf : ContDiff ℝ 1 f) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t) {t₀ : ℝ}
    (hxy : x t₀ = y t₀) : x = y := by
  funext t
  have hxc : ContinuousOn x (Icc (min t₀ t - 1) (max t₀ t + 1)) :=
    fun s _ => (hx s).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc (min t₀ t - 1) (max t₀ t + 1)) :=
    fun s _ => (hy s).continuousAt.continuousWithinAt
  have ht₀ : t₀ ∈ Ioo (min t₀ t - 1) (max t₀ t + 1) :=
    ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  exact eqOn_Icc_of_contDiff_two_sided hf ht₀ hxc (fun s _ => hx s) hyc (fun s _ => hy s) hxy
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩

end LocallyLipschitzODE

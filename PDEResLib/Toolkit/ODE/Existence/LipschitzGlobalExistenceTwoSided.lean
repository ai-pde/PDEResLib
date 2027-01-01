import PDEResLib.Toolkit.ODE.Existence.LipschitzGlobalExistence

/-!
# Two-sided global existence for globally Lipschitz autonomous fields

Companion to `pde_latex/PDE/Methods/ODEMethods/LipschitzGlobalExistenceTwoSided.tex`.

`ODE.exists_forall_hasDerivAt_of_lipschitzWith`: for a globally Lipschitz field `f` on a Banach
space, the autonomous equation `x' = f x`, `x t₀ = x₀` has a solution on **all of `ℝ`**, with a
genuine (two-sided) derivative at every time.  It is obtained by gluing the forward solution on
`[t₀, ∞)` (`ODE.exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith`) with the time-reversed
forward solution of `y' = -f y` on `(-∞, t₀]`.
-/

open Set Filter Topology
open scoped NNReal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The negative of a Lipschitz field is Lipschitz with the same constant. -/
theorem lipschitzWith_neg_field {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (fun x ↦ -f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_neg_neg]
  exact hf.dist_le_mul x y

/-- **Global two-sided existence** for a globally Lipschitz autonomous field: `x' = f x`,
`x t₀ = x₀` has a solution defined and differentiable on all of `ℝ`. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith [CompleteSpace E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (x₀ : E) (t₀ : ℝ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t, HasDerivAt α (f (α t)) t := by
  obtain ⟨β, rfl, hβ⟩ := exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith hf x₀ t₀
  obtain ⟨γ, hγ, hγ'⟩ := exists_forall_hasDerivWithinAt_Ici_of_lipschitzWith
    (lipschitzWith_neg_field hf) (β t₀) (-t₀)
  exact exists_forall_hasDerivAt_of_Ici (F := fun _ ↦ f) hβ hγ' hγ

end ODE

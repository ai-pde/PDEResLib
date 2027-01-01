import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth gluing at `t = 0`

A function known only for `t ≥ 0` (e.g. a solution of a forward evolution equation, or a semigroup
orbit) that is `C^∞` on `[0, ∞)` is glued at `0` to a smooth function on `ℝ` with the same jets
(supplied, e.g., by Borel's lemma, `Toolkit/Calculus/Borel.lean`):

* `contDiff_indicator_of_flat`: if `f` is `C^∞` on `[0, ∞)` and flat at `0` (all one-sided
  derivatives vanish), then `1_{[0,∞)} f` is `C^∞` on `ℝ`;
* `contDiff_piecewise_of_jets`: if `F` is `C^∞` on `ℝ`, `f` is `C^∞` on `[0, ∞)`, and their jets
  agree at `0`, then `t ↦ (t ≥ 0 ? f t : F t)` is `C^∞`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Toolkit.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Flat functions extend by zero**: if `f` is `C^∞` on `[0, ∞)` with all one-sided derivatives
zero at `0`, then `1_{[0,∞)} f` is `C^∞` on `ℝ`. -/
theorem contDiff_indicator_of_flat {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (hflat : ∀ j, iteratedDerivWithin j f (Ici 0) 0 = 0) :
    ContDiff ℝ ∞ ((Ici (0 : ℝ)).indicator f) := by
  set D : ℕ → ℝ → E := fun j ↦ iteratedDerivWithin j f (Ici 0)
  set g : ℕ → ℝ → E := fun j ↦ (Ici (0 : ℝ)).indicator (D j)
  have hD (j t) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (D j) (D (j + 1) t) (Ici 0) t := by
    rw [show D (j + 1) t = derivWithin (D j) (Ici 0) t by simp only [D, iteratedDerivWithin_succ]]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top j)
      (uniqueDiffOn_Ici 0) t ht).hasDerivWithinAt
  have hg₁ (j t) (ht : t ∈ Ici (0 : ℝ)) : g j t = D j t := indicator_of_mem ht _
  have hg₀ (j t) (ht : t ∈ Iic (0 : ℝ)) : g j t = 0 := by
    rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
    · exact indicator_of_notMem (by simpa using h) _
    · rw [hg₁ j 0 self_mem_Ici]
      exact hflat j
  have hg (j t) : HasDerivAt (g j) (g (j + 1) t) t := by
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine .union ?_ ?_
    · by_cases ht : t ∈ Iic (0 : ℝ)
      · rw [hg₀ _ t ht]
        exact (hasDerivWithinAt_const t _ 0).congr (hg₀ j) (hg₀ j t ht)
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
          (.of_notMem_closure (by rwa [isClosed_Iic.closure_eq]))
    · by_cases ht : t ∈ Ici (0 : ℝ)
      · rw [hg₁ _ t ht]
        exact (hD j t ht).congr (hg₁ j) (hg₁ j t ht)
      · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
          (.of_notMem_closure (by rwa [isClosed_Ici.closure_eq]))
  have hm (m : ℕ) : ∀ j, ContDiff ℝ m (g j) := by
    induction m with
    | zero => exact fun j ↦ contDiff_zero.2 (continuous_iff_continuousAt.2 fun t ↦
        (hg j t).continuousAt)
    | succ m ih =>
      intro j
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv, funext fun t ↦ (hg j t).deriv]
      exact ⟨fun t ↦ (hg j t).differentiableAt, fun h ↦ absurd h (by simp), ih (j + 1)⟩
  simpa only [g, D, iteratedDerivWithin_zero] using contDiff_infty.2 fun m ↦ hm m 0

/-- **Gluing with matching jets**: `F` smooth on `ℝ`, `f` smooth on `[0, ∞)`, equal jets at `0`;
then the function equal to `f` on `[0, ∞)` and to `F` on `(−∞, 0)` is smooth. -/
theorem contDiff_piecewise_of_jets {f F : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (hF : ContDiff ℝ ∞ F)
    (hj : ∀ j, iteratedDerivWithin j f (Ici 0) 0 = iteratedDeriv j F 0) :
    ContDiff ℝ ∞ fun t ↦ if 0 ≤ t then f t else F t := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd : ContDiffOn ℝ ∞ (fun t ↦ f t - F t) (Ici 0) := hf.sub hF.contDiffOn
  have hflat : ∀ j, iteratedDerivWithin j (fun t ↦ f t - F t) (Ici 0) 0 = 0 := by
    intro j
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
    rw [show (fun t ↦ f t - F t) = f - F from rfl,
      iteratedDerivWithin_sub h0 hu (hf.contDiffWithinAt h0 |>.of_le
      (by exact_mod_cast le_top)) (hF.contDiffAt.contDiffWithinAt.of_le
      (by exact_mod_cast le_top)), hj,
      iteratedDerivWithin_eq_iteratedDeriv hu (hF.contDiffAt.of_le (by exact_mod_cast le_top)) h0,
      sub_self]
  have hI := contDiff_indicator_of_flat hd hflat
  have e : (fun t ↦ if 0 ≤ t then f t else F t) =
      fun t ↦ F t + (Ici (0 : ℝ)).indicator (fun t ↦ f t - F t) t := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, indicator_of_mem (mem_Ici.2 ht)]; abel
    · rw [ite_eq_right ht, indicator_of_notMem (by simpa using ht), add_zero]
  rw [e]
  exact hF.add hI

end Toolkit.Calculus

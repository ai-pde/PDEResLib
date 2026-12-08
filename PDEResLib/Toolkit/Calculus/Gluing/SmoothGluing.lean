import Mathlib.Analysis.Calculus.ContDiff.Deriv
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
  set D : ℕ → ℝ → E := fun j => iteratedDerivWithin j f (Ici 0)
  set g : ℕ → ℝ → E := fun j => (Ici (0 : ℝ)).indicator (D j)
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hD : ∀ j, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (D j) (D (j + 1) t) (Ici 0) t := by
    intro j t ht
    have hd := hf.differentiableOn_iteratedDerivWithin (m := j)
      (by exact_mod_cast (ENat.coe_lt_top j)) hu t ht
    have e : D (j + 1) t = derivWithin (D j) (Ici 0) t := by
      simp only [D, iteratedDerivWithin_succ]
    rw [e]
    exact hd.hasDerivWithinAt
  have hg : ∀ j t, HasDerivAt (g j) (g (j + 1) t) t := by
    intro j t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h0 : g (j + 1) t = 0 := indicator_of_notMem (by simpa using ht) _
      rw [h0]
      refine (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact indicator_of_notMem (by simpa using hs) _
    · have h0 : g (j + 1) 0 = 0 := by
        simp only [g, indicator_of_mem (mem_Ici.2 le_rfl), D]; exact hflat _
      rw [h0]
      have hr : HasDerivWithinAt (g j) 0 (Ici 0) 0 := by
        have := hD j 0 (mem_Ici.2 le_rfl)
        rw [show D (j + 1) 0 = 0 from hflat _] at this
        exact this.congr (fun s hs => indicator_of_mem hs _)
          (indicator_of_mem (mem_Ici.2 le_rfl) _)
      have hl : HasDerivWithinAt (g j) 0 (Iic 0) 0 := by
        have hc : HasDerivWithinAt (fun _ : ℝ => (0 : E)) 0 (Iic 0) 0 :=
          hasDerivWithinAt_const _ _ _
        refine hc.congr (fun s hs => ?_) ?_
        · rcases (mem_Iic.1 hs).lt_or_eq with hs' | rfl
          · exact indicator_of_notMem (by simpa using hs') _
          · simp only [g, indicator_of_mem (mem_Ici.2 le_rfl), D]; exact hflat _
        · simp only [g, indicator_of_mem (mem_Ici.2 le_rfl), D]; exact hflat _
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have h1 : g (j + 1) t = D (j + 1) t := indicator_of_mem (mem_Ici.2 ht.le) _
      rw [h1]
      have hd := (hD j t (mem_Ici.2 ht.le)).hasDerivAt (Ici_mem_nhds ht)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact indicator_of_mem (mem_Ici.2 (le_of_lt hs)) _
  have hderiv : ∀ j, deriv (g j) = g (j + 1) := fun j => funext fun t => (hg j t).deriv
  have hm : ∀ m : ℕ, ∀ j, ContDiff ℝ m (g j) := by
    intro m
    induction m with
    | zero => exact fun j => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
        (hg j t).continuousAt)
    | succ m ih =>
      intro j
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun t => (hg j t).differentiableAt, fun h => absurd h (by simp), ?_⟩
      rw [hderiv]
      exact ih (j + 1)
  have h0 : g 0 = (Ici (0 : ℝ)).indicator f := by
    simp only [g, D, iteratedDerivWithin_zero]
  rw [← h0]
  exact contDiff_infty.2 fun m => hm m 0

/-- **Gluing with matching jets**: `F` smooth on `ℝ`, `f` smooth on `[0, ∞)`, equal jets at `0`;
then the function equal to `f` on `[0, ∞)` and to `F` on `(−∞, 0)` is smooth. -/
theorem contDiff_piecewise_of_jets {f F : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    (hF : ContDiff ℝ ∞ F)
    (hj : ∀ j, iteratedDerivWithin j f (Ici 0) 0 = iteratedDeriv j F 0) :
    ContDiff ℝ ∞ fun t => if 0 ≤ t then f t else F t := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd : ContDiffOn ℝ ∞ (fun t => f t - F t) (Ici 0) := hf.sub hF.contDiffOn
  have hflat : ∀ j, iteratedDerivWithin j (fun t => f t - F t) (Ici 0) 0 = 0 := by
    intro j
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
    rw [show (fun t => f t - F t) = f - F from rfl,
      iteratedDerivWithin_sub h0 hu (hf.contDiffWithinAt h0 |>.of_le
      (by exact_mod_cast le_top)) (hF.contDiffAt.contDiffWithinAt.of_le
      (by exact_mod_cast le_top)), hj,
      iteratedDerivWithin_eq_iteratedDeriv hu (hF.contDiffAt.of_le (by exact_mod_cast le_top)) h0,
      sub_self]
  have hI := contDiff_indicator_of_flat hd hflat
  have e : (fun t => if 0 ≤ t then f t else F t) =
      fun t => F t + (Ici (0 : ℝ)).indicator (fun t => f t - F t) t := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [if_pos ht, indicator_of_mem (mem_Ici.2 ht)]; abel
    · rw [if_neg ht, indicator_of_notMem (by simpa using ht), add_zero]
  rw [e]
  exact hF.add hI

end Toolkit.Calculus

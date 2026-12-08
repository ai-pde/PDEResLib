import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coordinate partial derivatives in phase space

Phase space `Vel dx × Vel dv` (`Vel d = EuclideanSpace ℝ (Fin d)`), phase-space functions
`g : Vel dx → Vel dv → ℝ` (`PhaseFun dx dv`), multi-indices `α : Fin dx → ℕ`, `β : Fin dv → ℕ`.

* `pdX i`, `pdV i`: the partial derivatives `∂_{Xᵢ}`, `∂_{Vᵢ}` (of the slices `g(·, V)`, `g(X, ·)`);
  `pdXV α β = ∂^α_X ∂^β_V` (iterated, in the order of the index lists `lX α`, `lX β`).
* `dd u`, `ddL l`: directional derivatives of the joint function `jt g = (X, V) ↦ g X V` along
  `u ∈ Vel dx × Vel dv` and along a list of directions; `Sm g`: joint smoothness.
* For jointly smooth `g`: `pdXV α β g = ddL (lst α β) g` (`pdXV_eq`), so partial derivatives
  commute (`ddL_perm`), are linear (`pdXV_add`, `pdXV_smul`), and obey Leibniz rules for
  multiplication by `Vᵢ` (`pdXV_mulV`) and by functions of `X` (`ddL_mulX`, `ddL_mulX'`,
  `pdXV_mulX'`); `ddL l g X V = D^{|l|} g(X, V)(l)` (`ddL_eq`).
* Rescaling: `a^{|α|} b^{|β|} |∂^α_X ∂^β_V g(X₀, V₀)| ≤ ‖D^{|α|+|β|}[g(X₀ + a·, V₀ + b·)](0)‖`
  (`abs_scaled_pdXV_le`); scaling fields `a X·∇_X + b V·∇_V` (`sc`, `pdXV_sc`); time-dependent
  families (`SmT`, `dt`, `pdXV_dt`).

This is the dimension-generic form of the calculus of `KineticTheory/Implosion/Spaces` (BCGJVY,
arXiv 2602.05981, where `dx = dv = 3`); the `d = 3` specialization, with the explicit
`∂^α_X ∂^β_V = (∂_{X₀})^{α₀}(∂_{X₁})^{α₁}(∂_{X₂})^{α₂}(∂_{V₀})^{β₀}⋯`, is
`KineticTheory/Implosion/Spaces/Calculus.lean`.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace KineticTheory.PhaseSpace

variable {dx dv d : ℕ}

/-- Phase-space functions `g(X, V)`, `X ∈ ℝ^{dx}`, `V ∈ ℝ^{dv}`. -/
abbrev PhaseFun (dx dv : ℕ) := Vel dx → Vel dv → ℝ

/-! ### Multi-indices and coordinate partial derivatives -/

/-- `|α| = Σᵢ αᵢ`. -/
def mabs (α : Fin d → ℕ) : ℕ := ∑ i, α i

/-- `∂_{Xᵢ} g`. -/
def pdX (i : Fin dx) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  fun X V => fderiv ℝ (fun Y => g Y V) X (EuclideanSpace.single i 1)

/-- `∂_{Vᵢ} g`. -/
def pdV (i : Fin dv) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  fun X V => fderiv ℝ (g X) V (EuclideanSpace.single i 1)

/-- The index list `[0, …, 0, 1, …, 1, …]` of a multi-index (`αᵢ` copies of `i`). -/
def lX (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i => List.replicate (α i) i

/-- `∂^α_X ∂^β_V g`. -/
def pdXV (α : Fin dx → ℕ) (β : Fin dv → ℕ) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  (lX α).foldr pdX ((lX β).foldr pdV g)



/-- The joint function `(X, V) ↦ g X V`. -/
abbrev jt (g : PhaseFun dx dv) : Vel dx × Vel dv → ℝ := fun p => g p.1 p.2

/-- Joint smoothness. -/
def Sm (g : PhaseFun dx dv) : Prop := ContDiff ℝ ∞ (jt g)

/-- The directional derivative of `g` in phase space along `u`. -/
def dd (u : Vel dx × Vel dv) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  fun X V => fderiv ℝ (jt g) (X, V) u

/-- The direction `eᵢ` in `X`. -/
def eX (i : Fin dx) : Vel dx × Vel dv := (EuclideanSpace.single i 1, 0)

/-- The direction `eᵢ` in `V`. -/
def eV (i : Fin dv) : Vel dx × Vel dv := (0, EuclideanSpace.single i 1)

/-- If `g` is jointly smooth, then `dd u g` is jointly smooth. -/
theorem Sm.deriv {g : PhaseFun dx dv} (hg : Sm g) (u : Vel dx × Vel dv) : Sm (dd u g) := by
  have h : ContDiff ℝ ∞ (fun p => fderiv ℝ (jt g) p u) :=
    (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  exact h

/-- If `g` is jointly smooth, then `(dd u)^[n] g` is jointly smooth. -/
theorem Sm.iter {g : PhaseFun dx dv} (hg : Sm g) (u : Vel dx × Vel dv) (n : ℕ) :
    Sm ((dd u)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv u

/-- If `g` is jointly smooth, then `jt g` is differentiable. -/
theorem Sm.diff {g : PhaseFun dx dv} (hg : Sm g) : Differentiable ℝ (jt g) :=
  ContDiff.differentiable (f := jt g) hg (by simp)

/-- If `g` is jointly smooth, then the spatial partial derivative of `g` in direction `i` equals
`dd (eX i) g`. -/
theorem pdX_eq {g : PhaseFun dx dv} (hg : Sm g) (i : Fin dx) : pdX i g = dd (eX i) g := by
  funext X V
  have hin : HasFDerivAt (fun Y : Vel dx => (Y, V))
      ((ContinuousLinearMap.id ℝ (Vel dx)).prod (0 : Vel dx →L[ℝ] Vel dv)) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
  have h2 := ((hg.diff (X, V)).hasFDerivAt.comp X hin).fderiv
  have : (fun Y => g Y V) = jt g ∘ (fun Y => (Y, V)) := rfl
  simp only [pdX, dd, eX]
  rw [this, h2]
  simp

/-- If `g` is jointly smooth, then the velocity partial derivative of `g` in direction `i` equals
`dd (eV i) g`. -/
theorem pdV_eq {g : PhaseFun dx dv} (hg : Sm g) (i : Fin dv) : pdV i g = dd (eV i) g := by
  funext X V
  have hin : HasFDerivAt (fun W : Vel dv => (X, W))
      ((0 : Vel dv →L[ℝ] Vel dx).prod (ContinuousLinearMap.id ℝ (Vel dv))) V :=
    (hasFDerivAt_const X V).prodMk (hasFDerivAt_id V)
  have h2 := ((hg.diff (X, V)).hasFDerivAt.comp V hin).fderiv
  have : g X = jt g ∘ (fun W => (X, W)) := rfl
  simp only [pdV, dd, eV]
  rw [this, h2]
  simp

/-- If `∀ g, Sm g → T g = dd u g` and `g` is jointly smooth, then `T^[n] g` equals `(dd u)^[n] g`.
-/
theorem iter_eq {T : PhaseFun dx dv → PhaseFun dx dv} {u : Vel dx × Vel dv}
    (hT : ∀ g, Sm g → T g = dd u g) {g : PhaseFun dx dv} (hg : Sm g) (n : ℕ) :
    T^[n] g = (dd u)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT _ (hg.iter u n)]

/-- If `g` is jointly smooth, then `dd u (dd w g)` equals `dd w (dd u g)`. -/
theorem dd_comm {g : PhaseFun dx dv} (hg : Sm g) (u w : Vel dx × Vel dv) :
    dd u (dd w g) = dd w (dd u g) := by
  funext X V
  have key : ∀ a b : Vel dx × Vel dv, dd a (dd b g) X V =
      fderiv ℝ (fderiv ℝ (jt g)) (X, V) a b := by
    intro a b
    have hD : Differentiable ℝ (fderiv ℝ (jt g)) :=
      (hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
    have h1 : jt (dd b g) = fun p => fderiv ℝ (jt g) p b := rfl
    simp only [dd]
    rw [h1, fderiv_clm_apply (hD _) (differentiableAt_const b)]
    simp
  rw [key, key]
  have hc : ContDiffAt ℝ ∞ (jt g) (X, V) := ContDiff.contDiffAt (f := jt g) hg
  exact ContDiffAt.isSymmSndFDerivAt hc (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _

/-- If `g` is jointly smooth, then `dd u ((dd w)^[n] g)` equals `(dd w)^[n] (dd u g)`. -/
theorem dd_iter_comm {g : PhaseFun dx dv} (hg : Sm g) (u w : Vel dx × Vel dv) (n : ℕ) :
    dd u ((dd w)^[n] g) = (dd w)^[n] (dd u g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dd_comm (hg.iter w n), ih]

/-- Iterated directional derivatives along a list of directions. -/
def ddL (l : List (Vel dx × Vel dv)) (g : PhaseFun dx dv) : PhaseFun dx dv := l.foldr dd g

/-- `ddL (u :: l) g` equals `dd u (ddL l g)`. -/
theorem ddL_cons (u : Vel dx × Vel dv) (l : List (Vel dx × Vel dv)) (g : PhaseFun dx dv) :
    ddL (u :: l) g = dd u (ddL l g) := rfl

/-- `ddL (l₁ ++ l₂) g` equals `ddL l₁ (ddL l₂ g)`. -/
theorem ddL_append (l₁ l₂ : List (Vel dx × Vel dv)) (g : PhaseFun dx dv) :
    ddL (l₁ ++ l₂) g = ddL l₁ (ddL l₂ g) := by
  simp [ddL, List.foldr_append]

/-- `ddL (List.replicate n u) g` equals `(dd u)^[n] g`. -/
theorem ddL_replicate (n : ℕ) (u : Vel dx × Vel dv) (g : PhaseFun dx dv) :
    ddL (List.replicate n u) g = (dd u)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ddL_cons, ih, Function.iterate_succ_apply']

/-- If `g` is jointly smooth, then `ddL l g` is jointly smooth. -/
theorem Sm.ddLs {g : PhaseFun dx dv} (hg : Sm g) (l : List (Vel dx × Vel dv)) : Sm (ddL l g) := by
  induction l with
  | nil => exact hg
  | cons u l ih => rw [ddL_cons]; exact ih.deriv u

/-- If `g` is jointly smooth, then `ddL l g` equals `ddL l' g`. -/
theorem ddL_perm {g : PhaseFun dx dv} (hg : Sm g) {l l' : List (Vel dx × Vel dv)} (h : l.Perm l') :
    ddL l g = ddL l' g := by
  induction h with
  | nil => rfl
  | cons u _ ih => rw [ddL_cons, ddL_cons, ih]
  | swap u w l => rw [ddL_cons, ddL_cons, ddL_cons, ddL_cons, dd_comm (hg.ddLs l)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Index lists of multi-indices -/

/-- `cnt t j` is the number of `j` in `t`. -/
def cnt (t : List (Fin d)) : Fin d → ℕ := fun j => t.count j

/-- `cnt ([] : List (Fin d))` vanishes. -/
theorem cnt_nil : cnt ([] : List (Fin d)) = 0 := by funext j; simp [cnt]

/-- `cnt (i :: t)` equals `cnt t + Pi.single i 1`. -/
theorem cnt_cons (i : Fin d) (t : List (Fin d)) : cnt (i :: t) = cnt t + Pi.single i 1 := by
  funext j
  simp only [cnt, Pi.add_apply, Pi.single_apply]
  rw [List.count_cons]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `(lX α).count j` equals `α j`. -/
theorem count_lX (α : Fin d → ℕ) (j : Fin d) : (lX α).count j = α j := by
  classical
  simp only [lX, List.count_flatMap]
  rw [← Fin.sum_univ_def]
  simp [List.count_replicate]

/-- `cnt (lX α)` equals `α`. -/
theorem cnt_lX (α : Fin d → ℕ) : cnt (lX α) = α := funext fun j => count_lX α j

/-- `lX (0 : Fin d → ℕ)` equals `[]`. -/
theorem lX_zero : lX (0 : Fin d → ℕ) = [] := by simp [lX]

/-- A derivative word can be permuted into the canonical word determined by its coordinate
multiplicities. -/
theorem perm_lX_cnt (t : List (Fin d)) : t.Perm (lX (cnt t)) := by
  classical
  refine List.perm_iff_count.2 fun j => ?_
  rw [count_lX]; rfl

/-- Adding one occurrence of coordinate `i` to a multi-index prepends that direction to its
derivative word up to permutation. -/
theorem lX_perm_add_single (α : Fin d → ℕ) (i : Fin d) :
    (lX (α + Pi.single i 1)).Perm (i :: lX α) := by
  classical
  refine List.perm_iff_count.2 fun j => ?_
  rw [count_lX, List.count_cons, count_lX]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Grouping the occurrences of a coordinate at the front of the word leaves the updated
multi-index for the other coordinates. -/
theorem lX_perm_update (β : Fin d → ℕ) (i : Fin d) :
    (lX β).Perm (List.replicate (β i) i ++ lX (Function.update β i 0)) := by
  classical
  refine List.perm_iff_count.2 fun j => ?_
  rw [count_lX, List.count_append, count_lX, List.count_replicate]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The list of directions of `∂^α_X ∂^β_V`. -/
def lst (α : Fin dx → ℕ) (β : Fin dv → ℕ) : List (Vel dx × Vel dv) :=
  (lX α).map eX ++ (lX β).map eV

/-- `lst α β` equals `(lX α).map eX ++ (lX β).map eV`. -/
theorem lst_eq (α : Fin dx → ℕ) (β : Fin dv → ℕ) : lst α β = (lX α).map eX ++ (lX β).map eV :=
  rfl

/-- If `g` is jointly smooth, then `l.foldr pdX g` equals `ddL (l.map eX) g`. -/
theorem foldr_pdX {g : PhaseFun dx dv} (hg : Sm g) (l : List (Fin dx)) :
    l.foldr pdX g = ddL (l.map eX) g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, List.map_cons, ddL_cons, pdX_eq (hg.ddLs _)]

/-- If `g` is jointly smooth, then `l.foldr pdV g` equals `ddL (l.map eV) g`. -/
theorem foldr_pdV {g : PhaseFun dx dv} (hg : Sm g) (l : List (Fin dv)) :
    l.foldr pdV g = ddL (l.map eV) g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, List.map_cons, ddL_cons, pdV_eq (hg.ddLs _)]

/-- If `g` is jointly smooth, then `pdXV α β g` equals `ddL (lst α β) g`. -/
theorem pdXV_eq {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β g = ddL (lst α β) g := by
  rw [pdXV, foldr_pdV hg, foldr_pdX (hg.ddLs _), lst, ddL_append]

/-- `pdXV 0 0 g` equals `g`. -/
theorem pdXV_zero (g : PhaseFun dx dv) : pdXV 0 0 g = g := by simp [pdXV, lX_zero]

/-- Increasing a spatial derivative count by one prepends the corresponding spatial direction up
to permutation. -/
theorem lst_perm_X (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dx) :
    (lst (α + Pi.single i 1) β).Perm (eX i :: lst α β) :=
  ((lX_perm_add_single α i).map eX).append_right _

/-- All occurrences of a given velocity direction can be moved to the front of the phase
derivative word. -/
theorem lst_perm_V (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dv) :
    (lst α β).Perm (List.replicate (β i) (eV i) ++ lst α (Function.update β i 0)) := by
  have h := ((lX_perm_update β i).map eV).append_left ((lX α).map eX)
  rw [List.map_append, List.map_replicate] at h
  refine h.trans ?_
  rw [lst, ← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- After removing one velocity derivative, the remaining copies of that direction can be moved to
the front of the derivative word. -/
theorem lst_perm_V' (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dv) :
    (lst α (β - Pi.single i 1)).Perm
      (List.replicate (β i - 1) (eV i) ++ lst α (Function.update β i 0)) := by
  have e : Function.update (β - Pi.single i 1) i 0 = Function.update β i 0 := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  have h := lst_perm_V α (β - Pi.single i 1) i
  rwa [e, Pi.sub_apply, Pi.single_eq_same] at h

/-- Increasing a velocity derivative count by one prepends that velocity direction up to
permutation. -/
theorem lst_perm_V2 (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dv) :
    (lst α (β + Pi.single i 1)).Perm (eV i :: lst α β) := by
  have h := ((lX_perm_add_single β i).map eV).append_left ((lX α).map eX)
  exact h.trans List.perm_middle

/-- If `u ∈ lst α (Function.update β i 0)`, then `u.2 i` vanishes. -/
theorem mem_lst_update {α : Fin dx → ℕ} {β : Fin dv → ℕ} {i : Fin dv} {u : Vel dx × Vel dv}
    (hu : u ∈ lst α (Function.update β i 0)) : u.2 i = 0 := by
  classical
  simp only [lst, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [eX]
  · have hc : 0 < (lX (Function.update β i 0)).count j := List.count_pos_iff.2 hj
    rw [count_lX] at hc
    have hji : j ≠ i := by rintro rfl; simp at hc
    simp [eV, Ne.symm hji]

/-- `dd (eᵢ in X)` after `∂^α_X ∂^β_V`. -/
theorem dd_eX_pdXV {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dx) :
    dd (eX i) (pdXV α β g) = pdXV (α + Pi.single i 1) β g := by
  rw [pdXV_eq hg, pdXV_eq hg, ← ddL_cons, ddL_perm hg (lst_perm_X α β i)]

/-- If `g` is jointly smooth, then `pdXV α β (dd u g)` equals `dd u (pdXV α β g)`. -/
theorem pdXV_dd {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (β : Fin dv → ℕ)
    (u : Vel dx × Vel dv) : pdXV α β (dd u g) = dd u (pdXV α β g) := by
  rw [pdXV_eq (hg.deriv u), pdXV_eq hg, ← ddL_cons,
    show ddL (lst α β) (dd u g) = ddL (lst α β ++ [u]) g by rw [ddL_append]; rfl,
    ddL_perm hg (List.perm_append_singleton _ _)]

/-- `jt` preserves addition. -/
theorem jt_add (f g : PhaseFun dx dv) : jt (f + g) = jt f + jt g := rfl

/-- `jt` preserves scalar multiplication. -/
theorem jt_smul (c : ℝ) (f : PhaseFun dx dv) : jt (c • f) = c • jt f := rfl

/-- If `f` is jointly smooth and `g` is jointly smooth, then `f + g` is jointly smooth. -/
theorem Sm.add {f g : PhaseFun dx dv} (hf : Sm f) (hg : Sm g) : Sm (f + g) := by
  unfold Sm; rw [jt_add]; exact ContDiff.add hf hg

/-- If `f` is jointly smooth, then `c • f` is jointly smooth. -/
theorem Sm.smul {f : PhaseFun dx dv} (hf : Sm f) (c : ℝ) : Sm (c • f) := by
  unfold Sm; rw [jt_smul]; exact ContDiff.const_smul c hf

/-- If `f` is jointly smooth and `g` is jointly smooth, then `dd u` preserves addition. -/
theorem dd_add {f g : PhaseFun dx dv} (hf : Sm f) (hg : Sm g) (u : Vel dx × Vel dv) :
    dd u (f + g) = dd u f + dd u g := by
  funext X V
  simp only [dd, jt_add, Pi.add_apply]
  rw [fderiv_add (hf.diff _) (hg.diff _)]
  rfl

/-- If `f` is jointly smooth, then `dd u` preserves scalar multiplication. -/
theorem dd_smul {f : PhaseFun dx dv} (hf : Sm f) (c : ℝ) (u : Vel dx × Vel dv) :
    dd u (c • f) = c • dd u f := by
  funext X V
  simp only [dd, jt_smul, Pi.smul_apply]
  rw [fderiv_const_smul (hf.diff _)]
  rfl

/-- If `f` is jointly smooth and `g` is jointly smooth, then `ddL l` preserves addition. -/
theorem ddL_add {f g : PhaseFun dx dv} (hf : Sm f) (hg : Sm g) (l : List (Vel dx × Vel dv)) :
    ddL l (f + g) = ddL l f + ddL l g := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [ddL_cons, ddL_cons, ddL_cons, ih, dd_add (hf.ddLs l) (hg.ddLs l)]

/-- If `f` is jointly smooth, then `ddL l` preserves scalar multiplication. -/
theorem ddL_smul {f : PhaseFun dx dv} (hf : Sm f) (c : ℝ) (l : List (Vel dx × Vel dv)) :
    ddL l (c • f) = c • ddL l f := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [ddL_cons, ddL_cons, ih, dd_smul (hf.ddLs l)]

/-- If `f` is jointly smooth and `g` is jointly smooth, then `pdXV α β` preserves addition. -/
theorem pdXV_add {f g : PhaseFun dx dv} (hf : Sm f) (hg : Sm g)
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) : pdXV α β (f + g) = pdXV α β f + pdXV α β g := by
  rw [pdXV_eq (hf.add hg), pdXV_eq hf, pdXV_eq hg, ddL_add hf hg]

/-- If `f` is jointly smooth, then `pdXV α β` preserves scalar multiplication. -/
theorem pdXV_smul {f : PhaseFun dx dv} (hf : Sm f) (c : ℝ) (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β (c • f) = c • pdXV α β f := by
  rw [pdXV_eq (hf.smul c), pdXV_eq hf, ddL_smul hf]

/-- Multiplication by `Vᵢ`. -/
def mulV (i : Fin dv) (h : PhaseFun dx dv) : PhaseFun dx dv := fun X V => V i * h X V

/-- `(fun p : Vel dx × Vel dv => p.2 i)` is smooth. -/
theorem contDiff_coordV (i : Fin dv) : ContDiff ℝ ∞ (fun p : Vel dx × Vel dv => p.2 i) :=
  ((EuclideanSpace.proj i : Vel dv →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel dx) (Vel dv))).contDiff

/-- If `h` is jointly smooth, then `mulV i h` is jointly smooth. -/
theorem Sm.mulV {h : PhaseFun dx dv} (hh : Sm h) (i : Fin dv) : Sm (mulV i h) :=
  (contDiff_coordV i).mul hh

/-- If `h` is jointly smooth, then `dd u (mulV i h)` equals `mulV i (dd u h) + u.2 i • h`. -/
theorem dd_mulV {h : PhaseFun dx dv} (hh : Sm h) (i : Fin dv) (u : Vel dx × Vel dv) :
    dd u (mulV i h) = mulV i (dd u h) + u.2 i • h := by
  funext X V
  set L : Vel dx × Vel dv →L[ℝ] ℝ := (EuclideanSpace.proj i : Vel dv →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (Vel dx) (Vel dv))
  have hL : ∀ p : Vel dx × Vel dv, L p = p.2 i := fun p => rfl
  have hj : jt (mulV i h) = fun p => L p * jt h p := rfl
  simp only [dd, hj]
  rw [fderiv_fun_mul L.differentiableAt (hh.diff _)]
  simp [hL, mulV, L.fderiv]
  rw [mul_comm (jt h (X, V))]
  rfl

/-- If `h` is jointly smooth and `∀ u ∈ l, u.2 i = 0`, then `ddL l (mulV i h)` equals `mulV i (ddL
l h)`. -/
theorem ddL_mulV {h : PhaseFun dx dv} (hh : Sm h) (i : Fin dv) (l : List (Vel dx × Vel dv))
    (hl : ∀ u ∈ l, u.2 i = 0) : ddL l (mulV i h) = mulV i (ddL l h) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [ddL_cons, ddL_cons, ih (fun w hw => hl w (List.mem_cons_of_mem u hw)),
      dd_mulV (hh.ddLs l), hl u List.mem_cons_self, zero_smul, add_zero]

/-- If `h` is jointly smooth, then `(dd u)^[n] (mulV i h)` equals `mulV i ((dd u)^[n] h) + ((n :
ℝ) * u.2 i) • (dd u)^[n - 1] h`. -/
theorem iter_mulV {h : PhaseFun dx dv} (hh : Sm h) (i : Fin dv) (u : Vel dx × Vel dv) (n : ℕ) :
    (dd u)^[n] (mulV i h) = mulV i ((dd u)^[n] h) + ((n : ℝ) * u.2 i) • (dd u)^[n - 1] h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      dd_add ((hh.iter u n).mulV i) ((hh.iter u (n - 1)).smul _),
      dd_mulV (hh.iter u n), dd_smul (hh.iter u (n - 1)), Function.iterate_succ_apply']
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, ← Function.iterate_succ_apply' (dd u)]
      funext X V
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

/-- Leibniz for multiplication by `Vᵢ`: `∂^α∂^β(Vᵢ h) = Vᵢ ∂^α∂^β h + βᵢ ∂^α∂^{β−eᵢ} h`. -/
theorem pdXV_mulV {h : PhaseFun dx dv} (hh : Sm h) (i : Fin dv)
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β (mulV i h) = mulV i (pdXV α β h) + (β i : ℝ) • pdXV α (β - Pi.single i 1) h := by
  rw [pdXV_eq (hh.mulV i), pdXV_eq hh, pdXV_eq hh, ddL_perm (hh.mulV i) (lst_perm_V α β i),
    ddL_perm hh (lst_perm_V α β i), ddL_perm hh (lst_perm_V' α β i), ddL_append, ddL_append,
    ddL_append, ddL_mulV hh i _ (fun u hu => mem_lst_update hu), ddL_replicate, ddL_replicate,
    ddL_replicate, iter_mulV (hh.ddLs _)]
  simp [eV]


/-- `mabs (α + Pi.single i 1)` equals `mabs α + 1`. -/
theorem abs_add_single (α : Fin d → ℕ) (i : Fin d) : mabs (α + Pi.single i 1) = mabs α + 1 := by
  simp [mabs, Finset.sum_add_distrib]

/-- If `1 ≤ β i`, then `mabs (β - Pi.single i 1) + 1` equals `mabs β`. -/
theorem abs_sub_single {β : Fin d → ℕ} {i : Fin d} (h : 1 ≤ β i) :
    mabs (β - Pi.single i 1) + 1 = mabs β := by
  have e : β = (β - Pi.single i 1) + Pi.single i 1 := by
    funext j; by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  conv_rhs => rw [e]
  rw [abs_add_single]

/-- `∂^α∂^β` after `∂_{Xᵢ}`. -/
theorem pdXV_pdX {f : PhaseFun dx dv} (hf : Sm f) (α : Fin dx → ℕ) (β : Fin dv → ℕ) (i : Fin dx) :
    pdXV α β (pdX i f) = pdXV (α + Pi.single i 1) β f := by
  rw [pdX_eq hf, pdXV_dd hf, dd_eX_pdXV hf]

/-- Multiplication by a function of `X`. -/
def mulX (w : Vel dx → ℝ) (h : PhaseFun dx dv) : PhaseFun dx dv := fun X V => w X * h X V

/-- The directional derivative `∂_v w` of a function of `X`. -/
def dX (v : Vel dx) (w : Vel dx → ℝ) : Vel dx → ℝ := fun X => fderiv ℝ w X v

/-- `∂_{X_{i₁}} ⋯ ∂_{X_{i_k}} w` for the index list `[i₁, …, i_k]`. -/
def dXL (s : List (Fin dx)) (w : Vel dx → ℝ) : Vel dx → ℝ :=
  s.foldr (fun i w => dX (EuclideanSpace.single i 1) w) w

/-- If `w` is smooth, then `dX v w` is smooth. -/
theorem contDiff_dX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (v : Vel dx) :
    ContDiff ℝ ∞ (dX v w) :=
  (hw.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- If `w` is smooth, then `dXL s w` is smooth. -/
theorem contDiff_dXL {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (s : List (Fin dx)) :
    ContDiff ℝ ∞ (dXL s w) := by
  induction s with
  | nil => exact hw
  | cons i s ih => exact contDiff_dX ih _

/-- If `w` is smooth and `h` is jointly smooth, then `mulX w h` is jointly smooth. -/
theorem Sm.mulX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h) :
    Sm (mulX w h) :=
  (hw.comp contDiff_fst).mul hh

/-- If `w` is smooth and `h` is jointly smooth, then `dd u (mulX w h)` equals `mulX (dX u.1 w) h +
mulX w (dd u h)`. -/
theorem dd_mulX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h)
    (u : Vel dx × Vel dv) : dd u (mulX w h) = mulX (dX u.1 w) h + mulX w (dd u h) := by
  funext X V
  have hj : jt (mulX w h) = fun p => (w ∘ Prod.fst) p * jt h p := rfl
  have hwd : DifferentiableAt ℝ (w ∘ Prod.fst) (X, V) :=
    ((hw.differentiable (by simp)) X).comp (X, V) differentiableAt_fst
  simp only [dd, hj]
  rw [fderiv_fun_mul hwd (hh.diff _), fderiv_comp (X, V) ((hw.differentiable (by simp)) X)
    differentiableAt_fst, fderiv_fst]
  simp [mulX, dX, dd]
  ring

/-- `mulX w` preserves addition. -/
theorem mulX_add (w : Vel dx → ℝ) (g h : PhaseFun dx dv) :
    mulX w (g + h) = mulX w g + mulX w h := by
  funext X V; simp [mulX, mul_add]

/-- If `∀ g ∈ L, Sm g`, then `L.sum` is jointly smooth. -/
theorem Sm.list_sum {L : List (PhaseFun dx dv)} (hL : ∀ g ∈ L, Sm g) : Sm L.sum := by
  induction L with
  | nil => exact contDiff_const
  | cons g L ih =>
    rw [List.sum_cons]
    exact (hL g List.mem_cons_self).add (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))

/-- If `∀ g ∈ L, Sm g`, then `dd u L.sum` equals `(L.map (dd u)).sum`. -/
theorem dd_list_sum {L : List (PhaseFun dx dv)} (hL : ∀ g ∈ L, Sm g) (u : Vel dx × Vel dv) :
    dd u L.sum = (L.map (dd u)).sum := by
  induction L with
  | nil =>
    funext X V
    show fderiv ℝ (fun _ => (0 : ℝ)) (X, V) u = 0
    simp
  | cons g L ih =>
    have hL' : ∀ g ∈ L, Sm g := fun g hg => hL g (List.mem_cons_of_mem _ hg)
    rw [List.sum_cons, dd_add (hL g List.mem_cons_self) (Sm.list_sum hL'), ih hL']
    simp

/-- Nonempty-left splittings `(s, t)` of an index list (as two sublists). -/
def partsNE {ι : Type*} : List ι → List (List ι × List ι)
  | [] => []
  | i :: l => (partsNE l).map (fun p => (i :: p.1, p.2)) ++
      (partsNE l).map (fun p => (p.1, i :: p.2)) ++ [([i], l)]

/-- **Leibniz rule** for `∂^α_X (w h)`, `w = w(X)`. -/
theorem ddL_mulX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h)
    (l : List (Fin dx)) :
    ddL (l.map eX) (mulX w h) = mulX w (ddL (l.map eX) h) +
      ((partsNE l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)).sum := by
  induction l with
  | nil => simp [ddL, partsNE]
  | cons i l ih =>
    have hS : ∀ g ∈ ((partsNE l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)), Sm g := by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
      exact (hh.ddLs _).mulX (contDiff_dXL hw _)
    have hS1 : Sm (mulX w (ddL (l.map eX) h)) := (hh.ddLs _).mulX hw
    have hS2 : Sm ((partsNE l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)).sum :=
      Sm.list_sum hS
    rw [List.map_cons, ddL_cons, ih, dd_add hS1 hS2, dd_mulX hw (hh.ddLs _), dd_list_sum hS,
      List.map_map]
    have e : ∀ p : List (Fin dx) × List (Fin dx), (dd (eX i) ∘ fun p =>
        mulX (dXL p.1 w) (ddL (p.2.map eX) h)) p =
        mulX (dXL (i :: p.1) w) (ddL (p.2.map eX) h) +
          mulX (dXL p.1 w) (ddL ((i :: p.2).map eX) h) := by
      intro p
      simp only [Function.comp_apply]
      rw [dd_mulX (contDiff_dXL hw _) (hh.ddLs _)]
      rfl
    have e3 : ((partsNE l).map (dd (eX i) ∘ fun p =>
        mulX (dXL p.1 w) (ddL (p.2.map eX) h))).sum =
        ((partsNE l).map fun p => mulX (dXL (i :: p.1) w) (ddL (p.2.map eX) h)).sum +
        ((partsNE l).map fun p => mulX (dXL p.1 w) (ddL ((i :: p.2).map eX) h)).sum := by
      rw [← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun p _ => e p
    rw [e3]
    simp only [partsNE, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
    have e2 : mulX (dX (eX (dv := dv) i).1 w) (ddL (List.map eX l) h) =
        mulX (dXL [i] w) (ddL (List.map eX l) h) := rfl
    rw [e2, ddL_cons]
    abel

/-- For every `p ∈ partsNE l`, `p.1` differs from `[]` and `cnt p.1 + cnt p.2` equals `cnt l` and
`p.1.length` is bounded above by `l.length`. -/
theorem partsNE_spec (l : List (Fin d)) : ∀ p ∈ partsNE l,
    p.1 ≠ [] ∧ cnt p.1 + cnt p.2 = cnt l ∧ p.1.length ≤ l.length := by
  induction l with
  | nil => simp [partsNE]
  | cons i l ih =>
    intro p hp
    simp only [partsNE, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
    · obtain ⟨h1, h2, h3⟩ := ih q hq
      refine ⟨by simp, ?_, by simp; omega⟩
      rw [cnt_cons, cnt_cons, ← h2]; abel
    · obtain ⟨h1, h2, h3⟩ := ih q hq
      refine ⟨h1, ?_, by simp; omega⟩
      rw [cnt_cons, cnt_cons, ← h2]; abel
    · refine ⟨by simp, ?_, by simp⟩
      rw [cnt_cons, cnt_cons, cnt_nil]; abel

/-- If `cnt t = 0`, then `t` equals `[]`. -/
theorem cnt_eq_zero {t : List (Fin d)} (h : cnt t = 0) : t = [] := by
  rcases t with _ | ⟨i, t⟩
  · rfl
  · have := congrFun h i; simp [cnt] at this

/-- `dXL s w X = Dᵏ w(X)(e_{i₁}, …, e_{i_k})`. -/
theorem dXL_eq {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (s : List (Fin dx)) (X : Vel dx) :
    dXL s w X = iteratedFDeriv ℝ s.length w X
      (fun k => EuclideanSpace.single (s.get k) (1 : ℝ)) := by
  induction s generalizing X with
  | nil => simp [dXL]
  | cons i s ih =>
    have hfun : dXL s w = fun Y => iteratedFDeriv ℝ s.length w Y
        (fun k => EuclideanSpace.single (s.get k) (1 : ℝ)) := funext ih
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ s.length w) X :=
      (hw.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) X
    show fderiv ℝ (dXL s w) X (EuclideanSpace.single i 1) = _
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hD]
    simp only [List.length_cons, iteratedFDeriv_succ_apply_left]
    rfl

/-- If `w` is smooth, then the absolute value of `dXL s w X` is bounded above by the norm of
`iteratedFDeriv ℝ s.length w X`. -/
theorem abs_dXL_le {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (s : List (Fin dx)) (X : Vel dx) :
    |dXL s w X| ≤ ‖iteratedFDeriv ℝ s.length w X‖ := by
  rw [dXL_eq hw, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ s.length w X).le_opNorm _).trans ?_
  simp

/-- If `f` is jointly smooth, then `ddL (t.map eX) (pdXV α β f)` equals `pdXV (α + cnt t) β f`. -/
theorem ddL_eX_pdXV {f : PhaseFun dx dv} (hf : Sm f) (t : List (Fin dx))
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) : ddL (t.map eX) (pdXV α β f) = pdXV (α + cnt t) β f := by
  induction t with
  | nil => rw [cnt_nil, add_zero]; rfl
  | cons i t ih =>
    rw [List.map_cons, ddL_cons, ih, dd_eX_pdXV hf, cnt_cons, add_assoc]

/-- If `f` is jointly smooth, then `ddL (t.map eV) (pdXV α β f)` equals `pdXV α (β + cnt t) f`. -/
theorem ddL_eV_pdXV {f : PhaseFun dx dv} (hf : Sm f) (t : List (Fin dv))
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) : ddL (t.map eV) (pdXV α β f) = pdXV α (β + cnt t) f := by
  induction t with
  | nil => rw [cnt_nil, add_zero]; rfl
  | cons i t ih =>
    rw [List.map_cons, ddL_cons, ih, cnt_cons, ← add_assoc, pdXV_eq hf, pdXV_eq hf,
      ← ddL_cons, ddL_perm hf (lst_perm_V2 α (β + cnt t) i)]

/-- If `w` is smooth and `h` is jointly smooth, then `ddL (t.map eV) (mulX w h)` equals `mulX w
(ddL (t.map eV) h)`. -/
theorem ddL_eV_mulX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h)
    (t : List (Fin dv)) : ddL (t.map eV) (mulX w h) = mulX w (ddL (t.map eV) h) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons, ddL_cons, ih, dd_mulX hw (hh.ddLs _)]
    funext X V
    simp [mulX, dX, eV, ddL_cons]

/-- `mabs` preserves addition. -/
theorem miabs_add (α β : Fin d → ℕ) : mabs (α + β) = mabs α + mabs β := by
  simp [mabs, Finset.sum_add_distrib]

/-- `mabs (cnt t)` equals `t.length`. -/
theorem miabs_cnt (t : List (Fin d)) : mabs (cnt t) = t.length := by
  induction t with
  | nil => simp [cnt_nil, mabs]
  | cons i t ih => rw [cnt_cons, abs_add_single, ih, List.length_cons]

/-- `(lX α).length` equals `mabs α`. -/
theorem length_lX (α : Fin d → ℕ) : (lX α).length = mabs α := by
  rw [← miabs_cnt, cnt_lX]

/-- If `p ∈ s`, then the absolute value of `F p` is bounded above by `∑ q ∈ s, if P q then |F q|
else 0`. -/
theorem abs_le_sum_ite {ι : Type*} {s : Finset ι} {P : ι → Prop} [DecidablePred P]
    {F : ι → ℝ} {p : ι} (hp : p ∈ s) (hP : P p) :
    |F p| ≤ ∑ q ∈ s, if P q then |F q| else 0 := by
  have h := Finset.single_le_sum (f := fun q => if P q then |F q| else 0)
    (fun q _ => by positivity) hp
  simpa [hP] using h

/-- If `∀ g ∈ L, |c * g X V| ≤ M`, then the absolute value of `c * L.sum X V` is bounded above by
`L.length * M`. -/
theorem abs_mul_list_sum_le {L : List (PhaseFun dx dv)} {c M : ℝ} {X : Vel dx} {V : Vel dv}
    (h : ∀ g ∈ L, |c * g X V| ≤ M) : |c * L.sum X V| ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have h1 := h g List.mem_cons_self
    have h2 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    rw [List.sum_cons, Pi.add_apply, Pi.add_apply, mul_add, List.length_cons]
    push_cast
    linarith [abs_add_le (c * g X V) (c * L.sum X V)]

/-- `∂_{u₁} ⋯ ∂_{u_k} g = Dᵏ g (u₁, …, u_k)`. -/
theorem ddL_eq {g : PhaseFun dx dv} (hg : Sm g) (l : List (Vel dx × Vel dv)) (X : Vel dx)
    (V : Vel dv) :
    ddL l g X V = iteratedFDeriv ℝ l.length (jt g) (X, V) (fun k => l.get k) := by
  induction l generalizing X V with
  | nil => simp [ddL]
  | cons u l ih =>
    have hfun : jt (ddL l g) = fun p => iteratedFDeriv ℝ l.length (jt g) p
        (fun k => l.get k) := funext fun p => ih p.1 p.2
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length (jt g)) (X, V) :=
      (ContDiff.differentiable_iteratedFDeriv (f := jt g) (n := ∞)
        (by exact_mod_cast WithTop.coe_lt_top _) hg) (X, V)
    show fderiv ℝ (jt (ddL l g)) (X, V) u = _
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hD]
    simp only [List.length_cons, iteratedFDeriv_succ_apply_left]
    rfl

/-- If `g` is jointly smooth and `∀ u ∈ l, ‖u‖ ≤ 1`, then the absolute value of `ddL l g X V` is
bounded above by the norm of `iteratedFDeriv ℝ l.length (jt g) (X, V)`. -/
theorem abs_ddL_le {g : PhaseFun dx dv} (hg : Sm g) {l : List (Vel dx × Vel dv)}
    (hl : ∀ u ∈ l, ‖u‖ ≤ 1) (X : Vel dx) (V : Vel dv) :
    |ddL l g X V| ≤ ‖iteratedFDeriv ℝ l.length (jt g) (X, V)‖ := by
  rw [ddL_eq hg, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ l.length (jt g) (X, V)).le_opNorm _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun k _ => hl _ (List.get_mem _ _))

/-- The affine rescaling `g(X₀ + a Y, V₀ + b W)`. -/
def resc (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  fun Y W => g (X₀ + a • Y) (V₀ + b • W)

/-- Its linear part. -/
def Lr (a b : ℝ) : (Vel dx × Vel dv) →L[ℝ] (Vel dx × Vel dv) :=
  (a • ContinuousLinearMap.fst ℝ (Vel dx) (Vel dv)).prod
    (b • ContinuousLinearMap.snd ℝ (Vel dx) (Vel dv))

/-- `jt (resc X₀ V₀ a b g)` is given pointwise by `fun p => jt g ((X₀, V₀) + Lr a b p)`. -/
theorem jt_resc (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ) (g : PhaseFun dx dv) :
    jt (resc X₀ V₀ a b g) = fun p => jt g ((X₀, V₀) + Lr a b p) := rfl

/-- If `g` is jointly smooth, then `resc X₀ V₀ a b g` is jointly smooth. -/
theorem Sm.resc {g : PhaseFun dx dv} (hg : Sm g) (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ) :
    Sm (resc X₀ V₀ a b g) := by
  unfold Sm; rw [jt_resc]
  exact hg.comp (contDiff_const.add (Lr a b).contDiff)

/-- If `g` is jointly smooth, then `dd u (resc X₀ V₀ a b g)` equals `resc X₀ V₀ a b (dd (Lr a b u)
g)`. -/
theorem dd_resc {g : PhaseFun dx dv} (hg : Sm g) (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ)
    (u : Vel dx × Vel dv) :
    dd u (resc X₀ V₀ a b g) = resc X₀ V₀ a b (dd (Lr a b u) g) := by
  funext Y W
  have hin : HasFDerivAt (fun p : Vel dx × Vel dv => (X₀, V₀) + Lr a b p) (Lr a b) (Y, W) :=
    (Lr a b).hasFDerivAt.const_add _
  have h := ((hg.diff ((X₀, V₀) + Lr a b (Y, W))).hasFDerivAt.comp (Y, W) hin).fderiv
  simp only [dd]
  rw [jt_resc]
  rw [show (fun p => jt g ((X₀, V₀) + Lr a b p)) =
    jt g ∘ (fun p : Vel dx × Vel dv => (X₀, V₀) + Lr a b p) from rfl, h]
  rfl

/-- If `g` is jointly smooth, then `ddL l (resc X₀ V₀ a b g)` equals `resc X₀ V₀ a b (ddL (l.map
(Lr a b)) g)`. -/
theorem ddL_resc {g : PhaseFun dx dv} (hg : Sm g) (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ)
    (l : List (Vel dx × Vel dv)) :
    ddL l (resc X₀ V₀ a b g) = resc X₀ V₀ a b (ddL (l.map (Lr a b)) g) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [ddL_cons, ih, dd_resc (hg.ddLs _), List.map_cons, ddL_cons]

/-- `dd (c • u) g` equals `c • dd u g`. -/
theorem dd_smul_dir (g : PhaseFun dx dv) (c : ℝ) (u : Vel dx × Vel dv) :
    dd (c • u) g = c • dd u g := by
  funext X V; simp [dd]

/-- If `g` is jointly smooth, then `ddL (l.map fun u => κ u • u) g` equals `(l.map κ).prod • ddL l
g`. -/
theorem ddL_map_smul {g : PhaseFun dx dv} (hg : Sm g) (κ : Vel dx × Vel dv → ℝ)
    (l : List (Vel dx × Vel dv)) :
    ddL (l.map fun u => κ u • u) g = (l.map κ).prod • ddL l g := by
  induction l with
  | nil => simp [ddL]
  | cons u l ih =>
    rw [List.map_cons, ddL_cons, ih, dd_smul_dir, dd_smul (hg.ddLs l), List.map_cons,
      List.prod_cons, ddL_cons, smul_smul, mul_comm]

/-- `(lst α β).length` equals `mabs α + mabs β`. -/
theorem length_lst (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    (lst α β).length = mabs α + mabs β := by
  simp [lst, length_lX]

/-- If `u ∈ lst α β`, then the norm of `u` is bounded above by `1`. -/
theorem norm_mem_lst {α : Fin dx → ℕ} {β : Fin dv → ℕ} {u : Vel dx × Vel dv}
    (hu : u ∈ lst α β) : ‖u‖ ≤ 1 := by
  simp only [lst, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> simp [eX, eV, Prod.norm_def]

/-- `(eV j : Vel dx × Vel dv).2` is nonzero. -/
theorem eV_snd_ne_zero (j : Fin dv) : (eV j : Vel dx × Vel dv).2 ≠ 0 := fun h => by
  have := congrArg (fun v : Vel dv => v j) h
  simp [eV] at this

/-- A function constant on the `X`- and on the `V`-directions, along `lst α β`. -/
theorem map_lst_const (α : Fin dx → ℕ) (β : Fin dv → ℕ) {κ : Vel dx × Vel dv → ℝ} {a b : ℝ}
    (hX : ∀ j, κ (eX j) = a) (hV : ∀ j, κ (eV j) = b) :
    (lst α β).map κ = List.replicate (mabs α) a ++ List.replicate (mabs β) b := by
  have e1 : κ ∘ eX = fun _ => a := funext hX
  have e2 : κ ∘ (eV : Fin dv → Vel dx × Vel dv) = fun _ => b := funext hV
  simp only [lst, List.map_append, List.map_map, e1, e2, List.map_const', length_lX]

/-- The scaling `Lr a b` acts on `lst α β` by `a` on `X`-directions and `b` on `V`-directions. -/
theorem Lr_mem_lst {α : Fin dx → ℕ} {β : Fin dv → ℕ} (a b : ℝ) {u : Vel dx × Vel dv}
    (hu : u ∈ lst α β) : Lr a b u = (if u.2 = 0 then a else b) • u := by
  simp only [lst, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
  · simp [Lr, eX]
  · rw [if_neg (eV_snd_ne_zero j)]
    simp [Lr, eV]

/-- **The rescaling identity**: `a^{|α|} b^{|β|} ∂^α_X ∂^β_V g(X₀, V₀)` is a value of the
`(|α|+|β|)`-th derivative at `0` of `(Y, W) ↦ g(X₀ + aY, V₀ + bW)`. -/
theorem abs_scaled_pdXV_le {g : PhaseFun dx dv} (hg : Sm g) (α : Fin dx → ℕ) (β : Fin dv → ℕ)
    (X₀ : Vel dx) (V₀ : Vel dv) (a b : ℝ) :
    |a ^ mabs α * b ^ mabs β * pdXV α β g X₀ V₀| ≤
      ‖iteratedFDeriv ℝ (mabs α + mabs β) (jt (resc X₀ V₀ a b g)) 0‖ := by
  set κ : Vel dx × Vel dv → ℝ := fun u => if u.2 = 0 then a else b with hκ
  have hmap : (lst α β).map (Lr a b) = (lst α β).map fun u => κ u • u :=
    List.map_congr_left fun u hu => Lr_mem_lst a b hu
  have hprod : ((lst α β).map κ).prod = a ^ mabs α * b ^ mabs β := by
    rw [map_lst_const α β (a := a) (b := b) (fun j => by simp [hκ, eX])
      (fun j => if_neg (eV_snd_ne_zero j)), List.prod_append, List.prod_replicate,
      List.prod_replicate]
  have h1 := abs_ddL_le (hg.resc X₀ V₀ a b) (l := lst α β) (fun u hu => norm_mem_lst hu) 0 0
  rw [length_lst, ddL_resc hg, hmap, ddL_map_smul hg, hprod] at h1
  rw [pdXV_eq hg]
  convert h1 using 2
  · simp [resc]
  · rfl

/-! #### The scaling field `a X·∇_X + b V·∇_V` and time derivatives -/

/-- The joint derivative split into its `X` and `V` parts. -/
theorem fderiv_jt_apply {g : PhaseFun dx dv} (hg : Sm g) (X w : Vel dx) (V z : Vel dv) :
    fderiv ℝ (jt g) (X, V) (w, z) = fderiv ℝ (fun Y => g Y V) X w + fderiv ℝ (g X) V z := by
  have hX : HasFDerivAt (fun Y : Vel dx => (Y, V))
      ((ContinuousLinearMap.id ℝ (Vel dx)).prod (0 : Vel dx →L[ℝ] Vel dv)) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const V X)
  have hV : HasFDerivAt (fun W : Vel dv => (X, W))
      ((0 : Vel dv →L[ℝ] Vel dx).prod (ContinuousLinearMap.id ℝ (Vel dv))) V :=
    (hasFDerivAt_const X V).prodMk (hasFDerivAt_id V)
  have h1 := ((hg.diff (X, V)).hasFDerivAt.comp X hX).fderiv
  have h2 := ((hg.diff (X, V)).hasFDerivAt.comp V hV).fderiv
  have e1 : (fun Y => g Y V) = jt g ∘ (fun Y => (Y, V)) := rfl
  have e2 : g X = jt g ∘ (fun W => (X, W)) := rfl
  rw [e1, h1, e2, h2, show ((w, z) : Vel dx × Vel dv) = (w, 0) + (0, z) by simp, map_add]
  simp

/-- Second directional derivatives. -/
theorem dd_dd_eq {g : PhaseFun dx dv} (hg : Sm g) (a b : Vel dx × Vel dv) (X : Vel dx)
    (V : Vel dv) :
    dd a (dd b g) X V = fderiv ℝ (fderiv ℝ (jt g)) (X, V) a b := by
  have hD : Differentiable ℝ (fderiv ℝ (jt g)) :=
    (hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have h1 : jt (dd b g) = fun p => fderiv ℝ (jt g) p b := rfl
  simp only [dd]
  rw [h1, fderiv_clm_apply (hD _) (differentiableAt_const b)]
  simp

/-- The scaling field `(a X·∇_X + b V·∇_V) g`. -/
def sc (a b : ℝ) (g : PhaseFun dx dv) : PhaseFun dx dv :=
  fun X V => fderiv ℝ (jt g) (X, V) (Lr a b (X, V))

/-- `sc a b g X V` equals `dd (Lr a b (X, V)) g X V`. -/
theorem sc_eq_dd (a b : ℝ) (g : PhaseFun dx dv) (X : Vel dx) (V : Vel dv) :
    sc a b g X V = dd (Lr a b (X, V)) g X V := rfl

/-- If `g` is jointly smooth, then `sc a b g` is jointly smooth. -/
theorem Sm.sc {g : PhaseFun dx dv} (hg : Sm g) (a b : ℝ) : Sm (sc a b g) := by
  have h : ContDiff ℝ ∞ (fun p : Vel dx × Vel dv => fderiv ℝ (jt g) p (Lr a b p)) :=
    (hg.fderiv_right (m := ∞) le_rfl).clm_apply (Lr a b).contDiff
  exact h

/-- If `g` is jointly smooth, then `dd u (sc a b g)` equals `sc a b (dd u g) + dd (Lr a b u) g`.
-/
theorem dd_sc {g : PhaseFun dx dv} (hg : Sm g) (a b : ℝ) (u : Vel dx × Vel dv) :
    dd u (sc a b g) = sc a b (dd u g) + dd (Lr a b u) g := by
  funext X V
  have hD : Differentiable ℝ (fderiv ℝ (jt g)) :=
    (hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hc : ContDiffAt ℝ ∞ (jt g) (X, V) := ContDiff.contDiffAt (f := jt g) hg
  have hsym := ContDiffAt.isSymmSndFDerivAt hc (by simp; exact WithTop.coe_le_coe.mpr le_top)
    (Lr a b (X, V)) u
  have h1 : jt (sc a b g) = fun p => fderiv ℝ (jt g) p (Lr a b p) := rfl
  rw [Pi.add_apply, Pi.add_apply, sc_eq_dd, dd_dd_eq hg, hsym]
  show fderiv ℝ (jt (sc a b g)) (X, V) u = _
  rw [h1, fderiv_clm_apply (hD _) (Lr a b).differentiableAt]
  simp only [dd, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.fderiv]
  exact add_comm _ _

/-- If `g` is jointly smooth and `∀ u ∈ l, Lr a b u = κ u • u`, then `ddL l (sc a b g)` equals `sc
a b (ddL l g) + (l.map κ).sum • ddL l g`. -/
theorem ddL_sc {g : PhaseFun dx dv} (hg : Sm g) (a b : ℝ) (κ : Vel dx × Vel dv → ℝ)
    (l : List (Vel dx × Vel dv)) (hl : ∀ u ∈ l, Lr a b u = κ u • u) :
    ddL l (sc a b g) = sc a b (ddL l g) + (l.map κ).sum • ddL l g := by
  induction l with
  | nil => simp [ddL]
  | cons u l ih =>
    rw [ddL_cons, ih (fun w hw => hl w (List.mem_cons_of_mem u hw)),
      dd_add ((hg.ddLs l).sc a b) ((hg.ddLs l).smul _), dd_sc (hg.ddLs l),
      dd_smul (hg.ddLs l), hl u List.mem_cons_self, dd_smul_dir, ddL_cons, List.map_cons,
      List.sum_cons]
    funext X V
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- `∂^α_X ∂^β_V (a X·∇_X + b V·∇_V) g = (a X·∇_X + b V·∇_V + a|α| + b|β|) ∂^α_X ∂^β_V g`. -/
theorem pdXV_sc {g : PhaseFun dx dv} (hg : Sm g) (a b : ℝ) (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β (sc a b g) = sc a b (pdXV α β g) + (a * mabs α + b * mabs β) • pdXV α β g := by
  set κ : Vel dx × Vel dv → ℝ := fun u => if u.2 = 0 then a else b with hκ
  have hmap : ∀ u ∈ lst α β, Lr a b u = κ u • u := fun u hu => Lr_mem_lst a b hu
  have hsum : ((lst α β).map κ).sum = a * mabs α + b * mabs β := by
    rw [map_lst_const α β (a := a) (b := b) (fun j => by simp [hκ, eX])
      (fun j => if_neg (eV_snd_ne_zero j)), List.sum_append, List.sum_replicate,
      List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [pdXV_eq (hg.sc a b), pdXV_eq hg, ddL_sc hg a b κ _ hmap, hsum]

/-- `(a X·∇_X + b V·∇_V)(w h) = (a X·∇w) h + w (a X·∇_X + b V·∇_V) h`. -/
theorem sc_mulX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h) (a b : ℝ)
    (X : Vel dx) (V : Vel dv) :
    sc a b (mulX w h) X V = fderiv ℝ w X (a • X) * h X V + w X * sc a b h X V := by
  rw [sc_eq_dd, dd_mulX hw hh, sc_eq_dd]
  simp [mulX, dX, Lr]

/-- The joint function of a time-dependent phase-space function. -/
abbrev jtT (f : ℝ → PhaseFun dx dv) : ℝ × (Vel dx × Vel dv) → ℝ := fun p => f p.1 p.2.1 p.2.2

/-- Joint smoothness in `(s, X, V)`. -/
def SmT (f : ℝ → PhaseFun dx dv) : Prop := ContDiff ℝ ∞ (jtT f)

/-- The time derivative `∂_s f` at `s`. -/
def dt (f : ℝ → PhaseFun dx dv) (s : ℝ) : PhaseFun dx dv := fun Y W => deriv (fun τ => f τ Y W) s

/-- If `f` is jointly smooth in time, position, and velocity, then `jtT f` is differentiable. -/
theorem SmT.diff {f : ℝ → PhaseFun dx dv} (hf : SmT f) : Differentiable ℝ (jtT f) :=
  ContDiff.differentiable (f := jtT f) hf (by simp)

/-- If `f` is jointly smooth in time, position, and velocity, then `f τ` is jointly smooth. -/
theorem SmT.slice {f : ℝ → PhaseFun dx dv} (hf : SmT f) (τ : ℝ) : Sm (f τ) := by
  have h : ContDiff ℝ ∞ (fun q : Vel dx × Vel dv => jtT f (τ, q)) :=
    ContDiff.comp (g := jtT f) hf (contDiff_const.prodMk contDiff_id)
  exact h

/-- If `f` is jointly smooth in time, position, and velocity, then `dd u (f τ) X V` equals `fderiv
ℝ (jtT f) (τ, (X, V)) (0, u)`. -/
theorem dd_eq_T {f : ℝ → PhaseFun dx dv} (hf : SmT f) (u : Vel dx × Vel dv) (τ : ℝ) (X : Vel dx)
    (V : Vel dv) :
    dd u (f τ) X V = fderiv ℝ (jtT f) (τ, (X, V)) (0, u) := by
  have hin : HasFDerivAt (fun q : Vel dx × Vel dv => (τ, q))
      ((0 : (Vel dx × Vel dv) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) (X, V) :=
    (hasFDerivAt_const τ _).prodMk (hasFDerivAt_id _)
  have h := ((hf.diff (τ, (X, V))).hasFDerivAt.comp (X, V) hin).fderiv
  show fderiv ℝ (jtT f ∘ fun q => (τ, q)) (X, V) u = _
  rw [h]; simp

/-- If `f` is jointly smooth in time, position, and velocity, then the derivative of `fun τ => f τ
Y W` at `s` is `fderiv ℝ (jtT f) (s, (Y, W)) (1, 0)`. -/
theorem hasDerivAt_T {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ) (Y : Vel dx) (W : Vel dv) :
    HasDerivAt (fun τ => f τ Y W) (fderiv ℝ (jtT f) (s, (Y, W)) (1, 0)) s := by
  have hin : HasDerivAt (fun τ : ℝ => (τ, (Y, W))) ((1 : ℝ), (0 : Vel dx × Vel dv)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s _)
  exact (hf.diff (s, (Y, W))).hasFDerivAt.comp_hasDerivAt s hin

/-- If `f` is jointly smooth in time, position, and velocity, then `dt f s Y W` equals `fderiv ℝ
(jtT f) (s, (Y, W)) (1, 0)`. -/
theorem dt_eq_T {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ) (Y : Vel dx) (W : Vel dv) :
    dt f s Y W = fderiv ℝ (jtT f) (s, (Y, W)) (1, 0) :=
  (hasDerivAt_T hf s Y W).deriv

/-- If `f` is jointly smooth in time, position, and velocity, then the map `fun τ => dd u (f τ)`
is jointly smooth in time, position, and velocity. -/
theorem SmT.dir {f : ℝ → PhaseFun dx dv} (hf : SmT f) (u : Vel dx × Vel dv) :
    SmT (fun τ => dd u (f τ)) := by
  have e : jtT (fun τ => dd u (f τ)) = fun p => fderiv ℝ (jtT f) p (0, u) :=
    funext fun p => dd_eq_T hf u p.1 p.2.1 p.2.2
  unfold SmT; rw [e]
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- If `f` is jointly smooth in time, position, and velocity, then the map `fun τ => ddL l (f τ)`
is jointly smooth in time, position, and velocity. -/
theorem SmT.ddLs {f : ℝ → PhaseFun dx dv} (hf : SmT f) (l : List (Vel dx × Vel dv)) :
    SmT (fun τ => ddL l (f τ)) := by
  induction l with
  | nil => exact hf
  | cons u l ih => exact ih.dir u

/-- If `f` is jointly smooth in time, position, and velocity, then the map `fun τ => pdXV α β (f
τ)` is jointly smooth in time, position, and velocity. -/
theorem SmT.pdXVs {f : ℝ → PhaseFun dx dv} (hf : SmT f) (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    SmT (fun τ => pdXV α β (f τ)) := by
  have e : (fun τ => pdXV α β (f τ)) = fun τ => ddL (lst α β) (f τ) :=
    funext fun τ => pdXV_eq (hf.slice τ) α β
  rw [e]; exact hf.ddLs _

/-- If `f` is jointly smooth in time, position, and velocity, then the map `fun _ => dt f s` is
jointly smooth in time, position, and velocity. -/
theorem SmT.dts {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ) : SmT (fun _ => dt f s) := by
  have e : jtT (fun _ => dt f s) = fun p => fderiv ℝ (jtT f) (s, p.2) (1, 0) :=
    funext fun p => dt_eq_T hf s p.2.1 p.2.2
  unfold SmT; rw [e]
  exact ((hf.fderiv_right (m := ∞) le_rfl).comp
    (contDiff_const.prodMk contDiff_snd)).clm_apply contDiff_const

/-- If `f` is jointly smooth in time, position, and velocity, then `dd u (dt f s)` equals `dt (fun
τ => dd u (f τ)) s`. -/
theorem dd_dt {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ) (u : Vel dx × Vel dv) :
    dd u (dt f s) = dt (fun τ => dd u (f τ)) s := by
  funext X V
  have hD : Differentiable ℝ (fderiv ℝ (jtT f)) :=
    (hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hc : ContDiffAt ℝ ∞ (jtT f) (s, (X, V)) := ContDiff.contDiffAt (f := jtT f) hf
  have hsym := ContDiffAt.isSymmSndFDerivAt hc (by simp; exact WithTop.coe_le_coe.mpr le_top)
    ((1 : ℝ), (0 : Vel dx × Vel dv)) (0, u)
  have h1 := dd_eq_T (hf.dts s) u s X V
  have h2 := dt_eq_T (hf.dir u) s X V
  have e1 : jtT (fun _ => dt f s) = fun p => fderiv ℝ (jtT f) (s, p.2) (1, 0) :=
    funext fun p => dt_eq_T hf s p.2.1 p.2.2
  have e2 : jtT (fun τ => dd u (f τ)) = fun p => fderiv ℝ (jtT f) p (0, u) :=
    funext fun p => dd_eq_T hf u p.1 p.2.1 p.2.2
  have hG : DifferentiableAt ℝ (fun q => fderiv ℝ (jtT f) q ((1 : ℝ), (0 : Vel dx × Vel dv)))
      (s, (X, V)) := (hD _).clm_apply (differentiableAt_const _)
  have hin : HasFDerivAt (fun p : ℝ × (Vel dx × Vel dv) => (s, p.2))
      ((0 : (ℝ × (Vel dx × Vel dv)) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ (Vel dx × Vel dv))) (s, (X, V)) :=
    (hasFDerivAt_const s _).prodMk hasFDerivAt_snd
  have hL := (hG.hasFDerivAt.comp (s, (X, V)) hin).fderiv
  rw [h1, h2, e1, e2]
  rw [show (fun p : ℝ × (Vel dx × Vel dv) => fderiv ℝ (jtT f) (s, p.2) (1, 0)) =
    (fun q => fderiv ℝ (jtT f) q ((1 : ℝ), (0 : Vel dx × Vel dv))) ∘ (fun p => (s, p.2)) from rfl,
    hL]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  rw [fderiv_clm_apply (hD _) (differentiableAt_const _),
    fderiv_clm_apply (hD _) (differentiableAt_const _)]
  simpa using hsym.symm

/-- If `f` is jointly smooth in time, position, and velocity, then `ddL l (dt f s)` equals `dt
(fun τ => ddL l (f τ)) s`. -/
theorem ddL_dt {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ) (l : List (Vel dx × Vel dv)) :
    ddL l (dt f s) = dt (fun τ => ddL l (f τ)) s := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [ddL_cons, ih, dd_dt (hf.ddLs l)]; rfl

/-- If `f` is jointly smooth in time, position, and velocity, then `pdXV α β (dt f s)` equals `dt
(fun τ => pdXV α β (f τ)) s`. -/
theorem pdXV_dt {f : ℝ → PhaseFun dx dv} (hf : SmT f) (s : ℝ)
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β (dt f s) = dt (fun τ => pdXV α β (f τ)) s := by
  have hS : Sm (dt f s) := (hf.dts s).slice s
  rw [pdXV_eq hS, ddL_dt hf]
  congr 1; funext τ; exact (pdXV_eq (hf.slice τ) α β).symm

/-! #### Leibniz with the full derivative on the multiplier; symmetry; coordinate bounds -/

/-- Nonempty-right splittings `(s, t)` of an index list (as two sublists). -/
def partsNR {ι : Type*} : List ι → List (List ι × List ι)
  | [] => []
  | i :: l => (partsNR l).map (fun p => (i :: p.1, p.2)) ++
      (partsNR l).map (fun p => (p.1, i :: p.2)) ++ [(l, [i])]

/-- For every `p ∈ partsNR l`, `p.2` differs from `[]` and `cnt p.1 + cnt p.2` equals `cnt l` and
`p.1.length` is strictly less than `l.length`. -/
theorem partsNR_spec (l : List (Fin d)) : ∀ p ∈ partsNR l,
    p.2 ≠ [] ∧ cnt p.1 + cnt p.2 = cnt l ∧ p.1.length < l.length := by
  induction l with
  | nil => simp [partsNR]
  | cons i l ih =>
    intro p hp
    simp only [partsNR, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
    · obtain ⟨h1, h2, h3⟩ := ih q hq
      refine ⟨h1, ?_, by simp; omega⟩
      rw [cnt_cons, cnt_cons, ← h2]; abel
    · obtain ⟨h1, h2, h3⟩ := ih q hq
      refine ⟨by simp, ?_, by simp; omega⟩
      rw [cnt_cons, cnt_cons, ← h2]; abel
    · refine ⟨by simp, ?_, by simp⟩
      rw [cnt_cons, cnt_cons, cnt_nil]; abel

/-- `(partsNR l).length + 1` equals `2 ^ l.length`. -/
theorem length_partsNR {ι : Type*} (l : List ι) : (partsNR l).length + 1 = 2 ^ l.length := by
  induction l with
  | nil => simp [partsNR]
  | cons i l ih => simp only [partsNR, List.length_append, List.length_map, List.length_cons,
      List.length_nil, pow_succ]; omega

/-- **Leibniz rule** for `∂^α_X (w h)`, `w = w(X)`, with the full derivative on `w` separated. -/
theorem ddL_mulX' {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFun dx dv} (hh : Sm h)
    (l : List (Fin dx)) :
    ddL (l.map eX) (mulX w h) = mulX (dXL l w) h +
      ((partsNR l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)).sum := by
  induction l with
  | nil => simp [ddL, partsNR, dXL]
  | cons i l ih =>
    have hS : ∀ g ∈ ((partsNR l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)), Sm g := by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
      exact (hh.ddLs _).mulX (contDiff_dXL hw _)
    have hS1 : Sm (mulX (dXL l w) h) := hh.mulX (contDiff_dXL hw _)
    have hS2 : Sm ((partsNR l).map fun p => mulX (dXL p.1 w) (ddL (p.2.map eX) h)).sum :=
      Sm.list_sum hS
    rw [List.map_cons, ddL_cons, ih, dd_add hS1 hS2, dd_mulX (contDiff_dXL hw _) hh,
      dd_list_sum hS, List.map_map]
    have e : ∀ p : List (Fin dx) × List (Fin dx), (dd (eX i) ∘ fun p =>
        mulX (dXL p.1 w) (ddL (p.2.map eX) h)) p =
        mulX (dXL (i :: p.1) w) (ddL (p.2.map eX) h) +
          mulX (dXL p.1 w) (ddL ((i :: p.2).map eX) h) := by
      intro p
      simp only [Function.comp_apply]
      rw [dd_mulX (contDiff_dXL hw _) (hh.ddLs _)]
      rfl
    have e3 : ((partsNR l).map (dd (eX i) ∘ fun p =>
        mulX (dXL p.1 w) (ddL (p.2.map eX) h))).sum =
        ((partsNR l).map fun p => mulX (dXL (i :: p.1) w) (ddL (p.2.map eX) h)).sum +
        ((partsNR l).map fun p => mulX (dXL p.1 w) (ddL ((i :: p.2).map eX) h)).sum := by
      rw [← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun p _ => e p
    rw [e3]
    simp only [partsNR, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_def]
    have e1 : mulX (dX (eX (dv := dv) i).1 (dXL l w)) h = mulX (dXL (i :: l) w) h := rfl
    have e2 : mulX (dXL l w) (dd (eX i) h) = mulX (dXL l w) (ddL [eX i] h) := rfl
    rw [e1, e2]
    abel

/-- `∂^α_X ∂^β_V (w g) = (∂^α w) ∂^β_V g + Σ_{(s,t), t ≠ ∅} (∂^s w) ∂^t_X ∂^β_V g`. -/
theorem pdXV_mulX' {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {g : PhaseFun dx dv} (hg : Sm g)
    (α : Fin dx → ℕ) (β : Fin dv → ℕ) :
    pdXV α β (mulX w g) = mulX (dXL (lX α) w) (pdXV 0 β g) +
      ((partsNR (lX α)).map fun p => mulX (dXL p.1 w) (pdXV (cnt p.2) β g)).sum := by
  have hG : Sm (pdXV 0 β g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have hG' : ddL ((lX β).map eV) g = pdXV 0 β g := by
    have h := ddL_eV_pdXV hg (lX β) 0 0
    rw [cnt_lX, zero_add, pdXV_zero] at h
    exact h
  rw [pdXV_eq (hg.mulX hw), lst_eq, ddL_append, ddL_eV_mulX hw hg, hG', ddL_mulX' hw hG]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  rw [ddL_eX_pdXV hg, zero_add]

/-- `X`-only phase functions. -/
def liftX (w : Vel dx → ℝ) : PhaseFun dx dv := fun X _ => w X

/-- If `w` is smooth, then `liftX (dv := dv) w` is jointly smooth. -/
theorem Sm.liftX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) : Sm (liftX (dv := dv) w) :=
  hw.comp contDiff_fst

/-- If `w` is smooth, then `dd u (liftX w)` equals `liftX (dX u.1 w)`. -/
theorem dd_liftX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (u : Vel dx × Vel dv) :
    dd u (liftX w) = liftX (dX u.1 w) := by
  funext X V
  have h : jt (liftX (dv := dv) w) = w ∘ Prod.fst := rfl
  simp only [dd, h]
  rw [fderiv_comp (X, V) ((hw.differentiable (by simp)) X) differentiableAt_fst, fderiv_fst]
  rfl

/-- If `w` is smooth, then `ddL (t.map eX) (liftX (dv := dv) w)` equals `liftX (dXL t w)`. -/
theorem ddL_liftX {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) (t : List (Fin dx)) :
    ddL (t.map eX) (liftX (dv := dv) w) = liftX (dXL t w) := by
  induction t with
  | nil => rfl
  | cons i t ih => rw [List.map_cons, ddL_cons, ih, dd_liftX (contDiff_dXL hw t)]; rfl

/-- `∂_{X_{i₁}} ⋯ ∂_{X_{i_k}} w` does not depend on the order. -/
theorem dXL_perm {w : Vel dx → ℝ} (hw : ContDiff ℝ ∞ w) {t t' : List (Fin dx)} (h : t.Perm t')
    (X : Vel dx) : dXL t w X = dXL t' w X := by
  have := congrFun (congrFun (ddL_perm (Sm.liftX (dv := dx) hw) (h.map eX)) X) X
  rwa [ddL_liftX hw, ddL_liftX hw] at this

/-- `x = Σₖ xₖ eₖ` in `ℝ^d`. -/
theorem vel_eq_sum (x : Vel d) : x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

/-- The norm of a multilinear form on `ℝ^d` is bounded by its values on the basis. -/
theorem norm_le_sum_basis {n : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vel d) ℝ) :
    ‖M‖ ≤ ∑ r : Fin n → Fin d, |M (fun j => EuclideanSpace.single (r j) (1 : ℝ))| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun j => ∑ i : Fin d, v j i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun j => vel_eq_sum (v j)
  conv_lhs => rw [hv, M.map_sum]
  simp_rw [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  gcongr
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)

end KineticTheory.PhaseSpace

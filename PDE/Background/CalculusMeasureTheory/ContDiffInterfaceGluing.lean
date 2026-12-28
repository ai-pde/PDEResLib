import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.NormNum

/-!
# Gluing `C²` Functions Across a Closed Interface

Mathlib provides `ContDiffOn` gluing for a union of *open* sets, but reflection
arguments in PDE theory (odd/even extensions across a boundary) need the
*closed* version: a function that is `C²` on each of two closed half-spaces,
with matching derivatives along the shared interface, is `C²` on the union.

This file proves the two-variable instance used by the wave library: gluing
across the interface `{0} × [0,∞)` of the closed half-planes
`(-∞,0] × [0,∞)` and `[0,∞) × [0,∞)`. The proof runs the
`contDiffOn_succ_iff_fderivWithin` induction: the union has unique
differentiability, the within-half derivatives glue to the within-union
derivative (`HasFDerivWithinAt.union` at interface points, within-neighborhood
monotonicity elsewhere), and the glued derivative is one degree smoother by
the same argument one level down.

## Main declarations

* `InterfaceGluing.contDiffOn_union_halfPlanes` — the `C²` gluing theorem for
  the two closed half-planes of `ℝ × ℝ` meeting along `{0} × Set.Ici 0`.

The one-variable analogue for `ℝ = Iic 0 ∪ Ici 0` is
`Wave.contDiff_two_oddExtension`-style compatibility
(`PDE/Basics/Wave/WaveBVP1D.lean`); this file is its two-variable,
parameter-carrying generalization.
-/

open Set

namespace InterfaceGluing

/-! ### Basic facts about the two half-planes and their union -/

lemma uniqueDiffOn_right : UniqueDiffOn ℝ ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

lemma uniqueDiffOn_left : UniqueDiffOn ℝ ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
  (uniqueDiffOn_Iic 0).prod (uniqueDiffOn_Ici 0)

lemma uniqueDiffOn_whole : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private lemma union_halves :
    (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) ∪ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))
      = (univ : Set ℝ) ×ˢ (Ici (0:ℝ)) := by
  rw [← union_prod, Iic_union_Ici]

/-- Around a point with `0 < z.1`, the right half-plane is a neighborhood
within the closed upper half-plane. -/
private lemma right_mem_nhdsWithin {z : ℝ × ℝ} (hz : 0 < z.1) :
    (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) ∈ nhdsWithin z ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
  refine mem_nhdsWithin.mpr ⟨{p : ℝ × ℝ | 0 < p.1},
    isOpen_lt continuous_const continuous_fst, hz, ?_⟩
  intro p hp
  exact mem_prod.mpr ⟨mem_Ici.mpr (le_of_lt hp.1), hp.2.2⟩

/-- Around a point with `z.1 < 0`, the left half-plane is a neighborhood
within the closed upper half-plane. -/
private lemma left_mem_nhdsWithin {z : ℝ × ℝ} (hz : z.1 < 0) :
    (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) ∈ nhdsWithin z ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
  refine mem_nhdsWithin.mpr ⟨{p : ℝ × ℝ | p.1 < 0},
    isOpen_lt continuous_fst continuous_const, hz, ?_⟩
  intro p hp
  exact mem_prod.mpr ⟨mem_Iic.mpr (le_of_lt hp.1), hp.2.2⟩

/-! ### The gluing combinator -/

variable {F : Type*}

/-- Glue two functions along the vertical axis: use `gp` for `0 ≤ x` and `gm`
for `x < 0`. -/
private noncomputable def glue (gp gm : ℝ × ℝ → F) : ℝ × ℝ → F :=
  fun z ↦ if 0 ≤ z.1 then gp z else gm z

private lemma glue_eqOn_right (gp gm : ℝ × ℝ → F) :
    EqOn (glue gp gm) gp ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
  fun _ hz ↦ ite_eq_left hz.1

private lemma glue_eqOn_left {gp gm : ℝ × ℝ → F}
    (hmatch : ∀ t : ℝ, 0 ≤ t → gp (0, t) = gm (0, t)) :
    EqOn (glue gp gm) gm ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) := by
  intro z hz
  rcases lt_or_eq_of_le (mem_Iic.mp hz.1) with h | h
  · exact ite_eq_right (not_le.mpr h)
  · have hz0 : z = (0, z.2) := Prod.ext h rfl
    calc glue gp gm z = gp z := ite_eq_left (le_of_eq h.symm)
      _ = gm z := by rw [hz0]; exact hmatch z.2 hz.2

/-! ### Gluing continuity -/

/-- Continuity of the glued function on the union, given continuity of each
branch on its closed half and agreement along the interface. -/
private lemma continuousOn_glue {G : Type*} [TopologicalSpace G] {gp gm : ℝ × ℝ → G}
    (hp : ContinuousOn gp ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hm : ContinuousOn gm ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hmatch : ∀ t : ℝ, 0 ≤ t → gp (0, t) = gm (0, t)) :
    ContinuousOn (glue gp gm) ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
  intro z hz
  rcases lt_trichotomy z.1 0 with h | h | h
  · have hzm : z ∈ (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hl : ContinuousWithinAt (glue gp gm) ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) z :=
      (hm z hzm).congr (fun y hy ↦ glue_eqOn_left hmatch hy)
        (glue_eqOn_left hmatch hzm)
    exact hl.mono_of_mem_nhdsWithin (left_mem_nhdsWithin h)
  · have hzp : z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.ge, hz.2⟩
    have hzm : z ∈ (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hr : ContinuousWithinAt (glue gp gm) ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) z :=
      (hp z hzp).congr (fun y hy ↦ glue_eqOn_right gp gm hy)
        (glue_eqOn_right gp gm hzp)
    have hl : ContinuousWithinAt (glue gp gm) ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) z :=
      (hm z hzm).congr (fun y hy ↦ glue_eqOn_left hmatch hy)
        (glue_eqOn_left hmatch hzm)
    have hu := hl.union hr
    rwa [union_halves] at hu
  · have hzp : z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hr : ContinuousWithinAt (glue gp gm) ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) z :=
      (hp z hzp).congr (fun y hy ↦ glue_eqOn_right gp gm hy)
        (glue_eqOn_right gp gm hzp)
    exact hr.mono_of_mem_nhdsWithin (right_mem_nhdsWithin h)

/-! ### Gluing first derivatives -/

section GlueDeriv

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise gluing of the within-half derivatives into a derivative within
the union: at off-interface points the relevant half is a within-neighborhood;
at interface points the two halves combine via `HasFDerivWithinAt.union`. -/
private lemma hasFDerivWithinAt_glue {g : ℝ × ℝ → F}
    (hgp : DifferentiableOn ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hgm : DifferentiableOn ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hmatch : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)) :
    ∀ z ∈ (univ : Set ℝ) ×ˢ (Ici (0:ℝ)),
      HasFDerivWithinAt g
        (glue (fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
          (fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)))) z)
        ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) z := by
  intro z hz
  rcases lt_trichotomy z.1 0 with h | h | h
  · have hzm : z ∈ (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hd := (hgm z hzm).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (left_mem_nhdsWithin h)
    simpa [glue, not_le.mpr h] using hd
  · have hzp : z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.ge, hz.2⟩
    have hzm : z ∈ (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hz0 : z = (0, z.2) := Prod.ext h rfl
    have heq : fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) z
        = fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) z := by
      rw [hz0]; exact (hmatch z.2 hz.2).symm
    have hl := (hgm z hzm).hasFDerivWithinAt
    rw [heq] at hl
    have hu := hl.union (hgp z hzp).hasFDerivWithinAt
    rw [union_halves] at hu
    simpa [glue, h.ge] using hu
  · have hzp : z ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := ⟨h.le, hz.2⟩
    have hd := (hgp z hzp).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (right_mem_nhdsWithin h)
    simpa [glue, h.le] using hd

/-- Differentiability on the union, from differentiability on the halves with
matching within-half derivatives on the interface. -/
private lemma differentiableOn_of_halves {g : ℝ × ℝ → F}
    (hgp : DifferentiableOn ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hgm : DifferentiableOn ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hmatch : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)) :
    DifferentiableOn ℝ g ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) :=
  fun z hz ↦ (hasFDerivWithinAt_glue hgp hgm hmatch z hz).differentiableWithinAt

/-- The within-union derivative is the glued within-half derivative. -/
private lemma fderivWithin_union_eqOn {g : ℝ × ℝ → F}
    (hgp : DifferentiableOn ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hgm : DifferentiableOn ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hmatch : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)) :
    EqOn (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))))
      (glue (fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
        (fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)))))
      ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) :=
  fun z hz ↦ (hasFDerivWithinAt_glue hgp hgm hmatch z hz).fderivWithin
    (uniqueDiffOn_whole z hz)

/-- **`C¹` gluing across the interface `{0} × [0,∞)`**: a function that is
`C¹` on each closed half-plane, with within-half first derivatives matching
along the interface, is `C¹` on the union. -/
private lemma contDiffOn_one_of_halves {g : ℝ × ℝ → F}
    (hgp : ContDiffOn ℝ 1 g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hgm : ContDiffOn ℝ 1 g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hmatch : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)) :
    ContDiffOn ℝ 1 g ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
  have hdp : DifferentiableOn ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
    hgp.differentiableOn (by norm_num)
  have hdm : DifferentiableOn ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
    hgm.differentiableOn (by norm_num)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_whole]
  refine ⟨differentiableOn_of_halves hdp hdm hmatch, by norm_num, ?_⟩
  rw [contDiffOn_zero]
  have hcont : ContinuousOn
      (glue (fderivWithin ℝ g ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
        (fderivWithin ℝ g ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)))))
      ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) :=
    continuousOn_glue
      (hgp.continuousOn_fderivWithin uniqueDiffOn_right le_rfl)
      (hgm.continuousOn_fderivWithin uniqueDiffOn_left le_rfl)
      hmatch
  exact hcont.congr (fderivWithin_union_eqOn hdp hdm hmatch)

end GlueDeriv

/-- **`C²` gluing across the interface `{0} × [0,∞)`.**

Let `f : ℝ × ℝ → ℝ` be `C²` on each closed half-plane
`S₋ = (-∞,0] × [0,∞)` and `S₊ = [0,∞) × [0,∞)`. If the within-half
first derivatives agree along the interface, and the within-half second
derivatives agree along the interface, then `f` is `C²` on the union
`ℝ × [0,∞)`. -/
theorem contDiffOn_union_halfPlanes {f : ℝ × ℝ → ℝ}
    (hpos : ContDiffOn ℝ 2 f ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hneg : ContDiffOn ℝ 2 f ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
    (hd1 : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ f ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ f ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t))
    (hd2 : ∀ t : ℝ, 0 ≤ t →
      fderivWithin ℝ (fderivWithin ℝ f ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))))
          ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ (fderivWithin ℝ f ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))))
          ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)) :
    ContDiffOn ℝ 2 f ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
  set Dp := fderivWithin ℝ f ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) with hDp
  set Dm := fderivWithin ℝ f ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) with hDm
  have hdp : DifferentiableOn ℝ f ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
    hpos.differentiableOn (by norm_num)
  have hdm : DifferentiableOn ℝ f ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) :=
    hneg.differentiableOn (by norm_num)
  -- `C¹` regularity of the within-half derivatives, from the `C²` data
  have hDp1 : ContDiffOn ℝ 1 Dp ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin uniqueDiffOn_right] at hpos
    exact hpos.2.2
  have hDm1 : ContDiffOn ℝ 1 Dm ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin uniqueDiffOn_left] at hneg
    exact hneg.2.2
  -- the glued first-derivative candidate is `C¹` on the union
  have hglue1 : ContDiffOn ℝ 1 (glue Dp Dm) ((univ : Set ℝ) ×ˢ (Ici (0:ℝ))) := by
    refine contDiffOn_one_of_halves
      (hDp1.congr (glue_eqOn_right Dp Dm))
      (hDm1.congr (glue_eqOn_left hd1))
      (fun t ht ↦ ?_)
    have hmem_r : ((0:ℝ), t) ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) :=
      mem_prod.mpr ⟨mem_Ici.mpr le_rfl, mem_Ici.mpr ht⟩
    have hmem_l : ((0:ℝ), t) ∈ (Iic (0:ℝ)) ×ˢ (Ici (0:ℝ)) :=
      mem_prod.mpr ⟨mem_Iic.mpr le_rfl, mem_Ici.mpr ht⟩
    calc fderivWithin ℝ (glue Dp Dm) ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t)
        = fderivWithin ℝ Dp ((Ici (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t) :=
          fderivWithin_congr (glue_eqOn_right Dp Dm) (glue_eqOn_right Dp Dm hmem_r)
      _ = fderivWithin ℝ Dm ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t) := hd2 t ht
      _ = fderivWithin ℝ (glue Dp Dm) ((Iic (0:ℝ)) ×ˢ (Ici (0:ℝ))) (0, t) :=
          (fderivWithin_congr (glue_eqOn_left hd1) (glue_eqOn_left hd1 hmem_l)).symm
  -- assemble: `f` differentiable on the union, its within-union derivative is
  -- the glued candidate, which is `C¹`
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin uniqueDiffOn_whole]
  refine ⟨differentiableOn_of_halves hdp hdm hd1, by norm_num, ?_⟩
  exact hglue1.congr (fderivWithin_union_eqOn hdp hdm hd1)

end InterfaceGluing

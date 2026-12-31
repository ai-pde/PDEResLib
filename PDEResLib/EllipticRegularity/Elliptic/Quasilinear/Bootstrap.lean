import PDEResLib.EllipticRegularity.Elliptic.Schauder.HigherRegularity
import PDEResLib.Toolkit.FunctionSpaces.Holder.Composition

/-!
# Higher regularity for quasilinear equations in non-divergence form

Classical solutions of the quasilinear equation `tr(A(x, u, ∇u) D²u) = B(x, u, ∇u)` are as smooth as
the functions `A` and `B` permit. The equation is a linear equation for `u` whose coefficients gain
one derivative whenever `u` does.

## Main results

* `contDiffHolderOn_add_two_of_quasilinear`: if `A` and `B` are in `C^{k,α}_loc`, then `u` is in
  `C^{k+2,α}_loc`.
* `contDiffOn_infty_of_quasilinear`: if `A` and `B` are smooth, then `u` is smooth.
-/

open Set Metric
open scoped Topology ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d k : ℕ} {U : Set (𝔼 d)} {α : ℝ} {u : (𝔼 d) → ℝ} {V : Set ((𝔼 d) × ℝ × 𝔼 d)}
  {A : (𝔼 d) × ℝ × (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {B : (𝔼 d) × ℝ × (𝔼 d) → ℝ}

/-- The **first jet** `(x, u(x), ∇u(x))` of a function. -/
def firstJet (u : (𝔼 d) → ℝ) (x : 𝔼 d) : (𝔼 d) × ℝ × 𝔼 d := (x, u x, dualVector _ (fderiv ℝ u x))

/-- The first jet has one derivative less than the function. -/
theorem contDiffHolderOn_firstJet (hU : IsOpen U) (hα1 : α ≤ 1)
    (hu : ContDiffHolderOn (k + 1) α u U) : ContDiffHolderOn k α (firstJet u) U :=
  ((contDiff_id (𝕜 := ℝ)).contDiffOn.contDiffHolderOn hU hα1).prodMk
    ((hu.of_succ hU hα1).prodMk
      (((contDiffHolderOn_succ_iff hU).1 hu).2.clm_comp (dualVector _) hU) hU) hU

/-- The first jet of a `C²` function is `C¹`. -/
theorem contDiffOn_firstJet (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (firstJet u) U :=
  contDiffOn_id.prodMk ((hu.of_le (by norm_num)).prodMk
    ((dualVector _).contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hU (by norm_num))))

/-- **Higher regularity for quasilinear equations.** Let `u` be a `C²` solution of `tr(A(x, u, ∇u)
D²u) = B(x, u, ∇u)` on the open set `U` whose first jet takes values in the open set `V`. If `A` is
elliptic at every point of `V`, and `A` and `B` are in `C^{k,α}_loc(V)`, then `u` is in
`C^{k+2,α}_loc(U)`. -/
theorem contDiffHolderOn_add_two_of_quasilinear (hU : IsOpen U) (hV : IsOpen V) (hα : 0 < α)
    (hα1 : α < 1) (hu : ContDiffOn ℝ 2 u U)
    (h : ∀ x ∈ U, hessianTrace (A (firstJet u x)) (fderiv ℝ (fderiv ℝ u) x) = B (firstJet u x))
    (hjet : MapsTo (firstJet u) U V)
    (hell : ∀ z ∈ V, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ContDiffHolderOn k α A V) (hB : ContDiffHolderOn k α B V) :
    ContDiffHolderOn (k + 2) α u U := by
  have hj1 := contDiffOn_firstJet hU hu
  have hsol : IsClassicalSolution U (fun x ↦ A (firstJet u x)) 0 0 (fun x ↦ B (firstJet u x)) u :=
    ⟨hu, fun x hx ↦ by simpa using h x hx⟩
  have h0 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (j : ℕ),
      ContDiffHolderOn j α (0 : (𝔼 d) → G) U := fun j ↦
    (contDiffOn_const (c := (0 : _))).contDiffHolderOn hU hα1.le
  -- one step of the bootstrap
  have hstep : ∀ j ≤ k, ContDiffHolderOn j α (firstJet u) U → ContDiffHolderOn (j + 2) α u U :=
    fun j hj hjj ↦ hsol.contDiffHolderOn_add_two hU hα hα1 (fun x hx ↦ hell _ (hjet hx))
      (ContDiffHolderOn.comp hU hV hα hα1.le hj1 hjet j (hA.of_le hV hα1.le hj) hjj) (h0 j) (h0 j)
      (ContDiffHolderOn.comp hU hV hα hα1.le hj1 hjet j (hB.of_le hV hα1.le hj) hjj)
  have hall : ∀ j ≤ k, ContDiffHolderOn (j + 2) α u U := by
    intro j
    induction j with
    | zero => exact fun hj ↦ hstep 0 hj (hj1.contDiffHolderOn hU hα1.le)
    | succ j ih =>
      exact fun hj ↦ hstep (j + 1) hj (contDiffHolderOn_firstJet hU hα1.le (ih (by omega)))
  exact hall k le_rfl

/-- **Smoothness for quasilinear equations.** If `A` and `B` are smooth, every `C²` solution of
`tr(A(x, u, ∇u) D²u) = B(x, u, ∇u)` is smooth. -/
theorem contDiffOn_infty_of_quasilinear (hU : IsOpen U) (hV : IsOpen V) (hu : ContDiffOn ℝ 2 u U)
    (h : ∀ x ∈ U, hessianTrace (A (firstJet u x)) (fderiv ℝ (fderiv ℝ u) x) = B (firstJet u x))
    (hjet : MapsTo (firstJet u) U V)
    (hell : ∀ z ∈ V, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ)
    (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) : ContDiffOn ℝ ∞ u U := by
  refine _root_.contDiffOn_infty.2 fun k ↦ ?_
  have h1 : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {g : (𝔼 d) × ℝ × (𝔼 d) → G}, ContDiffOn ℝ ∞ g V → ContDiffHolderOn k (1 / 2) g V := fun hg ↦
    (_root_.contDiffOn_infty.1 hg (k + 1)).contDiffHolderOn hV (by norm_num)
  exact ((contDiffHolderOn_add_two_of_quasilinear hU hV (by norm_num) (by norm_num) hu h hjet hell
    (h1 hA) (h1 hB)).of_le hU (by norm_num) (by omega : k ≤ k + 2)).1

end EllipticRegularity

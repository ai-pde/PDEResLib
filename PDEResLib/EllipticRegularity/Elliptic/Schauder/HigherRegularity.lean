import PDEResLib.EllipticRegularity.Elliptic.Schauder.DifferenceQuotients

/-!
# Higher interior regularity

Classical solutions of `tr(A D²u) + b·∇u + c u = f` are as smooth as the coefficients and the data
permit: they are in `C^{k+2,α}_loc` if `A`, `b`, `c` and `f` are in `C^{k,α}_loc`, and they are
smooth if `A`, `b`, `c` and `f` are smooth. The proof is by induction on `k`, applied to the
equation for the directional derivatives.

## Main results

* `IsClassicalSolution.contDiffHolderOn_add_two`: `u ∈ C^{k+2,α}_loc`.
* `IsClassicalSolution.contDiffOn_infty`: solutions of equations with smooth coefficients and
  smooth data are smooth.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Theorem 6.17.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {U : Set (𝔼 d)} {α : ℝ} {A : (𝔼 d) → (𝔼 d) →L[ℝ] 𝔼 d} {b : (𝔼 d) → 𝔼 d}
  {c f u : (𝔼 d) → ℝ} {k : ℕ}

/-- The regularity of the data of the differentiated equation. -/
theorem contDiffHolderOn_derivData (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1)
    (hA : ContDiffHolderOn (k + 1) α A U) (hb : ContDiffHolderOn (k + 1) α b U)
    (hc : ContDiffHolderOn (k + 1) α c U) (hf : ContDiffHolderOn (k + 1) α f U)
    (hu : ContDiffHolderOn (k + 2) α u U) (v : 𝔼 d) :
    ContDiffHolderOn k α (derivData A b c f u v) U := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (𝔼 d) → F},
      ContDiffHolderOn (k + 1) α g U → ContDiffHolderOn k α (fun x ↦ fderiv ℝ g x v) U :=
    fun hg ↦ ((contDiffHolderOn_succ_iff hU).1 hg).2.clm_comp
      (ContinuousLinearMap.apply ℝ _ v) hU
  have hu1 := ((contDiffHolderOn_succ_iff hU).1 hu).2
  have hu2 := ((contDiffHolderOn_succ_iff hU).1 hu1).2
  exact (h1 hf).sub (((ContDiffHolderOn.hessianTrace hU hα hα1 (h1 hA) hu2).add
    (ContDiffHolderOn.bilin hU hα hα1 k (ContinuousLinearMap.id ℝ ((𝔼 d) →L[ℝ] ℝ))
      (hu1.of_succ hU hα1) (h1 hb)) hU).add
    (ContDiffHolderOn.bilin hU hα hα1 k (ContinuousLinearMap.mul ℝ ℝ) (h1 hc)
      (hu.of_le hU hα1 (by omega))) hU) hU

/-- **Higher interior regularity.** If the coefficients and the data are in `C^{k,α}_loc(U)`, then
every classical solution on `U` is in `C^{k+2,α}_loc(U)`. -/
theorem IsClassicalSolution.contDiffHolderOn_add_two (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hα : 0 < α) (hα1 : α < 1)
    (hell : ∀ x ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffHolderOn k α A U) (hb : ContDiffHolderOn k α b U)
    (hc : ContDiffHolderOn k α c U) (hf : ContDiffHolderOn k α f U) :
    ContDiffHolderOn (k + 2) α u U := by
  induction k generalizing f u with
  | zero =>
    rw [contDiffHolderOn_zero_iff hα] at hA hb hc hf
    exact h.contDiffHolderOn_two hU hα hα1 hell hA hb hc hf
  | succ k ih =>
    have hu := ih h (hA.of_succ hU hα1.le) (hb.of_succ hU hα1.le) (hc.of_succ hU hα1.le)
      (hf.of_succ hU hα1.le)
    refine (contDiffHolderOn_succ_iff hU).2 ⟨h.contDiffOn.differentiableOn two_ne_zero,
      ContDiffHolderOn.of_clm_apply hU fun v ↦ ?_⟩
    have h1 : 1 ≤ k + 1 := by omega
    exact ih (h.fderiv_apply hU hα hα1 hell (hA.of_le hU hα1.le h1) (hb.of_le hU hα1.le h1)
      (hc.of_le hU hα1.le h1) (hf.of_le hU hα1.le h1) v).2 (hA.of_succ hU hα1.le)
      (hb.of_succ hU hα1.le) (hc.of_succ hU hα1.le)
      (contDiffHolderOn_derivData hU hα hα1.le hA hb hc hf hu v)

/-- A smooth function on an open set is in `C^{k,α}_loc` for every `k` and every `α ≤ 1`. -/
theorem _root_.ContDiffOn.contDiffHolderOn_of_infty {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {S : Set E}
    (hg : ContDiffOn ℝ ∞ g S) (hS : IsOpen S) (hα1 : α ≤ 1) (k : ℕ) : ContDiffHolderOn k α g S :=
  (_root_.contDiffOn_infty.1 hg (k + 1)).contDiffHolderOn hS hα1

/-- **Smoothness of solutions.** Classical solutions of an elliptic equation with smooth
coefficients and smooth data are smooth. -/
theorem IsClassicalSolution.contDiffOn_infty (h : IsClassicalSolution U A b c f u)
    (hU : IsOpen U) (hell : ∀ x ∈ U, ∃ lam, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
    (hA : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ u U := by
  refine _root_.contDiffOn_infty.2 fun k ↦ ?_
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  exact ((h.contDiffHolderOn_add_two hU one_half_pos one_half_lt_one hell
    (hA.contDiffHolderOn_of_infty hU h1 k) (hb.contDiffHolderOn_of_infty hU h1 k)
    (hc.contDiffHolderOn_of_infty hU h1 k) (hf.contDiffHolderOn_of_infty hU h1 k)).of_le hU h1
      (by omega : k ≤ k + 2)).1

end EllipticRegularity

import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBZygmundCore

/-!
# Appendix B: Zygmund's characterisation of `C^{1,γ}`

A bounded function on the half-space `[t₁, ∞) × ℝᴺ` whose symmetric second differences
satisfy `|f(p + v) + f(p − v) − 2f(p)| ≤ M|v|^{1+γ}` (`γ > 0`) is `C¹` on `(t₂, ∞) × ℝᴺ`
(`t₂ > t₁`) with bounded, `γ`-Hölder derivative.

This is the specialisation of the generic
`Zygmund.exists_contDiffOn_one_and_fderiv_holder_of_isOpen` (`AppBZygmundCore`) to
`U = (t₂, ∞) × ℝᴺ` with radius `ρ = t₂ − t₁`: for `p ∈ U` and `‖x‖ + ‖w‖ ≤ ρ`, the point `p + x`
is at time `≥ t₁ + ‖w‖`, so the second-difference hypothesis applies. Neither continuity nor
`γ < 1` is needed.
-/

open MeasureTheory Set

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Zygmund**: second differences `O(|v|^{1+γ})` give `C^{1,γ}` away from the boundary. -/
theorem exists_contDiffOn_one_and_fderiv_holder {γ : ℝ} (hγ : 0 < γ) {t₁ t₂ M : ℝ} (ht : t₁ < t₂)
    {f : ℝ × E → ℝ} (hb : ∀ p ∈ Ici t₁ ×ˢ (univ : Set E), |f p| ≤ M)
    (hz : ∀ p v : ℝ × E, t₁ ≤ p.1 - ‖v‖ → |f (p + v) + f (p - v) - 2 * f p| ≤ M * ‖v‖ ^ (1 + γ)) :
    ∃ C : ℝ, ContDiffOn ℝ 1 f (Ioi t₂ ×ˢ univ) ∧
      (∀ p ∈ Ioi t₂ ×ˢ (univ : Set E), ‖fderiv ℝ f p‖ ≤ C) ∧
      ∀ p ∈ Ioi t₂ ×ˢ (univ : Set E), ∀ q ∈ Ioi t₂ ×ˢ (univ : Set E),
        ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ C * dist p q ^ γ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (t₁, 0) ⟨le_refl t₁, trivial⟩)
  have hfst : ∀ x : ℝ × E, -‖x‖ ≤ x.1 := fun x => by
    have := norm_fst_le x; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le x.1]
  refine Zygmund.exists_contDiffOn_one_and_fderiv_holder_of_isOpen (isOpen_Ioi.prod isOpen_univ)
      (sub_pos.2 ht) hM hγ
    (fun p hp x w hxw => hz (p + x) w ?_) (B := 2 * M) (fun p hp v hv => ?_)
  · have := hfst x; have : t₂ < p.1 := hp.1
    rw [Prod.fst_add]; linarith
  · have hpv : (p + v).1 ∈ Ici t₁ := by
      have := hfst v; have : t₂ < p.1 := hp.1
      rw [mem_Ici, Prod.fst_add]; linarith
    have h1 := hb (p + v) ⟨hpv, trivial⟩
    have h2 := hb p ⟨le_of_lt (ht.trans hp.1), trivial⟩
    calc _ ≤ |f (p + v)| + |f p| := abs_sub _ _
      _ ≤ 2 * M := by linarith

end CaffarelliVasseur2010

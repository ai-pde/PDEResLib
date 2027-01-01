import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Positivity

/-!
# Ehrling's lemma

Let `X, Y, Z` be normed spaces, `i : X →L Y` a **compact** embedding and `j : Y →L Z` an
**injective** continuous embedding.  Then for every `ε > 0` there is `C(ε)` with

    ‖i u‖_Y ≤ ε ‖u‖_X + C(ε) ‖j (i u)‖_Z      for all `u ∈ X`.

Proof: let `K` be the compact closure of the image under `i` of the closed unit ball. On the
compact set `{y ∈ K | ε ≤ ‖y‖}` the function `‖y‖ / ‖j y‖` is continuous, since `j y ≠ 0`, hence
bounded by some `C`. So `‖y‖ ≤ ε + C ‖j y‖` on `K`, and the claim follows by homogeneity.

The standard application is `X = H^k(Ω)`, `Y = H^{k−1}(Ω)`, `Z = L¹(Ω)` on a bounded `C¹`
domain (equivalence of the full `H^k` norm with `Σ_{|α|=k} ‖D^α u‖² + ‖u‖²_{L¹}`);
`IsCompactOperator.exists_norm_equiv_add_norm_comp` records that abstract norm-equivalence
consequence.
-/

open Filter Topology

namespace IsCompactOperator

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Ehrling's lemma**: if `i` is compact and `j` is injective, then for every `ε > 0` there is
`C ≥ 0` with `‖i u‖ ≤ ε ‖u‖ + C ‖j (i u)‖` for all `u`. -/
theorem exists_norm_le_mul_add_mul_norm_comp {i : X →L[ℝ] Y} (hi : IsCompactOperator i)
    (j : Y →L[ℝ] Z) (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X, ‖i u‖ ≤ ε * ‖u‖ + C * ‖j (i u)‖ := by
  have hK := (hi.isCompact_closure_image_closedBall 1).inter_right
    (isClosed_le continuous_const continuous_norm : IsClosed {y : Y | ε ≤ ‖y‖})
  have hj0 : ∀ y : Y, ε ≤ ‖y‖ → 0 < ‖j y‖ := fun y hy ↦
    norm_pos_iff.2 ((map_ne_zero_iff j hj).2 (norm_pos_iff.1 (hε.trans_le hy)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun y ↦ ‖y‖ / ‖j y‖)
    (continuousOn_id.norm.div (by fun_prop) fun y hy ↦ (hj0 y hy.2).ne')
  refine ⟨max C 0, le_max_right _ _, fun u ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  suffices h : ‖i (‖u‖⁻¹ • u)‖ ≤ ε + max C 0 * ‖j (i (‖u‖⁻¹ • u))‖ by
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at h
    field_simp at h
    linarith
  rcases le_total ‖i (‖u‖⁻¹ • u)‖ ε with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (Real.le_norm_self _).trans (hC _ ⟨subset_closure (Set.mem_image_of_mem i
      (by simp [norm_smul, hu0.ne'])), h⟩)
    rw [div_le_iff₀ (hj0 _ h)] at h1
    nlinarith [le_max_left C 0, hj0 _ h]

/-- **Norm equivalence from Ehrling's lemma.** Suppose `‖·‖_X` splits as a "top-order" seminorm
`A` plus the `Y`-part: `A u ≤ ‖u‖_X` and `‖u‖_X ≤ A u + ‖i u‖`, and `‖j (i u)‖ ≤ K ‖u‖_X`.
Then `‖u‖_X` is equivalent to `A u + ‖j (i u)‖`:

    (A u + ‖j (i u)‖) ≤ (1 + K) ‖u‖_X   and   ‖u‖_X ≤ 2 (1 + C) (A u + ‖j (i u)‖),

where `C = C(1/2)` is the Ehrling constant for `ε = 1/2`. -/
theorem exists_norm_equiv_add_norm_comp {i : X →L[ℝ] Y} (hi : IsCompactOperator i)
    (j : Y →L[ℝ] Z) (hj : Function.Injective j) (A : X → ℝ) (hA0 : ∀ u, 0 ≤ A u)
    (hA1 : ∀ u, A u ≤ ‖u‖) (hA2 : ∀ u, ‖u‖ ≤ A u + ‖i u‖) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, ‖j (i u)‖ ≤ K * ‖u‖) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : X, c₁ * (A u + ‖j (i u)‖) ≤ ‖u‖ ∧ ‖u‖ ≤ c₂ * (A u + ‖j (i u)‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    hi.exists_norm_le_mul_add_mul_norm_comp j hj (ε := 1 / 2) (by norm_num)
  refine ⟨1 / (1 + K), 2 * (1 + C), by positivity, by positivity, fun u ↦ ?_⟩
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := hA1 u
    have := hK u
    nlinarith [norm_nonneg u]
  · have h1 := hC u
    have h2 := hA2 u
    -- `‖u‖ ≤ A u + ‖i u‖ ≤ A u + ½‖u‖ + C ‖j (i u)‖`
    have h3 : ‖u‖ ≤ 2 * A u + 2 * C * ‖j (i u)‖ := by linarith
    have h4 : 0 ≤ ‖j (i u)‖ := norm_nonneg _
    have h5 := hA0 u
    nlinarith

end IsCompactOperator

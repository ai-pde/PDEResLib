import Mathlib.Util.CountHeartbeats
import PDEResearchLib.KineticTheory.Implosion.Spaces.ProjMacroAux

/-!
# Commutators with the macroscopic projection: (C.12)–(C.15)

* `SpAux.projMacro_comm_L2` ((C.12)) and `commutator_projMacro_Y` ((C.14));
* `SpAux.projMacro_comm_sigma` ((C.13)) and `commutator_projMacro_YLam` ((C.15)).
BCGJVY Lemma C.10 (arXiv 2602.05981).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_rpow_le_pow contDiff_bracket_rpow
  norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

set_option Elab.async false in
#count_heartbeats in
set_option maxHeartbeats 3000000 in
/-- **BCGJVY (C.12) with `N = 0`.** Pointwise in `X`,
`‖R_{α,β}(X, ·)‖_{L²_V} ≲ ‖D^{<|α|+|β|} f(X, ·)‖_{L²_V}`. Proof in the paper: Leibniz in `X`
for `⟨f, Φᵢ⟩_V Φᵢ`, differentiation under the `V`-integral (C.11a), integration by parts in `V`
for `P_M D_{α,β}`, and the Gaussian bounds (C.20)–(C.24) on `D_{α,β}Φᵢ` (cf. `deriv_sqrtM1_le`). -/
theorem SpAux.projMacro_comm_L2 (B : Background) (Wt : SpatialWeight) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f : PhaseFn, IsPhaseRegular η f → ∀ X,
      ∫⁻ V, ENNReal.ofReal ((B'.Dab Wt s α β (B'.projMacro s f) X V -
          B'.projMacro s (B'.Dab Wt s α β f) X V) ^ 2) ≤
        ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          if α.abs + β.abs = 0 then 0 else
            ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) := by
  open FMAux PhaseCalc in
  set n := α.abs + β.abs with hn_def
  obtain ⟨K, hK0, hK⟩ := basis_Dab_L2 B Wt n
  set N := (partsNR (lX α)).length
  set C1 : ℝ := (Fintype.card (Fin 5) : ℝ) ^ 2 * K * (4 ^ n * K)
  set C2 : ℝ := (Fintype.card (Fin 5 × Fin N) : ℝ) ^ 2 * K * (2 * K + 2 * (4 ^ n * K))
  set C3 : ℝ := (Fintype.card (Fin 5 ⊕ Fin 5) : ℝ) ^ 2 * K * K
  refine ⟨2 * C1 + 4 * C2 + 4 * C3, fun B' hB' s hs f hf X => ?_⟩
  have hfS : Sm f := hf.1
  by_cases hn : n = 0
  · have hα : α = 0 := MI_eq_zero (by omega)
    have hβ : β = 0 := MI_eq_zero (by omega)
    subst hα hβ
    simp [Dab_zero]
  have hif : (∑ p ∈ miPairs (α.abs + β.abs - 1), if α.abs + β.abs = 0 then (0 : ℝ≥0∞) else
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) =
      ∑ p ∈ miPairs (n - 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) :=
    Finset.sum_congr rfl fun _ _ => if_neg hn
  rw [hif]
  set S := ∑ p ∈ miPairs (n - 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)
  have hS1 : ∀ a : MI, a.abs ≤ n - 1 →
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a 0 f X V ^ 2) ≤ S := by
    intro a ha
    have hmem : (a, (0 : MI)) ∈ miPairs (n - 1) := by
      refine mem_miPairs.2 ?_
      show a.abs + MI.abs 0 ≤ n - 1
      rw [miabs_zero]; omega
    have h := Finset.single_le_sum (f := fun p : MI × MI => ∫⁻ V,
      ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) (fun _ _ => zero_le) hmem
    exact h
  have hS2 : ∀ m ≤ n - 1, ∑ p ∈ miPairs m,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) ≤ S := fun m hm =>
    Finset.sum_le_sum_of_subset_of_nonneg (miPairs_mono hm) fun _ _ _ => zero_le
  have hKi : ∀ i : Fin 5, ∀ p ∈ miPairs n,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2) ≤ ENNReal.ofReal K :=
    fun i p hp => hK B' hB' s hs X i p hp
  have hΦL2 : ∀ i : Fin 5, ∫⁻ V, ENNReal.ofReal (B'.basis i s X V ^ 2) ≤ ENNReal.ofReal K := by
    intro i
    have hmem : ((0 : MI), (0 : MI)) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero])
    have h := hKi i (0, 0) hmem
    simp only [Dab_zero] at h
    exact h
  have hlα : (lX α).length ≤ n := by rw [length_lX]; omega
  have h4 : (4 : ℝ) ^ (lX α).length ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hlα
  -- the three groups
  set r : Fin 5 → ℝ := fun i => ∫ W, ∑ j : Fin N,
      B'.Dab Wt s (cnt (partsNR (lX α))[j.1].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR (lX α))[j.1].2) 0 (B'.basis i s) X W with hr
  have hG1 : ∫⁻ V, ENNReal.ofReal ((∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V) ^ 2) ≤
      ENNReal.ofReal C1 * S := by
    have hmem : ((0 : MI), β) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero, n])
    have h := lint_sq_sum_le r (fun i V => B'.Dab Wt s 0 β (B'.basis i s) X V)
      (fun i => cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X) hK0
      (fun i => hKi i (0, β) hmem) (E := ENNReal.ofReal (4 ^ n * K) * S) (fun i => by
        refine (coef_rest_le B' Wt s f (lX α) X hlα hK0 hfS (sm_basis B' i s)
          (hKi i)).trans ?_
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hK0))
          (hS2 _ (by omega)))
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hK0)]
  set c2 : Fin 5 × Fin N → ℝ := fun q =>
      (∫ W, B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].1) 0 f X W * B'.basis q.1 s X W) +
        ∫ W, ∑ j : Fin (partsNR (partsNR (lX α))[q.2.1].1).length,
          B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.1].1)[j.1].1) 0 f X W *
            B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.1].1)[j.1].2) 0
              (B'.basis q.1 s) X W with hc2
  have hG2 : ∫⁻ V, ENNReal.ofReal ((∑ q : Fin 5 × Fin N, c2 q *
      B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V) ^ 2) ≤
      ENNReal.ofReal C2 * S := by
    have hcoef : ∀ q : Fin 5 × Fin N, ENNReal.ofReal (c2 q ^ 2) ≤
        ENNReal.ofReal (2 * K + 2 * (4 ^ n * K)) * S := by
      intro q
      obtain ⟨-, -, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem q.2.2)
      rw [length_lX] at h3
      set l := (partsNR (lX α))[q.2.1].1
      have hl : l.length ≤ n := by omega
      have e1 := (coef_first_le B' Wt s (cnt l) X hfS (sm_basis B' q.1 s) (hΦL2 q.1)).trans
        (mul_le_mul_right (hS1 (cnt l) (by rw [miabs_cnt]; omega)) (ENNReal.ofReal K))
      have e2 := (coef_rest_le B' Wt s f l X hl hK0 hfS (sm_basis B' q.1 s) (hKi q.1)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hl) hK0)) (hS2 _ (by omega)))
      have e3 := (ofReal_sq_add_le _ _).trans (add_le_add (mul_le_mul_right e1 2)
        (mul_le_mul_right e2 2))
      refine e3.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring
    have hψ : ∀ q : Fin 5 × Fin N, ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s
        (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V ^ 2) ≤ ENNReal.ofReal K := by
      intro q
      have hc := cnt_le_of_parts (List.getElem_mem q.2.2)
      rw [length_lX] at hc
      have hmem : (cnt (partsNR (lX α))[q.2.1].2, β) ∈ miPairs n := mem_miPairs.2 (by
        show (cnt (partsNR (lX α))[q.2.1].2).abs + β.abs ≤ n
        omega)
      exact hKi q.1 (cnt (partsNR (lX α))[q.2.1].2, β) hmem
    have h := lint_sq_sum_le c2 (fun q V => B'.Dab Wt s
        (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V)
      (fun q => cont_Dab_slice B' Wt s (cnt (partsNR (lX α))[q.2.1].2) β (sm_basis B' q.1 s) X)
      hK0 hψ hcoef
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hK0)]
  have hG3 : ∫⁻ V, ENNReal.ofReal ((∑ i, (∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W) *
      B'.Dab Wt s 0 β (B'.basis i s) X V - ∑ i, (∫ W, B'.Dab Wt s α β f X W *
        B'.basis i s X W) * B'.basis i s X V) ^ 2) ≤ ENNReal.ofReal C3 * S := by
    by_cases hβ : β = 0
    · subst hβ
      simp only [Dab_zero, sub_self]
      simp
    have hβ1 : 1 ≤ β.abs := by
      by_contra h
      exact hβ (MI_eq_zero (by omega))
    have hαn : α.abs ≤ n - 1 := by omega
    set c3 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim
      (fun i => ∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W)
      (fun i => -∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) with hc3
    set ψ3 : Fin 5 ⊕ Fin 5 → Vel 3 → ℝ := Sum.elim
      (fun i V => B'.Dab Wt s 0 β (B'.basis i s) X V) (fun i V => B'.basis i s X V) with hψ3
    have hmem : ((0 : MI), β) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero, n])
    have hcont : ∀ t, Continuous (ψ3 t) := by
      rintro (i | i)
      · exact cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X
      · exact (contDiff_slice (sm_basis B' i s) X).continuous
    have hψb : ∀ t, ∫⁻ V, ENNReal.ofReal (ψ3 t V ^ 2) ≤ ENNReal.ofReal K := by
      rintro (i | i)
      · exact hKi i (0, β) hmem
      · exact hΦL2 i
    have hcb : ∀ t, ENNReal.ofReal (c3 t ^ 2) ≤ ENNReal.ofReal K * S := by
      rintro (i | i)
      · exact (coef_first_le B' Wt s α X hfS (sm_basis B' i s) (hΦL2 i)).trans
          (mul_le_mul_right (hS1 α hαn) _)
      · show ENNReal.ofReal ((-∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) ^ 2) ≤ _
        rw [neg_sq, ibp_Dab B' Wt hs hf i α β X, mul_pow, ← pow_mul, mul_comm β.abs 2,
          pow_mul, neg_one_sq, one_pow, one_mul]
        refine (ofReal_sq_integral_mul_le (cont_Dab_slice B' Wt s α 0 hfS X)
          (cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X)).trans ?_
        rw [mul_comm]
        exact mul_le_mul' (hKi i (0, β) hmem) (hS1 α hαn)
    have h := lint_sq_sum_le c3 ψ3 hcont hK0 hψb hcb
    have e : ∀ V, (∑ i, (∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W) *
        B'.Dab Wt s 0 β (B'.basis i s) X V - ∑ i, (∫ W, B'.Dab Wt s α β f X W *
          B'.basis i s X W) * B'.basis i s X V) = ∑ t, c3 t * ψ3 t V := by
      intro V
      rw [Fintype.sum_sum_type]
      simp only [hc3, hψ3, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
      ring
    simp_rw [e]
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hK0)]
  -- assembly
  set G3 : Vel 3 → ℝ := fun V => ∑ i, (∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W) *
      B'.Dab Wt s 0 β (B'.basis i s) X V - ∑ i, (∫ W, B'.Dab Wt s α β f X W *
        B'.basis i s X W) * B'.basis i s X V with hG3def
  have hexp : ∀ V, B'.Dab Wt s α β (B'.projMacro s f) X V -
      B'.projMacro s (B'.Dab Wt s α β f) X V =
      (∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V) + ((∑ q : Fin 5 × Fin N, c2 q *
        B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V) + G3 V) := by
    intro V
    rw [hr, hc2, hG3def]
    exact comm_expand B' Wt hs hf α β X V
  simp_rw [hexp]
  have hc1 : Continuous fun V => ∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X)
  have hc2' : Continuous fun V => ∑ q : Fin 5 × Fin N, c2 q *
      B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V :=
    continuous_finsetSum _ fun q _ => continuous_const.mul
      (cont_Dab_slice B' Wt s (cnt (partsNR (lX α))[q.2.1].2) β (sm_basis B' q.1 s) X)
  have k1 := lint_sq_add_le (G := fun V => (∑ q : Fin 5 × Fin N, c2 q *
        B'.Dab Wt s (cnt (partsNR (lX α))[q.2.1].2) β (B'.basis q.1 s) X V) + G3 V) hc1
  have k2 := lint_sq_add_le (G := G3) hc2'
  refine k1.trans ((add_le_add (mul_le_mul_right hG1 2) (mul_le_mul_right (k2.trans
    (add_le_add (mul_le_mul_right hG2 2) (mul_le_mul_right hG3 2))) 2)).trans (le_of_eq ?_))
  have hcK : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ 2 * K := fun m => mul_nonneg (sq_nonneg _) hK0
  have h4K : 0 ≤ (4 : ℝ) ^ n * K := mul_nonneg (pow_nonneg zero_le_four _) hK0
  have h1 : 0 ≤ C1 := mul_nonneg (hcK _) h4K
  have h2 : 0 ≤ C2 := mul_nonneg (hcK _)
    (add_nonneg (mul_nonneg zero_le_two hK0) (mul_nonneg zero_le_two h4K))
  have h3 : 0 ≤ C3 := mul_nonneg (hcK _) hK0
  have h1' : 0 ≤ 2 * C1 := mul_nonneg zero_le_two h1
  have h2' : 0 ≤ 4 * C2 := mul_nonneg zero_le_four h2
  rw [ENNReal.ofReal_add (add_nonneg h1' h2') (mul_nonneg zero_le_four h3),
    ENNReal.ofReal_add h1' h2',
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat]
  ring

end Background
end KineticTheory.Implosion

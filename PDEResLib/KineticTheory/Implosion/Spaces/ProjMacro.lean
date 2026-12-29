import PDEResLib.KineticTheory.Implosion.Spaces.ProjMacroAux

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
  refine ⟨2 * C1 + 4 * C2 + 4 * C3, fun B' hB' s hs f hf X ↦ ?_⟩
  have hfS : Sm f := hf.1
  by_cases hn : n = 0
  · have hα : α = 0 := MI_eq_zero (by omega)
    have hβ : β = 0 := MI_eq_zero (by omega)
    subst hα hβ
    simp [Dab_zero]
  have hif : (∑ p ∈ miPairs (α.abs + β.abs - 1), if α.abs + β.abs = 0 then (0 : ℝ≥0∞) else
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) =
      ∑ p ∈ miPairs (n - 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) :=
    Finset.sum_congr rfl fun _ _ ↦ ite_eq_right hn
  rw [hif]
  set S := ∑ p ∈ miPairs (n - 1), ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)
  have hS1 : ∀ a : MI, a.abs ≤ n - 1 →
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a 0 f X V ^ 2) ≤ S := by
    intro a ha
    have hmem : (a, (0 : MI)) ∈ miPairs (n - 1) := by
      refine mem_miPairs.2 ?_
      change a.abs + MI.abs 0 ≤ n - 1
      rw [miabs_zero]; omega
    have h := Finset.single_le_sum (f := fun p : MI × MI ↦ ∫⁻ V,
      ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) (fun _ _ ↦ zero_le) hmem
    exact h
  have hS2 : ∀ m ≤ n - 1, ∑ p ∈ miPairs m,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2) ≤ S := fun m hm ↦
    Finset.sum_le_sum_of_subset_of_nonneg (miPairs_mono hm) fun _ _ _ ↦ zero_le
  have hKi : ∀ i : Fin 5, ∀ p ∈ miPairs n,
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.basis i s) X V ^ 2) ≤ ENNReal.ofReal K :=
    fun i p hp ↦ hK B' hB' s hs X i p hp
  have hΦL2 : ∀ i : Fin 5, ∫⁻ V, ENNReal.ofReal (B'.basis i s X V ^ 2) ≤ ENNReal.ofReal K := by
    intro i
    have hmem : ((0 : MI), (0 : MI)) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero])
    have h := hKi i (0, 0) hmem
    simp only [Dab_zero] at h
    exact h
  have hlα : (lX α).length ≤ n := by rw [length_lX]; omega
  have h4 : (4 : ℝ) ^ (lX α).length ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hlα
  -- the three groups
  set r : Fin 5 → ℝ := fun i ↦ ∫ W, ∑ j : Fin N,
      B'.Dab Wt s (cnt (partsNR (lX α))[j.val].1) 0 f X W *
        B'.Dab Wt s (cnt (partsNR (lX α))[j.val].2) 0 (B'.basis i s) X W with hr
  have hG1 : ∫⁻ V, ENNReal.ofReal ((∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V) ^ 2) ≤
      ENNReal.ofReal C1 * S := by
    have hmem : ((0 : MI), β) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero, n])
    have h := lint_sq_sum_le r (fun i V ↦ B'.Dab Wt s 0 β (B'.basis i s) X V)
      (fun i ↦ cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X)
      (fun i ↦ hKi i (0, β) hmem) (E := ENNReal.ofReal (4 ^ n * K) * S) (fun i ↦ by
        refine (coef_rest_le B' Wt s f (lX α) X hlα hfS (sm_basis B' i s)
          (hKi i)).trans ?_
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hK0))
          (hS2 _ (by omega)))
    refine h.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hK0)]
  set c2 : Fin 5 × Fin N → ℝ := fun q ↦
      (∫ W, B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].1) 0 f X W * B'.basis q.1 s X W) +
        ∫ W, ∑ j : Fin (partsNR (partsNR (lX α))[q.2.val].1).length,
          B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.val].1)[j.val].1) 0 f X W *
            B'.Dab Wt s (cnt (partsNR (partsNR (lX α))[q.2.val].1)[j.val].2) 0
              (B'.basis q.1 s) X W with hc2
  have hG2 : ∫⁻ V, ENNReal.ofReal ((∑ q : Fin 5 × Fin N, c2 q *
      B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V) ^ 2) ≤
      ENNReal.ofReal C2 * S := by
    have hcoef : ∀ q : Fin 5 × Fin N, ENNReal.ofReal (c2 q ^ 2) ≤
        ENNReal.ofReal (2 * K + 2 * (4 ^ n * K)) * S := by
      intro q
      obtain ⟨-, -, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem q.2.isLt)
      rw [length_lX] at h3
      set l := (partsNR (lX α))[q.2.val].1
      have hl : l.length ≤ n := by omega
      have e1 := (coef_first_le B' Wt s (cnt l) X hfS (sm_basis B' q.1 s) (hΦL2 q.1)).trans
        (mul_le_mul_right (hS1 (cnt l) (by rw [miabs_cnt]; omega)) (ENNReal.ofReal K))
      have e2 := (coef_rest_le B' Wt s f l X hl hfS (sm_basis B' q.1 s) (hKi q.1)).trans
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
        (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V ^ 2) ≤ ENNReal.ofReal K := by
      intro q
      have hc := cnt_le_of_parts (List.getElem_mem q.2.isLt)
      rw [length_lX] at hc
      have hmem : (cnt (partsNR (lX α))[q.2.val].2, β) ∈ miPairs n := mem_miPairs.2 (by
        change (cnt (partsNR (lX α))[q.2.val].2).abs + β.abs ≤ n
        omega)
      exact hKi q.1 (cnt (partsNR (lX α))[q.2.val].2, β) hmem
    have h := lint_sq_sum_le c2 (fun q V ↦ B'.Dab Wt s
        (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V)
      (fun q ↦ cont_Dab_slice B' Wt s (cnt (partsNR (lX α))[q.2.val].2) β (sm_basis B' q.1 s) X) hψ
        hcoef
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
      (fun i ↦ ∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W)
      (fun i ↦ -∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) with hc3
    set ψ3 : Fin 5 ⊕ Fin 5 → Vel 3 → ℝ := Sum.elim
      (fun i V ↦ B'.Dab Wt s 0 β (B'.basis i s) X V) (fun i V ↦ B'.basis i s X V) with hψ3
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
      · change ENNReal.ofReal ((-∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) ^ 2) ≤ _
        rw [neg_sq, ibp_Dab B' Wt hs hf i α β X, mul_pow, ← pow_mul, mul_comm β.abs 2,
          pow_mul, neg_one_sq, one_pow, one_mul]
        refine (ofReal_sq_integral_mul_le (cont_Dab_slice B' Wt s α 0 hfS X)
          (cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X)).trans ?_
        rw [mul_comm]
        exact mul_le_mul' (hKi i (0, β) hmem) (hS1 α hαn)
    have h := lint_sq_sum_le c3 ψ3 hcont hψb hcb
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
  set G3 : Vel 3 → ℝ := fun V ↦ ∑ i, (∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W) *
      B'.Dab Wt s 0 β (B'.basis i s) X V - ∑ i, (∫ W, B'.Dab Wt s α β f X W *
        B'.basis i s X W) * B'.basis i s X V with hG3def
  have hexp : ∀ V, B'.Dab Wt s α β (B'.projMacro s f) X V -
      B'.projMacro s (B'.Dab Wt s α β f) X V =
      (∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V) + ((∑ q : Fin 5 × Fin N, c2 q *
        B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V) + G3 V) := by
    intro V
    rw [hr, hc2, hG3def]
    exact comm_expand B' Wt hs hf α β X V
  simp_rw [hexp]
  have hc1 : Continuous fun V ↦ ∑ i, r i * B'.Dab Wt s 0 β (B'.basis i s) X V :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (cont_Dab_slice B' Wt s 0 β (sm_basis B' i s) X)
  have hc2' : Continuous fun V ↦ ∑ q : Fin 5 × Fin N, c2 q *
      B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V :=
    continuous_finsetSum _ fun q _ ↦ continuous_const.mul
      (cont_Dab_slice B' Wt s (cnt (partsNR (lX α))[q.2.val].2) β (sm_basis B' q.1 s) X)
  have k1 := lint_sq_add_le (G := fun V ↦ (∑ q : Fin 5 × Fin N, c2 q *
        B'.Dab Wt s (cnt (partsNR (lX α))[q.2.val].2) β (B'.basis q.1 s) X V) + G3 V) hc1
  have k2 := lint_sq_add_le (G := G3) hc2'
  refine k1.trans ((add_le_add (mul_le_mul_right hG1 2) (mul_le_mul_right (k2.trans
    (add_le_add (mul_le_mul_right hG2 2) (mul_le_mul_right hG3 2))) 2)).trans (le_of_eq ?_))
  have hcK : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ 2 * K := fun m ↦ mul_nonneg (sq_nonneg _) hK0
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

/-- **Lemma C.10 (3), (C.14)**: `R_{α,β} = D_{α,β} P_M f − P_M D_{α,β} f` satisfies
`‖R_{α,β}‖_{Y_η} ≲ ‖D^{<|α|+|β|} f‖_{Y_η}` (from the pointwise bound (C.12),
`SpAux.projMacro_comm_L2`, after integration in `X` with weight `⟨X⟩^η`). -/
theorem commutator_projMacro_Y (α β : MI) (η : ℝ) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s,
    0 ≤ s → ∀ f : PhaseFn, IsPhaseRegular η f →
      YNormSq η (fun X V ↦ B'.Dab Wt s α β (B'.projMacro s f) X V -
          B'.projMacro s (B'.Dab Wt s α β f) X V) ≤
        ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          if α.abs + β.abs = 0 then 0 else YNormSq η (B'.Dab Wt s p.1 p.2 f) := by
  obtain ⟨C, hC⟩ := SpAux.projMacro_comm_L2 B Wt α β η
  refine ⟨C, fun B' hB' s hs f hf ↦ ?_⟩
  have hSm : PhaseCalc.Sm f := hf.1
  have hJ : Measurable (fun X : Vel 3 ↦ ENNReal.ofReal (bracket X ^ η)) :=
    ENNReal.measurable_ofReal.comp (contDiff_bracket_rpow η).continuous.measurable
  have hmeas : ∀ p ∈ miPairs (α.abs + β.abs - 1), Measurable (fun X ↦
      if α.abs + β.abs = 0 then 0 else ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) := by
    intro p _
    split_ifs
    · exact measurable_const
    · refine hJ.mul (Measurable.lintegral_prod_right' (f := fun q : Vel 3 × Vel 3 ↦
        ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f q.1 q.2 ^ 2)) ?_)
      exact ENNReal.measurable_ofReal.comp
        ((SpAux.continuous_Dab B' Wt s p.1 p.2 hSm).pow 2).measurable
  calc YNormSq η _ ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal C *
        ∑ p ∈ miPairs (α.abs + β.abs - 1), if α.abs + β.abs = 0 then 0 else
          ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) :=
        lintegral_mono fun X ↦ by gcongr; exact hC B' hB' s hs f hf X
    _ = ∫⁻ X, ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          (if α.abs + β.abs = 0 then 0 else ENNReal.ofReal (bracket X ^ η) *
            ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 f X V ^ 2)) := by
        congr 1; funext X
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp [YNormSq]

namespace FMAux

open PhaseCalc

/-- `V`-derivatives of a phase function only see the slice `g(X, ·)`. -/
theorem ddL_eV_slice {g : PhaseFn} (hg : Sm g) (l : List (Fin 3)) (X V : Vel 3) :
    ddL (l.map eV) g X V = dXL l (g X) V := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    have hfun : (ddL (l.map eV) g X) = dXL l (g X) := funext fun W ↦ ih W
    change fderiv ℝ (jt (ddL (l.map eV) g)) (X, V) (eV i) =
      fderiv ℝ (dXL l (g X)) V (EuclideanSpace.single i 1)
    rw [eV, fderiv_jt_apply (hg.ddLs _), map_zero, zero_add, hfun]

/-- Directional derivatives of `w ↦ h(U + c w)`. -/
theorem dXL_affine {h : Vel 3 → ℝ} (hh : ContDiff ℝ ∞ h) (U : Vel 3) (c : ℝ)
    (l : List (Fin 3)) (w : Vel 3) :
    dXL l (fun w ↦ h (U + c • w)) w = c ^ l.length * dXL l h (U + c • w) := by
  induction l generalizing w with
  | nil => simp [dXL]
  | cons i l ih =>
    have hfun : dXL l (fun w ↦ h (U + c • w)) = fun w ↦ c ^ l.length * dXL l h (U + c • w) :=
      funext ih
    change fderiv ℝ (dXL l (fun w ↦ h (U + c • w))) w (EuclideanSpace.single i 1) =
      c ^ (l.length + 1) * fderiv ℝ (dXL l h) (U + c • w) (EuclideanSpace.single i 1)
    have hd : DifferentiableAt ℝ (dXL l h) (U + c • w) :=
      ((contDiff_dXL hh l).differentiable (by simp)) _
    have ha : HasFDerivAt (fun w : Vel 3 ↦ U + c • w) (c • ContinuousLinearMap.id ℝ (Vel 3)) w :=
      ((hasFDerivAt_id w).const_smul c).const_add U
    have hc := (hd.hasFDerivAt.comp w ha).const_mul (c ^ l.length)
    rw [hfun, show (fun w ↦ c ^ l.length * dXL l h (U + c • w)) =
      (fun y ↦ c ^ l.length * (dXL l h ∘ fun w ↦ U + c • w) y) from rfl, hc.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, map_smul, pow_succ]
    ring

/-- Gaussian decay: `⟨w⟩^N µ(w)^{1/2}` is bounded. -/
theorem bracket_pow_sqrt_mu_le (N : ℕ) : ∃ C : ℝ, ∀ w : Vel 3, bracket w ^ N * √(mu w) ≤ C := by
  obtain ⟨φ, hφ⟩ := isSchwartzFn_mu
  obtain ⟨C0, hC0⟩ := φ.decay 0 0
  obtain ⟨C1, hC1⟩ := φ.decay (2 * N) 0
  refine ⟨√(2 ^ (2 * N) * (C0 + C1)), fun w ↦ ?_⟩
  have hmu : mu w = φ w := by rw [hφ]
  have hm0 : 0 ≤ mu w := by unfold mu maxwellian; positivity
  have h0 := hC0.2 w
  have h1 := hC1.2 w
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0 h1
  rw [← hmu, abs_of_nonneg hm0] at h0 h1
  have hJ := bracket_pos w
  have hj : bracket w ≤ 1 + ‖w‖ := bracket_le_one_add w
  have hb : bracket w ^ (2 * N) ≤ 2 ^ (2 * N) * (1 + ‖w‖ ^ (2 * N)) := by
    calc bracket w ^ (2 * N) ≤ (1 + ‖w‖) ^ (2 * N) := by gcongr
      _ ≤ 2 ^ (2 * N) * (1 + ‖w‖ ^ (2 * N)) := by
        rcases le_total ‖w‖ 1 with h | h
        · calc (1 + ‖w‖) ^ (2 * N) ≤ 2 ^ (2 * N) := by gcongr; linarith
            _ ≤ 2 ^ (2 * N) * (1 + ‖w‖ ^ (2 * N)) := by
              nlinarith [pow_nonneg (norm_nonneg w) (2 * N),
                pow_pos (two_pos : (0 : ℝ) < 2) (2 * N)]
        · calc (1 + ‖w‖) ^ (2 * N) ≤ (2 * ‖w‖) ^ (2 * N) := by gcongr; linarith
            _ = 2 ^ (2 * N) * ‖w‖ ^ (2 * N) := mul_pow _ _ _
            _ ≤ 2 ^ (2 * N) * (1 + ‖w‖ ^ (2 * N)) := by gcongr; linarith
  have key : (bracket w ^ N * √(mu w)) ^ 2 ≤ 2 ^ (2 * N) * (C0 + C1) := by
    rw [mul_pow, Real.sq_sqrt hm0, ← pow_mul, mul_comm N 2]
    calc bracket w ^ (2 * N) * mu w ≤ 2 ^ (2 * N) * (1 + ‖w‖ ^ (2 * N)) * mu w := by gcongr
      _ = 2 ^ (2 * N) * (mu w + ‖w‖ ^ (2 * N) * mu w) := by ring
      _ ≤ 2 ^ (2 * N) * (C0 + C1) := by gcongr
  calc bracket w ^ N * √(mu w) = √((bracket w ^ N * √(mu w)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt key

/-- A smooth function whose coordinate derivatives are bounded by `⟨w⟩^N µ(w)^{1/2}` is
Schwartz. -/
theorem isSchwartzFn_of_bound {h : Vel 3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hb : ∀ l : List (Fin 3), ∃ K : ℝ, ∃ N : ℕ, ∀ w, |dXL l h w| ≤ K * bracket w ^ N * √(mu w)) :
    IsSchwartzFn h := by
  refine ⟨⟨h, hh, fun k n ↦ ?_⟩, rfl⟩
  choose K N hK using fun r : Fin n → Fin 3 ↦ hb (List.ofFn r)
  choose Cm hCm using fun r : Fin n → Fin 3 ↦ bracket_pow_sqrt_mu_le (k + N r)
  refine ⟨∑ r, |K r| * |Cm r|, fun w ↦ ?_⟩
  have h1 := norm_le_sum_basis (iteratedFDeriv ℝ n h w)
  simp_rw [← dXL_ofFn hh] at h1
  have hJ := bracket_pos w
  have hw : ‖w‖ ^ k ≤ bracket w ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket w) k
  calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ n h w‖
      ≤ bracket w ^ k * ∑ r : Fin n → Fin 3, |dXL (List.ofFn r) h w| := by
        gcongr
    _ = ∑ r : Fin n → Fin 3, bracket w ^ k * |dXL (List.ofFn r) h w| := Finset.mul_sum _ _ _
    _ ≤ ∑ r : Fin n → Fin 3, |K r| * |Cm r| := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have e1 := hK r w
        have e2 := hCm r w
        have hs : 0 ≤ √(mu w) := Real.sqrt_nonneg _
        calc bracket w ^ k * |dXL (List.ofFn r) h w| ≤ bracket w ^ k * (|K r| * bracket w ^ N r *
            √(mu w)) := by
              gcongr
              exact e1.trans (by gcongr; exact le_abs_self _)
          _ = |K r| * (bracket w ^ (k + N r) * √(mu w)) := by rw [pow_add]; ring
          _ ≤ |K r| * |Cm r| := by gcongr; exact e2.trans (le_abs_self _)

end FMAux

namespace FMAux

open PhaseCalc

/-- Derivatives of phase-regular functions are phase-regular. -/
theorem regular_pdXV {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (α β : MI) :
    IsPhaseRegular η (pdXV α β g) := by
  have hS : Sm g := hg.1
  refine ⟨(show Sm (pdXV α β g) by rw [pdXV_eq hS]; exact hS.ddLs _), fun α' β' m ↦ ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun X ↦ lintegral_mono fun V ↦ ?_) (hg.2 (α + α')
    (β + β') m)
  rw [pdXV_pdXV hS]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ := one_le_bracket X
  have h1 : bracket X ^ (η + 2 * (α'.abs : ℝ)) ≤ bracket X ^ (η + 2 * ((α + α').abs : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hJ ?_
    rw [miabs_add]; push_cast; linarith [(Nat.cast_nonneg α.abs : (0 : ℝ) ≤ α.abs)]
  have h2 : 0 ≤ bracket V ^ m * pdXV (α + α') (β + β') g X V ^ 2 :=
    mul_nonneg (pow_nonneg (bracket_pos V).le _) (sq_nonneg _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- `C̄_s^{|l|} ∂^l_V D_{a,b} g = D_{a, b + cnt l} g`. -/
theorem dXL_slice_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) {g : PhaseFn} (hg : Sm g)
    (a b : MI) (l : List (Fin 3)) (X V : Vel 3) :
    B'.Cs s X ^ l.length * dXL l (B'.Dab Wt s a b g X) V = B'.Dab Wt s a (b + cnt l) g X V := by
  have hw : ContDiff ℝ ∞ (fun Y ↦ Wt.φ Y ^ a.abs * B'.Cs s Y ^ b.abs) :=
    (Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _)
  have hP : Sm (pdXV a b g) := by rw [pdXV_eq hg]; exact hg.ddLs _
  have e : B'.Dab Wt s a b g = mulX (fun Y ↦ Wt.φ Y ^ a.abs * B'.Cs s Y ^ b.abs)
      (pdXV a b g) := rfl
  rw [← ddL_eV_slice (sm_Dab B' Wt s a b hg), e, ddL_eV_mulX (hw.differentiable (by simp)) hP,
    ddL_eV_pdXV hg]
  simp only [mulX, Dab, miabs_add, miabs_cnt, pow_add]
  ring

/-- `B'.Vring s X (B'.Ubar X + B'.Cs s X • w)` equals `w`. -/
theorem Vring_affine (B' : Background) (s : ℝ) (X w : Vel 3) :
    B'.Vring s X (B'.Ubar X + B'.Cs s X • w) = w := by
  simp only [Vring, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (B'.Cs_pos s X).ne', one_smul]

/-- `√(B'.M1 s X (B'.Ubar X + B'.Cs s X • w))` equals `√((B'.Cs s X)⁻¹ ^ 3) * √(mu w)`. -/
theorem sqrtM1_affine (B' : Background) (s : ℝ) (X w : Vel 3) :
    √(B'.M1 s X (B'.Ubar X + B'.Cs s X • w)) = √((B'.Cs s X)⁻¹ ^ 3) * √(mu w) := by
  rw [B'.M1_eq_mu, Vring_affine, Real.sqrt_mul (by have := B'.Cs_pos s X; positivity)]

/-- The rescaled weighted derivatives of the basis are Schwartz. -/
theorem isSchwartzFn_Dab_basis (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin 5) (a b : MI) (X : Vel 3) :
    IsSchwartzFn (fun w ↦ B'.Dab Wt s a b (B'.basis i s) X (B'.Ubar X + B'.Cs s X • w)) := by
  have hΦ := sm_basis B' i s
  have hψ : ContDiff ℝ ∞ (B'.Dab Wt s a b (B'.basis i s) X) :=
    contDiff_slice (sm_Dab B' Wt s a b hΦ) X
  have haff : ContDiff ℝ ∞ (fun w : Vel 3 ↦ B'.Ubar X + B'.Cs s X • w) :=
    contDiff_const.add (contDiff_id.const_smul _)
  refine isSchwartzFn_of_bound (hψ.comp haff) fun l ↦ ?_
  obtain ⟨K, hK0, hK⟩ := Dab_basis_le B' Wt i a (b + cnt l)
  refine ⟨K * √((B'.Cs s X)⁻¹ ^ 3), 2 * (a.abs + (b + cnt l).abs + 2), fun w ↦ ?_⟩
  have h := dXL_affine hψ (B'.Ubar X) (B'.Cs s X) l w
  rw [h, dXL_slice_Dab B' Wt s hΦ a b l]
  refine (hK B' ⟨rfl, rfl⟩ s hs X _).trans (le_of_eq ?_)
  rw [Vring_affine, sqrtM1_affine]
  ring

/-- The rescaled weighted derivatives of a phase-regular function are Schwartz. -/
theorem isSchwartzFn_Dab_reg (B' : Background) (Wt : SpatialWeight) (s : ℝ) {η : ℝ}
    {f : PhaseFn} (hf : IsPhaseRegular η f) (a b : MI) (X : Vel 3) :
    IsSchwartzFn (fun w ↦ B'.Dab Wt s a b f X (B'.Ubar X + B'.Cs s X • w)) := by
  have h := isSchwartzFn_comp_smul (isSchwartzFn_comp_add ((regular_pdXV hf a b).schwartzFn X)
    (B'.Ubar X)) (B'.Cs_pos s X).ne'
  have h2 := isSchwartzFn_const_mul h (Wt.φ X ^ a.abs * B'.Cs s X ^ b.abs)
  have e : (fun w ↦ Wt.φ X ^ a.abs * B'.Cs s X ^ b.abs *
      pdXV a b f X (B'.Cs s X • w + B'.Ubar X)) =
      fun w ↦ B'.Dab Wt s a b f X (B'.Ubar X + B'.Cs s X • w) := by
    funext w; simp only [Dab, add_comm (B'.Cs s X • w)]
  rw [← e]; exact h2

/-- `(fun _ : Vel 3 ↦ (0 : ℝ))` is a Schwartz function. -/
theorem isSchwartzFn_zero : IsSchwartzFn (fun _ : Vel 3 ↦ (0 : ℝ)) := ⟨0, rfl⟩

/-- If `f` is a Schwartz function and `g` is a Schwartz function, then the map `fun w ↦ f w + g
w` is a Schwartz function. -/
theorem isSchwartzFn_add {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) :
    IsSchwartzFn (fun w ↦ f w + g w) := by
  obtain ⟨φ, rfl⟩ := hf; obtain ⟨ψ, rfl⟩ := hg
  exact ⟨φ + ψ, rfl⟩

/-- If `∀ i, IsSchwartzFn (f i)`, then `(fun w ↦ ∑ i ∈ S, f i w)` is a Schwartz function. -/
theorem isSchwartzFn_sum {ι : Type*} (S : Finset ι) {f : ι → Vel 3 → ℝ}
    (hf : ∀ i, IsSchwartzFn (f i)) : IsSchwartzFn (fun w ↦ ∑ i ∈ S, f i w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isSchwartzFn_zero
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isSchwartzFn_add (hf a) ih

/-- `‖Σ_t gₜ‖_σ ≤ Σ_t ‖gₜ‖_σ` for Schwartz `gₜ` (reference dissipation norm). -/
theorem dissNorm_sum_le (Q : CollisionOperator) {ι : Type*} (S : Finset ι) {g : ι → Vel 3 → ℝ}
    (hg : ∀ t, IsSchwartzFn (g t)) :
    Q.dissNormSq (fun w ↦ ∑ t ∈ S, g t w) ^ (1 / 2 : ℝ) ≤
      ∑ t ∈ S, Q.dissNormSq (g t) ^ (1 / 2 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : Q.dissNormSq (fun _ : Vel 3 ↦ (0 : ℝ)) = 0 := by
      have h := Q.dissNormSq_smul 0 (fun _ : Vel 3 ↦ (0 : ℝ))
      rw [zero_smul] at h
      exact (show (fun _ : Vel 3 ↦ (0 : ℝ)) = 0 from rfl) ▸ (h.trans (by simp))
    simp only [Finset.sum_empty, h0]
    simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (Q.dissNorm_add_le (hg a) (isSchwartzFn_sum S hg)).trans (add_le_add le_rfl ih)

end FMAux

namespace FMAux

open PhaseCalc

/-- `(y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)` equals `y`. -/
theorem ennreal_sqrt_sq (y : ℝ≥0∞) : (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := by
  rw [← ENNReal.rpow_mul]; norm_num

/-- The local `σ`-norm of a finite combination. -/
theorem sigma_sum_le (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3) {ι : Type*}
    [Fintype ι] (c : ι → ℝ) (ψ : ι → Vel 3 → ℝ)
    (hψ : ∀ t, IsSchwartzFn (fun w ↦ ψ t (B'.Ubar X + B'.Cs s X • w))) :
    B'.sigmaNormSq Q s X (fun V ↦ ∑ t, c t * ψ t V) ≤
      (Fintype.card ι : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) * B'.sigmaNormSq Q s X (ψ t) := by
  unfold sigmaNormSq
  set A := ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 6))
  set g : ι → Vel 3 → ℝ := fun t w ↦ c t * ψ t (B'.Ubar X + B'.Cs s X • w)
  have hg : ∀ t, IsSchwartzFn (g t) := fun t ↦ isSchwartzFn_const_mul (hψ t) (c t)
  have hgd : ∀ t, Q.dissNormSq (g t) = ENNReal.ofReal (c t ^ 2) *
      Q.dissNormSq (fun w ↦ ψ t (B'.Ubar X + B'.Cs s X • w)) := fun t ↦
    Q.dissNormSq_smul (c t) _
  have h1 := dissNorm_sum_le Q Finset.univ hg
  set x : ι → ℝ≥0∞ := fun t ↦ Q.dissNormSq (g t) ^ (1 / 2 : ℝ)
  have h2 : Q.dissNormSq (fun w ↦ ∑ t, g t w) ≤ (Fintype.card ι : ℝ≥0∞) * ∑ t, x t ^ (2 : ℝ) := by
    calc Q.dissNormSq (fun w ↦ ∑ t, g t w)
        = (Q.dissNormSq (fun w ↦ ∑ t, g t w) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          (ennreal_sqrt_sq _).symm
      _ ≤ (∑ t, x t) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
      _ ≤ (Finset.univ.card : ℝ≥0∞) ^ ((2 : ℝ) - 1) * ∑ t, x t ^ (2 : ℝ) :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ x (by norm_num)
      _ = _ := by rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, Finset.card_univ]
  have hx : ∀ t, x t ^ (2 : ℝ) = ENNReal.ofReal (c t ^ 2) *
      Q.dissNormSq (fun w ↦ ψ t (B'.Ubar X + B'.Cs s X • w)) := fun t ↦ by
    simp only [x]; rw [ennreal_sqrt_sq, hgd]
  simp_rw [hx] at h2
  calc A * Q.dissNormSq (fun W ↦ ∑ t, c t * ψ t (B'.Ubar X + B'.Cs s X • W))
      ≤ A * ((Fintype.card ι : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) *
          Q.dissNormSq (fun w ↦ ψ t (B'.Ubar X + B'.Cs s X • w))) := by gcongr
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Uniform pointwise bounds for the weighted derivatives of the basis up to order `n`. -/
theorem Dab_basis_unif (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V i, ∀ p ∈ miPairs n,
      |B'.Dab Wt s p.1 p.2 (B'.basis i s) X V| ≤
        K * bracket (B'.Vring s X V) ^ (2 * (n + 2)) * √(B'.M1 s X V) := by
  choose K hK0 hK using fun q : Fin 5 × (MI × MI) ↦ Dab_basis_le B Wt q.1 q.2.1 q.2.2
  refine ⟨∑ i : Fin 5, ∑ p ∈ miPairs n, K (i, p), Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hK0 _, fun B' hB' s hs X V i p hp ↦ ?_⟩
  have hpn := mem_miPairs.1 hp
  have hKle : K (i, p) ≤ ∑ i : Fin 5, ∑ p ∈ miPairs n, K (i, p) := by
    have h1 : K (i, p) ≤ ∑ q ∈ miPairs n, K (i, q) :=
      Finset.single_le_sum (f := fun q ↦ K (i, q)) (fun _ _ ↦ hK0 _) hp
    exact h1.trans (Finset.single_le_sum (f := fun j ↦ ∑ q ∈ miPairs n, K (j, q))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hK0 _) (Finset.mem_univ i))
  have hJ1 : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
  refine (hK (i, p) B' hB' s hs X V).trans ?_
  have hpow : bracket (B'.Vring s X V) ^ (2 * (p.1.abs + p.2.abs + 2)) ≤
      bracket (B'.Vring s X V) ^ (2 * (n + 2)) := pow_le_pow_right₀ hJ1 (by omega)
  have hs0 : 0 ≤ √(B'.M1 s X V) := Real.sqrt_nonneg _
  have hK00 := hK0 (i, p)
  have hS0 : 0 ≤ ∑ i : Fin 5, ∑ p ∈ miPairs n, K (i, p) := hK00.trans hKle
  exact mul_le_mul (mul_le_mul hKle hpow (by positivity) hS0) le_rfl hs0 (by positivity)

end FMAux

namespace FMAux

open PhaseCalc

/-- `B'.Cs s X ^ (γ + 6) * (B'.Cs s X)⁻¹ ^ 3` equals `B'.Cs s X ^ (γ + 3)`. -/
theorem Cs_rpow_split (B' : Background) (s γ : ℝ) (X : Vel 3) :
    B'.Cs s X ^ (γ + 6) * (B'.Cs s X)⁻¹ ^ 3 = B'.Cs s X ^ (γ + 3) := by
  have hC := B'.Cs_pos s X
  rw [show γ + 6 = (γ + 3) + (3 : ℕ) by push_cast; ring, Real.rpow_add hC, Real.rpow_natCast,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow, mul_one]

/-- **(C.27)-type bound**: `‖D_{α,β}Φᵢ‖²_σ ≲ C̄_s^{γ+3}`, uniformly. -/
theorem sigma_Dab_basis_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (n : ℕ) : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X i, ∀ p ∈ miPairs n,
      B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 (B'.basis i s) X) ≤
        ENNReal.ofReal Cψ * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) := by
  obtain ⟨K, hK0, hK⟩ := Dab_basis_unif B Wt (n + 1)
  obtain ⟨CH, hCH, hH⟩ := Q.dissNormSq_le_H1
  set N0 := ⌈|Q.gain|⌉₊
  set M := 2 * (n + 1 + 2)
  have hMf := lintegral_bracket_pow_mu_lt_top (M + N0)
  set Mμ := (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (M + N0)) * mu w)).toReal
  refine ⟨CH * (10 * K ^ 2) * Mμ, by positivity, fun B' hB' s hs X i p hp ↦ ?_⟩
  have hC := B'.Cs_pos s X
  set U := B'.Ubar X
  set c := B'.Cs s X
  set ψ := B'.Dab Wt s p.1 p.2 (B'.basis i s) X
  set ψt : Vel 3 → ℝ := fun w ↦ ψ (U + c • w)
  have hΦ := sm_basis B' i s
  have hψS : IsSchwartzFn ψt := isSchwartzFn_Dab_basis B' Wt hs i p.1 p.2 X
  have hψc : ContDiff ℝ ∞ ψ := contDiff_slice (sm_Dab B' Wt s p.1 p.2 hΦ) X
  set E : Vel 3 → ℝ := fun w ↦ bracket w ^ M * √(c⁻¹ ^ 3) * √(mu w)
  have hE0 : ∀ w, 0 ≤ E w := fun w ↦ by
    have := bracket_pos w; positivity
  have hpn := mem_miPairs.1 hp
  have hb0 : ∀ w, |ψt w| ≤ K * E w := by
    intro w
    have h := hK B' hB' s hs X (U + c • w) i p (mem_miPairs.2 (by omega))
    rw [Vring_affine, sqrtM1_affine] at h
    refine h.trans (le_of_eq ?_)
    simp only [E]; ring
  have hb1 : ∀ w (k : Fin 3), |fderiv ℝ ψt w (EuclideanSpace.single k 1)| ≤ K * E w := by
    intro w k
    have e1 := dXL_affine hψc U c [k] w
    have e2 := dXL_slice_Dab B' Wt s hΦ p.1 p.2 [k] X (U + c • w)
    simp only [List.length_singleton, pow_one] at e1 e2
    have e3 : fderiv ℝ ψt w (EuclideanSpace.single k 1) =
        B'.Dab Wt s p.1 (p.2 + cnt [k]) (B'.basis i s) X (U + c • w) := by
      rw [← e2, ← e1]; rfl
    rw [e3]
    have hmem : (p.1, p.2 + cnt [k]) ∈ miPairs (n + 1) := by
      refine mem_miPairs.2 ?_
      change p.1.abs + (p.2 + cnt [k]).abs ≤ n + 1
      rw [miabs_add, miabs_cnt]; simp; omega
    have h := hK B' hB' s hs X (U + c • w) i _ hmem
    rw [Vring_affine, sqrtM1_affine] at h
    refine h.trans (le_of_eq ?_)
    simp only [E]; ring
  have hpt : ∀ w : Vel 3, bracket w ^ Q.gain * (ψt w ^ 2 + ‖fderiv ℝ ψt w‖ ^ 2) ≤
      10 * K ^ 2 * c⁻¹ ^ 3 * (bracket w ^ (2 * (M + N0)) * mu w) := by
    intro w
    have hJ := bracket_pos w
    have hn1 : ‖fderiv ℝ ψt w‖ ≤ 3 * (K * E w) := by
      refine (norm_clm_le_sum _).trans ?_
      calc ∑ k : Fin 3, |fderiv ℝ ψt w (EuclideanSpace.single k 1)| ≤ ∑ _k : Fin 3, K * E w :=
            Finset.sum_le_sum fun k _ ↦ hb1 w k
        _ = 3 * (K * E w) := by simp
    have h0 : ψt w ^ 2 ≤ (K * E w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb0 w) 2
    have h1 : ‖fderiv ℝ ψt w‖ ^ 2 ≤ (3 * (K * E w)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hE2 : E w ^ 2 = bracket w ^ (2 * M) * c⁻¹ ^ 3 * mu w := by
      simp only [E]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by unfold mu maxwellian; positivity), ← pow_mul, mul_comm M 2]
    have hg := bracket_rpow_le_pow w Q.gain
    have hmu : 0 ≤ mu w := by unfold mu maxwellian; positivity
    calc bracket w ^ Q.gain * (ψt w ^ 2 + ‖fderiv ℝ ψt w‖ ^ 2)
        ≤ bracket w ^ (2 * N0) * (10 * K ^ 2 * E w ^ 2) := by
          have hs : ψt w ^ 2 + ‖fderiv ℝ ψt w‖ ^ 2 ≤ 10 * K ^ 2 * E w ^ 2 := by nlinarith [h0, h1]
          exact mul_le_mul hg hs (by positivity) (by positivity)
      _ = _ := by rw [hE2, show 2 * (M + N0) = 2 * M + 2 * N0 by ring, pow_add]; ring
  calc B'.sigmaNormSq Q s X ψ = ENNReal.ofReal (c ^ (Q.γ + 6)) * Q.dissNormSq ψt := rfl
    _ ≤ ENNReal.ofReal (c ^ (Q.γ + 6)) * (ENNReal.ofReal CH * ∫⁻ w, ENNReal.ofReal
          (bracket w ^ Q.gain * (ψt w ^ 2 + ‖fderiv ℝ ψt w‖ ^ 2))) := by
        gcongr; exact hH ψt hψS
    _ ≤ ENNReal.ofReal (c ^ (Q.γ + 6)) * (ENNReal.ofReal CH * ∫⁻ w, ENNReal.ofReal
          (10 * K ^ 2 * c⁻¹ ^ 3) * ENNReal.ofReal (bracket w ^ (2 * (M + N0)) * mu w)) := by
        gcongr with w
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((hpt w).trans (le_of_eq (by ring)))
    _ = ENNReal.ofReal (CH * (10 * K ^ 2) * Mμ) * ENNReal.ofReal (c ^ (Q.γ + 3)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_toReal hMf.ne,
          ← Cs_rpow_split B' s Q.γ X]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Mμ, c]
        ring

end FMAux

namespace FMAux

open PhaseCalc

/-- `B'.Vring s X` is continuous. -/
theorem continuous_Vring_slice (B' : Background) (s : ℝ) (X : Vel 3) :
    Continuous (B'.Vring s X) := by
  unfold Vring
  fun_prop

/-- `B'.Cs s X ^ 3 * B'.Cs s X ^ (γ + 3)` equals `B'.Cs s X ^ (γ + 6)`. -/
theorem Cs_three_mul (B' : Background) (s γ : ℝ) (X : Vel 3) :
    B'.Cs s X ^ 3 * B'.Cs s X ^ (γ + 3) = B'.Cs s X ^ (γ + 6) := by
  have hC := B'.Cs_pos s X
  rw [← Cs_rpow_split B' s γ X, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hC.ne', one_pow,
    mul_one]

/-- **(C.30)-type bound for the coefficients**: `|⟨Σ gₜ χₜ⟩_V|² C̄_s^{γ+3} ≲ Σ ‖gₜ‖²_σ` for
Gaussian-bounded `χₜ` (`Λ`-weighted Cauchy–Schwarz and `gain_le_dissNormSq`). -/
theorem coef_sigma_le (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3) {ι : Type*}
    (S : Finset ι) (g χ : ι → Vel 3 → ℝ)
    (hgS : ∀ t, IsSchwartzFn (fun w ↦ g t (B'.Ubar X + B'.Cs s X • w)))
    (hgc : ∀ t, Continuous (g t)) (hχc : ∀ t, Continuous (χ t)) {Kχ : ℝ}
    {m : ℕ} (hχ : ∀ t V, |χ t V| ≤ Kχ * bracket (B'.Vring s X V) ^ m * √(B'.M1 s X V))
    {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ g, IsSchwartzFn g →
      ∫⁻ v, ENNReal.ofReal (bracket v ^ Q.gain * g v ^ 2) ≤ ENNReal.ofReal Cg * Q.dissNormSq g)
    {Mμ : ℝ} (hMμ : ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w) ≤
      ENNReal.ofReal Mμ) :
    ENNReal.ofReal ((∫ V, ∑ t ∈ S, g t V * χ t V) ^ 2) *
        ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) ≤
      ENNReal.ofReal (S.card * (Cg * Kχ ^ 2 * Mμ)) * ∑ t ∈ S, B'.sigmaNormSq Q s X (g t) := by
  have hC := B'.Cs_pos s X
  set U := B'.Ubar X
  set c := B'.Cs s X
  set ρ : Vel 3 → ℝ := fun V ↦ bracket (B'.Vring s X V) ^ Q.gain
  have hρ : ∀ V, 0 < ρ V := fun V ↦ Real.rpow_pos_of_pos (bracket_pos _) _
  have hρc : Continuous ρ := (contDiff_bracket_rpow Q.gain).continuous.comp
    (continuous_Vring_slice B' s X)
  set g' : ι → Vel 3 → ℝ := fun t V ↦ √(ρ V) * g t V
  set χ' : ι → Vel 3 → ℝ := fun t V ↦ χ t V / √(ρ V)
  have he : ∀ V, ∑ t ∈ S, g t V * χ t V = ∑ t ∈ S, g' t V * χ' t V := fun V ↦
    Finset.sum_congr rfl fun t _ ↦ by
      have := Real.sqrt_pos.2 (hρ V)
      simp only [g', χ']; field_simp
  simp_rw [he]
  have h := ofReal_sq_integral_sum_le S g' χ' (fun t ↦ (hρc.sqrt).mul (hgc t))
    (fun t ↦ (hχc t).div hρc.sqrt fun V ↦ (Real.sqrt_pos.2 (hρ V)).ne')
  have hA : ∀ t, ∫⁻ V, ENNReal.ofReal (g' t V ^ 2) ≤ ENNReal.ofReal (c ^ 3) *
      (ENNReal.ofReal Cg * Q.dissNormSq (fun w ↦ g t (U + c • w))) := by
    intro t
    rw [lintegral_affine hC U]
    gcongr
    refine le_of_eq_of_le (lintegral_congr fun w ↦ ?_) (hCg _ (hgS t))
    simp only [g', ρ]
    rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (bracket_pos _).le _), Vring_affine]
  have hB : ∀ t, ∫⁻ V, ENNReal.ofReal (χ' t V ^ 2) ≤ ENNReal.ofReal (Kχ ^ 2) *
      ENNReal.ofReal Mμ := by
    intro t
    rw [lintegral_affine hC U]
    calc ENNReal.ofReal (c ^ 3) * ∫⁻ w, ENNReal.ofReal (χ' t (U + c • w) ^ 2)
        ≤ ENNReal.ofReal (c ^ 3) * ∫⁻ w, ENNReal.ofReal (Kχ ^ 2 * c⁻¹ ^ 3) *
            ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w) := by
          gcongr with w
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hJ := bracket_pos w
          have hχw := hχ t (U + c • w)
          rw [Vring_affine, sqrtM1_affine] at hχw
          have hmu : 0 ≤ mu w := by unfold mu maxwellian; positivity
          have hρw : ρ (U + c • w) = bracket w ^ Q.gain := by simp only [ρ]; rw [Vring_affine]
          simp only [χ']
          rw [div_pow, Real.sq_sqrt (hρ _).le, hρw, div_eq_mul_inv, ← Real.rpow_neg hJ.le]
          have hg := bracket_rpow_le_pow w (-Q.gain)
          rw [abs_neg] at hg
          have hsq : χ t (U + c • w) ^ 2 ≤ Kχ ^ 2 * (bracket w ^ (2 * m) * c⁻¹ ^ 3 * mu w) := by
            rw [← sq_abs]
            refine (pow_le_pow_left₀ (abs_nonneg _) hχw 2).trans (le_of_eq ?_)
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hmu,
              ← pow_mul, mul_comm m 2]
            ring
          calc χ t (U + c • w) ^ 2 * bracket w ^ (-Q.gain)
              ≤ Kχ ^ 2 * (bracket w ^ (2 * m) * c⁻¹ ^ 3 * mu w) * bracket w ^ (2 * ⌈|Q.gain|⌉₊) :=
                mul_le_mul hsq hg (by positivity) (by positivity)
            _ = _ := by rw [show 2 * (m + ⌈|Q.gain|⌉₊) = 2 * m + 2 * ⌈|Q.gain|⌉₊ by ring,
                  pow_add]; ring
      _ ≤ ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal (Kχ ^ 2 * c⁻¹ ^ 3) * ENNReal.ofReal Mμ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  calc ENNReal.ofReal ((∫ V, ∑ t ∈ S, g' t V * χ' t V) ^ 2) * ENNReal.ofReal (c ^ (Q.γ + 3))
      ≤ ((S.card : ℝ≥0∞) * ∑ t ∈ S, (ENNReal.ofReal (c ^ 3) * (ENNReal.ofReal Cg *
          Q.dissNormSq (fun w ↦ g t (U + c • w)))) * (ENNReal.ofReal (Kχ ^ 2) *
            ENNReal.ofReal Mμ)) * ENNReal.ofReal (c ^ (Q.γ + 3)) := by
        gcongr
        refine h.trans ?_
        gcongr with t
        · exact hA t
        · exact hB t
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show B'.sigmaNormSq Q s X (g t) = ENNReal.ofReal (c ^ (Q.γ + 6)) *
          Q.dissNormSq (fun w ↦ g t (U + c • w)) from rfl, ← Cs_three_mul B' s Q.γ X,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

end FMAux

namespace FMAux

open PhaseCalc

/-- The squared coefficient is bounded by the local collision dissipation with the stated cutoff
and Maxwellian constants. -/
theorem coef_sigma_single (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3)
    (g χ : Vel 3 → ℝ) (hgS : IsSchwartzFn (fun w ↦ g (B'.Ubar X + B'.Cs s X • w)))
    (hgc : Continuous g) (hχc : Continuous χ) {Kχ : ℝ} {m : ℕ}
    (hχ : ∀ V, |χ V| ≤ Kχ * bracket (B'.Vring s X V) ^ m * √(B'.M1 s X V))
    {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ g, IsSchwartzFn g →
      ∫⁻ v, ENNReal.ofReal (bracket v ^ Q.gain * g v ^ 2) ≤ ENNReal.ofReal Cg * Q.dissNormSq g)
    {Mμ : ℝ} (hMμ : ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w) ≤
      ENNReal.ofReal Mμ) :
    ENNReal.ofReal ((∫ V, g V * χ V) ^ 2) * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) ≤
      ENNReal.ofReal (Cg * Kχ ^ 2 * Mμ) * B'.sigmaNormSq Q s X g := by
  have h := coef_sigma_le B' Q s X (Finset.univ : Finset Unit) (fun _ ↦ g) (fun _ ↦ χ)
    (fun _ ↦ hgS) (fun _ ↦ hgc) (fun _ ↦ hχc) (fun _ ↦ hχ) hCg0 hCg hMμ
  simpa using h

/-- `B'.sigmaNormSq Q s X (fun _ ↦ 0)` vanishes. -/
theorem sigma_zero (B' : Background) (Q : CollisionOperator) (s : ℝ) (X : Vel 3) :
    B'.sigmaNormSq Q s X (fun _ ↦ 0) = 0 := by
  have h := Q.dissNormSq_smul 0 (fun _ : Vel 3 ↦ (0 : ℝ))
  rw [zero_smul] at h
  have h0 : Q.dissNormSq (fun _ : Vel 3 ↦ (0 : ℝ)) = 0 :=
    (show (fun _ : Vel 3 ↦ (0 : ℝ)) = 0 from rfl) ▸ (h.trans (by simp))
  simp [sigmaNormSq, h0]

end FMAux


namespace FMAux

open PhaseCalc

/-- The number of terms of the Leibniz expansion of a list of length at most `n` is at most
`2 ^ n`; the bound of its square. -/
private theorem length_partsNR_sq_le {n : ℕ} {l : List (Fin 3)} (hl : l.length ≤ n) :
    ((partsNR l).length : ℝ) ^ 2 ≤ 4 ^ n := by
  have h := length_partsNR l
  have h2 : (partsNR l).length ≤ 2 ^ n :=
    (Nat.le.intro h).trans (Nat.pow_le_pow_right (by norm_num) hl)
  have h3 : ((partsNR l).length : ℝ) ≤ 2 ^ n := by exact_mod_cast h2
  calc ((partsNR l).length : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The lower-order sums in the expansion of the commutator**: the moment of the sum over the
proper parts of `l` is bounded by the sum `Sσ` of the lower-order `σ`-norms. -/
private theorem coef_partsNR_sigma_le (B' : Background) (Q : CollisionOperator)
    (Wt : SpatialWeight) (s : ℝ) (X : Vel 3) (f : PhaseFn) (i : Fin 5) {n m : ℕ}
    {l : List (Fin 3)} (hl : l.length ≤ n)
    (hgS : ∀ a : MI, IsSchwartzFn (fun w ↦ B'.Dab Wt s a 0 f X (B'.Ubar X + B'.Cs s X • w)))
    (hgc : ∀ a : MI, Continuous (B'.Dab Wt s a 0 f X))
    (hΦc : ∀ a b : MI, Continuous (B'.Dab Wt s a b (B'.basis i s) X)) {Kχ : ℝ}
    (hχ : ∀ p : MI × MI, p ∈ miPairs n → ∀ V, |B'.Dab Wt s p.1 p.2 (B'.basis i s) X V| ≤
      Kχ * bracket (B'.Vring s X V) ^ m * √(B'.M1 s X V))
    {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ g, IsSchwartzFn g →
      ∫⁻ v, ENNReal.ofReal (bracket v ^ Q.gain * g v ^ 2) ≤ ENNReal.ofReal Cg * Q.dissNormSq g)
    {Mμ : ℝ} (hMμ : ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w) ≤
      ENNReal.ofReal Mμ) (hCgK : 0 ≤ Cg * Kχ ^ 2 * Mμ) {Sσ : ℝ≥0∞}
    (hS1 : ∀ a : MI, a.abs ≤ n - 1 → B'.sigmaNormSq Q s X (B'.Dab Wt s a 0 f X) ≤ Sσ) :
    ENNReal.ofReal ((∫ W, ∑ j : Fin (partsNR l).length,
      B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).1) 0 f X W *
        B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).2) 0 (B'.basis i s) X W) ^ 2) *
      ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) ≤
        ENNReal.ofReal (4 ^ n * (Cg * Kχ ^ 2 * Mμ)) * Sσ := by
  have h := coef_sigma_le B' Q s X (Finset.univ : Finset (Fin (partsNR l).length))
    (fun j ↦ B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).1) 0 f X)
    (fun j ↦ B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).2) 0 (B'.basis i s) X)
    (fun j ↦ hgS (cnt ((partsNR l)[j.val]'j.isLt).1))
      (fun j ↦ hgc (cnt ((partsNR l)[j.val]'j.isLt).1))
    (fun j ↦ hΦc (cnt ((partsNR l)[j.val]'j.isLt).2) 0) (fun j V ↦ by
      have hc := cnt_le_of_parts (List.getElem_mem j.isLt)
      have hmem : (cnt ((partsNR l)[j.val]'j.isLt).2, (0 : MI)) ∈ miPairs n := by
        refine mem_miPairs.2 ?_
        change (cnt ((partsNR l)[j.val]'j.isLt).2).abs + MI.abs 0 ≤ n
        rw [miabs_zero]; omega
      exact hχ (cnt ((partsNR l)[j.val]'j.isLt).2, 0) hmem V) hCg0 hCg hMμ
  refine h.trans ?_
  have hsum : ∑ j : Fin (partsNR l).length,
      B'.sigmaNormSq Q s X (B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).1) 0 f X) ≤
        ((partsNR l).length : ℝ≥0∞) * Sσ := by
    calc _ ≤ ∑ _j : Fin (partsNR l).length, Sσ := Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨-, -, h3⟩ := partsNR_spec l _ (List.getElem_mem j.isLt)
          exact hS1 _ (by rw [miabs_cnt]; omega)
      _ = _ := by simp
  calc ENNReal.ofReal ((Finset.univ : Finset (Fin (partsNR l).length)).card *
        (Cg * Kχ ^ 2 * Mμ)) * ∑ j : Fin (partsNR l).length,
          B'.sigmaNormSq Q s X (B'.Dab Wt s (cnt ((partsNR l)[j.val]'j.isLt).1) 0 f X)
      ≤ ENNReal.ofReal ((partsNR l).length * (Cg * Kχ ^ 2 * Mμ)) *
          (((partsNR l).length : ℝ≥0∞) * Sσ) := by
        rw [Finset.card_univ, Fintype.card_fin]; gcongr
    _ = ENNReal.ofReal (((partsNR l).length : ℝ) ^ 2 * (Cg * Kχ ^ 2 * Mμ)) * Sσ := by
        rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ _ := by gcongr; exact length_partsNR_sq_le hl

/-- The bound of the square of a sum of two coefficients, from the bounds `K` and `M * K`, `1 ≤ M`,
of the two. -/
private theorem ofReal_sq_add_mul_le {a b K M : ℝ} {y S : ℝ≥0∞} (hK : 0 ≤ K) (hM : 1 ≤ M)
    (ha : ENNReal.ofReal (a ^ 2) * y ≤ ENNReal.ofReal K * S)
    (hb : ENNReal.ofReal (b ^ 2) * y ≤ ENNReal.ofReal (M * K) * S) :
    ENNReal.ofReal ((a + b) ^ 2) * y ≤ ENNReal.ofReal (4 * M * K) * S := by
  calc ENNReal.ofReal ((a + b) ^ 2) * y
      ≤ (2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2)) * y := by
        gcongr; exact ofReal_sq_add_le a b
    _ ≤ 2 * (ENNReal.ofReal K * S) + 2 * (ENNReal.ofReal (M * K) * S) := by
        rw [add_mul, mul_assoc, mul_assoc]
        gcongr
    _ ≤ 2 * (ENNReal.ofReal (M * K) * S) + 2 * (ENNReal.ofReal (M * K) * S) := by
        gcongr
        exact le_mul_of_one_le_left hK hM
    _ = (2 + 2) * ENNReal.ofReal (M * K) * S := by ring
    _ = ENNReal.ofReal (4 * M * K) * S := by
        rw [show (2 + 2 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

/-- The final summation: a sum of products `c t ^ 2 * p t` is bounded if `p t ≤ Cψ y` and
`c t ^ 2 * y ≤ Cc S`. -/
private theorem card_mul_sum_mul_le {ι : Type*} [Fintype ι] {c : ι → ℝ} {p : ι → ℝ≥0∞}
    {y S : ℝ≥0∞} {Cψ Cc : ℝ} (hCψ : 0 ≤ Cψ)
    (hc : ∀ t, ENNReal.ofReal (c t ^ 2) * y ≤ ENNReal.ofReal Cc * S)
    (hp : ∀ t, p t ≤ ENNReal.ofReal Cψ * y) :
    (Fintype.card ι : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) * p t ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (Fintype.card ι * (Cψ * Cc))) * S := by
  calc (Fintype.card ι : ℝ≥0∞) * ∑ t, ENNReal.ofReal (c t ^ 2) * p t
      ≤ (Fintype.card ι : ℝ≥0∞) * ∑ _t : ι, ENNReal.ofReal Cψ * (ENNReal.ofReal Cc * S) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ ?_) _
        calc ENNReal.ofReal (c t ^ 2) * p t
            ≤ ENNReal.ofReal (c t ^ 2) * (ENNReal.ofReal Cψ * y) := by gcongr; exact hp t
          _ = ENNReal.ofReal Cψ * (ENNReal.ofReal (c t ^ 2) * y) := by ring
          _ ≤ _ := mul_le_mul_right (hc t) _
    _ = _ := by
        have e : ENNReal.ofReal ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (Cψ * Cc))) =
            (Fintype.card ι : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) *
              (ENNReal.ofReal Cψ * ENNReal.ofReal Cc)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hCψ, ENNReal.ofReal_natCast]
        rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end FMAux

/-- **BCGJVY (C.13) with `N = 0`.** Pointwise in `X`,
`‖R_{α,β}(X, ·)‖_σ ≲ ‖D^{<|α|+|β|} f(X, ·)‖_σ`. Proof in the paper: the expansion of `R_{α,β}` used
for (C.12) writes it as a finite combination of `D_{α',β'}Φᵢ` with coefficients
`|c| ≲ ‖⟨V̊⟩^{−N} D^{<|α|+|β|} f‖_{L²_V}`; then `‖D_{α',β'}Φᵢ‖_σ ≲ C̄_s^{(γ+3)/2}` (C.27, from
`dissNormSq_le_H1`) and `‖⟨V̊⟩^{−N} g‖_{L²} ≲ C̄_s^{−(γ+3)/2} ‖g‖_σ` (C.30, from
`gain_le_dissNormSq`). -/
theorem SpAux.projMacro_comm_sigma (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ f : PhaseFn, IsPhaseRegular η f → ∀ X,
      B'.sigmaNormSq Q s X (fun V ↦ B'.Dab Wt s α β (B'.projMacro s f) X V -
          B'.projMacro s (B'.Dab Wt s α β f) X V) ≤
        ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          if α.abs + β.abs = 0 then 0 else B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X) := by
  open FMAux PhaseCalc in
  set n := α.abs + β.abs with hn_def
  obtain ⟨Kχ, hKχ0, hKχ⟩ := Dab_basis_unif B Wt n
  obtain ⟨Cg, hCg0, hCg⟩ := Q.gain_le_dissNormSq
  obtain ⟨Cψ, hCψ0, hCψ⟩ := sigma_Dab_basis_le B Q Wt n
  set m := 2 * (n + 2)
  have hMf := lintegral_bracket_pow_mu_lt_top (m + ⌈|Q.gain|⌉₊)
  set Mμ := (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w)).toReal
  have hMμ : ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * (m + ⌈|Q.gain|⌉₊)) * mu w) ≤
      ENNReal.ofReal Mμ := by rw [ENNReal.ofReal_toReal hMf.ne]
  set N := (partsNR (lX α)).length
  set ι := Fin 5 ⊕ ((Fin 5 × Fin N) ⊕ (Fin 5 ⊕ Fin 5))
  set Cc : ℝ := 4 * 4 ^ n * (Cg * Kχ ^ 2 * Mμ)
  refine ⟨(Fintype.card ι : ℝ) * (Fintype.card ι * (Cψ * Cc)), fun B' hB' s hs f hf X ↦ ?_⟩
  have hfS : Sm f := hf.1
  by_cases hn : n = 0
  · have hab : α.abs = 0 ∧ β.abs = 0 := Nat.add_eq_zero_iff.1 (hn_def.symm.trans hn)
    have hα : α = 0 := MI_eq_zero hab.1
    have hβ : β = 0 := MI_eq_zero hab.2
    subst hα hβ
    simp only [Dab_zero, sub_self, sigma_zero]
    exact zero_le
  have hif : (∑ p ∈ miPairs (α.abs + β.abs - 1), if α.abs + β.abs = 0 then (0 : ℝ≥0∞) else
      B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)) =
      ∑ p ∈ miPairs (n - 1), B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X) :=
    Finset.sum_congr rfl fun _ _ ↦ ite_eq_right hn
  rw [hif]
  set Sσ := ∑ p ∈ miPairs (n - 1), B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)
  have hS1 : ∀ a : MI, a.abs ≤ n - 1 → B'.sigmaNormSq Q s X (B'.Dab Wt s a 0 f X) ≤ Sσ := by
    intro a ha
    have hmem : (a, (0 : MI)) ∈ miPairs (n - 1) := by
      refine mem_miPairs.2 ?_
      change a.abs + MI.abs 0 ≤ n - 1
      rw [miabs_zero]; omega
    have h := Finset.single_le_sum (f := fun p : MI × MI ↦
      B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)) (fun _ _ ↦ zero_le) hmem
    exact h
  have hχ : ∀ (i : Fin 5) (p : MI × MI), p ∈ miPairs n → ∀ V,
      |B'.Dab Wt s p.1 p.2 (B'.basis i s) X V| ≤
        Kχ * bracket (B'.Vring s X V) ^ m * √(B'.M1 s X V) :=
    fun i p hp V ↦ hKχ B' hB' s hs X V i p hp
  have hΦb : ∀ (i : Fin 5) V, |B'.basis i s X V| ≤
      Kχ * bracket (B'.Vring s X V) ^ m * √(B'.M1 s X V) := by
    intro i V
    have h := hχ i (0, 0) (mem_miPairs.2 (by simp [miabs_zero])) V
    simp only [Dab_zero] at h
    exact h
  have hgS : ∀ a : MI, IsSchwartzFn (fun w ↦ B'.Dab Wt s a 0 f X (B'.Ubar X + B'.Cs s X • w)) :=
    fun a ↦ isSchwartzFn_Dab_reg B' Wt s hf a 0 X
  have hgc : ∀ a : MI, Continuous (B'.Dab Wt s a 0 f X) := fun a ↦ cont_Dab_slice B' Wt s a 0 hfS X
  have hΦc : ∀ (i : Fin 5) (a b : MI), Continuous (B'.Dab Wt s a b (B'.basis i s) X) :=
    fun i a b ↦ cont_Dab_slice B' Wt s a b (sm_basis B' i s) X
  have hCgK : 0 ≤ Cg * Kχ ^ 2 * Mμ := by positivity
  -- the lower-order sums
  have hrest := fun (i : Fin 5) (l : List (Fin 3)) (hl : l.length ≤ n) ↦
    coef_partsNR_sigma_le B' Q Wt s X f i hl hgS hgc (hΦc i) (hχ i) hCg0.le hCg hMμ hCgK hS1
  have hfirst : ∀ (i : Fin 5) (a b : MI), a.abs ≤ n - 1 → (b, (0 : MI)) ∈ miPairs n →
      ENNReal.ofReal ((∫ W, B'.Dab Wt s a 0 f X W * B'.Dab Wt s b 0 (B'.basis i s) X W) ^ 2) *
        ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) ≤ ENNReal.ofReal (Cg * Kχ ^ 2 * Mμ) * Sσ := by
    intro i a b ha hb
    exact (coef_sigma_single B' Q s X _ _ (hgS a) (hgc a) (hΦc i b 0) (hχ i (b, 0) hb)
      hCg0.le hCg hMμ).trans (by gcongr; exact hS1 a ha)
  -- the expansion as one finite combination
  let r : Fin 5 → ℝ := fun i ↦ ∫ W, ∑ j : Fin N,
      B'.Dab Wt s (cnt ((partsNR (lX α))[j.val]'j.isLt).1) 0 f X W *
        B'.Dab Wt s (cnt ((partsNR (lX α))[j.val]'j.isLt).2) 0 (B'.basis i s) X W
  let c2 : Fin 5 × Fin N → ℝ := fun q ↦
      (∫ W, B'.Dab Wt s (cnt ((partsNR (lX α))[q.2.val]'q.2.isLt).1) 0 f X W * B'.basis q.1 s X W) +
        ∫ W, ∑ j : Fin (partsNR ((partsNR (lX α))[q.2.val]'q.2.isLt).1).length,
          B'.Dab Wt s (cnt ((partsNR ((partsNR (lX α))[q.2.val]'q.2.isLt).1)[j.val]'j.isLt).1) 0 f X
          W *
            B'.Dab Wt s (cnt ((partsNR ((partsNR (lX α))[q.2.val]'q.2.isLt).1)[j.val]'j.isLt).2) 0
              (B'.basis q.1 s) X W
  let c3 : Fin 5 ⊕ Fin 5 → ℝ := fun t ↦ if β = 0 then 0 else Sum.elim
      (fun i ↦ ∫ W, B'.Dab Wt s α 0 f X W * B'.basis i s X W)
      (fun i ↦ -∫ W, B'.Dab Wt s α β f X W * B'.basis i s X W) t
  let ψ3 : Fin 5 ⊕ Fin 5 → Vel 3 → ℝ := Sum.elim
      (fun i ↦ B'.Dab Wt s 0 β (B'.basis i s) X) (fun i ↦ B'.basis i s X)
  let cc : ι → ℝ := Sum.elim r (Sum.elim c2 c3)
  let ψψ : ι → Vel 3 → ℝ := Sum.elim (fun i ↦ B'.Dab Wt s 0 β (B'.basis i s) X)
    (Sum.elim (fun q ↦ B'.Dab Wt s (cnt ((partsNR (lX α))[q.2.val]'q.2.isLt).2) β
    (B'.basis q.1 s) X) ψ3)
  have hR : (fun V ↦ B'.Dab Wt s α β (B'.projMacro s f) X V -
      B'.projMacro s (B'.Dab Wt s α β f) X V) = fun V ↦ ∑ t, cc t * ψψ t V := by
    funext V
    rw [comm_expand B' Wt hs hf α β X V, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [cc, ψψ, ψ3, Sum.elim_inl, Sum.elim_inr, c3]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
    by_cases hβ : β = 0
    · subst hβ
      simp [Dab_zero]
    · simp only [ite_eq_right hβ, neg_mul, Finset.sum_neg_distrib]
      ring
  rw [hR]
  have hlα : (lX α).length ≤ n := by rw [length_lX]; omega
  -- Schwartz and `σ` bounds for the velocity factors
  have hψS : ∀ t, IsSchwartzFn (fun w ↦ ψψ t (B'.Ubar X + B'.Cs s X • w)) := by
    rintro (i | q | i | i)
    · exact isSchwartzFn_Dab_basis B' Wt hs i 0 β X
    · exact isSchwartzFn_Dab_basis B' Wt hs q.1 _ β X
    · exact isSchwartzFn_Dab_basis B' Wt hs i 0 β X
    · have h := isSchwartzFn_Dab_basis B' Wt hs i 0 0 X
      simp only [Dab_zero] at h
      exact h
  have hψσ : ∀ t, B'.sigmaNormSq Q s X (ψψ t) ≤
      ENNReal.ofReal Cψ * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) := by
    have h0β : ((0 : MI), β) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero, n])
    rintro (i | q | i | i)
    · exact hCψ B' hB' s hs X i (0, β) h0β
    · have hc := cnt_le_of_parts (List.getElem_mem q.2.isLt)
      rw [length_lX] at hc
      have hmem : (cnt ((partsNR (lX α))[q.2.val]'q.2.isLt).2, β) ∈ miPairs n := mem_miPairs.2 (by
        change (cnt ((partsNR (lX α))[q.2.val]'q.2.isLt).2).abs + β.abs ≤ n
        omega)
      exact hCψ B' hB' s hs X q.1 (cnt ((partsNR (lX α))[q.2.val]'q.2.isLt).2, β) hmem
    · exact hCψ B' hB' s hs X i (0, β) h0β
    · have h := hCψ B' hB' s hs X i (0, 0) (mem_miPairs.2 (by simp [miabs_zero]))
      simp only [Dab_zero] at h
      exact h
  -- coefficient bounds
  have hcb : ∀ t, ENNReal.ofReal (cc t ^ 2) * ENNReal.ofReal (B'.Cs s X ^ (Q.γ + 3)) ≤
      ENNReal.ofReal Cc * Sσ := by
    have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hCc1 : 4 ^ n * (Cg * Kχ ^ 2 * Mμ) ≤ Cc := by
      simp only [Cc]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans h4n) (by norm_num)) hCgK
    have hCc2 : Cg * Kχ ^ 2 * Mμ ≤ Cc := by
      simp only [Cc]
      exact le_mul_of_one_le_left hCgK (one_le_mul_of_one_le_of_one_le (by norm_num) h4n)
    rintro (i | q | t)
    · exact (hrest i (lX α) hlα).trans (by gcongr)
    · obtain ⟨-, -, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem q.2.isLt)
      rw [length_lX] at h3
      set l := ((partsNR (lX α))[q.2.val]'q.2.isLt).1
      have hl : l.length ≤ n := by omega
      have e1 := hfirst q.1 (cnt l) 0 (by rw [miabs_cnt]; omega)
        (mem_miPairs.2 (by simp [miabs_zero]))
      simp only [Dab_zero] at e1
      have e2 := hrest q.1 l hl
      exact ofReal_sq_add_mul_le hCgK h4n e1 e2
    · by_cases hβ : β = 0
      · simp only [cc, c3, Sum.elim_inr, ite_eq_left hβ]
        simp
      have hβ1 : 1 ≤ β.abs := by
        by_contra h
        exact hβ (MI_eq_zero (by omega))
      have hαn : α.abs ≤ n - 1 := by omega
      rcases t with i | i
      · simp only [cc, c3, Sum.elim_inr, Sum.elim_inl, ite_eq_right hβ]
        have e1 := hfirst i α 0 hαn (mem_miPairs.2 (by simp [miabs_zero]))
        simp only [Dab_zero] at e1
        exact e1.trans (by gcongr)
      · simp only [cc, c3, Sum.elim_inr, ite_eq_right hβ]
        rw [neg_sq, ibp_Dab B' Wt hs hf i α β X, mul_pow, ← pow_mul, mul_comm β.abs 2,
          pow_mul, neg_one_sq, one_pow, one_mul]
        have h0β : ((0 : MI), β) ∈ miPairs n := mem_miPairs.2 (by simp [miabs_zero, n])
        exact (coef_sigma_single B' Q s X _ _ (hgS α) (hgc α) (hΦc i 0 β)
          (hχ i (0, β) h0β) hCg0.le hCg hMμ).trans (by gcongr; exact hS1 α hαn)
  refine (sigma_sum_le B' Q s X cc ψψ hψS).trans ?_
  exact card_mul_sum_mul_le hCψ0 hcb hψσ

/-- `(X, V) ↦ D_{α,β} f(X, V)` is smooth for jointly smooth `f`. -/
theorem SpAux.contDiff_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) (α β : MI)
    {f : PhaseFn} (hf : PhaseCalc.Sm f) :
    ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 ↦ B'.Dab Wt s α β f q.1 q.2) := by
  have hpd : ContDiff ℝ ∞ (PhaseCalc.jt (pdXV α β f)) := by
    rw [PhaseCalc.pdXV_eq hf]; exact hf.ddLs _
  exact (((Wt.contDiff.comp contDiff_fst).pow _).mul
    (((SpAux.contDiff_Cs B' s).comp contDiff_fst).pow _)).mul hpd

/-- **Lemma C.10 (3), (C.15)**: the same in `Y_{Λ,η}` (from the pointwise bound (C.13),
`SpAux.projMacro_comm_sigma`, after integration in `X`; the measurability hypothesis allows
exchanging the lower integral with the finite sum). -/
theorem commutator_projMacro_YLam (α β : MI) (η : ℝ) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s,
    0 ≤ s →
    (∀ h : PhaseFn, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ h p.1 p.2) →
      Measurable fun X ↦ B'.sigmaNormSq Q s X (h X)) →
    ∀ f : PhaseFn, IsPhaseRegular η f →
      B'.YLamNormSq Q s η (fun X V ↦ B'.Dab Wt s α β (B'.projMacro s f) X V -
          B'.projMacro s (B'.Dab Wt s α β f) X V) ≤
        ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          if α.abs + β.abs = 0 then 0 else B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 f) := by
  obtain ⟨C, hC⟩ := SpAux.projMacro_comm_sigma B Q Wt α β η
  refine ⟨C, fun B' hB' s hs hmeasσ f hf ↦ ?_⟩
  have hSm : PhaseCalc.Sm f := hf.1
  have hJ : Measurable (fun X : Vel 3 ↦ ENNReal.ofReal (bracket X ^ η)) :=
    ENNReal.measurable_ofReal.comp (contDiff_bracket_rpow η).continuous.measurable
  have hmeas : ∀ p ∈ miPairs (α.abs + β.abs - 1), Measurable (fun X ↦
      if α.abs + β.abs = 0 then 0 else ENNReal.ofReal (bracket X ^ η) *
        B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)) := by
    intro p _
    split_ifs
    · exact measurable_const
    · exact hJ.mul (hmeasσ (B'.Dab Wt s p.1 p.2 f) (SpAux.contDiff_Dab B' Wt s p.1 p.2 hSm))
  calc B'.YLamNormSq Q s η _ ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal C *
        ∑ p ∈ miPairs (α.abs + β.abs - 1), if α.abs + β.abs = 0 then 0 else
          B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)) :=
        lintegral_mono fun X ↦ by gcongr; exact hC B' hB' s hs f hf X
    _ = ∫⁻ X, ENNReal.ofReal C * ∑ p ∈ miPairs (α.abs + β.abs - 1),
          (if α.abs + β.abs = 0 then 0 else ENNReal.ofReal (bracket X ^ η) *
            B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 f X)) := by
        congr 1; funext X
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ hmeas]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp [YLamNormSq]

end Background

end KineticTheory.Implosion

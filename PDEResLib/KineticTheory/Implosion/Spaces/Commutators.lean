import PDEResLib.KineticTheory.Implosion.Calculus.SymbolCalculus
import PDEResLib.KineticTheory.Implosion.SelfSimilar.ErrorBounds

/-!
# Lemma 6.1, Lemma C.12, Corollary C.3, (C.9), (C.10)

* `lam_interp_cubic`, `lam_interp_linear`: BCGJVY Lemma 6.1 (interpolation of transport
  weights by `Λ`) under `TransportAdmissible`;
* `deriv_Lam_le`, `deriv_sqrtM1_le`: Lemma C.12 (C.19), (C.21);
* `Dab_comp`: Corollary C.3;
* `commutator_freeTransport`, `commutator_selfSimilar`: Lemma C.10 (C.9), (C.10).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal Laplacian

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

open FluidEquations.CompressibleEuler.Implosion (soundField velField)

/-! ### Lemma 6.1: interpolation of transport weights by `Λ` -/

/-- **BCGJVY Lemma 6.1, (6.1a)**: `⟨X⟩^{−r}⟨V̊⟩³ ≲ ⟨X⟩⁻¹ C̄_s ⟨V̊⟩³ ≲ Λ^{3/gain}`, uniformly in
`s ≥ 0` and `R₀`. -/
theorem lam_interp_cubic (hQ : TransportAdmissible Q B.r) : ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X V,
      bracket X ^ (-B.r) * bracket (B'.Vring s X V) ^ 3 ≤
        C * (bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3) ∧
      bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3 ≤
        C * B'.Lam Q s X V ^ (3 / Q.gain) := by
  obtain ⟨c, K, hc, hK, hb⟩ := SpAux.Cs_bounds B
  obtain ⟨C1, h1⟩ := SpAux.bracket_inv_le_Cs_rpow B (3 * (Q.γ + 3) / Q.gain - 1) hQ.spatial_cubic
  have hg : Q.gain ≠ 0 := by linarith [hQ.three_lt_gain]
  refine ⟨max c⁻¹ C1, fun B' hB' s hs X V ↦ ⟨?_, ?_⟩⟩
  · have hcs := (hb B' hB' s X).1
    have hJ := bracket_pos X
    have hj3 : 0 ≤ bracket (B'.Vring s X V) ^ 3 := pow_nonneg (bracket_pos _).le 3
    have e1 : bracket X ^ (-B.r) = bracket X ^ (-1 : ℝ) * bracket X ^ (-B.r + 1) := by
      rw [← Real.rpow_add hJ]; ring_nf
    have e2 : bracket X ^ (-B.r + 1) ≤ c⁻¹ * B'.Cs s X := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
    have hJm : 0 ≤ bracket X ^ (-1 : ℝ) := (rpow_pos_of_pos hJ _).le
    have hCs := B'.Cs_pos s X
    rw [e1]
    calc bracket X ^ (-1 : ℝ) * bracket X ^ (-B.r + 1) * bracket (B'.Vring s X V) ^ 3
        ≤ bracket X ^ (-1 : ℝ) * (c⁻¹ * B'.Cs s X) * bracket (B'.Vring s X V) ^ 3 := by gcongr
      _ = c⁻¹ * (bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3) := by ring
      _ ≤ max c⁻¹ C1 * (bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3) := by
        gcongr; exact le_max_left _ _
  · have hCs := B'.Cs_pos s X
    have e1 := h1 B' hB' s hs X
    rw [SpAux.Lam_rpow, mul_div_cancel₀ _ hg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have e2 : bracket X ^ (-1 : ℝ) * B'.Cs s X ≤ C1 * B'.Cs s X ^ ((Q.γ + 3) * (3 / Q.gain)) := by
      have : B'.Cs s X ^ ((Q.γ + 3) * (3 / Q.gain)) =
          B'.Cs s X ^ (3 * (Q.γ + 3) / Q.gain - 1) * B'.Cs s X := by
        rw [← Real.rpow_add_one hCs.ne']; ring_nf
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e1 hCs.le
    have hj3 : 0 ≤ bracket (B'.Vring s X V) ^ 3 := pow_nonneg (bracket_pos _).le 3
    have hpos : 0 ≤ B'.Cs s X ^ ((Q.γ + 3) * (3 / Q.gain)) := (rpow_pos_of_pos hCs _).le
    calc bracket X ^ (-1 : ℝ) * B'.Cs s X * bracket (B'.Vring s X V) ^ 3
        ≤ C1 * B'.Cs s X ^ ((Q.γ + 3) * (3 / Q.gain)) * bracket (B'.Vring s X V) ^ 3 := by gcongr
      _ ≤ max c⁻¹ C1 * B'.Cs s X ^ ((Q.γ + 3) * (3 / Q.gain)) *
          bracket (B'.Vring s X V) ^ 3 := by gcongr; exact le_max_right _ _
      _ = _ := mul_assoc _ _ _

/-- **BCGJVY Lemma 6.1, (6.1b)**: `⟨X⟩⁻¹ + ⟨X⟩⁻¹|V| + ⟨X⟩⁻¹ C̄_s ⟨V̊⟩ ≲ Λ^{1/2}`. -/
theorem lam_interp_linear (hQ : TransportAdmissible Q B.r) : ∃ C : ℝ, ∀ B', B.Sibling B' →
    ∀ s, 0 ≤ s → ∀ X V,
      bracket X ^ (-1 : ℝ) * (1 + ‖V‖ + B'.Cs s X * bracket (B'.Vring s X V)) ≤
        C * B'.Lam Q s X V ^ (1 / 2 : ℝ) := by
  have hr1 : 0 < B.r - 1 := by linarith [B.P.one_lt_r]
  have hg3 := hQ.three_lt_gain
  obtain ⟨KU, hKU, hU⟩ := SpAux.Ubar_le B
  obtain ⟨C1, h1⟩ := SpAux.bracket_inv_le_Cs_rpow B ((Q.γ + 3) / 2) (by
    have := hQ.spatial_linear; rw [mul_div_assoc] at this; exact this)
  obtain ⟨C2, h2⟩ := SpAux.bracket_inv_le_Cs_rpow B ((Q.γ + 1) / 2) (by
    have := hQ.spatial_linear; nlinarith)
  refine ⟨max C1 0 + (KU + 2) * max C2 0, fun B' hB' s hs X V ↦ ?_⟩
  set Cs := B'.Cs s X with hCsdef
  set j := bracket (B'.Vring s X V) with hjdef
  have hCs : 0 < Cs := B'.Cs_pos s X
  have hj : 1 ≤ j := one_le_bracket _
  have hJm : 0 ≤ bracket X ^ (-1 : ℝ) := (rpow_pos_of_pos (bracket_pos X) _).le
  -- `|V| ≤ |Ū| + C̄_s |V̊|`
  have hV : ‖V‖ ≤ KU * Cs + Cs * j := by
    have e : V = B'.Ubar X + Cs • B'.Vring s X V := by
      rw [Vring, ← hCsdef, smul_smul, mul_inv_cancel₀ hCs.ne', one_smul]; abel
    have hVr : ‖B'.Vring s X V‖ ≤ j := norm_le_bracket _
    calc ‖V‖ = ‖B'.Ubar X + Cs • B'.Vring s X V‖ := by rw [← e]
      _ ≤ ‖B'.Ubar X‖ + Cs * ‖B'.Vring s X V‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hCs.le]
      _ ≤ KU * Cs + Cs * j := by
          gcongr
          exact hU B' hB' s X
  have hL : B'.Lam Q s X V ^ (1 / 2 : ℝ) = Cs ^ ((Q.γ + 3) / 2) * j ^ (Q.gain / 2) := by
    rw [SpAux.Lam_rpow, ← hCsdef, ← hjdef, mul_one_div, mul_one_div]
  rw [hL]
  have hjg : j ≤ j ^ (Q.gain / 2) := by
    calc j = j ^ (1 : ℝ) := (Real.rpow_one j).symm
      _ ≤ j ^ (Q.gain / 2) := Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  have hjg1 : 1 ≤ j ^ (Q.gain / 2) := le_trans hj hjg
  have e1 : bracket X ^ (-1 : ℝ) ≤ max C1 0 * Cs ^ ((Q.γ + 3) / 2) :=
    (h1 B' hB' s hs X).trans (by gcongr; exact le_max_left _ _)
  have e2 : bracket X ^ (-1 : ℝ) * Cs ≤ max C2 0 * Cs ^ ((Q.γ + 3) / 2) := by
    have : Cs ^ ((Q.γ + 3) / 2) = Cs ^ ((Q.γ + 1) / 2) * Cs := by
      rw [← Real.rpow_add_one hCs.ne']; ring_nf
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h2 B' hB' s hs X).trans
      (by gcongr; exact le_max_left _ _)) hCs.le
  have hP : 0 ≤ Cs ^ ((Q.γ + 3) / 2) := (rpow_pos_of_pos hCs _).le
  have hM1 : 0 ≤ max C1 0 := le_max_right _ _
  have hM2 : 0 ≤ max C2 0 := le_max_right _ _
  calc bracket X ^ (-1 : ℝ) * (1 + ‖V‖ + Cs * j)
      ≤ bracket X ^ (-1 : ℝ) * 1 + (KU + 2) * (bracket X ^ (-1 : ℝ) * Cs) * j := by
        nlinarith [mul_le_mul_of_nonneg_left hV hJm,
          mul_nonneg (mul_nonneg (mul_nonneg hKU hJm) hCs.le) (sub_nonneg.2 hj)]
    _ ≤ max C1 0 * Cs ^ ((Q.γ + 3) / 2) * j ^ (Q.gain / 2) +
        (KU + 2) * (max C2 0 * Cs ^ ((Q.γ + 3) / 2)) * j ^ (Q.gain / 2) := by
        gcongr
    _ = _ := by ring

/-! ### Appendix C.1–C.2 -/

/-- `|D_{α,β} M₁^{±1/2}| ≲ ⟨V̊⟩^{|β|+2|α|} M₁^{±1/2}` (C.21). -/
theorem deriv_sqrtM1_le (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X V,
    |B'.Dab Wt s α β (fun Y W ↦ √(B'.M1 s Y W)) X V| ≤
        C * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs) * √(B'.M1 s X V) ∧
      |B'.Dab Wt s α β (fun Y W ↦ (√(B'.M1 s Y W))⁻¹) X V| ≤
        C * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs) * (√(B'.M1 s X V))⁻¹ := by
  obtain ⟨C₁, -, h₁⟩ := SymCalc.GaussSym.Dab_le (SymCalc.gsym_sqrtM1 B Wt) α β
  obtain ⟨C₂, -, h₂⟩ := SymCalc.GaussSym.Dab_le (SymCalc.gsym_sqrtM1_inv B Wt) α β
  refine ⟨max C₁ C₂, fun B' hB' s hs X V ↦ ⟨(h₁ B' hB' s hs X V).trans ?_,
    (h₂ B' hB' s hs X V).trans ?_⟩⟩ <;>
  · have := Real.sqrt_pos.2 (B'.M1_pos s X V)
    have := bracket_pos (B'.Vring s X V)
    gcongr
    first | exact le_max_left _ _ | exact le_max_right _ _

open Classical in
/-- **Corollary C.3**: `D_{α₁,β₁} D_{α,β} f − D_{α₁+α,β₁+β} f` is a combination, with class `F`
(bounded) coefficients, of `D_{α',β'} f`, `α' ≺ α₁ + α`, `β' ⪯ β₁ + β`. -/
theorem Dab_comp (α₁ β₁ α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f : PhaseFn, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ f p.1 p.2) → ∀ X V,
      |B'.Dab Wt s α₁ β₁ (B'.Dab Wt s α β f) X V - B'.Dab Wt s (α₁ + α) (β₁ + β) f X V| ≤
        C * ∑ p ∈ miPairs ((α₁ + α).abs + (β₁ + β).abs),
          if (p.1 ≤ α₁ + α ∧ p.1 ≠ α₁ + α ∧ p.2 ≤ β₁ + β) then |B'.Dab Wt s p.1 p.2 f X V|
          else 0 := by
  have hφpos : ∀ X, 0 < Wt.φ X := by
    obtain ⟨c, C, hc, h⟩ := Wt.comparable
    exact fun X ↦ lt_of_lt_of_le (mul_pos hc (bracket_pos X)) (h X).1
  have hW := ((SpAux.symb_phi (SpAux.Adm B) Wt).pow (fun _ X ↦ (hφpos X).le) α.abs).mul
    ((SpAux.symb_Cs B).pow (fun j X ↦ (j.1.Cs_pos j.2 X).le) β.abs)
    (fun _ X ↦ pow_nonneg (hφpos X).le _) (fun j X ↦ pow_nonneg (j.1.Cs_pos j.2 X).le _)
  choose A hA using hW.2
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  have hCφ : 0 < Cφ := by
    have h := (hφ 0).1.trans (hφ 0).2.1
    have hJ := bracket_pos (0 : Vel 3)
    by_contra hn; push Not at hn; nlinarith
  set N := (PhaseCalc.partsNE (PhaseCalc.lX α₁)).length with hN
  set C' := ∑ k ∈ Finset.range (α₁.abs + 1), |A k| * Cφ ^ k with hC'
  refine ⟨N * C', fun B' hB' s hs f hf X V ↦ ?_⟩
  have hSm : PhaseCalc.Sm f := hf
  set n := (α₁ + α).abs + (β₁ + β).abs with hn
  set S := ∑ p ∈ miPairs n, if (p.1 ≤ α₁ + α ∧ p.1 ≠ α₁ + α ∧ p.2 ≤ β₁ + β) then
    |B'.Dab Wt s p.1 p.2 f X V| else 0 with hS
  obtain ⟨w, hwdef⟩ : ∃ w : Vel 3 → ℝ, w = fun Y ↦ Wt.φ Y ^ α.abs * B'.Cs s Y ^ β.abs :=
    ⟨_, rfl⟩
  have hwc : ContDiff ℝ ∞ w := by
    rw [hwdef]; exact (Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _)
  set g := pdXV α β f with hg
  have hgS : PhaseCalc.Sm g := by rw [hg, PhaseCalc.pdXV_eq hSm]; exact hSm.ddLs _
  have hDab : B'.Dab Wt s α β f = PhaseCalc.mulX w g := by rw [hwdef]; rfl
  set G := pdXV α (β + β₁) f with hG
  -- the Leibniz expansion
  have hexp : pdXV α₁ β₁ (PhaseCalc.mulX w g) = PhaseCalc.mulX w (pdXV (α + α₁) (β + β₁) f) +
      ((PhaseCalc.partsNE (PhaseCalc.lX α₁)).map fun p ↦
        PhaseCalc.mulX (PhaseCalc.dXL p.1 w) (pdXV (α + PhaseCalc.cnt p.2) (β + β₁) f)).sum := by
    have hGS : PhaseCalc.Sm G := by rw [hG, PhaseCalc.pdXV_eq hSm]; exact hSm.ddLs _
    rw [PhaseCalc.pdXV_eq (hgS.mulX hwc), PhaseCalc.lst_eq, PhaseCalc.ddL_append,
      PhaseCalc.ddL_eV_mulX (hwc.differentiable (by simp)) hgS, hg, PhaseCalc.ddL_eV_pdXV hSm,
      PhaseCalc.cnt_lX, ← hG,
      PhaseCalc.ddL_mulX hwc hGS, hG, PhaseCalc.ddL_eX_pdXV hSm, PhaseCalc.cnt_lX]
    congr 2
    refine List.map_congr_left fun p _ ↦ ?_
    rw [PhaseCalc.ddL_eX_pdXV hSm]
  have hlen : ∀ p ∈ PhaseCalc.partsNE (PhaseCalc.lX α₁), 1 ≤ p.1.length ∧
      p.1.length ≤ α₁.abs ∧ PhaseCalc.cnt p.1 + PhaseCalc.cnt p.2 = α₁ := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := PhaseCalc.partsNE_spec _ p hp
    rw [PhaseCalc.length_lX] at h3
    rw [PhaseCalc.cnt_lX] at h2
    exact ⟨List.length_pos_iff.2 h1, h3, h2⟩
  have hCs : 0 < B'.Cs s X := B'.Cs_pos s X
  have hφX := hφpos X
  have hJ := bracket_pos X
  have hC'0 : ∀ k ∈ Finset.range (α₁.abs + 1), 0 ≤ |A k| * Cφ ^ k :=
    fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hCφ.le _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrem : ∀ q ∈ (PhaseCalc.partsNE (PhaseCalc.lX α₁)).map (fun p ↦
      PhaseCalc.mulX (PhaseCalc.dXL p.1 w) (pdXV (α + PhaseCalc.cnt p.2) (β + β₁) f)),
      |Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs * q X V| ≤ C' * S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨hk1, hk2, hc⟩ := hlen p hp
    set k := p.1.length with hk
    set α' := α + PhaseCalc.cnt p.2 with hα'
    have habs' : α'.abs + k = α.abs + α₁.abs := by
      rw [hα', PhaseCalc.miabs_add, ← hc, PhaseCalc.miabs_add, PhaseCalc.miabs_cnt,
        PhaseCalc.miabs_cnt]
      omega
    have hd : |PhaseCalc.dXL p.1 w X| ≤
        |A k| * (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (bracket X)⁻¹ ^ k := by
      refine (PhaseCalc.abs_dXL_le hwc p.1 X).trans ?_
      have h := hA k (B', s) ⟨hB', hs⟩ X
      rw [hwdef]
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (pow_nonneg hφX.le _) (pow_nonneg hCs.le _)))
        (pow_nonneg (inv_nonneg.2 hJ.le) _))
    have hjinv : (bracket X)⁻¹ ^ k ≤ Cφ ^ k * (Wt.φ X)⁻¹ ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 hJ.le) ?_ k
      rw [← div_eq_mul_inv, le_div_iff₀ hφX, inv_mul_le_iff₀ hJ]
      linarith [(hφ X).2.1]
    have e1 : Wt.φ X ^ α₁.abs * Wt.φ X ^ α.abs = Wt.φ X ^ α'.abs * Wt.φ X ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have e2 : Wt.φ X ^ k * (Wt.φ X)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hφX.ne', one_pow]
    have e3 : B'.Cs s X ^ β₁.abs * B'.Cs s X ^ β.abs = B'.Cs s X ^ (β + β₁).abs := by
      rw [PhaseCalc.miabs_add, pow_add, mul_comm]
    have hpow : Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs *
        (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (Wt.φ X)⁻¹ ^ k =
        Wt.φ X ^ α'.abs * B'.Cs s X ^ (β + β₁).abs := by
      calc _ = (Wt.φ X ^ α₁.abs * Wt.φ X ^ α.abs) * (B'.Cs s X ^ β₁.abs * B'.Cs s X ^ β.abs) *
            (Wt.φ X)⁻¹ ^ k := by ring
        _ = Wt.φ X ^ α'.abs * (Wt.φ X ^ k * (Wt.φ X)⁻¹ ^ k) * B'.Cs s X ^ (β + β₁).abs := by
            rw [e1, e3]; ring
        _ = _ := by rw [e2, mul_one]
    -- the term `(α', β + β₁)` is admissible
    have hmem : (α', β + β₁) ∈ miPairs n := by
      rw [PhaseCalc.mem_miPairs, hn]
      simp only [PhaseCalc.miabs_add] at habs' ⊢
      omega
    have hcond : α' ≤ α₁ + α ∧ α' ≠ α₁ + α ∧ β + β₁ ≤ β₁ + β := by
      refine ⟨fun j ↦ ?_, fun heq ↦ ?_, le_of_eq (add_comm _ _)⟩
      · have := congrFun hc j
        simp only [hα', Pi.add_apply] at this ⊢
        omega
      · have h0 : PhaseCalc.cnt p.1 = 0 := by
          funext j
          have h1 := congrFun hc j
          have h2 := congrFun heq j
          simp only [hα', Pi.add_apply] at h1 h2 ⊢
          simp only [Pi.zero_apply]
          omega
        have := PhaseCalc.cnt_eq_zero h0
        rw [hk, this] at hk1
        simp at hk1
    have hD : |B'.Dab Wt s α' (β + β₁) f X V| ≤ S := by
      let terms : MI × MI → ℝ := fun q ↦
        if q.1 ≤ α₁ + α ∧ q.1 ≠ α₁ + α ∧ q.2 ≤ β₁ + β then
          |B'.Dab Wt s q.1 q.2 f X V| else 0
      have hs : terms (α', β + β₁) ≤ S :=
        Finset.single_le_sum (f := terms) (fun j _ ↦ by dsimp [terms]; split <;> positivity) hmem
      rwa [show terms (α', β + β₁) = |B'.Dab Wt s α' (β + β₁) f X V| by
        exact ite_eq_left hcond] at hs
    have hkC : |A k| * Cφ ^ k ≤ C' :=
      Finset.single_le_sum hC'0 (Finset.mem_range.2 (by omega))
    have hDab' : B'.Dab Wt s α' (β + β₁) f X V =
        Wt.φ X ^ α'.abs * B'.Cs s X ^ (β + β₁).abs * pdXV α' (β + β₁) f X V := rfl
    have hφ0 : 0 ≤ Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs :=
      mul_nonneg (pow_nonneg hφX.le _) (pow_nonneg hCs.le _)
    have hw0 : 0 ≤ Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs :=
      mul_nonneg (pow_nonneg hφX.le _) (pow_nonneg hCs.le _)
    have hC'nn : 0 ≤ C' := Finset.sum_nonneg hC'0
    calc |Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs *
          PhaseCalc.mulX (PhaseCalc.dXL p.1 w) (pdXV α' (β + β₁) f) X V|
        = Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs * |PhaseCalc.dXL p.1 w X| *
          |pdXV α' (β + β₁) f X V| := by
          simp only [PhaseCalc.mulX, abs_mul, abs_of_nonneg hφ0]; ring
      _ ≤ Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs *
          (|A k| * (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (Cφ ^ k * (Wt.φ X)⁻¹ ^ k)) *
          |pdXV α' (β + β₁) f X V| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd.trans
            (mul_le_mul_of_nonneg_left hjinv (mul_nonneg (abs_nonneg _) hw0))) hφ0)
            (abs_nonneg _)
      _ = |A k| * Cφ ^ k * (Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs *
          (Wt.φ X ^ α.abs * B'.Cs s X ^ β.abs) * (Wt.φ X)⁻¹ ^ k *
          |pdXV α' (β + β₁) f X V|) := by ring
      _ = |A k| * Cφ ^ k * |B'.Dab Wt s α' (β + β₁) f X V| := by
          rw [hpow, hDab', abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hφX.le _)
            (pow_nonneg hCs.le _))]
      _ ≤ C' * S := mul_le_mul hkC hD (abs_nonneg _) hC'nn
  -- conclusion
  have hmain : B'.Dab Wt s α₁ β₁ (B'.Dab Wt s α β f) X V - B'.Dab Wt s (α₁ + α) (β₁ + β) f X V =
      Wt.φ X ^ α₁.abs * B'.Cs s X ^ β₁.abs *
        ((PhaseCalc.partsNE (PhaseCalc.lX α₁)).map fun p ↦ PhaseCalc.mulX
          (PhaseCalc.dXL p.1 w) (pdXV (α + PhaseCalc.cnt p.2) (β + β₁) f)).sum X V := by
    have h1 : B'.Dab Wt s α₁ β₁ (B'.Dab Wt s α β f) X V = Wt.φ X ^ α₁.abs *
        B'.Cs s X ^ β₁.abs * pdXV α₁ β₁ (PhaseCalc.mulX w g) X V := by rw [hDab]; rfl
    rw [h1, hexp, add_comm α α₁, add_comm β β₁]
    simp only [Pi.add_apply, PhaseCalc.mulX, Dab, PhaseCalc.miabs_add, hwdef, pow_add]
    ring
  rw [hmain]
  exact (PhaseCalc.abs_mul_list_sum_le hrem).trans (by rw [List.length_map, ← hN, mul_assoc])

/-- **Lemma C.10 (2), (C.9)**: `[V·∇_X, D_{α,β}] f = O(C̄_s⟨X⟩⁻¹⟨V̊⟩) Σ_{|α'|+|β'|=|α|+|β|}
|D_{α',β'} f|`. -/
theorem commutator_freeTransport (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ f : PhaseFn, ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 ↦ f p.1 p.2) → ∀ X V,
      |freeTransport (B'.Dab Wt s α β f) X V - B'.Dab Wt s α β (freeTransport f) X V| ≤
        C * B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) *
          ∑ p ∈ miPairs (α.abs + β.abs), if p.1.abs + p.2.abs = α.abs + β.abs then
            |B'.Dab Wt s p.1 p.2 f X V| else 0 := by
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  obtain ⟨Cw, hCw, hw⟩ := SpAux.fderiv_weight_le B Wt α.abs β.abs
  obtain ⟨KV, hKV, hV⟩ := SpAux.norm_V_le B
  refine ⟨Cw * KV + 3 * (β.abs / cφ), fun B' hB' s hs f hf X V ↦ ?_⟩
  have hSm : PhaseCalc.Sm f := hf
  set n := α.abs + β.abs with hn
  set S := ∑ p ∈ miPairs n, if p.1.abs + p.2.abs = n then
    |B'.Dab Wt s p.1 p.2 f X V| else 0 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨w, hwdef⟩ : ∃ w : Vel 3 → ℝ, w = fun Y ↦ Wt.φ Y ^ α.abs * B'.Cs s Y ^ β.abs :=
    ⟨_, rfl⟩
  set g := pdXV α β f with hg
  have hgS : PhaseCalc.Sm g := by rw [hg, PhaseCalc.pdXV_eq hSm]; exact hSm.ddLs _
  have hpS : ∀ i, PhaseCalc.Sm (pdX i f) := fun i ↦ by
    rw [PhaseCalc.pdX_eq hSm]; exact hSm.deriv _
  have hwd : DifferentiableAt ℝ w X := by
    rw [hwdef]
    exact ((Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _)).differentiable (by simp) X
  have hgd : DifferentiableAt ℝ (fun Y ↦ g Y V) X := by
    have hin : DifferentiableAt ℝ (fun Y : Vel 3 ↦ (Y, V)) X :=
      differentiableAt_id.prodMk (differentiableAt_const V)
    exact (hgS.diff (X, V)).comp X hin
  set Q : Fin 3 → ℝ := fun i ↦ pdXV (α + Pi.single i 1) (β - Pi.single i 1) f X V with hQ
  have h1 : freeTransport (B'.Dab Wt s α β f) X V =
      fderiv ℝ w X V * g X V + w X * ∑ i, V i * pdXV (α + Pi.single i 1) β f X V := by
    have e : (fun Y ↦ B'.Dab Wt s α β f Y V) = fun Y ↦ w Y * g Y V := by rw [hwdef]; rfl
    have e2 : fderiv ℝ (fun Y ↦ g Y V) X V =
        ∑ i, V i * pdXV (α + Pi.single i 1) β f X V := by
      have := PhaseCalc.freeTransport_eq_sum g X V
      unfold freeTransport at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PhaseCalc.pdX_eq hgS, hg, PhaseCalc.dd_eX_pdXV hSm]
    unfold freeTransport
    rw [e, fderiv_fun_mul hwd hgd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [e2]; ring
  have h2 : B'.Dab Wt s α β (freeTransport f) X V = w X * ∑ i,
      (V i * pdXV (α + Pi.single i 1) β f X V + (β i : ℝ) * Q i) := by
    rw [hwdef]
    change _ * pdXV α β (freeTransport f) X V = _
    rw [PhaseCalc.freeTransport_eq_mulV, PhaseCalc.pdXV_add (((hpS 0).mulV 0).add ((hpS 1).mulV 1))
      ((hpS 2).mulV 2), PhaseCalc.pdXV_add ((hpS 0).mulV 0) ((hpS 1).mulV 1),
      PhaseCalc.pdXV_mulV (hpS 0), PhaseCalc.pdXV_mulV (hpS 1), PhaseCalc.pdXV_mulV (hpS 2),
      PhaseCalc.pdXV_pdX hSm, PhaseCalc.pdXV_pdX hSm, PhaseCalc.pdXV_pdX hSm,
      PhaseCalc.pdXV_pdX hSm, PhaseCalc.pdXV_pdX hSm, PhaseCalc.pdXV_pdX hSm]
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PhaseCalc.mulV, hQ]
  have hφX : 0 < Wt.φ X := lt_of_lt_of_le (mul_pos hcφ (bracket_pos X)) (hφ X).1
  have hCs : 0 < B'.Cs s X := B'.Cs_pos s X
  have hJ := bracket_pos X
  have hj : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
  have hJm : bracket X ^ (-1 : ℝ) = (bracket X)⁻¹ := Real.rpow_neg_one _
  have hw0 : 0 ≤ w X := by rw [hwdef]; positivity
  -- the main term
  have T0 : |fderiv ℝ w X V * g X V| ≤ Cw * KV * B'.Cs s X * (bracket X)⁻¹ *
      bracket (B'.Vring s X V) * S := by
    have hD : |B'.Dab Wt s α β f X V| ≤ S := PhaseCalc.abs_Dab_le_sum (p := (α, β)) rfl
    have hD' : w X * |g X V| = |B'.Dab Wt s α β f X V| := by
      have : B'.Dab Wt s α β f X V = w X * g X V := by rw [hwdef]; rfl
      rw [this, abs_mul, abs_of_nonneg hw0]
    have hf1 : |fderiv ℝ w X V| ≤ ‖fderiv ℝ w X‖ * ‖V‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ w X).le_opNorm V
    have hf2 : ‖fderiv ℝ w X‖ ≤ Cw * w X * (bracket X)⁻¹ := by
      have := hw B' hB' s hs X; rw [hwdef]; exact this
    have hf3 := hV B' hB' s X V
    have hg0 : 0 ≤ |g X V| := abs_nonneg _
    calc |fderiv ℝ w X V * g X V| = |fderiv ℝ w X V| * |g X V| := abs_mul _ _
      _ ≤ (‖fderiv ℝ w X‖ * ‖V‖) * |g X V| := mul_le_mul_of_nonneg_right hf1 hg0
      _ ≤ ((Cw * w X * (bracket X)⁻¹) * (KV * B'.Cs s X * bracket (B'.Vring s X V))) * |g X V| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hf2 hf3 (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCw hw0) (inv_nonneg.2 hJ.le))) hg0
      _ = Cw * KV * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) * (w X * |g X V|) :=
          by ring
      _ ≤ _ := by
          rw [hD']
          refine mul_le_mul_of_nonneg_left hD ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCw hKV) hCs.le)
            (inv_nonneg.2 hJ.le)) (by linarith)
  -- the terms `βᵢ D_{α+eᵢ,β−eᵢ}`
  have Ti : ∀ i, |w X * ((β i : ℝ) * Q i)| ≤ β.abs / cφ * B'.Cs s X * (bracket X)⁻¹ *
      bracket (B'.Vring s X V) * S := by
    intro i
    have hR : 0 ≤ β.abs / cφ * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) * S :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcφ.le)
        hCs.le) (inv_nonneg.2 hJ.le)) (by linarith)) hS0
    rcases Nat.eq_zero_or_pos (β i) with h0 | h0
    · simp [h0, hR]
    have hb := PhaseCalc.abs_sub_single (β := β) (i := i) h0
    have ha := PhaseCalc.abs_add_single α i
    have hp : (α + Pi.single i 1).abs + (β - Pi.single i 1).abs = n := by rw [hn]; omega
    have hD : |B'.Dab Wt s (α + Pi.single i 1) (β - Pi.single i 1) f X V| ≤ S :=
      PhaseCalc.abs_Dab_le_sum (p := (α + Pi.single i 1, β - Pi.single i 1)) hp
    have hβi : (β i : ℝ) ≤ β.abs := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have ew : w X * Q i = B'.Cs s X / Wt.φ X *
        B'.Dab Wt s (α + Pi.single i 1) (β - Pi.single i 1) f X V := by
      rw [hwdef]
      simp only [hQ, Dab, ha, ← hb]
      field_simp
      ring
    have hφinv : B'.Cs s X / Wt.φ X ≤ 1 / cφ * B'.Cs s X * (bracket X)⁻¹ *
        bracket (B'.Vring s X V) := by
      rw [div_le_iff₀ hφX]
      calc B'.Cs s X = 1 / cφ * B'.Cs s X * (bracket X)⁻¹ * 1 * (cφ * bracket X) := by
            field_simp
        _ ≤ 1 / cφ * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V) * Wt.φ X := by
            gcongr; exact (hφ X).1
    calc |w X * ((β i : ℝ) * Q i)| = (β i : ℝ) * |w X * Q i| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, Nat.abs_cast]; ring
      _ = (β i : ℝ) * (B'.Cs s X / Wt.φ X *
          |B'.Dab Wt s (α + Pi.single i 1) (β - Pi.single i 1) f X V|) := by
          rw [ew, abs_mul, abs_of_nonneg (div_nonneg hCs.le hφX.le)]
      _ ≤ β.abs * ((1 / cφ * B'.Cs s X * (bracket X)⁻¹ * bracket (B'.Vring s X V)) * S) := by
          refine mul_le_mul hβi (mul_le_mul hφinv hD (abs_nonneg _) ?_)
            (mul_nonneg (div_nonneg hCs.le hφX.le) (abs_nonneg _)) (Nat.cast_nonneg _)
          exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one hcφ.le) hCs.le)
            (inv_nonneg.2 hJ.le)) (by linarith)
      _ = _ := by ring
  rw [h1, h2, hJm]
  have e : fderiv ℝ w X V * g X V + w X * ∑ i, V i * pdXV (α + Pi.single i 1) β f X V -
      w X * ∑ i, (V i * pdXV (α + Pi.single i 1) β f X V + (β i : ℝ) * Q i) =
      fderiv ℝ w X V * g X V - (w X * ((β 0 : ℝ) * Q 0) + w X * ((β 1 : ℝ) * Q 1) +
        w X * ((β 2 : ℝ) * Q 2)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [e]
  have t0 := Ti 0
  have t1 := Ti 1
  have t2 := Ti 2
  calc _ ≤ |fderiv ℝ w X V * g X V| + (|w X * ((β 0 : ℝ) * Q 0)| + |w X * ((β 1 : ℝ) * Q 1)| +
        |w X * ((β 2 : ℝ) * Q 2)|) := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by nlinarith

namespace SpAux

open FluidEquations.CompressibleEuler.Implosion (div3)

/-- A sibling of `B` is `B` with another `R₀`. -/
theorem sibling_eq {B' : Background} (h : B.Sibling B') : B' = B.withR0 B'.R0 B'.one_le_R0 := by
  obtain ⟨hP, hχ⟩ := h
  cases B; cases B'
  simp only [withR0] at hP hχ ⊢
  subst hP hχ
  rfl

/-- If `x ≠ 0`, then `(n : ℝ) * x ^ (n - 1)` equals `n * x ^ n / x`. -/
theorem natCast_mul_pow_pred {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    (n : ℝ) * x ^ (n - 1) = n * x ^ n / x := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- `(∂_s + c̄_x X·∇) C̄_s − c̄_v C̄_s = O(C̄_s ⟨X⟩⁻¹)`, uniformly over siblings and `s ≥ 0`
(the Euler equation for `C̄` through `E_C`, cf. the proof of BCGJVY Lemma A.1). -/
theorem Cs_ss_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
    |fderiv ℝ (fun p : ℝ × Vel 3 ↦ B'.Cs p.1 p.2) (s, X) (1, 0) +
      B'.cx * fderiv ℝ (B'.Cs s) X X - B'.cv * B'.Cs s X| ≤ K * B'.Cs s X * (bracket X)⁻¹ := by
  obtain ⟨Ke, hKe⟩ := B.errorC_errorU_deriv_le 0
  obtain ⟨Kv, hKv⟩ := B.P.vel_decay 1
  obtain ⟨CC, hCC0, hCC⟩ := Cs_fderiv_le B
  obtain ⟨KU, hKU0, hKU⟩ := Ubar_le B
  obtain ⟨c, Kc, hc, hKc, hb⟩ := Cs_bounds B
  set Ld := ‖traceCLM‖ with hLd
  have hLd0 : 0 ≤ Ld := norm_nonneg (traceCLM : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] ℝ)
  refine ⟨|Ke| + Ld * |Kv| / 3 + CC * KU * Kc, by positivity, fun B' hB' s hs X ↦ ?_⟩
  have hr1 := B.P.one_lt_r
  have hC := B'.Cs_pos s X
  have hJ := bracket_pos X
  have hJ1 := one_le_bracket X
  have hJi : 0 ≤ (bracket X)⁻¹ := inv_nonneg.2 hJ.le
  have hUb : B'.Ubar = velField B.P.U := by
    funext Y; simp [Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel, hB'.1]
  -- the formula
  have e1 : fderiv ℝ (fun p : ℝ × Vel 3 ↦ B'.Cs p.1 p.2) (s, X) (1, 0) +
      B'.cx * fderiv ℝ (B'.Cs s) X X - B'.cv * B'.Cs s X =
      B'.Cs s X * B'.errorC s X - 1 / 3 * B'.Cs s X * div3 B'.Ubar X -
        fderiv ℝ (B'.Cs s) X (B'.Ubar X) := by
    rw [errorC_formula, fderiv_Cs_apply, fderiv_Cs_apply, cdot0]
    rw [show ((1 : ℝ), B'.cx • X + B'.Ubar X) = (1, 0) + B'.cx • ((0 : ℝ), X) +
      (0, B'.Ubar X) by ext <;> simp, map_add, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [e1]
  -- the three bounds
  have hE : |B'.errorC s X| ≤ |Ke| * (bracket X)⁻¹ := by
    have h := hKe B'.R0 B'.one_le_R0 s hs X
    rw [← sibling_eq B hB', norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at h
    have hi : Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} 1 X ≤ (1 : ℝ) := by
      by_cases hX : X ∈ {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} <;> simp [hX]
    have hi0 : 0 ≤ Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} (1 : Vel 3 → ℝ) X :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) X
    have hjr : bracket X ^ (-B.r - ((0 : ℕ) : ℝ)) ≤ (bracket X)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by simp; linarith)
    have hjr0 : 0 ≤ bracket X ^ (-B.r - ((0 : ℕ) : ℝ)) := Real.rpow_nonneg hJ.le _
    calc |B'.errorC s X| ≤ Ke * bracket X ^ (-B.r - ((0 : ℕ) : ℝ)) *
          Set.indicator {Y : Vel 3 | B'.Rs s ≤ ‖Y‖} 1 X := by
          linarith [norm_nonneg (B'.errorU s X)]
      _ ≤ |Ke| * bracket X ^ (-B.r - ((0 : ℕ) : ℝ)) * 1 := by
          have := le_abs_self Ke
          have := mul_le_mul_of_nonneg_right this hjr0
          nlinarith [mul_nonneg (abs_nonneg Ke) hjr0]
      _ ≤ |Ke| * (bracket X)⁻¹ := by rw [mul_one]; gcongr
  have hD : |div3 B'.Ubar X| ≤ Ld * |Kv| * (bracket X)⁻¹ := by
    rw [div3_eq_traceCLM, ← Real.norm_eq_abs]
    refine (traceCLM.le_opNorm _).trans ?_
    have h := hKv X
    rw [norm_iteratedFDeriv_one, ← hUb] at h
    have hjr : bracket X ^ (-B.P.r + 1 - ((1 : ℕ) : ℝ)) ≤ (bracket X)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by simp; linarith)
    have h2 : ‖fderiv ℝ B'.Ubar X‖ ≤ |Kv| * (bracket X)⁻¹ := by
      refine h.trans ?_
      have := Real.rpow_nonneg hJ.le (-B.P.r + 1 - ((1 : ℕ) : ℝ))
      calc Kv * bracket X ^ (-B.P.r + 1 - ((1 : ℕ) : ℝ)) ≤
          |Kv| * bracket X ^ (-B.P.r + 1 - ((1 : ℕ) : ℝ)) := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    calc Ld * ‖fderiv ℝ B'.Ubar X‖ ≤ Ld * (|Kv| * (bracket X)⁻¹) := by gcongr
      _ = _ := by ring
  have hF : |fderiv ℝ (B'.Cs s) X (B'.Ubar X)| ≤ CC * KU * Kc * B'.Cs s X * (bracket X)⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (B'.Cs s) X).le_opNorm _).trans ?_
    have h1 := hCC B' hB' s hs X
    have h2 := hKU B' hB' s X
    have h3 := (hb B' hB' s X).2 hs
    calc ‖fderiv ℝ (B'.Cs s) X‖ * ‖B'.Ubar X‖ ≤
        (CC * B'.Cs s X * (bracket X)⁻¹) * (KU * B'.Cs s X) := by gcongr
      _ ≤ (CC * B'.Cs s X * (bracket X)⁻¹) * (KU * Kc) := by gcongr
      _ = _ := by ring
  have e2 : |B'.Cs s X * B'.errorC s X| ≤ B'.Cs s X * (|Ke| * (bracket X)⁻¹) := by
    rw [abs_mul, abs_of_pos hC]; gcongr
  have e3 : |1 / 3 * B'.Cs s X * div3 B'.Ubar X| ≤ B'.Cs s X * (Ld * |Kv| / 3 * (bracket X)⁻¹) := by
    rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    nlinarith
  calc _ ≤ |B'.Cs s X * B'.errorC s X| + |1 / 3 * B'.Cs s X * div3 B'.Ubar X| +
        |fderiv ℝ (B'.Cs s) X (B'.Ubar X)| := abs_sub_le_iff.2 ⟨by
          linarith [abs_sub (B'.Cs s X * B'.errorC s X) (1 / 3 * B'.Cs s X * div3 B'.Ubar X),
            le_abs_self (B'.Cs s X * B'.errorC s X - 1 / 3 * B'.Cs s X * div3 B'.Ubar X -
              fderiv ℝ (B'.Cs s) X (B'.Ubar X)), abs_sub (B'.Cs s X * B'.errorC s X -
              1 / 3 * B'.Cs s X * div3 B'.Ubar X) (fderiv ℝ (B'.Cs s) X (B'.Ubar X))],
          by linarith [abs_sub (B'.Cs s X * B'.errorC s X - 1 / 3 * B'.Cs s X * div3 B'.Ubar X)
              (fderiv ℝ (B'.Cs s) X (B'.Ubar X)),
            abs_sub (B'.Cs s X * B'.errorC s X) (1 / 3 * B'.Cs s X * div3 B'.Ubar X),
            neg_abs_le (B'.Cs s X * B'.errorC s X - 1 / 3 * B'.Cs s X * div3 B'.Ubar X -
              fderiv ℝ (B'.Cs s) X (B'.Ubar X))]⟩
    _ ≤ _ := by nlinarith

/-- `T g − V·∇_X g = (c̄_x X·∇_X + c̄_v V·∇_V) g`. -/
theorem transport_sub_free (B' : Background) {g : PhaseFn} (hg : PhaseCalc.Sm g) (X V : Vel 3) :
    B'.transport g X V - freeTransport g X V = PhaseCalc.sc B'.cx B'.cv g X V := by
  have hL : PhaseCalc.Lr B'.cx B'.cv (X, V) = (B'.cx • X, B'.cv • V) := by
    simp [PhaseCalc.Lr]
  rw [PhaseCalc.sc, hL, PhaseCalc.fderiv_jt_apply hg]
  simp only [transport, freeTransport, map_add]
  ring

end SpAux

/-- **Lemma C.10 (2), (C.10)**: `[∂_s + T − V·∇_X, D_{α,β}] f = O(C̄_s⟨X⟩⁻¹⟨V̊⟩ + ⟨X⟩⁻¹)
|D_{α,β} f|`, for a time-dependent `f`. -/
theorem commutator_selfSimilar (α β : MI) : ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 < s →
    ∀ f : ℝ → PhaseFn, ContDiff ℝ ∞ (fun p : ℝ × Vel 3 × Vel 3 ↦ f p.1 p.2.1 p.2.2) → ∀ X V,
      |(deriv (fun τ ↦ B'.Dab Wt τ α β (f τ) X V) s +
          B'.transport (B'.Dab Wt s α β (f s)) X V -
          freeTransport (B'.Dab Wt s α β (f s)) X V) -
        B'.Dab Wt s α β (fun Y W ↦ deriv (fun τ ↦ f τ Y W) s + B'.transport (f s) Y W -
          freeTransport (f s) Y W) X V| ≤
        C * (B'.Cs s X * bracket X ^ (-1 : ℝ) * bracket (B'.Vring s X V) + bracket X ^ (-1 : ℝ)) *
          |B'.Dab Wt s α β (f s) X V| := by
  obtain ⟨K0, hK00, hK0⟩ := SpAux.Cs_ss_le B
  obtain ⟨cφ, Cφ, C1, hcφ, hC1, hφ⟩ := SpAux.phi_bounds Wt
  obtain ⟨Cl, hCl⟩ := Wt.log_deriv
  set a := α.abs with ha
  set b := β.abs with hb
  have hr1 := B.P.one_lt_r
  set Ct := (a : ℝ) * (1 / B.r) * |Cl| / cφ + b * K0 with hCt
  have hCt0 : 0 ≤ Ct := by
    have : 0 < 1 / B.r := by positivity
    positivity
  refine ⟨Ct, fun B' hB' s hs f hf X V ↦ ?_⟩
  have hr : B'.r = B.r := by change B'.P.r = B.P.r; rw [hB'.1]
  have hfT : PhaseCalc.SmT f := hf
  set G : ℝ → PhaseFn := fun τ ↦ pdXV α β (f τ) with hG
  have hGT : PhaseCalc.SmT G := PhaseCalc.SmT.pdXVs hfT α β
  have hGs : PhaseCalc.Sm (G s) := hGT.slice s
  set w : Vel 3 → ℝ := fun Y ↦ Wt.φ Y ^ a * B'.Cs s Y ^ b with hw
  have hwc : ContDiff ℝ ∞ w := (Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _)
  have hDab : B'.Dab Wt s α β (f s) = PhaseCalc.mulX w (G s) := rfl
  set P := Wt.φ X with hPdef
  set c := B'.Cs s X with hcdef
  set g := G s X V with hgdef
  have hJ := bracket_pos X
  have hP : 0 < P := lt_of_lt_of_le (mul_pos hcφ hJ) (hφ X).1
  have hc : 0 < c := B'.Cs_pos s X
  -- the time derivative
  set Cτ := fderiv ℝ (fun p : ℝ × Vel 3 ↦ B'.Cs p.1 p.2) (s, X) (1, 0) with hCτdef
  have hCτ : HasDerivAt (fun τ ↦ B'.Cs τ X) Cτ s := B'.hasDerivAt_Cs_time s X
  have hGτ : HasDerivAt (fun τ ↦ G τ X V) (PhaseCalc.dt G s X V) s := by
    rw [PhaseCalc.dt_eq_T hGT]; exact PhaseCalc.hasDerivAt_T hGT s X V
  have hDτ : HasDerivAt (fun τ ↦ B'.Dab Wt τ α β (f τ) X V)
      (P ^ a * ((b : ℝ) * c ^ (b - 1) * Cτ) * g + P ^ a * c ^ b * PhaseCalc.dt G s X V) s :=
    ((hCτ.pow b).const_mul (P ^ a)).mul hGτ
  have hSD : PhaseCalc.Sm (B'.Dab Wt s α β (f s)) := by rw [hDab]; exact hGs.mulX hwc
  rw [hDτ.deriv, add_sub_assoc, SpAux.transport_sub_free B' hSD, hDab,
    PhaseCalc.sc_mulX (hwc.differentiable (by simp)) hGs]
  -- the right side
  have hR : (fun Y W ↦ deriv (fun τ ↦ f τ Y W) s + B'.transport (f s) Y W -
      freeTransport (f s) Y W) = PhaseCalc.dt f s + PhaseCalc.sc B'.cx B'.cv (f s) := by
    funext Y W
    rw [add_sub_assoc, SpAux.transport_sub_free B' (hfT.slice s)]; rfl
  have hdtS : PhaseCalc.Sm (PhaseCalc.dt f s) := (hfT.dts s).slice s
  have hRD : B'.Dab Wt s α β (PhaseCalc.dt f s + PhaseCalc.sc B'.cx B'.cv (f s)) X V =
      P ^ a * c ^ b * (PhaseCalc.dt G s X V + (PhaseCalc.sc B'.cx B'.cv (G s) X V +
        (B'.cx * a + B'.cv * b) * g)) := by
    change P ^ a * c ^ b * pdXV α β _ X V = _
    rw [PhaseCalc.pdXV_add hdtS ((hfT.slice s).sc _ _), PhaseCalc.pdXV_dt hfT,
      PhaseCalc.pdXV_sc (hfT.slice s)]
    rfl
  rw [hR, hRD]
  -- the derivative of the weight
  have hφd : DifferentiableAt ℝ Wt.φ X := Wt.contDiff.differentiable (by simp) X
  have hCd : DifferentiableAt ℝ (B'.Cs s) X :=
    (SpAux.contDiff_Cs B' s).differentiable (by simp) X
  have hwd : fderiv ℝ w X (B'.cx • X) = B'.cx * ((a : ℝ) * P ^ (a - 1) * fderiv ℝ Wt.φ X X *
      c ^ b + P ^ a * ((b : ℝ) * c ^ (b - 1) * fderiv ℝ (B'.Cs s) X X)) := by
    have hD : HasFDerivAt w _ X := (hφd.hasFDerivAt.pow a).mul (hCd.hasFDerivAt.pow b)
    rw [hD.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, map_smul,
      hPdef, hcdef]
    ring
  have hwX : w X = P ^ a * c ^ b := rfl
  have hmX : PhaseCalc.mulX w (G s) X V = P ^ a * c ^ b * g := rfl
  rw [hwd, hwX, hmX, SpAux.natCast_mul_pow_pred hP.ne', SpAux.natCast_mul_pow_pred hc.ne']
  set dφ := fderiv ℝ Wt.φ X X with hdφ
  set dC := fderiv ℝ (B'.Cs s) X X with hdC
  set K := Cτ + B'.cx * dC - B'.cv * c with hK
  set D := P ^ a * c ^ b * g with hDdef
  have hcx : B'.cx = 1 / B.r := by simp only [cx, hr]
  have hcx0 : 0 < 1 / B.r := by have : (1 : ℝ) < B.r := hr1; positivity
  have hKb : |K| ≤ K0 * c * (bracket X)⁻¹ := hK0 B' hB' s hs.le X
  have hφb : |dφ - P| ≤ |Cl| := (hCl X).trans (le_abs_self _)
  have hPJ : cφ * bracket X ≤ P := (hφ X).1
  have hcoef : |(a : ℝ) * B'.cx * (dφ - P) / P + (b : ℝ) * K / c| ≤ Ct * (bracket X)⁻¹ := by
    calc _ ≤ |(a : ℝ) * B'.cx * (dφ - P) / P| + |(b : ℝ) * K / c| := abs_add_le _ _
      _ ≤ a * (1 / B.r) * |Cl| / cφ * (bracket X)⁻¹ + b * K0 * (bracket X)⁻¹ := by
          gcongr ?_ + ?_
          · rw [abs_div, abs_mul, abs_mul, hcx, abs_of_pos hP, Nat.abs_cast, abs_of_pos hcx0,
              div_le_iff₀ hP]
            calc (a : ℝ) * (1 / B.r) * |dφ - P| ≤ a * (1 / B.r) * |Cl| := by gcongr
              _ = a * (1 / B.r) * |Cl| / cφ * (bracket X)⁻¹ * (cφ * bracket X) := by field_simp
              _ ≤ _ := by gcongr
          · rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hc, div_le_iff₀ hc]
            calc (b : ℝ) * |K| ≤ b * (K0 * c * (bracket X)⁻¹) := by gcongr
              _ = _ := by ring
      _ = Ct * (bracket X)⁻¹ := by rw [hCt]; ring
  have hJm : bracket X ^ (-1 : ℝ) = (bracket X)⁻¹ := Real.rpow_neg_one _
  have hextra : 0 ≤ c * (bracket X)⁻¹ * bracket (B'.Vring s X V) :=
    mul_nonneg (mul_nonneg hc.le (inv_nonneg.2 hJ.le)) (bracket_pos _).le
  rw [hJm]
  calc _ = |((a : ℝ) * B'.cx * (dφ - P) / P + (b : ℝ) * K / c) * D| := by
        congr 1
        rw [hK, hDdef]
        field_simp
        ring
    _ = |(a : ℝ) * B'.cx * (dφ - P) / P + (b : ℝ) * K / c| * |D| := abs_mul _ _
    _ ≤ Ct * (bracket X)⁻¹ * |D| := by gcongr
    _ ≤ Ct * (c * (bracket X)⁻¹ * bracket (B'.Vring s X V) + (bracket X)⁻¹) * |D| := by
        gcongr; exact le_add_of_nonneg_left hextra

end Background

end KineticTheory.Implosion

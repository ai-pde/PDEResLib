import PDEResLib.KineticTheory.Implosion.MicroLinear.MacroTransportPt
import PDEResLib.KineticTheory.Implosion.MicroLinear.Theorem63

/-!
# (6.8d): the top-order term and the proof of `macro_transport_term_le`

`macro_transport_term_le_mt` is the statement of `macro_transport_term_le` (`MacroForcing.lean`)
under the hypothesis `Hdd`, the statement of `lintegral_dd_bound_le` (proved in `MacroForcing.lean`,
which imports this file).

* `|α| < k`: `|D_{α,β}P_m[V·∇_X F_M]| ≲ C̄_s⟨X⟩⁻¹⟨V̊⟩^N M₁^{1/2}E_{|α|+1}(c)^{1/2}`
  (`Dab_projMicro_ft_FM_le`) and `⟨X⟩⁻¹C̄_s ≲ Λ^{1/2}` (`Hdd`, `abs_pairing_le_lam`).
* `|α| = k`, `β = 0`: `D_{α,0}P_m[V·∇_X F_M] − V·∇_X D_{α,0}F_M = R − Σₖᵢ φ₁^{|α|}∂^α∂ₖcᵢ
  P_M[VₖΦᵢ]` with `R` of order `|α|` (`top_rest_le`). Since `P_M[VₖΦᵢ] = Σₗ Aₖᵢₗ Φₗ`, the last sum
  paired with `D_{α,0}g` is `Σ ∂ₖf · Aₖᵢₗ G`, `f = ∂^α cᵢ`, `G = ⟨X⟩^η φ₁^{2|α|}⟨∂^α g, Φₗ⟩_V`;
  one integration by parts in `Xₖ` moves `∂ₖ` to `Aₖᵢₗ G` (`top_ibp_le`), and
  `∂ₖG` is of order `|α|` in `g` since `g` is micro (`micro_moment_eq`, `rest_sq_le`, as in
  `TopTerms.lean`). This produces the lower-order norms `‖D_q g‖_{Y_{Λ,η}}`, `|q| ≤ |α|`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow continuous_bracket
  measurable_ofReal_bracket norm_le_bracket one_le_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace MacroTr

open SymCalc PhaseCalc

/-! ### Integration in `X` -/

/-- `∫⟨X⟩^η Σᵢ E_m(cᵢ) ≲ Σ_{|p|≤m}‖D_p F_M‖²_{Y_η}` (Lemma C.13, `FMAux.TL`; as in
`lintegral_dd_bound_le`). -/
theorem lintegral_En_le (η : ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X) ≤
        ENNReal.ofReal C * ∑ p ∈ miPairs m, YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W)) := by
  obtain ⟨KT, hKT0, hKT⟩ := FMAux.TL B Wt m
  set Nc : ℝ := ∑ j ∈ Finset.range (m + 1), (3 : ℝ) ^ j
  have hNc : 0 ≤ Nc := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨Nc * KT, by positivity, fun B' hB' s hs W hW ↦ ?_⟩
  set S : Vel 3 → ℝ≥0∞ := fun X ↦ ∑ p ∈ miPairs m,
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) with hS
  have hE : ∀ X, ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X) ≤
      ENNReal.ofReal (Nc * KT) * S X := by
    intro X
    have e : ∑ i, FMAux.En Wt m (FMAux.wc W i) X = ∑ j ∈ Finset.range (m + 1),
        ∑ r : Fin j → Fin 3, ∑ i, (Wt.φ X ^ (List.ofFn r).length *
          PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2 := by
      unfold FMAux.En
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [List.length_ofFn]
    rw [e, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    have h1 : ∀ j ∈ Finset.range (m + 1), ENNReal.ofReal (∑ r : Fin j → Fin 3, ∑ i,
        (Wt.φ X ^ (List.ofFn r).length * PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2) ≤
        ENNReal.ofReal ((3 : ℝ) ^ j) * (ENNReal.ofReal KT * S X) := by
      intro j hj
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      calc ∑ r : Fin j → Fin 3, ENNReal.ofReal (∑ i, (Wt.φ X ^ (List.ofFn r).length *
            PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2)
          ≤ ∑ _r : Fin j → Fin 3, ENNReal.ofReal KT * S X := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            refine hKT B' hB' s hs W hW X (List.ofFn r) ?_
            rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul]
            congr 1
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← mul_assoc, ← ENNReal.ofReal_mul hNc]
  have hmeas : ∀ p : MI × MI, Measurable fun X ↦ ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) := fun p ↦
    (measurable_ofReal_bracket η).mul (measurable_ofReal_sq
      (SpAux.continuous_Dab B' Wt s p.1 p.2 (FMAux.sm_FM B' s hW))).lintegral_prod_right'
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X)
      ≤ ∫⁻ X, ENNReal.ofReal (Nc * KT) * (ENNReal.ofReal (bracket X ^ η) * S X) := by
        refine lintegral_mono fun X ↦ ?_
        rw [mul_left_comm]
        gcongr
        exact hE X
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        simp only [hS, Finset.mul_sum]
        rw [lintegral_finsetSum' _ fun p _ ↦ (hmeas p).aemeasurable]
        rfl

/-- `∫⟨X⟩^η Σ_{|q|≤n} ∫Λ|D_q g|² ≲ Σ_{|q|≤n} ‖D_q g‖²_{Y_{Λ,η}}`. -/
theorem lintegral_lam_one_le : ∃ C : ℝ, 0 < C ∧ ∀ (B' : Background) (s η : ℝ), 0 ≤ s →
    ∀ g, IsPhaseRegular η g → ∀ n : ℕ,
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
        (B'.Lam Q s X V ^ (1 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2) ≤
        ENNReal.ofReal C * ∑ q ∈ miPairs n, B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g) := by
  obtain ⟨C, hC, hlam⟩ := lintegral_lam_le_sigma Q
  refine ⟨C, hC, fun B' s η hs g hg n ↦ ?_⟩
  rw [B'.tt_lintegral_sum Q Wt s 1 η hg.1 n, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  unfold YLamNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  rw [mul_left_comm]
  gcongr
  simp_rw [Real.rpow_one]
  exact hlam B' s X _ (B'.isSchwartzFn_local_ml (B'.isPhaseRegular_Dab Wt hg hs q.1 q.2) s X)

include Wt in
/-- **Integrability of a pairing** dominated in `Y_{Λ,η}`: if `|f| ≤ G` and
`∫⟨X⟩^η ∫G²/Λ < ∞`, then `X ↦ ⟨X⟩^η ∫ f h dV` is integrable. -/
theorem integrable_pair (B' : Background) {s η : ℝ} (hs : 0 ≤ s) {f G h : PhaseFn}
    (hh : IsPhaseRegular η h) (hf : Continuous fun p : Vel 3 × Vel 3 ↦ f p.1 p.2)
    (hG : Continuous fun p : Vel 3 × Vel 3 ↦ G p.1 p.2) (hfG : ∀ X V, |f X V| ≤ G X V)
    (hfin : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X V) < ⊤) :
    Integrable (fun X ↦ bracket X ^ η * ∫ V, f X V * h X V) := by
  obtain ⟨C, hC, hlam⟩ := lintegral_lam_one_le Q Wt
  have hhc : Continuous fun p : Vel 3 × Vel 3 ↦ h p.1 p.2 := hh.1.continuous
  have hLc := B'.continuous_Lam_ml Q s
  have hmeasF : AEStronglyMeasurable fun X ↦ ∫ V, f X V * h X V :=
    ((hf.mul hhc).aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right'
  have hSm : Measurable fun X ↦ ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X V) :=
    (ENNReal.measurable_ofReal.comp ((hG.pow 2).div hLc
      fun p ↦ (B'.Lam_pos_pt Q s p.1 p.2).ne').measurable).lintegral_prod_right'
  refine integrable_of_sq_bound η hmeasF hSm (K := 1)
    (A := fun X ↦ ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ (1 : ℝ) * h X V ^ 2))
    (fun X ↦ ?_) hfin ?_
  · have h1 := B'.sq_integral_le_lam Q 1 s X (u := h X) (ψ := f X)
      (hhc.comp (continuous_const.prodMk continuous_id))
      (hf.comp (continuous_const.prodMk continuous_id))
    have e : ∫ V, f X V * h X V = ∫ V, h X V * f X V :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)
    have h3 : ∫⁻ V, ENNReal.ofReal (f X V ^ 2 / B'.Lam Q s X V ^ (1 : ℝ)) ≤
        ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X V) := by
      refine lintegral_mono fun V ↦ ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_one]
      have hL := B'.Lam_pos_pt Q s X V
      refine div_le_div_of_nonneg_right ?_ hL.le
      rw [← sq_abs (f X V)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfG X V) 2
    rw [e, ENNReal.ofReal_one, one_mul]
    calc _ ≤ _ := h1
      _ ≤ (∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V ^ (1 : ℝ) * h X V ^ 2)) *
          ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X V) := by gcongr
      _ = _ := mul_comm _ _
  · have h2 := hlam B' s η hs h hh 0
    simp only [miPairs_zero_ml, Finset.sum_singleton, FMAux.Dab_zero] at h2
    exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (B'.YLamNormSq_lt_top_ml Q hh hs))


/-- The statement of `lintegral_dd_bound_le` (`MacroForcing.lean`), as a hypothesis. -/
def DDBound (η : ℝ) : Prop :=
  ∀ α β : MI, ∃ A : ℝ, 0 ≤ A ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField,
    ContDiff ℝ ∞ W → ∀ K : ℝ, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
      ((K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs + 5) *
        √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X)) ^ 2 / B'.Lam Q s X V) ≤
      ENNReal.ofReal (A * K ^ 2) *
        ∑ p ∈ miPairs α.abs, YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W))

/-- `MI.abs (Pi.single (0 : Fin 3) m)` equals `m`. -/
theorem abs_single_mt (m : ℕ) : MI.abs (Pi.single (0 : Fin 3) m) = m := by
  simp [MI.abs, Pi.single_apply]

/-- **Pairing a function of order `m` in `F_M`**: if
`|f| ≤ K C̄_s⟨X⟩⁻¹⟨V̊⟩^N M₁^{1/2}(Σᵢ E_m(cᵢ))^{1/2}`, then `X ↦ ⟨X⟩^η∫ f h` is integrable and
`|⟨f, h⟩_{Y_η}| ≲ K (Σ_{|p|≤m}‖D_p F_M‖²_{Y_η})^{1/2} ‖h‖_{Y_{Λ,η}}`. -/
theorem pair_bound {η : ℝ} (Hdd : DDBound B Q Wt η) (m N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W → ∀ h, IsPhaseRegular η h →
    ∀ (f : PhaseFn) (K : ℝ), 0 ≤ K → Continuous (fun p : Vel 3 × Vel 3 ↦ f p.1 p.2) →
    (∀ X V, |f X V| ≤ K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ N *
      √(B'.M1 s X V) * √(∑ i, FMAux.En Wt m (FMAux.wc W i) X)) →
    Integrable (fun X ↦ bracket X ^ η * ∫ V, f X V * h X V) ∧
      |∫ X, bracket X ^ η * ∫ V, f X V * h X V| ≤
        C * K * √(∑ p ∈ miPairs m, (YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W))).toReal) *
          √(B'.YLamNormSq Q s η h).toReal := by
  obtain ⟨A, hA0, hA⟩ := Hdd (Pi.single 0 m) (Pi.single 0 N)
  obtain ⟨Cp, hCp, hpair⟩ := abs_pairing_le_lam Q
  refine ⟨√A * √Cp, by positivity, fun B' hB' s hs W hW h hh f K hK hfc hf ↦ ?_⟩
  rw [abs_single_mt, abs_single_mt] at hA
  set G : PhaseFn := fun X V ↦ K * (B'.Cs s X * (bracket X)⁻¹) *
    bracket (B'.Vring s X V) ^ (N + 2 * m + 5) * √(B'.M1 s X V) *
    √(∑ i, FMAux.En Wt m (FMAux.wc W i) X) with hGdef
  have hGc : Continuous fun p : Vel 3 × Vel 3 ↦ G p.1 p.2 := by
    have hC : Continuous fun p : Vel 3 × Vel 3 ↦ B'.Cs s p.1 :=
      (B'.continuous_Cs_ml s).comp continuous_fst
    have hJ : Continuous fun p : Vel 3 × Vel 3 ↦ bracket p.1 :=
        continuous_bracket.comp continuous_fst
    have hV : Continuous fun p : Vel 3 × Vel 3 ↦ B'.Vring s p.1 p.2 :=
      (SpAux.contDiff_Vring B' s).continuous
    have hM : Continuous fun p : Vel 3 × Vel 3 ↦ B'.M1 s p.1 p.2 := B'.continuous_M1_ml s
    have hE : Continuous fun p : Vel 3 × Vel 3 ↦ ∑ i, FMAux.En Wt m (FMAux.wc W i) p.1 :=
      continuous_finsetSum _ fun i _ ↦
        (FMAux.continuous_En Wt m (FMAux.contDiff_wc hW.1 i)).comp continuous_fst
    have hJ0 : ∀ p : Vel 3 × Vel 3, bracket p.1 ≠ 0 := fun p ↦ (bracket_pos p.1).ne'
    simp only [hGdef]
    exact ((((continuous_const.mul (hC.mul (hJ.inv₀ hJ0))).mul
      ((continuous_bracket.comp hV).pow _)).mul hM.sqrt).mul hE.sqrt)
  have hfG : ∀ X V, |f X V| ≤ G X V := by
    intro X V
    refine (hf X V).trans ?_
    simp only [hGdef]
    have hj := one_le_bracket (B'.Vring s X V)
    have := B'.Cs_pos s X; have := bracket_pos X
    gcongr
    omega
  have h1 := hA B' hB' s hs W hW.1 K
  set Yq : MI × MI → ℝ≥0∞ := fun q ↦ YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))
  have hYq : ∀ q, Yq q < ⊤ := fun q ↦ B'.YNormSq_Dab_FM_lt_top Wt hW hs q.1 q.2
  have hfin : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (G X V ^ 2 / B'.Lam Q s X V) < ⊤ :=
    h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun q _ ↦ hYq q))
  refine ⟨integrable_pair Q Wt B' hs hh hfc hGc hfG hfin, ?_⟩
  have key := hpair B' s η f G h hh hGc hfG
  set YL := B'.YLamNormSq Q s η h
  have hYL : YL < ⊤ := B'.YLamNormSq_lt_top_ml Q hh hs
  set Sr := ∑ q ∈ miPairs m, (Yq q).toReal
  have hSr : ∑ q ∈ miPairs m, Yq q = ENNReal.ofReal Sr := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun q _ ↦ (ENNReal.ofReal_toReal (hYq q).ne).symm
  have hS0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * ∫ V, f X V * h X V| ≤
      ENNReal.ofReal (√(A * K ^ 2 * Sr) * √(Cp * YL.toReal)) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCp.le,
      ENNReal.ofReal_toReal hYL.ne, ← hSr]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  refine key2.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hCp.le,
    Real.sqrt_sq hK]
  ring


/-! ### The top-order term: pointwise bounds -/

/-- The coefficient `Aₖᵢₗ = ⟨VₖΦᵢ, Φₗ⟩_V` (`P_M[VₖΦᵢ] = Σₗ Aₖᵢₗ Φₗ`). -/
def cA (B' : Background) (s : ℝ) (j : Fin 3) (i l : Fin 5) : Vel 3 → ℝ :=
  FMAux.Iv fun Y W ↦ Gf (some j, i) (B', s) Y W * B'.basis l s Y W

/-- `G = ⟨X⟩^η φ₁^{2|α|}⟨∂^α g, Φₗ⟩_V` (as in `TopTerms.lean`). -/
def Gm (B' : Background) (s η : ℝ) (α : MI) (g : PhaseFn) (l : Fin 5) : Vel 3 → ℝ :=
  fun Y ↦ bracket Y ^ η * (Wt.φ Y ^ (2 * α.abs) *
    FMAux.Iv (fun Y W ↦ pdXV α 0 g Y W * B'.basis l s Y W) Y)

/-- `|φ₁^{|u|}∂^u Aₜₗ| ≲ wₜ` (`iv_coef_le`). -/
theorem coef_le (t : Option (Fin 3) × Fin 5) (l : Fin 5) (u : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ X,
      |Wt.φ X ^ u.length * dXL u (FMAux.Iv fun Y W ↦ Gf t (B', s) Y W * B'.basis l s Y W) X| ≤
        K * scG Wt t (B', s) X := by
  obtain ⟨m, hG, hm⟩ := gsym_Gf B Wt t
  obtain ⟨C, hC, h⟩ := GaussSym.Dab_le (hG.mul (gsym_basis B Wt l)) (cnt u) 0
  set N := (cnt u).abs + 4
  refine ⟨C * (∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)).toReal,
    mul_nonneg hC ENNReal.toReal_nonneg, fun B' hB' s hs X ↦ ?_⟩
  have hadm : SpAux.Adm B (B', s) := ⟨hB', hs⟩
  have hsc := scG_nonneg Wt t (B', s) X
  refine (iv_coef_le Wt B' s (ldx_Gf_basis B Wt t hB' hs l) u (K := C * scG Wt t (B', s) X)
    (mul_nonneg hC hsc) X (N := N) fun V ↦ (h B' hB' s hs X V).trans ?_).trans (le_of_eq (by ring))
  have hmX := hm (B', s) hadm X V
  simp only [jv, vr] at hmX ⊢
  have hM := B'.M1_pos s X V
  have hq : √(B'.M1 s X V) * √(B'.M1 s X V) = B'.M1 s X V := Real.mul_self_sqrt hM.le
  have hj := one_le_bracket (B'.Vring s X V)
  calc C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * (cnt u).abs) * (m (B', s) X V *
        (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V)))
      ≤ C * bracket (B'.Vring s X V) ^ (MI.abs 0 + 2 * (cnt u).abs) * ((1 * scG Wt t (B', s) X *
          bracket (B'.Vring s X V) ^ 5 * √(B'.M1 s X V)) *
            (bracket (B'.Vring s X V) ^ 2 * √(B'.M1 s X V))) := by gcongr
    _ = C * scG Wt t (B', s) X * bracket (B'.Vring s X V) ^ (2 * (cnt u).abs + 7) *
          (√(B'.M1 s X V) * √(B'.M1 s X V)) := by rw [FMAux.miabs_zero]; ring
    _ ≤ _ := by
        rw [hq]
        gcongr
        omega

/-- The pointwise integration-by-parts error bound gives the stated quadratic energy estimate
after collecting the coefficient and weight bounds. -/
theorem ibp_arith {a E dA A n0 M1 M2 cc q Cs ip KA C0 c2 σ R D : ℝ}
    (ha : a ^ 2 ≤ E) (hdA : |dA| ≤ KA * q) (hA : |A| ≤ KA * Cs) (hcc : |cc| ≤ C0 * ip)
    (hq : q = Cs * ip) (hn0 : n0 ^ 2 ≤ c2 * σ) (hM1 : M1 ^ 2 ≤ R * (c2 * σ))
    (hM2 : M2 ^ 2 ≤ c2 * σ) (hD : q ^ 2 * c2 ≤ D) (hKA : 0 ≤ KA) (hC0 : 0 ≤ C0)
    (hip : 0 ≤ ip) (hCs : 0 ≤ Cs) (hR0 : 0 ≤ R) (hσ : 0 ≤ σ) :
    (a * (dA * n0 + A * (cc * n0 + ip * (M1 + M2)))) ^ 2 ≤
      3 * KA ^ 2 * ((1 + C0) ^ 2 + R + 1) * D * E * σ := by
  have hq0 : 0 ≤ q := hq ▸ mul_nonneg hCs hip
  have hc2σ : 0 ≤ c2 * σ := (sq_nonneg n0).trans hn0
  have hR : 0 ≤ R * (c2 * σ) := (sq_nonneg M1).trans hM1
  have hin : |dA * n0 + A * (cc * n0 + ip * (M1 + M2))| ≤
      KA * q * ((1 + C0) * |n0| + |M1| + |M2|) := by
    have h1 : |dA * n0| ≤ KA * q * |n0| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdA (abs_nonneg _)
    have h2 : |A * (cc * n0)| ≤ KA * q * (C0 * |n0|) := by
      rw [abs_mul, abs_mul, hq]
      calc |A| * (|cc| * |n0|) ≤ (KA * Cs) * ((C0 * ip) * |n0|) := by gcongr
        _ = _ := by ring
    have h3 : |A * (ip * (M1 + M2))| ≤ KA * q * (|M1| + |M2|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hip, hq]
      calc |A| * (ip * |M1 + M2|) ≤ (KA * Cs) * (ip * (|M1| + |M2|)) := by
            gcongr; exact abs_add_le _ _
        _ = _ := by ring
    calc |dA * n0 + A * (cc * n0 + ip * (M1 + M2))|
        = |dA * n0 + A * (cc * n0) + A * (ip * (M1 + M2))| := by ring_nf
      _ ≤ |dA * n0| + |A * (cc * n0)| + |A * (ip * (M1 + M2))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ KA * q * |n0| + KA * q * (C0 * |n0|) + KA * q * (|M1| + |M2|) := by gcongr
      _ = _ := by ring
  have hsq : ((1 + C0) * |n0| + |M1| + |M2|) ^ 2 ≤
      3 * ((1 + C0) ^ 2 * n0 ^ 2 + M1 ^ 2 + M2 ^ 2) := by
    have e1 : ((1 + C0) * |n0|) ^ 2 = (1 + C0) ^ 2 * n0 ^ 2 := by rw [mul_pow, sq_abs]
    have e2 : |M1| ^ 2 = M1 ^ 2 := sq_abs _
    have e3 : |M2| ^ 2 = M2 ^ 2 := sq_abs _
    nlinarith [sq_nonneg ((1 + C0) * |n0| - |M1|), sq_nonneg ((1 + C0) * |n0| - |M2|),
      sq_nonneg (|M1| - |M2|)]
  have hsq2 : 3 * ((1 + C0) ^ 2 * n0 ^ 2 + M1 ^ 2 + M2 ^ 2) ≤
      3 * ((1 + C0) ^ 2 + R + 1) * (c2 * σ) := by
    have : (1 + C0) ^ 2 * n0 ^ 2 ≤ (1 + C0) ^ 2 * (c2 * σ) :=
      mul_le_mul_of_nonneg_left hn0 (sq_nonneg _)
    nlinarith
  have hin2 : (dA * n0 + A * (cc * n0 + ip * (M1 + M2))) ^ 2 ≤
      KA ^ 2 * (3 * ((1 + C0) ^ 2 + R + 1)) * D * σ := by
    rw [← sq_abs]
    have hpos : 0 ≤ KA * q * ((1 + C0) * |n0| + |M1| + |M2|) := by positivity
    calc |dA * n0 + A * (cc * n0 + ip * (M1 + M2))| ^ 2
        ≤ (KA * q * ((1 + C0) * |n0| + |M1| + |M2|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hin 2
      _ = KA ^ 2 * q ^ 2 * ((1 + C0) * |n0| + |M1| + |M2|) ^ 2 := by ring
      _ ≤ KA ^ 2 * q ^ 2 * (3 * ((1 + C0) ^ 2 + R + 1) * (c2 * σ)) := by
          gcongr; exact hsq.trans hsq2
      _ = KA ^ 2 * (3 * ((1 + C0) ^ 2 + R + 1)) * (q ^ 2 * c2) * σ := by ring
      _ ≤ _ := by
          have : 0 ≤ (1 + C0) ^ 2 + R + 1 := by positivity
          gcongr
  have hE0 : 0 ≤ E := (sq_nonneg a).trans ha
  rw [mul_pow]
  calc a ^ 2 * (dA * n0 + A * (cc * n0 + ip * (M1 + M2))) ^ 2
      ≤ E * (KA ^ 2 * (3 * ((1 + C0) ^ 2 + R + 1)) * D * σ) :=
        mul_le_mul ha hin2 (sq_nonneg _) hE0
    _ = _ := by ring


/-- Assume `0 < K`, `0 ≤ E`, `E = 0 → x ≤ 0`, and `S ≠ ⊤ → x ≤ K * E * S.toReal`. Then the
nonnegative extended-real value of `x` is bounded above by `ENNReal.ofReal K * ENNReal.ofReal E *
S`. -/
theorem ofReal_le_of_toReal {x K E : ℝ} {S : ℝ≥0∞} (hK : 0 < K) (hE : 0 ≤ E)
    (h0 : E = 0 → x ≤ 0) (h : S ≠ ⊤ → x ≤ K * E * S.toReal) :
    ENNReal.ofReal x ≤ ENNReal.ofReal K * ENNReal.ofReal E * S := by
  by_cases hS : S = ⊤
  · rcases hE.eq_or_lt with hE0 | hE0
    · rw [ENNReal.ofReal_eq_zero.2 (h0 hE0.symm)]; exact zero_le
    · rw [hS, ENNReal.mul_top (by simp [hK, hE0])]; exact le_top
  · rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_mul hK.le,
      ← ENNReal.ofReal_mul (mul_nonneg hK.le hE)]
    exact ENNReal.ofReal_le_ofReal (h hS)

open FMAux in
/-- **The integrand after the integration by parts, pointwise** (`θ = 1`):
`|f ∂ₖ(A G)|² ≤ K ⟨X⟩^{2η} Σᵢ E_{|α|}(cᵢ) Σ_{|q|≤|α|} ∫Λ|D_q g|²`, `f = φ₁^{|α|}∂^αcᵢ`. -/
theorem top_main_sq (hQ : TransportAdmissible Q B.r) (α : MI) (j : Fin 3) (i l : Fin 5)
    (η : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField,
      ContDiff ℝ ∞ W → ∀ g, IsPhaseRegular η g → B'.projMicro s g = g → ∀ X,
      ENNReal.ofReal (((Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc W i) X) *
        (fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
          cA B' s j i l X * ((η * X j / bracket X ^ 2 +
            2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
          (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single j 1) 0 g X W * B'.basis l s X W) +
            ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single j 1) 0 (B'.basis l s) X W))))
          ^ 2) ≤
        ENNReal.ofReal K * ENNReal.ofReal (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) *
          (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
            (B'.Lam Q s X W ^ (1 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨KV, KP, CW, Cφ, C1, hKV, hKP, hCW, hCφ, hC1, hφX, hB⟩ := B.tt_consts Q Wt hQ α l j
  have hθ : 0 ≤ Q.gain * (1 : ℝ) := by have := hQ.three_lt_gain; positivity
  obtain ⟨K0, hK0, hc0⟩ := coef_le B Wt (some j, i) l []
  obtain ⟨K1, hK1, hc1⟩ := coef_le B Wt (some j, i) l [j]
  obtain ⟨gM, hgM⟩ : ∃ x, x = (gaussMom (2 * (α.abs + 3))).toReal := ⟨_, rfl⟩
  have hgM0 : 0 ≤ gM := hgM ▸ ENNReal.toReal_nonneg
  obtain ⟨C₀, hC₀⟩ : ∃ x, x = |η| * Cφ + 2 * α.abs * C1 := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := hC₀ ▸ by positivity
  obtain ⟨KA, hKA⟩ : ∃ x, x = K0 + K1 := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := hKA ▸ add_nonneg hK0 hK1
  obtain ⟨Kf, hKf⟩ : ∃ x : ℝ, x = 3 * KA ^ 2 * ((1 + C₀) ^ 2 + 4 ^ (α.abs + 1) + 1) *
    (CW ^ 2 * (KP ^ 2 * gM)) := ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := hKf ▸ by positivity
  refine ⟨Kf + 1, by linarith, fun B' hB' s hs W hW g hg hm X ↦ ?_⟩
  obtain ⟨hGb, hΦb, hW'⟩ := hB B' hB' s hs X
  have hφ := SymCalc.phi_pos Wt X
  have hC := B'.Cs_pos s X
  have hJ := bracket_pos X
  obtain ⟨Cθ, hCθd⟩ : ∃ x, x = B'.Cs s X ^ ((Q.γ + 3) * (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hCθ : 0 < Cθ := hCθd ▸ Real.rpow_pos_of_pos hC _
  rw [← hCθd] at hW'
  have hCθ2 : B'.Cs s X ^ ((Q.γ + 3) * (1 : ℝ)) = Cθ ^ 2 := by
    rw [hCθd, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]; congr 1; push_cast; ring
  -- the `g`-moments
  have hΦ0 : ∀ W, |B'.basis l s X W| ≤ KP * (bracket (B'.Vring s X W) ^ (2 * (α.abs + 3)) *
      √(B'.M1 s X W)) := fun W ↦ by
    have := hΦb 0 (by rw [miabs_zero]; omega) W; rwa [Dab_zero] at this
  have hn0 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    (2 * (α.abs + 3)) (contDiff_slice (sm_basis B' l s) X).continuous hΦ0
  have hM2 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    (2 * (α.abs + 3)) (cont_Dab_slice B' Wt s _ 0 (sm_basis B' l s) X)
    (hΦb (Pi.single j 1) (by rw [tt_abs_single]; omega))
  rw [hCθ2] at hn0 hM2
  have hmic := micro_moment_eq Wt hs hg hm l (j :: lX α) X
  rw [cnt_cons, cnt_lX] at hmic
  have hr := rest_sq_le Q Wt hθ B' s hg.1 (sm_basis B' l s) (j :: lX α) X (2 * (α.abs + 3))
    (c := KP) (fun a ha W ↦ hΦb a (by simp only [List.length_cons, length_lX] at ha; omega) W)
  simp only [List.length_cons, length_lX, Nat.add_sub_cancel] at hr
  rw [← neg_eq_iff_eq_neg.mpr hmic, hCθ2, neg_sq,
    ← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hr
  -- the coefficients
  have ha : (Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc W i) X) ^ 2 ≤
      ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X := by
    have h := FMAux.le_En Wt (FMAux.wc W i) X (t := lX α) (m := α.abs) (by rw [length_lX])
    rw [length_lX] at h
    exact h.trans (Finset.single_le_sum (f := fun i ↦ FMAux.En Wt α.abs (FMAux.wc W i) X)
      (fun i _ ↦ FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
  have hA : |cA B' s j i l X| ≤ KA * B'.Cs s X := by
    have h := hc0 B' hB' s hs X
    simp only [List.length_nil, pow_zero, one_mul, scG, Option.elim] at h
    exact h.trans (by rw [hKA]; gcongr; linarith)
  have hdA : |fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1)| ≤
      KA * (B'.Cs s X * (Wt.φ X)⁻¹) := by
    have h := hc1 B' hB' s hs X
    simp only [List.length_singleton, pow_one, scG, Option.elim] at h
    have e : dXL [j] (FMAux.Iv fun Y W ↦ Gf (some j, i) (B', s) Y W * B'.basis l s Y W) X =
        fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1) := rfl
    rw [e, abs_mul, abs_of_pos hφ, ← le_div_iff₀' hφ] at h
    refine h.trans ?_
    rw [div_eq_mul_inv, mul_assoc]
    gcongr
    rw [hKA]; linarith
  have hcc : |η * X j / bracket X ^ 2 +
      2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)| ≤
      C₀ * (Wt.φ X)⁻¹ := by
    obtain ⟨hφC, hdφ⟩ := hφX X
    have hXk : |X j| ≤ bracket X := by
      refine le_trans ?_ (norm_le_bracket X)
      have := PiLp.norm_apply_le X j
      simpa [Real.norm_eq_abs] using this
    have h1 : |η * X j / bracket X ^ 2| ≤ |η| * Cφ * (Wt.φ X)⁻¹ := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < bracket X ^ 2)]
      rw [div_le_iff₀ (by positivity)]
      have h2 : bracket X ≤ Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2 := by
        have e : Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2 = bracket X * ((Cφ * bracket X) / Wt.φ X) := by
          field_simp
        rw [e]
        exact le_mul_of_one_le_right hJ.le ((one_le_div hφ).2 hφC)
      calc |η| * |X j| ≤ |η| * bracket X := by gcongr
        _ ≤ |η| * (Cφ * (Wt.φ X)⁻¹ * bracket X ^ 2) := by gcongr
        _ = _ := by ring
    have h3 : |2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)| ≤
        2 * α.abs * C1 * (Wt.φ X)⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos hφ, abs_of_nonneg (by positivity), div_eq_mul_inv,
        mul_assoc (2 * (α.abs : ℝ)) C1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdφ (inv_nonneg.2 hφ.le))
        (by positivity)
    rw [hC₀]
    calc _ ≤ |η * X j / bracket X ^ 2| +
          |2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)| :=
          abs_add_le _ _
      _ ≤ _ := by linarith
  have hE0 : 0 ≤ ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X :=
    Finset.sum_nonneg fun _ _ ↦ FMAux.En_nonneg _ _ _ _
  refine ofReal_le_of_toReal (by linarith) hE0 (fun h0 ↦ ?_) (fun hS ↦ ?_)
  · rw [h0] at ha
    have : Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc W i) X = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ha (sq_nonneg _))
    rw [this]; simp
  -- to real numbers
  have hgMt : gaussMom (2 * (α.abs + 3)) ≠ ⊤ := (gaussMom_lt_top _).ne
  have hn0' := tt_toReal_le (by positivity) hgMt hS hn0
  have hM2' := tt_toReal_le (by positivity) hgMt hS hM2
  have hr' := tt_toReal_le (by positivity) hgMt hS hr
  rw [← hgM] at hn0' hM2' hr'
  obtain ⟨σ, hσ⟩ : ∃ x, x = (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ (1 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)).toReal := ⟨_, rfl⟩
  rw [← hσ] at hn0' hM2' hr' ⊢
  have hσ0 : 0 ≤ σ := hσ ▸ ENNReal.toReal_nonneg
  have hD : (B'.Cs s X * (Wt.φ X)⁻¹) ^ 2 * (KP ^ 2 / Cθ ^ 2 * gM) ≤ CW ^ 2 * (KP ^ 2 * gM) := by
    have hq : (B'.Cs s X * (Wt.φ X)⁻¹) ^ 2 ≤ CW ^ 2 * Cθ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hW' 2
    calc (B'.Cs s X * (Wt.φ X)⁻¹) ^ 2 * (KP ^ 2 / Cθ ^ 2 * gM)
        ≤ CW ^ 2 * Cθ ^ 2 * (KP ^ 2 / Cθ ^ 2 * gM) := by gcongr
      _ = _ := by field_simp
  refine (ibp_arith (R := ((4 ^ (α.abs + 1) : ℕ) : ℝ)) ha hdA hA hcc rfl ?_ ?_ ?_ hD hKA0 hC₀0
    (inv_nonneg.2 hφ.le) hC.le (by positivity) hσ0).trans ?_
  · linarith
  · push_cast at hr' ⊢; linarith
  · linarith
  rw [hKf]
  push_cast
  have : 0 ≤ (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) * σ := mul_nonneg hE0 hσ0
  linarith


open FMAux in
/-- **The products without the derivative on `g`'s side** (for integrability), `θ = 0`:
`|(φ₁^{|t|}∂^t cᵢ)(φ₁^{−e}A n₀)|² ≤ K Σᵢ E_{|t|}(cᵢ) Σ_{|q|≤|α|}∫|D_q g|²`, `e ≤ 1`. -/
theorem top_zero_sq (α : MI) (j : Fin 3) (i l : Fin 5) (t : List (Fin 3)) (e : ℕ) (he : e ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField,
      ContDiff ℝ ∞ W → ∀ η g, IsPhaseRegular η g → ∀ X,
      ENNReal.ofReal (((Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X) *
        ((Wt.φ X)⁻¹ ^ e * cA B' s j i l X * ∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W)) ^ 2) ≤
        ENNReal.ofReal K * ENNReal.ofReal (∑ i, FMAux.En Wt t.length (FMAux.wc W i) X) *
          (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
            (B'.Lam Q s X W ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)) := by
  obtain ⟨K0, hK0, hc0⟩ := coef_le B Wt (some j, i) l []
  obtain ⟨KP, hKP, hP⟩ := FMAux.Dab_basis_le B Wt l 0 0
  obtain ⟨c, Kc, hc, hKc, hCsb⟩ := SpAux.Cs_bounds B
  obtain ⟨cφ, hcφ, hφi⟩ := phi_inv_le Wt
  have hθ : 0 ≤ Q.gain * (0 : ℝ) := by simp
  obtain ⟨gM, hgM⟩ : ∃ x, x = (gaussMom 4).toReal := ⟨_, rfl⟩
  have hgM0 : 0 ≤ gM := hgM ▸ ENNReal.toReal_nonneg
  obtain ⟨Bb, hBb⟩ : ∃ x : ℝ, x = (1 + cφ⁻¹) * (K0 * Kc) := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := hBb ▸ by positivity
  refine ⟨Bb ^ 2 * (KP ^ 2 * gM) + 1, by positivity, fun B' hB' s hs W hW η g hg X ↦ ?_⟩
  have hφ := SymCalc.phi_pos Wt X
  have hC := B'.Cs_pos s X
  have hΦ0 : ∀ W, |B'.basis l s X W| ≤ KP * (bracket (B'.Vring s X W) ^ 4 * √(B'.M1 s X W)) := by
    intro W
    have h := hP B' hB' s hs X W
    rw [Dab_zero, FMAux.miabs_zero] at h
    exact h.trans (le_of_eq (by ring))
  have hn0 := tt_moment_sq_le Q Wt hθ B' s hg.1 (n := α.abs) (b := α) le_rfl X
    4 (contDiff_slice (sm_basis B' l s) X).continuous hΦ0
  rw [mul_zero, Real.rpow_zero, div_one] at hn0
  have ha : (Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X) ^ 2 ≤
      ∑ i, FMAux.En Wt t.length (FMAux.wc W i) X :=
    (FMAux.le_En Wt (FMAux.wc W i) X le_rfl).trans
      (Finset.single_le_sum (f := fun i ↦ FMAux.En Wt t.length (FMAux.wc W i) X)
        (fun i _ ↦ FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
  have hb : |(Wt.φ X)⁻¹ ^ e * cA B' s j i l X| ≤ Bb := by
    have h := hc0 B' hB' s hs X
    simp only [List.length_nil, pow_zero, one_mul, scG, Option.elim] at h
    have h1 : |cA B' s j i l X| ≤ K0 * Kc :=
      h.trans (mul_le_mul_of_nonneg_left ((hCsb B' hB' s X).2 hs) hK0)
    have h2 : (Wt.φ X)⁻¹ ^ e ≤ 1 + cφ⁻¹ := by
      interval_cases e
      · simp only [pow_zero, le_add_iff_nonneg_right, inv_nonneg]; positivity
      · rw [pow_one]
        have := hφi X
        have h3 : cφ⁻¹ * (bracket X)⁻¹ ≤ cφ⁻¹ :=
          mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_bracket X))
        linarith
    rw [abs_mul, abs_of_nonneg (by positivity), hBb]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  have hE0 : 0 ≤ ∑ i, FMAux.En Wt t.length (FMAux.wc W i) X :=
    Finset.sum_nonneg fun _ _ ↦ FMAux.En_nonneg _ _ _ _
  refine ofReal_le_of_toReal (by positivity) hE0 (fun h0 ↦ ?_) (fun hS ↦ ?_)
  · rw [h0] at ha
    have : Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ha (sq_nonneg _))
    rw [this]; simp
  have hn0' := tt_toReal_le (by positivity) (gaussMom_lt_top _).ne hS hn0
  rw [← hgM] at hn0'
  obtain ⟨σ, hσ⟩ : ∃ x, x = (∑ q ∈ miPairs α.abs, ∫⁻ W, ENNReal.ofReal
      (B'.Lam Q s X W ^ (0 : ℝ) * B'.Dab Wt s q.1 q.2 g X W ^ 2)).toReal := ⟨_, rfl⟩
  rw [← hσ] at hn0' ⊢
  have hσ0 : 0 ≤ σ := hσ ▸ ENNReal.toReal_nonneg
  set a := Wt.φ X ^ t.length * dXL t (FMAux.wc W i) X
  set n := ∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W
  set b := (Wt.φ X)⁻¹ ^ e * cA B' s j i l X
  have hb2 : b ^ 2 ≤ Bb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have e1 : (a * (b * n)) ^ 2 = a ^ 2 * (b ^ 2 * n ^ 2) := by ring
  rw [e1]
  have h1 : b ^ 2 * n ^ 2 ≤ Bb ^ 2 * (KP ^ 2 * gM * σ) :=
    mul_le_mul hb2 (by linarith) (sq_nonneg _) (sq_nonneg _)
  calc a ^ 2 * (b ^ 2 * n ^ 2) ≤ (∑ i, FMAux.En Wt t.length (FMAux.wc W i) X) *
        (Bb ^ 2 * (KP ^ 2 * gM * σ)) := mul_le_mul ha h1 (by positivity) hE0
    _ ≤ _ := by
        have : 0 ≤ (∑ i, FMAux.En Wt t.length (FMAux.wc W i) X) * σ := mul_nonneg hE0 hσ0
        nlinarith


/-- Assume `0 ≤ s`, `W` is a regular macro field at weight exponent `η`, and `B.Sibling B'`. Then
`∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X)` is
finite. -/
theorem En_fin {η : ℝ} (m : ℕ) {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {W : MacroField} (hW : IsMacroRegular η W) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η) *
      ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X) < ⊤ := by
  obtain ⟨C, -, hC⟩ := lintegral_En_le B Wt η m
  exact (hC B' hB' s hs W hW.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.2 fun q _ ↦ B'.YNormSq_Dab_FM_lt_top Wt hW hs q.1 q.2))

/-- If `W` is smooth, then the map `fun X ↦ ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X)`
is measurable. -/
theorem measurable_En (m : ℕ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    Measurable fun X ↦ ENNReal.ofReal (∑ i, FMAux.En Wt m (FMAux.wc W i) X) :=
  ENNReal.measurable_ofReal.comp (continuous_finsetSum _ fun i _ ↦
    FMAux.continuous_En Wt m (FMAux.contDiff_wc hW i)).measurable

/-- Measurability in `X` of the integrand in the second family of terms (step in the proof of
`top_ibp_le`). -/
private theorem top_ibp_le_mF2 {α : MI} {j : Fin 3} {i l : Fin 5} (η : ℝ) {B' : Background} {s : ℝ}
    {g : PhaseFn} {c : Vel 3 → ℝ}
    (hm0 : AEStronglyMeasurable (fun X ↦ ∫ W : Vel 3, B'.Dab Wt s α 0 g X W * B'.basis l s X W)
    volume)
    (hm1 : AEStronglyMeasurable (fun X ↦ ∫ W : Vel 3, B'.Dab Wt s (α + Pi.single j 1) 0 g X W *
    B'.basis l s X W) volume)
    (hm2 : AEStronglyMeasurable (fun X ↦ ∫ W : Vel 3, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single
    j 1) 0 (B'.basis l s) X W) volume) (mφ : Measurable Wt.φ)
      (mA : AEStronglyMeasurable (cA B' s j i l))
    (mdA : AEStronglyMeasurable fun X ↦ fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1))
    (mdφ : Measurable fun X ↦ fderiv ℝ Wt.φ X (EuclideanSpace.single j 1))
    (mJ : Measurable (bracket : Vel 3 → ℝ)) (mXj : Measurable fun X : Vel 3 ↦ X j)
    (mt : ∀ t : List (Fin 3), Measurable fun X ↦ Wt.φ X ^ t.length * dXL t c X) :
    AEStronglyMeasurable fun X ↦ (Wt.φ X ^ α.abs * dXL (lX α) c X) * (fderiv ℝ (cA B' s j i l) X
    (EuclideanSpace.single j 1) * (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) + cA B' s j i l X
    * ((η * X j / bracket X ^ 2 + 2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ
    X)) * (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) + (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α +
    Pi.single j 1) 0 g X W * B'.basis l s X W) + ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single
    j 1) 0 (B'.basis l s) X W))) := by
  have mcc : Measurable fun X : Vel 3 ↦ η * X j / bracket X ^ 2 +
      2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X) :=
    ((measurable_const.mul mXj).div (mJ.pow_const 2)).add (measurable_const.mul (mdφ.div mφ))
  have h := mt (lX α)
  rw [length_lX] at h
  exact h.aestronglyMeasurable.mul ((mdA.mul hm0).add
    (mA.mul ((mcc.aestronglyMeasurable.mul hm0).add
      (mφ.inv.aestronglyMeasurable.mul (hm1.add hm2)))))

open FMAux in
/-- **One top term** (`|α| = k`, `β = 0`): `Tₖᵢₗ = ⟨X⟩^η (φ₁^{|α|}∂^α∂ₖcᵢ) Aₖᵢₗ ⟨D_{α,0}g, Φₗ⟩_V`
is integrable and
`|∫ Tₖᵢₗ| ≲ (Σ_{|p|≤|α|}‖D_pF_M‖²_{Y_η})^{1/2}(Σ_{|q|≤|α|}‖D_q g‖²_{Y_{Λ,η}})^{1/2}`:
one integration by parts in `Xₖ`, then `top_main_sq`. -/
theorem top_ibp_le (hQ : TransportAdmissible Q B.r) (α : MI) (j : Fin 3) (i l : Fin 5)
    (η : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      Integrable (fun X ↦ bracket X ^ η * ((Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
        pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) *
          ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V)) ∧
      |∫ X, bracket X ^ η * ((Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
        pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) *
          ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V)| ≤
        C * √(∑ p ∈ miPairs α.abs, (YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W))).toReal) *
          √(∑ q ∈ miPairs α.abs, (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) := by
  obtain ⟨K2, hK2, h2⟩ := top_main_sq B Q Wt hQ α j i l η
  obtain ⟨K1, hK1, h1⟩ := top_zero_sq B Q Wt α j i l (j :: lX α) 1 le_rfl
  obtain ⟨K3, hK3, h3⟩ := top_zero_sq B Q Wt α j i l (lX α) 0 zero_le_one
  obtain ⟨CE, hCE0, hCE⟩ := lintegral_En_le B Wt η α.abs
  obtain ⟨CL, hCL, hlam⟩ := lintegral_lam_one_le Q Wt
  refine ⟨√K2 * √CE * √CL, by positivity, fun B' hB' s hs W hW g hg hm ↦ ?_⟩
  set c := FMAux.wc W i
  have hc : ContDiff ℝ ∞ c := FMAux.contDiff_wc hW.1 i
  set f := dXL (lX α) c
  have hf : ContDiff ℝ ∞ f := contDiff_dXL hc _
  have hAc : ContDiff ℝ ∞ (cA B' s j i l) := (ldx_Gf_basis B Wt (some j, i) hB' hs l).contDiff
  have hp : ContDiff ℝ ∞ (Iv fun Y W ↦ pdXV α 0 g Y W * B'.basis l s Y W) :=
    (LDX_mul (regular_pdXV hg α 0) (sm_basis B' l s)
      (Background.locPoly_basis Wt B' hs l)).contDiff
  have hGm : ContDiff ℝ ∞ (Gm Wt B' s η α g l) :=
    (contDiff_bracket_rpow η).mul ((Wt.contDiff.pow _).mul hp)
  have hAG : ContDiff ℝ ∞ (fun Y ↦ cA B' s j i l Y * Gm Wt B' s η α g l Y) := hAc.mul hGm
  have hJ : ∀ X : Vel 3, 0 < bracket X ^ η := fun X ↦ Real.rpow_pos_of_pos (bracket_pos X) η
  -- the moments
  have hn0 : ∀ X, ∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W =
      Wt.φ X ^ α.abs * Iv (fun Y W ↦ pdXV α 0 g Y W * B'.basis l s Y W) X :=
    tt_n0_eq Wt B' s g α l
  -- the identities
  have eT : ∀ X : Vel 3, bracket X ^ η * ((Wt.φ X ^ α.abs * dXL (lX α) (wT W (some j, i)) X) *
      pairV (Gf (some j, i) (B', s) X) (B'.basis l s X) *
        ∫ V, B'.Dab Wt s α 0 g X V * B'.basis l s X V) =
      fderiv ℝ f X (EuclideanSpace.single j 1) * (cA B' s j i l X * Gm Wt B' s η α g l X) := by
    intro X
    have e1 : dXL (lX α) (wT W (some j, i)) X = fderiv ℝ f X (EuclideanSpace.single j 1) := by
      change dXL (lX α) (dXL [j] c) X = _
      rw [← dXL_append_ml, dXL_perm hc (List.perm_append_singleton j (lX α)) X]
      rfl
    rw [e1, hn0 X]
    simp only [Gm, cA, pairV, Iv]
    rw [two_mul, pow_add]
    ring
  have e1 : ∀ X, fderiv ℝ f X (EuclideanSpace.single j 1) *
      (cA B' s j i l X * Gm Wt B' s η α g l X) = bracket X ^ η *
      ((Wt.φ X ^ (j :: lX α).length * dXL (j :: lX α) c X) *
        ((Wt.φ X)⁻¹ ^ 1 * cA B' s j i l X * ∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W)) := by
    intro X
    have hφ := SymCalc.phi_pos Wt X
    rw [hn0 X]
    have e : dXL (j :: lX α) c X = fderiv ℝ f X (EuclideanSpace.single j 1) := rfl
    simp only [e, Gm, List.length_cons, length_lX]
    field_simp
    ring
  have e3 : ∀ X : Vel 3, f X * (cA B' s j i l X * Gm Wt B' s η α g l X) = bracket X ^ η *
      ((Wt.φ X ^ (lX α).length * dXL (lX α) c X) *
        ((Wt.φ X)⁻¹ ^ 0 * cA B' s j i l X * ∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W)) := by
    intro X
    rw [hn0 X]
    simp only [Gm, length_lX, pow_zero, one_mul, f]
    rw [two_mul, pow_add]
    ring
  have e2 : ∀ X, f X * fderiv ℝ (fun Y ↦ cA B' s j i l Y * Gm Wt B' s η α g l Y) X
      (EuclideanSpace.single j 1) = bracket X ^ η * ((Wt.φ X ^ α.abs * dXL (lX α) c X) *
        (fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
          cA B' s j i l X * ((η * X j / bracket X ^ 2 +
            2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)) *
            (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
          (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single j 1) 0 g X W * B'.basis l s X W) +
            ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single j 1) 0 (B'.basis l s) X W)))) := by
    intro X
    rw [fderiv_fun_mul (hAc.differentiable (by simp) X) (hGm.differentiable (by simp) X)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hG : fderiv ℝ (Gm Wt B' s η α g l) X (EuclideanSpace.single j 1) =
        bracket X ^ η * Wt.φ X ^ α.abs * ((η * X j / bracket X ^ 2 +
          2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)) *
          (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
        (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single j 1) 0 g X W * B'.basis l s X W) +
          ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single j 1) 0 (B'.basis l s) X W)) :=
      tt_fderiv_eq Wt B' hs hg α l j X
    have hp2 : Wt.φ X ^ (2 * α.abs) = Wt.φ X ^ α.abs * Wt.φ X ^ α.abs := by
      rw [two_mul, pow_add]
    rw [hG]
    simp only [Gm]
    rw [hn0 X, hp2]
    ring
  -- integrability of the three products
  have hS0 := B'.tt_fin_zero Q Wt hs hg α.abs
  have hS1 : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∑ q ∈ miPairs α.abs, ∫⁻ V, ENNReal.ofReal
      (B'.Lam Q s X V ^ (1 : ℝ) * B'.Dab Wt s q.1 q.2 g X V ^ 2) < ⊤ :=
    (hlam B' s η hs g hg α.abs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.2 fun q _ ↦
        B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs q.1 q.2) hs))
  have hnm : ∀ b : MI, ∀ ψ : PhaseFn, Sm ψ →
      AEStronglyMeasurable fun X ↦ ∫ W, B'.Dab Wt s b 0 g X W * ψ X W := by
    intro b ψ hψ
    exact ((SpAux.continuous_Dab B' Wt s b 0 hg.1).mul hψ.continuous
      |>.aestronglyMeasurable (μ := volume.prod volume)).integral_prod_right'
  have hm0 := hnm α (B'.basis l s) (sm_basis B' l s)
  have hm1 := hnm (α + Pi.single j 1) (B'.basis l s) (sm_basis B' l s)
  have hm2 := hnm α _ (FMAux.sm_Dab B' Wt s (Pi.single j 1) 0 (sm_basis B' l s))
  have mφ : Measurable Wt.φ := Wt.contDiff.continuous.measurable
  have mA : Measurable (cA B' s j i l) := hAc.continuous.measurable
  have mdA : Measurable fun X ↦ fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1) :=
    ((hAc.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have mdφ : Measurable fun X ↦ fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) :=
    ((Wt.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  have mJ : Measurable (bracket : Vel 3 → ℝ) := continuous_bracket.measurable
  have mXj : Measurable fun X : Vel 3 ↦ X j := by fun_prop
  have mt : ∀ t : List (Fin 3), Measurable fun X ↦ Wt.φ X ^ t.length * dXL t c X := fun t ↦
    (mφ.pow_const _).mul (contDiff_dXL hc t).continuous.measurable
  have hEn := fun m ↦ En_fin B Wt m hB' hs hW
  have I1 : Integrable fun X ↦ fderiv ℝ f X (EuclideanSpace.single j 1) *
      (cA B' s j i l X * Gm Wt B' s η α g l X) := by
    have hm := (mt (j :: lX α)).aestronglyMeasurable.mul
      (((mφ.inv.pow_const (1 : ℕ)).mul mA).aestronglyMeasurable.mul hm0)
    have hbound := h1 B' hB' s hs W hW.1 η g hg
    have hSm := measurable_En Wt (j :: lX α).length hW.1
    have hSint := hEn (j :: lX α).length
    have h := integrable_of_sq_bound η hm hSm hbound hSint hS0
    exact h.congr (Filter.Eventually.of_forall fun X ↦ (e1 X).symm)
  have I3 : Integrable fun X ↦ f X * (cA B' s j i l X * Gm Wt B' s η α g l X) := by
    have hm := (mt (lX α)).aestronglyMeasurable.mul
      (((mφ.inv.pow_const (0 : ℕ)).mul mA).aestronglyMeasurable.mul hm0)
    have hbound := h3 B' hB' s hs W hW.1 η g hg
    have hSm := measurable_En Wt (lX α).length hW.1
    have hSint := hEn (lX α).length
    have h := integrable_of_sq_bound η hm hSm hbound hSint hS0
    exact h.congr (Filter.Eventually.of_forall fun X ↦ (e3 X).symm)
  have mF2 : AEStronglyMeasurable fun X ↦ (Wt.φ X ^ α.abs * dXL (lX α) c X) * (fderiv ℝ (cA B' s j i
      l) X (EuclideanSpace.single j 1) * (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) + cA B' s j
      i l X * ((η * X j / bracket X ^ 2 + 2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) /
      Wt.φ X)) * (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) + (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s
      (α + Pi.single j 1) 0 g X W * B'.basis l s X W) + ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s
      (Pi.single j 1) 0 (B'.basis l s) X W))) :=
        top_ibp_le_mF2 Wt η hm0 hm1 hm2 mφ mA.aestronglyMeasurable mdA.aestronglyMeasurable mdφ mJ
      mXj mt
  have I2 : Integrable fun X ↦ f X * fderiv ℝ (fun Y ↦ cA B' s j i l Y * Gm Wt B' s η α g l Y)
      X (EuclideanSpace.single j 1) := by
    have h := integrable_of_sq_bound η mF2 (measurable_En Wt _ hW.1)
      (h2 B' hB' s hs W hW.1 g hg hm) (hEn _) hS1
    exact h.congr (Filter.Eventually.of_forall fun X ↦ (e2 X).symm)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I1 I2 I3
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hAG.differentiable (by simp) x)
  refine ⟨I1.congr (Filter.Eventually.of_forall fun X ↦ (eT X).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall eT), ← neg_neg (∫ X, _ * _), ← hIBP,
    abs_neg, integral_congr_ae (Filter.Eventually.of_forall e2)]
  -- the bound
  have key := ofReal_abs_integral_le_of_sq η (measurable_En Wt α.abs hW.1)
    (Finset.measurable_sum _ fun q _ ↦ B'.tt_meas1 Q Wt s 1 hg.1 q)
    (h2 B' hB' s hs W hW.1 g hg hm)
  have hE := hCE B' hB' s hs W hW.1
  have hL := hlam B' s η hs g hg α.abs
  set Yq : MI × MI → ℝ≥0∞ := fun q ↦ YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))
  have hYq : ∀ q, Yq q < ⊤ := fun q ↦ B'.YNormSq_Dab_FM_lt_top Wt hW hs q.1 q.2
  set Lq : MI × MI → ℝ≥0∞ := fun q ↦ B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)
  have hLq : ∀ q, Lq q < ⊤ := fun q ↦
    B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs q.1 q.2) hs
  set Sr := ∑ q ∈ miPairs α.abs, (Yq q).toReal
  set Lr := ∑ q ∈ miPairs α.abs, (Lq q).toReal
  have hSr : ∑ q ∈ miPairs α.abs, Yq q = ENNReal.ofReal Sr := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun q _ ↦ (ENNReal.ofReal_toReal (hYq q).ne).symm
  have hLr : ∑ q ∈ miPairs α.abs, Lq q = ENNReal.ofReal Lr := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun q _ ↦ (ENNReal.ofReal_toReal (hLq q).ne).symm
  have hS0' : 0 ≤ Sr := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hL0' : 0 ≤ Lr := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rw [hSr, ← ENNReal.ofReal_mul hCE0] at hE
  rw [hLr, ← ENNReal.ofReal_mul hCL.le] at hL
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * ((Wt.φ X ^ α.abs * dXL (lX α) c X) *
      (fderiv ℝ (cA B' s j i l) X (EuclideanSpace.single j 1) *
          (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
        cA B' s j i l X * ((η * X j / bracket X ^ 2 +
          2 * α.abs * (fderiv ℝ Wt.φ X (EuclideanSpace.single j 1) / Wt.φ X)) *
          (∫ W, B'.Dab Wt s α 0 g X W * B'.basis l s X W) +
        (Wt.φ X)⁻¹ * ((∫ W, B'.Dab Wt s (α + Pi.single j 1) 0 g X W * B'.basis l s X W) +
          ∫ W, B'.Dab Wt s α 0 g X W * B'.Dab Wt s (Pi.single j 1) 0 (B'.basis l s) X W))))| ≤
      ENNReal.ofReal (√K2 * (√(CE * Sr) * √(CL * Lr))) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hK2.le (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  refine key2.trans (le_of_eq ?_)
  rw [Real.sqrt_mul hCE0, Real.sqrt_mul hCL.le]
  ring

end MacroTr

end Background

end KineticTheory.Implosion

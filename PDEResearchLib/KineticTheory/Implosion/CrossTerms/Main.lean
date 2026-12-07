import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Split
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.TopIBP

/-!
# Cross terms: Lemma 7.2 and Proposition 7.1 (BCGJVY §7)

Part of `KineticTheory/Implosion/CrossTerms.lean`. Cauchy–Schwarz for the `X^k_η` pairing,
frozen remainders and coefficient bounds, Lemma 7.2 (`cross_main_terms`), the integration by
parts helper `CrossAux.top_cross_ibp` ((7.8)–(7.11)) and Proposition 7.1 (`cross_cancellation`,
`cross_dM`, `cross_macro_loss`, `cross_micro_loss`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace CrossAux

/-- If `Wa` is smooth and `Wb` is smooth, then `xI Wt n η ϖ Wa Wb` is continuous. -/
theorem continuous_xI (Wt : SpatialWeight) {n : ℕ} (hn : Even n) (η ϖ : ℝ) {Wa Wb : MacroField}
    (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb) : Continuous (xI Wt n η ϖ Wa Wb) := by
  have hU : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ∀ m,
      Continuous (lapIter m (fun Y => (W Y).1)) := fun h m =>
    (LapAux.contDiff_lapIter (contDiff_fst.comp h) m).continuous
  have hP : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ∀ m,
      Continuous (lapIter m (fun Y => (W Y).2.1)) := fun h m =>
    (LapAux.contDiff_lapIter (contDiff_fst.comp (contDiff_snd.comp h)) m).continuous
  have hB : ∀ {W : MacroField}, ContDiff ℝ ∞ W → ∀ m,
      Continuous (lapIter m (fun Y => (W Y).2.2)) := fun h m =>
    (LapAux.contDiff_lapIter (contDiff_snd.comp (contDiff_snd.comp h)) m).continuous
  unfold xI topPair macroPair
  simp only [if_pos hn, id]
  have h0 := hU ha 0; have h0' := hU hb 0
  have p0 := hP ha 0; have p0' := hP hb 0
  have b0 := hB ha 0; have b0' := hB hb 0
  simp only [lapIter, Function.iterate_zero, id] at h0 h0' p0 p0' b0 b0'
  exact (contDiff_bracket_rpow η).continuous.mul (((Wt.contDiff.continuous.pow _).mul
    ((((hU ha _).inner (hU hb _)).add ((hP ha _).mul (hP hb _))).add
      (continuous_const.mul ((hB ha _).mul (hB hb _))))).add (continuous_const.mul
        (((h0.inner h0').add (p0.mul p0')).add (continuous_const.mul (b0.mul b0')))))

/-- Integrability of the `X^n_η` integrand of two fields from the diagonal ones. -/
theorem integrable_xI (Wt : SpatialWeight) {n : ℕ} (hn : Even n) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {Wa Wb : MacroField} (ha : ContDiff ℝ ∞ Wa) (hb : ContDiff ℝ ∞ Wb)
    (ia : Integrable (xI Wt n η ϖ Wa Wa)) (ib : Integrable (xI Wt n η ϖ Wb Wb)) :
    Integrable (xI Wt n η ϖ Wa Wb) := by
  refine ((ia.add ib).div_const 2).mono' (continuous_xI Wt hn η ϖ ha hb).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_xI_le Wt hn η hϖ Wa Wb X).trans ?_
  have h1 := xI_nonneg Wt hn η hϖ Wa X
  have h2 := xI_nonneg Wt hn η hϖ Wb X
  have := Real.sq_sqrt h1; have := Real.sq_sqrt h2
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (√(xI Wt n η ϖ Wa Wa X) - √(xI Wt n η ϖ Wb Wb X))]

/-- **Helper (BCGJVY (7.8)–(7.11), integrations by parts in `X`).** For even
`k ≥ 2` and micro `g`, the top-order part of `κ⟨W, (−I₁, −I₂, I₂)(g)⟩_{X^k_η}` is the top-order
cross term `crossTop` of (6.8d) up to `O(‖W‖_{X^k_η}‖g‖_{Y^k_{Λ,η}})`:
`κ ∫ ⟨X⟩^η φ₁^{2k} (ΔⁿW, Δⁿ(−I₁, −I₂, I₂)(g)) = −∬ (V·∇_X φ₁^kΔⁿg)(φ₁^kΔⁿF_M + R)⟨X⟩^η + O(J)`
(Lemma 7.2 summed over the `∂^α` of `Δⁿ`: `CrossAux.mu_core`, `CrossAux.main_comm`), then
`∬ (V·∇_X φ₁^kΔⁿg) R ⟨X⟩^η = O(J)` by one integration by parts in `X` ((7.11), `‖D^{≤1}R‖ ≲
‖D^{≤k}F_M‖`), `∬ V·∇_X(φ₁^kΔⁿg · φ₁^kΔⁿF_M)⟨X⟩^η = O(J)` ((7.10), `|∇(φ₁^{2k}⟨X⟩^η)| ≲
⟨X⟩^{−1}φ₁^{2k}⟨X⟩^η` and (6.1b)), and (7.8): `Σ_{|α|=k} k!/α! ∬ (V·∇_X D_α F_M) D_α g ⟨X⟩^η =
∬ (V·∇_X φ₁^kΔⁿF_M) φ₁^kΔⁿg ⟨X⟩^η + O(J)` by repeated integration by parts moving single
`∂ᵢ` between the two factors ((2.30)); here `J = ‖g‖_{Y^k_{Λ,η}}‖F_M‖_{Y^k_η}` and
`‖F_M‖_{Y^k_η} ≲ ‖W‖_{X^k_η}` (Lemma C.13).

**Proved 2026-11-17 (W14-C21)** in `TopIBP*.lean` by a different route: in the coefficients
`cᵢ`, `Δⁿ ⊗ Δⁿ` becomes `Σ_{|α|=2n} (2n)!/α! ∂^α ⊗ ∂^α` by integrations by parts in `X` only
(`TopIBP.sum_tuples`, with a cutoff IBP `ibp_w` since the boundary products are not integrable at
these weights), then each `α` by Lemma 7.2 at general `η`, (7.11) and one `X`-integration by parts
(`alpha_term`); `hη` is not needed. -/
theorem top_cross_ibp (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k)
    {η : ℝ} (hη : η ≤ etaBar B.r) (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |kappa * XnInner Wt k η 0 W (B'.microForcing s g) -
          B'.crossTop Wt s k η (B'.FM s W) g| ≤
        C * XnNorm Wt k η ϖ W * B'.YkLamNorm Q Wt s ν k η g := by
  have _ := hη
  exact TopIBP.top_cross B Q Wt hQ k hk hk2 ν ϖ hν hν1 hϖ


/-! ### Lemma 7.2: frozen remainders and coefficient bounds -/

/-- `(pdV i)^[n] (fun _ V => h X V)` is given pointwise by `fun _ V => (pdV i)^[n] h X V`. -/
theorem iter_pdV_frz (X : Vel 3) (i : Fin 3) (n : ℕ) (h : PhaseFn) :
    (pdV i)^[n] (fun _ V => h X V) = fun _ V => (pdV i)^[n] h X V := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (pdV i h)

/-- The spatial partial derivative of `fun (_ : Vel 3) (V : Vel 3) => r V` in direction `i` equals
`(0 : PhaseFn)`. -/
theorem pdX_frz (i : Fin 3) (r : Vel 3 → ℝ) :
    pdX i (fun (_ : Vel 3) (V : Vel 3) => r V) = (0 : PhaseFn) := by
  funext X V; simp [pdX]

/-- `(pdX i)^[n] (0 : PhaseFn)` vanishes. -/
theorem iter_pdX_zero (i : Fin 3) (n : ℕ) : (pdX i)^[n] (0 : PhaseFn) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, pdX_zero_ml, ih]

/-- If `n ≠ 0`, then `(pdX i)^[n] (fun (_ : Vel 3) (V : Vel 3) => r V)` equals `(0 : PhaseFn)`. -/
theorem iter_pdX_frz (i : Fin 3) {n : ℕ} (hn : n ≠ 0) (r : Vel 3 → ℝ) :
    (pdX i)^[n] (fun (_ : Vel 3) (V : Vel 3) => r V) = (0 : PhaseFn) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Function.iterate_succ_apply, pdX_frz, iter_pdX_zero]

/-- Derivatives of a function frozen in `X`: only `V`-derivatives survive. -/
theorem pdXV_frz (X : Vel 3) (α β : MI) (h : PhaseFn) :
    pdXV α β (fun _ V => h X V) =
      if α = 0 then (fun (_ : Vel 3) (V : Vel 3) => pdXV 0 β h X V) else (0 : PhaseFn) := by
  have hV : (pdV 0)^[β 0] ((pdV 1)^[β 1] ((pdV 2)^[β 2] (fun _ V => h X V))) =
      fun _ V => (pdV 0)^[β 0] ((pdV 1)^[β 1] ((pdV 2)^[β 2] h)) X V := by
    rw [iter_pdV_frz, iter_pdV_frz, iter_pdV_frz]
  simp only [pdXV, hV]
  split_ifs with hα
  · subst hα; rfl
  · set H : Vel 3 → ℝ := fun V => (pdV 0)^[β 0] ((pdV 1)^[β 1] ((pdV 2)^[β 2] h)) X V
    show (pdX 0)^[α 0] ((pdX 1)^[α 1] ((pdX 2)^[α 2] (fun _ V => H V)))  = (0 : PhaseFn)
    by_cases h2 : α 2 = 0
    · by_cases h1 : α 1 = 0
      · have h0 : α 0 ≠ 0 := fun h0 => hα (funext fun j => by fin_cases j <;> simp_all)
        rw [h2, h1, Function.iterate_zero_apply, Function.iterate_zero_apply,
          iter_pdX_frz 0 h0]
      · rw [h2, Function.iterate_zero_apply, iter_pdX_frz 1 h1, iter_pdX_zero]
    · rw [iter_pdX_frz 2 h2, iter_pdX_zero, iter_pdX_zero]

/-- `D_{0,β} D_{α,0} f = D_{α,β} f`. -/
theorem Dab_zero_Dab (B' : Background) (Wt : SpatialWeight) (s : ℝ) {f : PhaseFn}
    (hf : PhaseCalc.Sm f) (α β : MI) :
    B'.Dab Wt s 0 β (B'.Dab Wt s α 0 f) = B'.Dab Wt s α β f := by
  have hw : ContDiff ℝ ∞ (fun Y => Wt.φ Y ^ α.abs * B'.Cs s Y ^ (0 : MI).abs) :=
    (Wt.contDiff.pow _).mul ((SpAux.contDiff_Cs B' s).pow _)
  have hp : PhaseCalc.Sm (pdXV α 0 f) := by rw [PhaseCalc.pdXV_eq hf]; exact hf.ddLs _
  have e : B'.Dab Wt s α 0 f =
      PhaseCalc.mulX (fun Y => Wt.φ Y ^ α.abs * B'.Cs s Y ^ (0 : MI).abs) (pdXV α 0 f) := rfl
  have hl0 : PhaseCalc.lX 0 = [] := rfl
  have e2 : pdXV 0 β (pdXV α 0 f) = pdXV α β f := by
    rw [PhaseCalc.pdXV_eq hp, PhaseCalc.pdXV_eq hf, PhaseCalc.pdXV_eq hf,
      ← PhaseCalc.ddL_append]
    refine PhaseCalc.ddL_perm hf ?_
    rw [PhaseCalc.lst_eq, PhaseCalc.lst_eq, PhaseCalc.lst_eq, hl0]
    simpa using List.perm_append_comm
  funext X V
  rw [e]
  simp only [Dab]
  rw [PhaseCalc.pdXV_mulX' hw hp, hl0, e2]
  simp only [PhaseCalc.partsNR, List.map_nil, List.sum_nil, PhaseCalc.mulX,
    PhaseCalc.dXL, List.foldr_nil, FMAux.miabs_zero, pow_zero, mul_one, one_mul, Pi.add_apply,
    Pi.zero_apply, add_zero]
  ring

/-- The `L²_V` norms of `D_{α,β}F_M(W)` are finite. -/
theorem l2_FM_lt_top (B : Background) (Wt : SpatialWeight) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ∀ p ∈ miPairs n, l2NormSq (B'.Dab Wt s p.1 p.2 (B'.FM s W) X) < ⊤ := by
  obtain ⟨K, hK0, hK⟩ := FMAux.FM_Dab_L2_le B Wt n
  exact ⟨K, hK0, fun B' hB' s hs W hW X p hp =>
    (hK B' hB' s hs W hW X p hp).trans_lt ENNReal.ofReal_lt_top⟩

/-- For every `B'`, if `B.Sibling B'`, then for every `s`, if `s` is nonnegative, then for every
`W : MacroField`, if `W` is smooth, then for every `X`, the nonnegative extended-real value of
`B'.DleL2Sq Wt s n (B'.FM s W) X` expands as the sum `∑ p ∈ miPairs n, ∫⁻ V, ENNReal.ofReal
(B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2)`. -/
theorem ofReal_DleL2Sq (B : Background) (Wt : SpatialWeight) (n : ℕ) :
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ENNReal.ofReal (B'.DleL2Sq Wt s n (B'.FM s W) X) = ∑ p ∈ miPairs n,
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) := by
  obtain ⟨K, -, hK⟩ := l2_FM_lt_top B Wt n
  intro B' hB' s hs W hW X
  rw [DleL2Sq, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact Finset.sum_congr rfl fun p hp => ENNReal.ofReal_toReal (hK B' hB' s hs W hW X p hp).ne

/-- **The coefficients**: `Σᵢ (D^α_X cᵢ(W))² ≲ ‖D^{≤m}F_M(W)‖²_{L²_V}` for `|α| ≤ m`
(the lower bound of Lemma C.13, pointwise). -/
theorem coef_sq_le (B : Background) (Wt : SpatialWeight) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X (α : MI),
      α.abs ≤ m → ∑ i, B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 ^ 2 ≤
        K * B'.DleL2Sq Wt s m (B'.FM s W) X := by
  obtain ⟨K, hK0, hK⟩ := FMAux.TL B Wt m
  refine ⟨K, hK0, fun B' hB' s hs W hW X α hα => ?_⟩
  have e : ∀ i, B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 =
      Wt.φ X ^ (PhaseCalc.lX α).length * PhaseCalc.dXL (PhaseCalc.lX α) (FMAux.wc W i) X := by
    intro i
    have h := congrFun (congrFun (pdXV_liftX (FMAux.contDiff_wc hW i) α) X) 0
    simp only [Dab, PhaseCalc.length_lX, FMAux.miabs_zero, pow_zero, mul_one]
    exact congrArg _ h
  simp_rw [e]
  have h := hK B' hB' s hs W hW X (PhaseCalc.lX α) (by rw [PhaseCalc.length_lX]; exact hα)
  rw [← ofReal_DleL2Sq B Wt m B' hB' s hs W hW X, ← ENNReal.ofReal_mul hK0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (Finset.sum_nonneg fun _ _ =>
    ENNReal.toReal_nonneg))).1 h

/-- `Σᵢ E_m(cᵢ(W))(X) ≲ ‖D^{≤m}F_M(W)(X, ·)‖²_{L²_V}` (`FMAux.TL` for every list of length
`≤ m`). -/
theorem sum_En_le (B : Background) (Wt : SpatialWeight) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ∑ i, FMAux.En Wt m (FMAux.wc W i) X ≤ K * B'.DleL2Sq Wt s m (B'.FM s W) X := by
  obtain ⟨KT, hKT0, hKT⟩ := FMAux.TL B Wt m
  refine ⟨(∑ j ∈ Finset.range (m + 1), (3 : ℝ) ^ j) * KT, by positivity,
    fun B' hB' s hs W hW X => ?_⟩
  set D := B'.DleL2Sq Wt s m (B'.FM s W) X
  have hr : ∀ j ∈ Finset.range (m + 1), ∀ r : Fin j → Fin 3,
      ∑ i, (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2 ≤ KT * D := by
    intro j hj r
    have h := hKT B' hB' s hs W hW X (List.ofFn r) (by
      rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [List.length_ofFn, ← ofReal_DleL2Sq B Wt m B' hB' s hs W hW X,
      ← ENNReal.ofReal_mul hKT0] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKT0 (Finset.sum_nonneg fun _ _ =>
      ENNReal.toReal_nonneg))).1 h
  calc ∑ i, FMAux.En Wt m (FMAux.wc W i) X
      = ∑ j ∈ Finset.range (m + 1), ∑ r : Fin j → Fin 3,
          ∑ i, (Wt.φ X ^ j * PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2 := by
        simp only [FMAux.En]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (m + 1), ∑ _r : Fin j → Fin 3, KT * D :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun r _ => hr j hj r
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **`V`-derivatives do not touch `W`**: `‖D_{α,β}F_M(W)‖²_{L²_V} ≲ ‖D^{≤m}F_M(W)‖²_{L²_V}`
for `|α| ≤ m` (Leibniz `D_{α,β}(cᵢΦᵢ) = Σ_γ (φ₁^{|γ|}∂^γcᵢ) D_{α−γ,β}Φᵢ`, (C.20), and the
pointwise lower bound of Lemma C.13). -/
theorem DabFM_L2_le (B : Background) (Wt : SpatialWeight) (n m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      ∀ p ∈ miPairs n, p.1.abs ≤ m →
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) ≤
          ENNReal.ofReal (K * B'.DleL2Sq Wt s m (B'.FM s W) X) := by
  obtain ⟨K1, hK10, hK1⟩ := FMAux.FM_Dab_L2_le' B Wt n m
  obtain ⟨K2, hK20, hK2⟩ := sum_En_le B Wt m
  refine ⟨K1 * K2, mul_nonneg hK10 hK20, fun B' hB' s hs W hW X p hp hpm => ?_⟩
  refine (hK1 B' hB' s hs W hW X p hp hpm).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK2 B' hB' s hs W hW X) hK10

/-- If `f` is jointly smooth and `g` is jointly smooth, then `B'.Dab Wt s α β (c • f + d • g) X V`
equals `c * B'.Dab Wt s α β f X V + d * B'.Dab Wt s α β g X V`. -/
theorem Dab_add_smul (B' : Background) (Wt : SpatialWeight) (s : ℝ) (α β : MI) {f g : PhaseFn}
    (hf : PhaseCalc.Sm f) (hg : PhaseCalc.Sm g) (c d : ℝ) (X V : Vel 3) :
    B'.Dab Wt s α β (c • f + d • g) X V =
      c * B'.Dab Wt s α β f X V + d * B'.Dab Wt s α β g X V := by
  simp only [Dab]
  rw [PhaseCalc.pdXV_add (hf.smul c) (hg.smul d), PhaseCalc.pdXV_smul hf,
    PhaseCalc.pdXV_smul hg]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The remainder of Lemma 7.2** `R = Σᵢ (D^α_X cᵢ(W))(X) Φᵢ(X, ·) − D^α_X F_M(W)(X, ·)`, frozen
at `X`: `‖D^{≤1}R‖²_{L²_V} ≲ ‖D^{≤|α|}F_M(W)‖²_{L²_V}`. -/
theorem frozen_remainder_le (B : Background) (Wt : SpatialWeight) (α : MI) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X,
      B'.DleL2Sq Wt s 1 (fun _ V => (∑ i, B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 *
          B'.basis i s X V) - B'.Dab Wt s α 0 (B'.FM s W) X V) X ≤
        C * B'.DleL2Sq Wt s α.abs (B'.FM s W) X := by
  obtain ⟨K1, hK10, hK1⟩ := coef_sq_le B Wt α.abs
  obtain ⟨K2, hK20, hK2⟩ := FMAux.basis_Dab_L2 B Wt 1
  obtain ⟨Kf, hKf0, hKf⟩ := DabFM_L2_le B Wt (α.abs + 1) α.abs
  refine ⟨(miPairs 1).card * (2 * Kf + 10 * K2 * K1), by positivity, ?_⟩
  intro B' hB' s hs W hW X
  obtain ⟨a, ha⟩ : ∃ a : Fin 5 → ℝ,
      a = fun i => B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 := ⟨_, rfl⟩
  have ha' : ∀ i, B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 = a i := fun i => by rw [ha]
  simp_rw [ha']
  obtain ⟨D, hD⟩ : ∃ D, D = B'.DleL2Sq Wt s α.abs (B'.FM s W) X := ⟨_, rfl⟩
  rw [← hD]
  have hD0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hFS := FMAux.sm_FM B' s hW
  have hDS : PhaseCalc.Sm (B'.Dab Wt s α 0 (B'.FM s W)) := SpAux.contDiff_Dab B' Wt s α 0 hFS
  have hΦS : PhaseCalc.Sm (fun Y V => ∑ i, a i * B'.basis i s Y V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ i, a i * B'.basis i s q.1 q.2) :=
      ContDiff.sum fun i _ => contDiff_const.mul (FMAux.sm_basis B' i s)
    exact this
  obtain ⟨h, hh⟩ : ∃ h : PhaseFn, h = (1 : ℝ) • (fun Y V => ∑ i, a i * B'.basis i s Y V) +
    (-1 : ℝ) • B'.Dab Wt s α 0 (B'.FM s W) := ⟨_, rfl⟩
  have hR : (fun (_ : Vel 3) V => (∑ i, a i * B'.basis i s X V) -
      B'.Dab Wt s α 0 (B'.FM s W) X V) = fun _ V => h X V := by
    funext Y V; simp only [hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hR]
  have hterm : ∀ p ∈ miPairs 1, (l2NormSq (B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X)).toReal ≤
      (2 * Kf + 10 * K2 * K1) * D := by
    intro p hp
    by_cases hp1 : p.1 = 0
    · have e : ∀ V, B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X V =
          (∑ i, a i * B'.Dab Wt s 0 p.2 (B'.basis i s) X V) -
            B'.Dab Wt s α p.2 (B'.FM s W) X V := by
        intro V
        have e1 : B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X V = B'.Dab Wt s 0 p.2 h X V := by
          simp only [Dab, pdXV_frz, hp1, ↓reduceIte]
        have hfi : ∀ i, PhaseCalc.Sm (fun Y V => a i * B'.basis i s Y V) := fun i => by
          have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => a i * B'.basis i s q.1 q.2) :=
            contDiff_const.mul (FMAux.sm_basis B' i s)
          exact this
        rw [e1, hh, Dab_add_smul B' Wt s 0 p.2 hΦS hDS, Dab_zero_Dab B' Wt s hFS,
          FMAux.Dab_finsum B' Wt s Finset.univ (f := fun i Y V => a i * B'.basis i s Y V)
            hfi]
        have e2 : ∀ i, B'.Dab Wt s 0 p.2 (fun Y V => a i * B'.basis i s Y V) X V =
            a i * B'.Dab Wt s 0 p.2 (B'.basis i s) X V := by
          intro i
          have := Dab_add_smul B' Wt s 0 p.2 (FMAux.sm_basis B' i s) (FMAux.sm_basis B' i s)
            (a i) 0 X V
          simp only [zero_smul, add_zero, zero_mul] at this
          exact this
        simp only [e2]
        ring
      have hcg : ∀ i, Continuous fun V => B'.Dab Wt s 0 p.2 (B'.basis i s) X V := fun i => by
        have h : Continuous ((fun q : Vel 3 × Vel 3 => B'.Dab Wt s 0 p.2 (B'.basis i s) q.1 q.2) ∘
            fun V : Vel 3 => (X, V)) :=
          (SpAux.continuous_Dab B' Wt s 0 p.2 (FMAux.sm_basis B' i s)).comp
            (continuous_const.prodMk continuous_id)
        exact h
      have hcF : Continuous fun V => B'.Dab Wt s α p.2 (B'.FM s W) X V := by
        have h : Continuous ((fun q : Vel 3 × Vel 3 => B'.Dab Wt s α p.2 (B'.FM s W) q.1 q.2) ∘
            fun V : Vel 3 => (X, V)) :=
          (SpAux.continuous_Dab B' Wt s α p.2 hFS).comp (continuous_const.prodMk continuous_id)
        exact h
      obtain ⟨c, hc⟩ : ∃ c : Option (Fin 5) → ℝ, c = fun o => o.elim 2 fun i => 10 * a i ^ 2 :=
        ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ g : Option (Fin 5) → Vel 3 → ℝ, g = fun o => o.elim
        (fun V => B'.Dab Wt s α p.2 (B'.FM s W) X V)
        (fun i V => B'.Dab Wt s 0 p.2 (B'.basis i s) X V) := ⟨_, rfl⟩
      have hpt : ∀ V, B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X V ^ 2 ≤
          ∑ o, c o * g o V ^ 2 := by
        intro V
        rw [e V, Fintype.sum_option, hc, hg]
        simp only [Option.elim]
        have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
          (f := fun i => a i * B'.Dab Wt s 0 p.2 (B'.basis i s) X V)
        simp only [Finset.card_univ, Fintype.card_fin, mul_pow, Nat.cast_ofNat] at h1
        have h2 : ∑ i, 10 * a i ^ 2 * B'.Dab Wt s 0 p.2 (B'.basis i s) X V ^ 2 =
            10 * ∑ i, a i ^ 2 * B'.Dab Wt s 0 p.2 (B'.basis i s) X V ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
        nlinarith [sq_nonneg ((∑ i, a i * B'.Dab Wt s 0 p.2 (B'.basis i s) X V) +
          B'.Dab Wt s α p.2 (B'.FM s W) X V)]
      have hc0 : ∀ o, 0 ≤ c o := fun o => by
        rw [hc]
        rcases o with _ | i
        · simp
        · simp only [Option.elim]; positivity
      have hgc : ∀ o, Continuous (g o) := fun o => by
        rcases o with _ | i
        · rw [hg]; exact hcF
        · rw [hg]; exact hcg i
      have hl := FMAux.lint_sum_le Finset.univ c g hc0 hgc _ hpt
      have hp' := mem_miPairs_iff_ml.1 hp
      have hβ : p.2.abs ≤ 1 := by rw [hp1, FMAux.miabs_zero] at hp'; omega
      have hb : ∀ i, ∫⁻ V, ENNReal.ofReal (g (some i) V ^ 2) ≤ ENNReal.ofReal K2 := fun i =>
        hg ▸ hK2 B' hB' s hs X i (0, p.2) (mem_miPairs_iff_ml.2 (by
          show (0 : MI).abs + p.2.abs ≤ 1; rw [FMAux.miabs_zero]; omega))
      have hf : ∫⁻ V, ENNReal.ofReal (g none V ^ 2) ≤ ENNReal.ofReal (Kf * D) :=
        hg ▸ hD ▸ hKf B' hB' s hs W hW X (α, p.2) (mem_miPairs_iff_ml.2 (by
          show α.abs + p.2.abs ≤ α.abs + 1; omega)) le_rfl
      have hsa : ∑ i, a i ^ 2 ≤ K1 * D := by
        have := hK1 B' hB' s hs W hW X α le_rfl
        simp_rw [ha'] at this; rw [hD]; exact this
      have hfin : l2NormSq (B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X) ≤
          ENNReal.ofReal ((2 * Kf + 10 * K2 * K1) * D) := by
        refine hl.trans ?_
        have hcn : c none = 2 := by rw [hc]; rfl
        have hcs : ∀ i, c (some i) = 10 * a i ^ 2 := fun i => by rw [hc]; rfl
        rw [Fintype.sum_option, hcn]
        simp only [hcs]
        calc ENNReal.ofReal 2 * (∫⁻ V, ENNReal.ofReal (g none V ^ 2)) +
              ∑ i, ENNReal.ofReal (10 * a i ^ 2) * ∫⁻ V, ENNReal.ofReal (g (some i) V ^ 2)
            ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Kf * D) +
              ∑ i, ENNReal.ofReal (10 * a i ^ 2) * ENNReal.ofReal K2 := by
              exact add_le_add (mul_le_mul_right hf _)
                (Finset.sum_le_sum fun i _ => mul_le_mul_right (hb i) _)
          _ = ENNReal.ofReal (2 * (Kf * D) + 10 * K2 * ∑ i, a i ^ 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              simp_rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 * a _ ^ 2)]
              rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
                ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => by positivity)]
              congr 1
              rw [Finset.mul_sum]
              exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_left hsa (by positivity : (0 : ℝ) ≤ 10 * K2)
              nlinarith
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin
    · have e : B'.Dab Wt s p.1 p.2 (fun _ V => h X V) X = 0 := by
        funext V
        simp only [Dab, pdXV_frz, if_neg hp1, Pi.zero_apply, mul_zero]
      rw [e]
      simp only [l2NormSq, Pi.zero_apply]
      norm_num
      positivity
  calc B'.DleL2Sq Wt s 1 (fun _ V => h X V) X
      ≤ ∑ _p ∈ miPairs 1, (2 * Kf + 10 * K2 * K1) * D := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end CrossAux

/-- **BCGJVY Lemma 7.2** (with the integral parenthesized:
`(∫ (V·∇_X D^α_X F̃_m)(D^α_X F̃_M + R) dV) + E`). Without parentheses the binder `∫ V,` extends
over `+ E`, so an unparenthesized version reads
`… = ∫ ((V·∇_X D^α_X F̃_m)(D^α_X F̃_M + R) + E) dV`; the
Bochner integral of a nonzero constant over `ℝ³` is `0`, so at any `X` where
`V·∇_X D^α_X F̃_m(X, ·) ≡ 0` that statement forces the left side to vanish, which fails in general.
Proved from `CrossAux.moment_comm` ((3.14), (C.11)) and `CrossAux.DabFM_L2_le`. -/
theorem cross_main_terms (hQ : TransportAdmissible Q B.r) (α : MI) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular (etaBar B.r) W →
      ∀ g, IsPhaseRegular (etaBar B.r) g → B'.projMicro s g = g → ∀ X, ∃ (R : PhaseFn) (E : ℝ),
        kappa * (∑ i : Fin 3, B'.Dab Wt s α 0 (fun Y _ => (W Y).1 i) X 0 *
              B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y i) X 0 +
          (B'.Dab Wt s α 0 (fun Y _ => (W Y).2.1) X 0 -
              3 / 2 * B'.Dab Wt s α 0 (fun Y _ => (W Y).2.2) X 0) *
            B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) =
          (∫ V, freeTransport (B'.Dab Wt s α 0 g) X V *
            (B'.Dab Wt s α 0 (B'.FM s W) X V + R X V)) + E ∧
        B'.DleL2Sq Wt s 1 R X ≤ C * B'.DleL2Sq Wt s α.abs (B'.FM s W) X ∧
        |E| ≤ C * √(B'.DleL2Sq Wt s α.abs (B'.FM s W) X) *
          √(B'.DleSigmaSq Q Wt s α.abs g X) := by
  obtain ⟨C1, hC10, hC1⟩ := CrossAux.moment_comm B Q Wt hQ α
  obtain ⟨K1, hK10, hK1⟩ := CrossAux.coef_sq_le B Wt α.abs
  obtain ⟨CR, hCR0, hCR⟩ := CrossAux.frozen_remainder_le B Wt α
  refine ⟨max CR (C1 * √K1), fun B' hB' s hs W hW g hg hm X => ?_⟩
  have hcW := hW.1
  have hU : ∀ j : Fin 3, ContDiff ℝ ∞ (fun Y => (W Y).1 j) := fun j => by
    exact (EuclideanSpace.proj j).contDiff.comp (contDiff_fst.comp hcW)
  have hP : ContDiff ℝ ∞ (fun Y => (W Y).2.1) := contDiff_fst.comp (contDiff_snd.comp hcW)
  have hB : ContDiff ℝ ∞ (fun Y => (W Y).2.2) := contDiff_snd.comp (contDiff_snd.comp hcW)
  have lin : ∀ (u v : Vel 3 → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ∀ c d : ℝ,
      B'.Dab Wt s α 0 (fun Y _ => c * u Y + d * v Y) X 0 =
        c * B'.Dab Wt s α 0 (fun Y _ => u Y) X 0 + d * B'.Dab Wt s α 0 (fun Y _ => v Y) X 0 := by
    intro u v hu hv c d
    have e : (fun Y (_ : Vel 3) => c * u Y + d * v Y) =
        c • PhaseCalc.liftX u + d • PhaseCalc.liftX v := by
      funext Y V; simp [PhaseCalc.liftX]
    rw [e]
    exact CrossAux.Dab_add_smul B' Wt s α 0 (PhaseCalc.Sm.liftX hu) (PhaseCalc.Sm.liftX hv) c d X 0
  obtain ⟨a, ha⟩ : ∃ a : Fin 5 → ℝ,
      a = fun i => B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 := ⟨_, rfl⟩
  have hai : ∀ (i : Fin 5) (u v : Vel 3 → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → ∀ c d : ℝ,
      (∀ Y, fmCoef (W Y) i = c * u Y + d * v Y) →
      a i = c * B'.Dab Wt s α 0 (fun Y _ => u Y) X 0 +
        d * B'.Dab Wt s α 0 (fun Y _ => v Y) X 0 := by
    intro i u v hu hv c d hY
    rw [ha, ← lin u v hu hv c d]
    simp only [hY]
  have ha1 := hai 1 _ _ (hU 0) (hU 0) √kappa 0 fun Y => by simp [fmCoef]
  have ha2 := hai 2 _ _ (hU 1) (hU 1) √kappa 0 fun Y => by simp [fmCoef]
  have ha3 := hai 3 _ _ (hU 2) (hU 2) √kappa 0 fun Y => by simp [fmCoef]
  have ha4 := hai 4 _ _ hP hB (2 / √6) (-3 / √6) fun Y => by simp [fmCoef]; ring
  simp only [zero_mul, add_zero] at ha1 ha2 ha3
  -- the left side of Lemma 7.2 as a combination of the moments
  have hk : √kappa * √kappa = kappa := Real.mul_self_sqrt (by norm_num [kappa])
  have h6 : (√6)⁻¹ * (√6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hLHS : kappa * (∑ i : Fin 3, B'.Dab Wt s α 0 (fun Y _ => (W Y).1 i) X 0 *
          B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y i) X 0 +
        (B'.Dab Wt s α 0 (fun Y _ => (W Y).2.1) X 0 -
            3 / 2 * B'.Dab Wt s α 0 (fun Y _ => (W Y).2.2) X 0) *
          B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) =
      a 1 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 0) X 0) +
        a 2 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 1) X 0) +
        a 3 * (√kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 2) X 0) +
        a 4 * (3 * kappa / √6 * B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) := by
    rw [ha1, ha2, ha3, ha4, Fin.sum_univ_three]
    simp only [div_eq_mul_inv]
    linear_combination (-(B'.Dab Wt s α 0 (fun Y _ => (W Y).1 0) X 0 *
        B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 0) X 0 +
      B'.Dab Wt s α 0 (fun Y _ => (W Y).1 1) X 0 *
        B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 1) X 0 +
      B'.Dab Wt s α 0 (fun Y _ => (W Y).1 2) X 0 *
        B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y 2) X 0)) * hk +
      (-(kappa * B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0 *
        (6 * B'.Dab Wt s α 0 (fun Y _ => (W Y).2.1) X 0 -
          9 * B'.Dab Wt s α 0 (fun Y _ => (W Y).2.2) X 0))) * h6
  have hD0 : 0 ≤ B'.DleL2Sq Wt s α.abs (B'.FM s W) X :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hRfun := hCR B' hB' s hs W hcW X
  have ha' : ∀ i, B'.Dab Wt s α 0 (fun Y _ => fmCoef (W Y) i) X 0 = a i := fun i => by rw [ha]
  simp only [ha'] at hRfun
  refine ⟨fun _ V => (∑ i, a i * B'.basis i s X V) - B'.Dab Wt s α 0 (B'.FM s W) X V,
    kappa * (∑ i : Fin 3, B'.Dab Wt s α 0 (fun Y _ => (W Y).1 i) X 0 *
          B'.Dab Wt s α 0 (fun Y _ => B'.momentI1 s g Y i) X 0 +
        (B'.Dab Wt s α 0 (fun Y _ => (W Y).2.1) X 0 -
            3 / 2 * B'.Dab Wt s α 0 (fun Y _ => (W Y).2.2) X 0) *
          B'.Dab Wt s α 0 (fun Y _ => B'.momentI2 s g Y) X 0) -
      ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * ∑ i, a i * B'.basis i s X V, ?_, ?_, ?_⟩
  · have hI : ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V *
        (B'.Dab Wt s α 0 (B'.FM s W) X V + ((∑ i, a i * B'.basis i s X V) -
          B'.Dab Wt s α 0 (B'.FM s W) X V)) =
        ∫ V, freeTransport (B'.Dab Wt s α 0 g) X V * ∑ i, a i * B'.basis i s X V :=
      integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
    rw [hI]; ring
  · exact hRfun.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0)
  · rw [hLHS]
    refine (hC1 B' hB' s hs g hg hm X a).trans ?_
    have hsa : √(∑ i, a i ^ 2) ≤ √K1 * √(B'.DleL2Sq Wt s α.abs (B'.FM s W) X) := by
      rw [← Real.sqrt_mul hK10]
      refine Real.sqrt_le_sqrt ?_
      have := hK1 B' hB' s hs W hcW X α le_rfl
      rw [ha]; exact this
    calc C1 * √(∑ i, a i ^ 2) * √(B'.DleSigmaSq Q Wt s α.abs g X)
        ≤ C1 * (√K1 * √(B'.DleL2Sq Wt s α.abs (B'.FM s W) X)) *
          √(B'.DleSigmaSq Q Wt s α.abs g X) := by gcongr
      _ = (C1 * √K1) * √(B'.DleL2Sq Wt s α.abs (B'.FM s W) X) *
          √(B'.DleSigmaSq Q Wt s α.abs g X) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **BCGJVY Proposition 7.1, (7.1a)** (the cancellation of the top-order cross terms): for even
`k ≥ 2` (at `k = 0` the `ϖ`-term of `X⁰` loses a derivative; high-frequency counterexample),
`η ≤ η̄`,
`|κ⟨W, (−I₁, −I₂, I₂)(F̃_m)⟩_{X^k_η} − ⟨P_m[V·∇_X F̃_M], F̃_m⟩_{Y^k_η}| ≲
‖W‖_{X^k_η} ‖F̃_m‖_{Y^k_{Λ,η}}` -/
theorem cross_cancellation (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k)
    {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |kappa * XnInner Wt k η ϖ W (B'.microForcing s g) -
          B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) g| ≤
        C * XnNorm Wt k η ϖ W * B'.YkLamNorm Q Wt s ν k η g := by
  have _ := hη
  obtain ⟨Ctop, hCtop⟩ := CrossAux.top_cross_ibp B Q Wt hQ k hk hk2 hη ν ϖ hν hν1 hϖ
  obtain ⟨Ct, hCt⟩ := B.macro_transport_estimate Q Wt hQ k η
  obtain ⟨C2, hC20, hC2⟩ := CrossAux.YkNorm_FM_le_even B Wt hν hk η ϖ hϖ
  obtain ⟨Cx, hCx0, hCx⟩ := CrossAux.XnSq_microForcing_le B Q Wt hQ (⟨0, rfl⟩ : Even 0) η ν ϖ hν hν1
    hϖ.le
  obtain ⟨Cx', -, hCx'⟩ := CrossAux.XnSq_microForcing_le B Q Wt hQ hk η ν 0 hν hν1 le_rfl
  set c : ℝ := ϖ / (1 + ϖ)
  have hc0 : 0 ≤ c := by positivity
  have hνp : 0 ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hν.le _
  set A := kappa * c * √((1 + ϖ) / ϖ) * √Cx
  refine ⟨|Ctop| + |Ct| * ν ^ (-(1 / 2 : ℝ)) * C2 + A, fun B' hB' s hs W hW g hg hm => ?_⟩
  set mf := B'.microForcing s g
  have hcW := hW.1
  have hcm : ContDiff ℝ ∞ mf := CrossAux.contDiff_microForcing B' Wt ⟨rfl, rfl⟩ hs hg
  set L := B'.YkLamNorm Q Wt s ν k η g
  set XN := XnNorm Wt k η ϖ W
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt s ν k η g
  have hXN0 : 0 ≤ XN := Real.sqrt_nonneg _
  obtain ⟨n, rfl⟩ := hk
  have h2n : n + n = 2 * n := by ring
  -- integrability of the diagonal integrands
  have iWW : ∀ ϖ' : ℝ, 0 ≤ ϖ' → ∀ m : ℕ, Integrable (CrossAux.xI Wt (2 * m) η ϖ' W W) :=
    fun ϖ' h m => (FMAux.integrand_facts Wt m η ϖ' h hW).2
  have imm0 : Integrable (CrossAux.xI Wt (n + n) η 0 mf mf) := (hCx' B' hB' s hs g hg).1
  have imm1 := (hCx B' hB' s hs g hg).1
  have iWW0 : Integrable (CrossAux.xI Wt 0 η ϖ W W) := by
    have := iWW ϖ hϖ.le 0; simpa using this
  have iWWk : Integrable (CrossAux.xI Wt (n + n) η 0 W W) := by
    rw [h2n]; exact iWW 0 le_rfl n
  have iWm0 : Integrable (CrossAux.xI Wt (n + n) η 0 W mf) :=
    CrossAux.integrable_xI Wt ⟨n, rfl⟩ η le_rfl hcW hcm iWWk imm0
  have iWm1 : Integrable (CrossAux.xI Wt 0 η ϖ W mf) :=
    CrossAux.integrable_xI Wt (⟨0, rfl⟩ : Even 0) η hϖ.le hcW hcm iWW0 imm1
  -- the decomposition of the `X^k` pairing
  have hdec : XnInner Wt (n + n) η ϖ W mf =
      XnInner Wt (n + n) η 0 W mf + c * XnInner Wt 0 η ϖ W mf := by
    have e : XnInner Wt 0 η ϖ W mf = ∫ X, CrossAux.xI Wt 0 η ϖ W mf X := rfl
    have e1 : XnInner Wt (n + n) η 0 W mf = ∫ X, CrossAux.xI Wt (n + n) η 0 W mf X := rfl
    rw [e, e1, ← integral_const_mul, ← integral_add iWm0 (iWm1.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [CrossAux.xI, c]
    have e0 : topPair 0 W mf X = macroPair id id W mf X := by
      simp [topPair]; rfl
    rw [e0]
    field_simp
    ring
  -- the `ϖ`-term
  have hW0 : XnInner Wt 0 η ϖ W W ≤ (1 + ϖ) / ϖ * XN ^ 2 := by
    rw [show XN ^ 2 = XnInner Wt (n + n) η ϖ W W from
      Real.sq_sqrt (integral_nonneg fun X => CrossAux.xI_nonneg Wt ⟨n, rfl⟩ η hϖ.le W X)]
    have e : XnInner Wt 0 η ϖ W W = ∫ X, CrossAux.xI Wt 0 η ϖ W W X := rfl
    have e2 : XnInner Wt (n + n) η ϖ W W = ∫ X, CrossAux.xI Wt (n + n) η ϖ W W X := rfl
    rw [e, e2, ← integral_const_mul]
    refine integral_mono iWW0 ((by rw [h2n]; exact iWW ϖ hϖ.le n :
      Integrable (CrossAux.xI Wt (n + n) η ϖ W W)).const_mul _) fun X => ?_
    simp only [CrossAux.xI]
    have hT : 0 ≤ topPair (n + n) W W X := by
      unfold topPair macroPair
      split_ifs
      · simp only [real_inner_self_eq_norm_sq]
        exact add_nonneg (add_nonneg (sq_nonneg _) (mul_self_nonneg _))
          (mul_nonneg (by norm_num) (mul_self_nonneg _))
      · refine Finset.sum_nonneg fun i _ => ?_
        simp only [real_inner_self_eq_norm_sq]
        exact add_nonneg (add_nonneg (sq_nonneg _) (mul_self_nonneg _))
          (mul_nonneg (by norm_num) (mul_self_nonneg _))
    have e0 : topPair 0 W W X = macroPair id id W W X := by simp [topPair]; rfl
    have hM : 0 ≤ macroPair id id W W X := by
      simp only [macroPair, id, real_inner_self_eq_norm_sq]
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_self_nonneg _))
        (mul_nonneg (by norm_num) (mul_self_nonneg _))
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have hφ : 0 ≤ Wt.φ X ^ (2 * (n + n)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    rw [e0, pow_zero, one_mul]
    have : (1 + ϖ) / ϖ * (bracket X ^ η * (Wt.φ X ^ (2 * (n + n)) * topPair (n + n) W W X +
        ϖ * macroPair id id W W X)) - bracket X ^ η * (macroPair id id W W X +
          ϖ * macroPair id id W W X) = (1 + ϖ) / ϖ * (bracket X ^ η *
            (Wt.φ X ^ (2 * (n + n)) * topPair (n + n) W W X)) := by
      field_simp; ring
    have h0 : 0 ≤ (1 + ϖ) / ϖ * (bracket X ^ η * (Wt.φ X ^ (2 * (n + n)) * topPair (n +
        n) W W X)) :=
      by positivity
    linarith
  have hmm : XnInner Wt 0 η ϖ mf mf ≤ Cx * L ^ 2 := by
    refine (hCx B' hB' s hs g hg).2.trans (mul_le_mul_of_nonneg_left ?_ hCx0)
    -- `‖g‖_{Y¹_Λ} ≤ ‖g‖_{Y^k_Λ}` for `ν ≤ 1`
    have hfin : B'.YkLamNormSq Q Wt s ν (n + n) η g < ⊤ :=
      ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs)
    show B'.YkLamNorm Q Wt s ν (0 + 1) η g ^ 2 ≤ B'.YkLamNorm Q Wt s ν (n + n) η g ^ 2
    unfold YkLamNorm
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    refine ENNReal.toReal_mono hfin.ne ?_
    have hsub : miPairs (0 + 1) ⊆ miPairs (n + n) := FMAux.miPairs_mono (by omega)
    refine (Finset.sum_le_sum fun q hq => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by simp)
    gcongr ?_ * _
    refine ENNReal.ofReal_le_ofReal ?_
    unfold yCoeff
    refine mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hν hν1 ?_)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    push_cast; omega
  have hϖterm : |c * XnInner Wt 0 η ϖ W mf| ≤ c * √((1 + ϖ) / ϖ) * √Cx * XN * L := by
    rw [abs_mul, abs_of_nonneg hc0]
    have h1 := CrossAux.abs_XnInner_le Wt (⟨0, rfl⟩ : Even 0) η hϖ.le iWW0 imm1
    have h2 : XnNorm Wt 0 η ϖ W ≤ √((1 + ϖ) / ϖ) * XN := by
      rw [XnNorm, ← Real.sqrt_sq hXN0, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hW0
    have h3 : XnNorm Wt 0 η ϖ mf ≤ √Cx * L := by
      rw [XnNorm, ← Real.sqrt_sq hL0, ← Real.sqrt_mul hCx0]
      exact Real.sqrt_le_sqrt hmm
    calc c * |XnInner Wt 0 η ϖ W mf| ≤ c * (XnNorm Wt 0 η ϖ W * XnNorm Wt 0 η ϖ mf) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ c * ((√((1 + ϖ) / ϖ) * XN) * (√Cx * L)) := by
          gcongr
          · exact Real.sqrt_nonneg _
      _ = _ := by ring
  -- the three pieces
  have hT := hCtop B' hB' s hs W hW g hg hm
  have hY := hCt ν hν hν1 B' hB' s hs W hW g hg hm
  have hN : B'.YkNorm Wt s ν (n + n) η (B'.FM s W) ≤ C2 * XN := hC2 B' hB' s hs W hW
  have hN0 := B'.YkNorm_nonneg_ml Wt s ν (n + n) η (B'.FM s W)
  rw [hdec]
  set T := XnInner Wt (n + n) η 0 W mf
  set Y := B'.YkInner Wt s ν (n + n) η (B'.projMicro s (freeTransport (B'.FM s W))) g
  set X1 := B'.crossTop Wt s (n + n) η (B'.FM s W) g
  have e : kappa * (T + c * XnInner Wt 0 η ϖ W mf) - Y =
      (kappa * T - X1) + (-Y + X1) + kappa * (c * XnInner Wt 0 η ϖ W mf) := by ring
  rw [e]
  have hκ : (0 : ℝ) ≤ kappa := by unfold kappa; norm_num
  have hb2 : |-Y + X1| ≤ |Ct| * ν ^ (-(1 / 2 : ℝ)) * C2 * XN * L := by
    refine hY.trans ?_
    calc Ct * ν ^ (-(1 / 2 : ℝ)) * L * B'.YkNorm Wt s ν (n + n) η (B'.FM s W)
        ≤ |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * (C2 * XN) := by
          gcongr
          exact le_abs_self _
      _ = _ := by ring
  have hb3 : |kappa * (c * XnInner Wt 0 η ϖ W mf)| ≤ A * XN * L := by
    rw [abs_mul, abs_of_nonneg hκ]
    calc kappa * |c * XnInner Wt 0 η ϖ W mf| ≤ kappa * (c * √((1 + ϖ) / ϖ) * √Cx * XN * L) :=
          mul_le_mul_of_nonneg_left hϖterm hκ
      _ = _ := by simp only [A]; ring
  have hb1 : |kappa * T - X1| ≤ |Ctop| * XN * L := by
    refine le_trans hT ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hXN0) hL0
  calc |kappa * T - X1 + (-Y + X1) + kappa * (c * XnInner Wt 0 η ϖ W mf)|
      ≤ |kappa * T - X1| + |-Y + X1| + |kappa * (c * XnInner Wt 0 η ϖ W mf)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |Ctop| * XN * L + |Ct| * ν ^ (-(1 / 2 : ℝ)) * C2 * XN * L + A * XN * L := by
        gcongr
    _ = _ := by ring

/-- **BCGJVY Proposition 7.1, (7.1b)**: `|⟨P_m[(2d_M + d̃_M) F̃_M], F̃_m⟩_{Y^k_η}| ≲
‖W‖_{X^k_η} ‖F̃_m‖_{Y^k_{Λ,η}}`. -/
theorem cross_dM (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g| ≤
        C * XnNorm Wt k η ϖ W * B'.YkLamNorm Q Wt s ν k η g := by
  have _ := hη
  obtain ⟨C1, hC10, hC1⟩ := CrossAux.abs_YkInner_dM_le B Q Wt hQ k η hν hν1
  obtain ⟨C2, hC20, hC2⟩ := CrossAux.YkNorm_FM_le_even B Wt hν hk η ϖ hϖ
  refine ⟨C1 * C2, fun B' hB' s hs W hW g hg hm => ?_⟩
  refine (hC1 B' hB' s hs W hW g hg hm).trans ?_
  have hL := B'.YkLamNorm_nonneg_ml Q Wt s ν k η g
  calc C1 * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W)
      ≤ C1 * B'.YkLamNorm Q Wt s ν k η g * (C2 * XnNorm Wt k η ϖ W) :=
        mul_le_mul_of_nonneg_left (hC2 B' hB' s hs W hW) (mul_nonneg hC10 hL)
    _ = _ := by ring

/-- **BCGJVY Proposition 7.1, (7.1c)** (the macro forcing costs one derivative of `F̃_m`):
`|⟨W, (−I₁, −I₂, I₂)(F̃_m)⟩_{X^k_η}| ≲ ‖F̃_m‖_{Y^{k+1}_{Λ,η}} ‖W‖_{X^k_η}`. -/
theorem cross_macro_loss (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |XnInner Wt k η ϖ W (B'.microForcing s g)| ≤
        C * B'.YkLamNorm Q Wt s ν (k + 1) η g * XnNorm Wt k η ϖ W := by
  have _ := hη
  obtain ⟨C, hC0, hC⟩ := CrossAux.XnSq_microForcing_le B Q Wt hQ hk η ν ϖ hν hν1 hϖ.le
  refine ⟨√C, fun B' hB' s hs W hW g hg _ => ?_⟩
  obtain ⟨hFi, hFle⟩ := hC B' hB' s hs g hg
  have hWi : Integrable (CrossAux.xI Wt k η ϖ W W) := by
    obtain ⟨m, rfl⟩ := hk
    have h := (FMAux.integrand_facts Wt m η ϖ hϖ.le hW).2
    rw [← two_mul]
    exact h
  have h := CrossAux.abs_XnInner_le Wt hk η hϖ.le hWi hFi
  have hL0 := B'.YkLamNorm_nonneg_ml Q Wt s ν (k + 1) η g
  have hF : XnNorm Wt k η ϖ (B'.microForcing s g) ≤ √C * B'.YkLamNorm Q Wt s ν (k + 1) η g := by
    rw [XnNorm, ← Real.sqrt_sq hL0, ← Real.sqrt_mul hC0]
    exact Real.sqrt_le_sqrt hFle
  calc |XnInner Wt k η ϖ W (B'.microForcing s g)|
      ≤ XnNorm Wt k η ϖ W * XnNorm Wt k η ϖ (B'.microForcing s g) := h
    _ ≤ XnNorm Wt k η ϖ W * (√C * B'.YkLamNorm Q Wt s ν (k + 1) η g) :=
        mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **BCGJVY Proposition 7.1, (7.1d)** (the micro forcing costs one derivative of `W`):
`|⟨P_m[(V·∇_X + 2d_M + d̃_M) F̃_M], F̃_m⟩_{Y^k_η}| ≲ ‖F̃_m‖_{Y^k_{Λ,η}} ‖W‖_{X^{k+1}_η}`. -/
theorem cross_micro_loss (hQ : TransportAdmissible Q B.r) (k : ℕ) (hk : Even k) {η : ℝ}
    (hη : η ≤ etaBar B.r) (ν ϖ : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (hϖ : 0 < ϖ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |B'.YkInner Wt s ν k η (B'.macroForcing s (B'.FM s W)) g| ≤
        C * B'.YkLamNorm Q Wt s ν k η g * XnNorm Wt (k + 1) η ϖ W := by
  have _ := hη
  obtain ⟨Ct, hCt⟩ := B.macro_transport_estimate Q Wt hQ k η
  obtain ⟨Cx, hCx0, hCx⟩ := CrossAux.crossTop_le B Q Wt hQ k η hν hν1
  obtain ⟨Cd, hCd0, hCd⟩ := CrossAux.abs_YkInner_dM_le B Q Wt hQ k η hν hν1
  obtain ⟨Co, hCo0, hCo⟩ := CrossAux.YkNorm_FM_le_odd B Wt hν hk η ϖ hϖ
  refine ⟨(Cx + |Ct| * ν ^ (-(1 / 2 : ℝ)) + Cd) * Co, fun B' hB' s hs W hW g hg hm => ?_⟩
  have hFS := FMAux.sm_FM B' s hW.1
  have hfin := CrossAux.YkNormSq_FM_lt_top B' Wt hs ν (k + 1) hW
  set L := B'.YkLamNorm Q Wt s ν k η g with hL
  set N := B'.YkNorm Wt s ν k η (B'.FM s W) with hN
  set N₁ := B'.YkNorm Wt s ν (k + 1) η (B'.FM s W) with hN₁
  have hL0 : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt s ν k η g
  have hN0 : 0 ≤ N := B'.YkNorm_nonneg_ml Wt s ν k η _
  have hNN : N ≤ N₁ := CrossAux.YkNorm_le_succ B' Wt s hν hν1 k η hfin
  have hνp : 0 ≤ ν ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hν.le _
  have h1 := hCt ν hν hν1 B' hB' s hs W hW g hg hm
  have h2 := hCx B' hB' s hs (B'.FM s W) hFS hfin g hg
  have h3 := hCd B' hB' s hs W hW g hg hm
  have h4 := hCo B' hB' s hs W hW
  rw [CrossAux.YkInner_macroForcing_split B' Wt hs ν k hW hg]
  set T := B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) g
  set D := B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
    (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g
  set X1 := B'.crossTop Wt s k η (B'.FM s W) g
  have hT : |T| ≤ |X1| + |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * N := by
    have h5 : Ct * ν ^ (-(1 / 2 : ℝ)) * L * N ≤ |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hνp) hL0) hN0
    rw [abs_le]
    constructor <;> linarith [le_abs_self (-T + X1), neg_abs_le (-T + X1), le_abs_self X1,
      neg_abs_le X1]
  have hX : 0 ≤ XnNorm Wt (k + 1) η ϖ W := Real.sqrt_nonneg _
  have hN₁X : N₁ ≤ Co * XnNorm Wt (k + 1) η ϖ W := h4
  have hTD : |T + D| ≤ |T| + |D| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le T, neg_abs_le D, le_abs_self T, le_abs_self D]
  calc |T + D| ≤ |T| + |D| := hTD
    _ ≤ Cx * L * N₁ + |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * N₁ + Cd * L * N₁ := by
        have e1 : |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * N ≤ |Ct| * ν ^ (-(1 / 2 : ℝ)) * L * N₁ :=
          mul_le_mul_of_nonneg_left hNN (mul_nonneg (mul_nonneg (abs_nonneg _) hνp) hL0)
        have e2 : Cd * L * N ≤ Cd * L * N₁ :=
          mul_le_mul_of_nonneg_left hNN (mul_nonneg hCd0 hL0)
        linarith
    _ = (Cx + |Ct| * ν ^ (-(1 / 2 : ℝ)) + Cd) * L * N₁ := by ring
    _ ≤ (Cx + |Ct| * ν ^ (-(1 / 2 : ℝ)) + Cd) * L * (Co * XnNorm Wt (k + 1) η ϖ W) :=
        mul_le_mul_of_nonneg_left hN₁X (mul_nonneg (by positivity) hL0)
    _ = _ := by ring

end Background

end KineticTheory.Implosion

end

import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculusTimeAll
import PDEResearchLib.KineticTheory.Implosion.Calculus.MomentsBridge
import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.TransportFM

/-!
# `τ ↦ F_M(w)` is a regular family (auxiliary for `Bootstrap/Setup/SystemAux.lean`)

For a macro-regular field `w`, the family `τ ↦ F_M(w) = Σᵢ cᵢ(w) Φᵢ(τ)` is in
`IsRegularFamily η` (`isRegularFamily_FM_rf`), and regular families are closed under sums
(`IsRegularFamily.add_rf`). The inputs are the bounds of the basis on time windows `[−T, T]`
(negative times included, all `j`, `SymCalcT.basis_iterDt_bound`):
`|∂^α_X ∂^β_V ∂_τ^j Φᵢ| ≲_T ⟨X⟩^{−|α|} e^{−a|V − Ū(X)|²}`, the Leibniz rule in `X`
(`PhaseCalc.pdXV_mulX'`) and the weighted `L²` bounds `⟨X⟩^{η/2+n} ∇ⁿ w ∈ L²` of `w`; the
supremum over `τ` is bounded by a `τ`-independent function (`lintegral_sup_mulX_lt_top_rf`).
-/

open MeasureTheory Real Set Finset
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_le_one_add bracket_pos bracket_pow_mul_exp_le bracket_weight_split
  norm_le_bracket one_le_bracket)

/-! ### Gaussian velocity weights -/

/-- `∫ ⟨V⟩^m e^{−b|V − U|²} dV` is bounded uniformly for `|U| ≤ K_U`. -/
theorem lintegral_gauss_weight_le_rf (m : ℕ) {b : ℝ} (hb : 0 < b) (KU : ℝ) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ U : Vel 3, ‖U‖ ≤ KU →
      ∫⁻ V, ENNReal.ofReal (bracket V ^ m * Real.exp (-(b * ‖V - U‖ ^ 2))) ≤ M := by
  obtain ⟨K, hK0, hK⟩ := bracket_pow_mul_exp_le (E := Vel 3) m hb
  set A : ℝ := (2 * (1 + max KU 0)) ^ m * K
  have hint : Integrable (fun W : Vel 3 => Real.exp (-(b / 2) * ‖W‖ ^ 2)) :=
    integrable_exp_neg_mul_sq_norm (by positivity)
  refine ⟨ENNReal.ofReal A * ∫⁻ W : Vel 3, ENNReal.ofReal (Real.exp (-(b / 2) * ‖W‖ ^ 2)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.lintegral_lt_top, fun U hU => ?_⟩
  have hpt : ∀ V : Vel 3, bracket V ^ m * Real.exp (-(b * ‖V - U‖ ^ 2)) ≤
      A * Real.exp (-(b / 2) * ‖V - U‖ ^ 2) := by
    intro V
    have h1 : bracket V ≤ 2 * (1 + max KU 0) * bracket (V - U) := by
      have a1 := bracket_le_one_add V
      have a2 : ‖V‖ ≤ ‖V - U‖ + max KU 0 :=
        (norm_le_norm_sub_add V U).trans (by gcongr; exact hU.trans (le_max_left _ _))
      have a3 := norm_le_bracket (V - U)
      have a4 := one_le_bracket (V - U)
      have a5 : 0 ≤ max KU 0 := le_max_right _ _
      nlinarith
    have h2 := hK (V - U)
    have hj := bracket_pos V
    calc bracket V ^ m * Real.exp (-(b * ‖V - U‖ ^ 2))
        ≤ (2 * (1 + max KU 0) * bracket (V - U)) ^ m * Real.exp (-(b * ‖V - U‖ ^ 2)) := by
          gcongr
      _ = (2 * (1 + max KU 0)) ^ m * (bracket (V - U) ^ m * Real.exp (-(b * ‖V - U‖ ^ 2))) := by
          rw [mul_pow]; ring
      _ ≤ (2 * (1 + max KU 0)) ^ m * (K * Real.exp (-(b / 2 * ‖V - U‖ ^ 2))) := by
          gcongr
      _ = _ := by simp only [A]; ring_nf
  calc ∫⁻ V, ENNReal.ofReal (bracket V ^ m * Real.exp (-(b * ‖V - U‖ ^ 2)))
      ≤ ∫⁻ V, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(b / 2) * ‖V - U‖ ^ 2)) :=
        lintegral_mono fun V => by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt V)
    _ = ENNReal.ofReal A * ∫⁻ V, ENNReal.ofReal (Real.exp (-(b / 2) * ‖V - U‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_sub_right_eq_self (fun W => ENNReal.ofReal (Real.exp (-(b / 2) * ‖W‖ ^ 2)))
          U]

/-- `Ū` is bounded. -/
theorem Background.Ubar_bounded_rf (B : Background) : ∃ KU : ℝ, ∀ X, ‖B.Ubar X‖ ≤ KU := by
  obtain ⟨K, hK⟩ := B.P.vel_decay 0
  refine ⟨|K|, fun X => ?_⟩
  have hU : B.Ubar = FluidEquations.CompressibleEuler.Implosion.velField B.P.U := by
    funext Y
    simp [Background.Ubar, FluidEquations.CompressibleEuler.Implosion.ImplodingProfile.vel]
  have h := hK X
  rw [norm_iteratedFDeriv_zero, ← hU] at h
  have hJ1 : bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_bracket X) (by push_cast; linarith [B.P.one_lt_r])
  have hJ0 : 0 ≤ bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) :=
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
  calc ‖B.Ubar X‖ ≤ K * bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) := h
    _ ≤ |K| * bracket X ^ (-B.P.r + 1 - ((0 : ℕ) : ℝ)) := by gcongr; exact le_abs_self K
    _ ≤ |K| * 1 := by gcongr
    _ = |K| := mul_one _

/-! ### Products `c(X) h_τ(X, V)` -/

open PhaseCalc in
/-- The Leibniz expansion of `∂^α_X ∂^β_V (c h)` as a sum over the list
`(lX α, []) :: partsNR (lX α)` of splittings. -/
theorem pdXV_mulX_eq_sum_rf {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c) {g : PhaseFn} (hg : Sm g)
    (α β : MI) (X V : Vel 3) :
    pdXV α β (mulX c g) X V = ∑ k : Fin ((lX α, []) :: partsNR (lX α)).length,
      dXL (((lX α, []) :: partsNR (lX α))[k.1]).1 c X *
        pdXV (cnt (((lX α, []) :: partsNR (lX α))[k.1]).2) β g X V := by
  have hev : ∀ (M : List (List (Fin 3) × List (Fin 3))) (F : List (Fin 3) × List (Fin 3) →
      PhaseFn), (M.map F).sum X V = (M.map fun p => F p X V).sum := by
    intro M F
    induction M with
    | nil => rfl
    | cons p M ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  rw [pdXV_mulX' hc hg, Pi.add_apply, Pi.add_apply, hev, Fin.sum_univ_fun_getElem
    ((lX α, []) :: partsNR (lX α)) (fun q => dXL q.1 c X * pdXV (cnt q.2) β g X V),
    List.map_cons, List.sum_cons, cnt_nil]
  rfl

open PhaseCalc in
/-- For every `q ∈ (lX α, []) :: partsNR (lX α)`, `q.1.length + (cnt q.2).abs` equals `α.abs`. -/
theorem spec_parts_rf (α : MI) : ∀ q ∈ (lX α, []) :: partsNR (lX α),
    q.1.length + (cnt q.2).abs = α.abs := by
  intro q hq
  rw [List.mem_cons] at hq
  rcases hq with h0 | hp
  · rw [h0, cnt_nil, length_lX]; simp [MI.abs]
  · obtain ⟨-, h2, -⟩ := partsNR_spec (lX α) q hp
    rw [← miabs_cnt, ← miabs_add, h2, cnt_lX]

open PhaseCalc in
/-- **Uniform-in-`τ` bound for products `c(X) h_τ(X, V)`**: if `⟨X⟩^{η/2+n} ∇ⁿc ∈ L²` for all
`n` and `|∂^a_X ∂^β_V h_τ| ≲ ⟨X⟩^{−|a|} e^{−b|V − Ū|²}` uniformly for `τ ∈ S`, then the
`IsRegularFamily`-type integral of `∂^α_X ∂^β_V (c h_τ)` with `sup_{τ ∈ S}` inside is finite
(Leibniz, Cauchy–Schwarz, and a `τ`-independent majorant). -/
theorem lintegral_sup_mulX_lt_top_rf (B : Background) {η : ℝ} {c : Vel 3 → ℝ}
    (hc : ContDiff ℝ ∞ c)
    (hcb : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n c X‖ ^ 2) < ⊤)
    {h : ℝ → PhaseFn} (hh : ∀ σ, Sm (h σ)) (S : Set ℝ) (β : MI)
    (hb : ∀ a : MI, ∃ K b : ℝ, 0 < b ∧ ∀ σ ∈ S, ∀ X V,
      |pdXV a β (h σ) X V| ≤ K * (bracket X)⁻¹ ^ a.abs * Real.exp (-(b * ‖V - B.Ubar X‖ ^ 2)))
    (α : MI) (m : ℕ) :
    ∫⁻ X, ∫⁻ V, ⨆ σ ∈ S, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
      pdXV α β (mulX c (h σ)) X V ^ 2) < ⊤ := by
  set L := (lX α, []) :: partsNR (lX α) with hL
  set N := L.length
  choose K bb hbb hbnd using hb
  obtain ⟨KU, hKU⟩ := B.Ubar_bounded_rf
  have hM := fun k : Fin N => lintegral_gauss_weight_le_rf m
    (b := 2 * bb (cnt (L[k.1]).2)) (by have := hbb (cnt (L[k.1]).2); positivity) KU
  choose M hMtop hMle using hM
  set n : Fin N → ℕ := fun k => (L[k.1]).1.length
  set a : Fin N → MI := fun k => cnt (L[k.1]).2
  have hna : ∀ k, n k + (a k).abs = α.abs := fun k =>
    spec_parts_rf α _ (List.getElem_mem k.2)
  set A : Fin N → Vel 3 → ℝ := fun k X =>
    N * K (a k) ^ 2 * (bracket X ^ (η + 2 * (n k : ℝ)) * ‖iteratedFDeriv ℝ (n k) c X‖ ^ 2)
  set g : Fin N → Vel 3 → Vel 3 → ℝ := fun k X V =>
    bracket V ^ m * Real.exp (-(2 * bb (a k) * ‖V - B.Ubar X‖ ^ 2))
  have hA0 : ∀ k X, 0 ≤ A k X := fun k X => by
    have := bracket_pos X; simp only [A]; positivity
  have hg0 : ∀ k X V, 0 ≤ g k X V := fun k X V => by
    have := bracket_pos V; simp only [g]; positivity
  -- the pointwise `τ`-independent majorant
  have hpt : ∀ σ ∈ S, ∀ X V, bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
      pdXV α β (mulX c (h σ)) X V ^ 2 ≤ ∑ k, A k X * g k X V := by
    intro σ hσ X V
    have hJX := bracket_pos X
    have hJV := bracket_pos V
    rw [pdXV_mulX_eq_sum_rf hc (hh σ)]
    have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k => dXL (L[k.1]).1 c X * pdXV (a k) β (h σ) X V)
    rw [Finset.card_univ, Fintype.card_fin] at hCS
    have hw : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m := by positivity
    refine (mul_le_mul_of_nonneg_left hCS hw).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : |dXL (L[k.1]).1 c X| ≤ ‖iteratedFDeriv ℝ (n k) c X‖ := abs_dXL_le hc _ X
    have h2 := hbnd (a k) σ hσ X V
    have h3 : (dXL (L[k.1]).1 c X * pdXV (a k) β (h σ) X V) ^ 2 ≤
        ‖iteratedFDeriv ℝ (n k) c X‖ ^ 2 * (K (a k) * (bracket X)⁻¹ ^ (a k).abs *
          Real.exp (-(bb (a k) * ‖V - B.Ubar X‖ ^ 2))) ^ 2 := by
      rw [mul_pow, ← sq_abs (dXL _ c X), ← sq_abs (pdXV _ β (h σ) X V)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
        (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
    have hexp : Real.exp (-(bb (a k) * ‖V - B.Ubar X‖ ^ 2)) ^ 2 =
        Real.exp (-(2 * bb (a k) * ‖V - B.Ubar X‖ ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hwt := bracket_weight_split X η (n k) (a k).abs
    rw [hna k] at hwt
    calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (N *
          (dXL (L[k.1]).1 c X * pdXV (a k) β (h σ) X V) ^ 2)
        ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (N *
          (‖iteratedFDeriv ℝ (n k) c X‖ ^ 2 * (K (a k) * (bracket X)⁻¹ ^ (a k).abs *
            Real.exp (-(bb (a k) * ‖V - B.Ubar X‖ ^ 2))) ^ 2)) := by gcongr
      _ = N * K (a k) ^ 2 * ((bracket X ^ (η + 2 * (α.abs : ℝ)) * ((bracket X)⁻¹ ^ (a k).abs) ^ 2) *
            ‖iteratedFDeriv ℝ (n k) c X‖ ^ 2) * (bracket V ^ m *
              Real.exp (-(bb (a k) * ‖V - B.Ubar X‖ ^ 2)) ^ 2) := by ring
      _ = A k X * g k X V := by
          rw [hexp]
          simp only [A, g]
          rw [hwt]
  -- integrate
  have hsup : ∀ (X : Vel 3) (V : Vel 3), ⨆ σ ∈ S, ENNReal.ofReal (bracket X ^ (η + 2 *
      (α.abs : ℝ)) * bracket V ^ m *
      pdXV α β (mulX c (h σ)) X V ^ 2) ≤ ∑ k, ENNReal.ofReal (A k X) *
        ENNReal.ofReal (g k X V) := fun X V => by
    refine iSup₂_le fun σ hσ => ?_
    calc ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
          pdXV α β (mulX c (h σ)) X V ^ 2) ≤ ENNReal.ofReal (∑ k, A k X * g k X V) :=
          ENNReal.ofReal_le_ofReal (hpt σ hσ X V)
      _ = ∑ k, ENNReal.ofReal (A k X * g k X V) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hA0 k X) (hg0 k X V)
      _ = _ := Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hA0 k X)
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have cU : Continuous B.Ubar := B.contDiff_Ubar.continuous
  have mg : ∀ k X, Measurable fun V => ENNReal.ofReal (g k X V) := fun k X =>
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by simp only [g]; fun_prop))
  have mA : ∀ k, Measurable fun X => ENNReal.ofReal (A k X) := fun k => by
    have c1 : Continuous fun X : Vel 3 => bracket X ^ (η + 2 * (n k : ℝ)) :=
      cJ.rpow_const fun X => Or.inl (bracket_pos X).ne'
    have c2 : Continuous fun X => ‖iteratedFDeriv ℝ (n k) c X‖ :=
      (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    exact ENNReal.measurable_ofReal.comp
      (Continuous.measurable (by simp only [A]; exact continuous_const.mul (c1.mul (c2.pow 2))))
  calc ∫⁻ X, ∫⁻ V, ⨆ σ ∈ S, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
        pdXV α β (mulX c (h σ)) X V ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, ∑ k, ENNReal.ofReal (A k X) * ENNReal.ofReal (g k X V) :=
        lintegral_mono fun X => lintegral_mono fun V => hsup X V
    _ = ∫⁻ X, ∑ k, ENNReal.ofReal (A k X) * ∫⁻ V, ENNReal.ofReal (g k X V) := by
        refine lintegral_congr fun X => ?_
        rw [lintegral_finsetSum _ fun k _ => (mg k X).const_mul _]
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (mg k X)
    _ ≤ ∫⁻ X, ∑ k, ENNReal.ofReal (A k X) * M k :=
        lintegral_mono fun X => Finset.sum_le_sum fun k _ =>
          by gcongr; exact hMle k (B.Ubar X) (hKU X)
    _ = ∑ k, (∫⁻ X, ENNReal.ofReal (A k X)) * M k := by
        rw [lintegral_finsetSum _ fun k _ => (mA k).mul_const _]
        exact Finset.sum_congr rfl fun k _ => lintegral_mul_const _ (mA k)
    _ < ⊤ := by
        refine ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ?_ (hMtop k)
        have e : ∀ X, ENNReal.ofReal (A k X) = ENNReal.ofReal (N * K (a k) ^ 2) *
            ENNReal.ofReal (bracket X ^ (η + 2 * (n k : ℝ)) * ‖iteratedFDeriv ℝ (n k) c X‖ ^ 2) :=
          fun X => ENNReal.ofReal_mul (by positivity)
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcb (n k))

/-! ### Regular families -/

open PhaseCalc in
/-- The `j`-th time derivative of `∂^α_X ∂^β_V F` is continuous in `(X, V)`. -/
theorem continuous_iteratedDeriv_pdXV_rf {F : ℝ → PhaseFn} (hF : SmT F) (α β : MI) {j : ℕ}
    (σ : ℝ) :
    Continuous fun q : Vel 3 × Vel 3 => iteratedDeriv j (fun τ => pdXV α β (F τ) q.1 q.2) σ :=
  ((aug_smT_iterDtF (SmT.pdXVs hF α β) j).slice σ).continuous

open PhaseCalc in
/-- `∂_τ^j ∂^α_X ∂^β_V` is additive on smooth families. -/
theorem iteratedDeriv_pdXV_add_rf {f g : ℝ → PhaseFn} (hf : SmT f) (hg : SmT g) (α β : MI)
    {j : ℕ} (σ : ℝ) (X V : Vel 3) :
    iteratedDeriv j (fun τ => pdXV α β (fun Y U => f τ Y U + g τ Y U) X V) σ =
      iteratedDeriv j (fun τ => pdXV α β (f τ) X V) σ +
        iteratedDeriv j (fun τ => pdXV α β (g τ) X V) σ := by
  have e : ∀ τ, pdXV α β (fun Y U => f τ Y U + g τ Y U) X V =
      pdXV α β (f τ) X V + pdXV α β (g τ) X V := fun τ => by
    rw [show (fun Y U => f τ Y U + g τ Y U) = f τ + g τ from rfl,
      pdXV_add (hf.slice τ) (hg.slice τ)]
    rfl
  simp_rw [e]
  have hc : ∀ F : ℝ → PhaseFn, SmT F → ContDiffAt ℝ j (fun τ => pdXV α β (F τ) X V) σ :=
    fun F hF => by
      have h := (SmT.pdXVs hF α β).comp (contDiff_id.prodMk (contDiff_const (c := (X, V))))
      exact (h.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  exact iteratedDeriv_fun_add (hc f hf) (hc g hg)

/-- If `F` is measurable, then `∫⁻ x, (2 * F x + 2 * G x) ∂μ` equals `2 * (∫⁻ x, F x ∂μ) + 2 * ∫⁻
x, G x ∂μ`. -/
theorem lintegral_two_add_rf {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, (2 * F x + 2 * G x) ∂μ = 2 * (∫⁻ x, F x ∂μ) + 2 * ∫⁻ x, G x ∂μ := by
  rw [lintegral_add_left (hF.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- **Sums of regular families are regular.** -/
theorem IsRegularFamily.add_rf {η : ℝ} {f g : ℝ → PhaseFn} (hf : IsRegularFamily η f)
    (hg : IsRegularFamily η g) : IsRegularFamily η (fun τ Y U => f τ Y U + g τ Y U) := by
  refine ⟨hf.1.add hg.1, fun T α β m j => ?_⟩
  set w : Vel 3 → Vel 3 → ℝ := fun X V => bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m
  have hw : ∀ X V, 0 ≤ w X V := fun X V => by
    have := bracket_pos X; have := bracket_pos V
    simp only [w]; positivity
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have cw : Continuous fun q : Vel 3 × Vel 3 => w q.1 q.2 :=
    ((cJ.comp continuous_fst).rpow_const fun q => Or.inl (bracket_pos _).ne').mul
      ((cJ.comp continuous_snd).pow m)
  set Sf : Vel 3 × Vel 3 → ℝ≥0∞ := fun q => ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (w q.1 q.2 *
    iteratedDeriv j (fun τ => pdXV α β (f τ) q.1 q.2) σ ^ 2)
  set Sg : Vel 3 × Vel 3 → ℝ≥0∞ := fun q => ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (w q.1 q.2 *
    iteratedDeriv j (fun τ => pdXV α β (g τ) q.1 q.2) σ ^ 2)
  have mS : ∀ F : ℝ → PhaseFn, PhaseCalc.SmT F → Measurable fun q : Vel 3 × Vel 3 =>
      ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (w q.1 q.2 *
        iteratedDeriv j (fun τ => pdXV α β (F τ) q.1 q.2) σ ^ 2) := fun F hF =>
    (lowerSemicontinuous_biSup fun σ _ => (ENNReal.continuous_ofReal.comp (cw.mul
      ((continuous_iteratedDeriv_pdXV_rf hF α β (j := j) σ).pow 2))).lowerSemicontinuous).measurable
  have mf : Measurable Sf := mS f hf.1
  have hpt : ∀ (X : Vel 3) V, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
      bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (fun Y U => f τ Y U + g τ Y U) X V) σ ^ 2)
      ≤ 2 * Sf (X, V) + 2 * Sg (X, V) := fun X V => by
    refine iSup₂_le fun σ hσ => ?_
    rw [iteratedDeriv_pdXV_add_rf hf.1 hg.1 α β σ X V]
    set a := iteratedDeriv j (fun τ => pdXV α β (f τ) X V) σ
    set b := iteratedDeriv j (fun τ => pdXV α β (g τ) X V) σ
    have h1 : bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * (a + b) ^ 2 ≤
        2 * (w X V * a ^ 2) + 2 * (w X V * b ^ 2) := by
      have := hw X V
      have : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      show w X V * (a + b) ^ 2 ≤ _
      nlinarith
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have e2 : ∀ x : ℝ, ENNReal.ofReal (2 * x) = 2 * ENNReal.ofReal x := fun x => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (hw X V) (sq_nonneg _)))
      (mul_nonneg (by norm_num) (mul_nonneg (hw X V) (sq_nonneg _))), e2, e2]
    gcongr
    · exact le_iSup₂ (f := fun σ (_ : σ ∈ Icc (-T) T) => ENNReal.ofReal (w X V *
        iteratedDeriv j (fun τ => pdXV α β (f τ) X V) σ ^ 2)) σ hσ
    · exact le_iSup₂ (f := fun σ (_ : σ ∈ Icc (-T) T) => ENNReal.ofReal (w X V *
        iteratedDeriv j (fun τ => pdXV α β (g τ) X V) σ ^ 2)) σ hσ
  have hfX : Measurable fun X => ∫⁻ V, Sf (X, V) := mf.lintegral_prod_right'
  have hf2 := hf.2 T α β m j
  have hg2 := hg.2 T α β m j
  calc ∫⁻ X, ∫⁻ V, ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) *
        bracket V ^ m * iteratedDeriv j (fun τ => pdXV α β (fun Y U => f τ Y U +
            g τ Y U) X V) σ ^ 2)
      ≤ ∫⁻ X, ∫⁻ V, (2 * Sf (X, V) + 2 * Sg (X, V)) :=
        lintegral_mono fun X => lintegral_mono fun V => hpt X V
    _ = 2 * (∫⁻ X, ∫⁻ V, Sf (X, V)) + 2 * ∫⁻ X, ∫⁻ V, Sg (X, V) := by
        refine (lintegral_congr fun X =>
          lintegral_two_add_rf (mf.comp measurable_prodMk_left)).trans ?_
        exact lintegral_two_add_rf hfX
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hf2,
        ENNReal.mul_lt_top (by simp) hg2⟩

open PhaseCalc in
/-- **`τ ↦ c(X) Φᵢ(τ)` is a regular family** when `⟨X⟩^{η/2+n}∇ⁿc ∈ L²` for all `n`. -/
theorem Background.isRegularFamily_mulX_basis_rf (B : Background) (i : Fin 5) {η : ℝ}
    {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcb : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n c X‖ ^ 2) < ⊤) :
    IsRegularFamily η (fun τ Y U => c Y * B.basis i τ Y U) := by
  have hS : SmT (fun σ => B.basis i σ) := SymCalcT.smT_basis B i
  have hSc : SmT (fun σ => mulX c (B.basis i σ)) :=
    ContDiff.mul (hc.comp contDiff_snd.fst) hS
  refine ⟨hSc, fun T α β m j => ?_⟩
  have hb : ∀ a : MI, ∃ K b : ℝ, 0 < b ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV a β (iterDtF j (fun σ => B.basis i σ) σ) X V| ≤
        K * (bracket X)⁻¹ ^ a.abs * Real.exp (-(b * ‖V - B.Ubar X‖ ^ 2)) := fun a => by
    obtain ⟨K, b, -, hb, h⟩ := SymCalcT.basis_iterDt_bound B T i j a β
    exact ⟨K, b, hb, fun σ hσ X V => h σ hσ X V⟩
  have e : ∀ σ X V, iteratedDeriv j (fun τ => pdXV α β
      ((fun τ Y U => c Y * B.basis i τ Y U) τ) X V) σ =
      pdXV α β (mulX c (iterDtF j (fun σ => B.basis i σ) σ)) X V := fun σ X V => by
    refine (rf_pdXV_iterDtF hSc j α β σ X V).symm.trans ?_
    congr 1
    funext Y U
    exact iteratedDeriv_const_mul_field (c Y) (fun τ => B.basis i τ Y U)
  simp only [e]
  exact lintegral_sup_mulX_lt_top_rf B hc hcb (fun σ => (aug_smT_iterDtF hS j).slice σ)
    (Icc (-T) T) β hb α m

/-- The coordinates `cᵢ(w)` of a macro-regular field have the weighted `L²` bounds. -/
theorem lintegral_fmCoef_lt_top_rf {η : ℝ} {w : MacroField} (hw : IsMacroRegular η w)
    (i : Fin 5) (n : ℕ) : ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
      ‖iteratedFDeriv ℝ n (fun X => Background.fmCoef (w X) i) X‖ ^ 2) < ⊤ := by
  set L := fmCoefL_bs i
  have hle : ∀ X, ‖iteratedFDeriv ℝ n (fun X => Background.fmCoef (w X) i) X‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ n w X‖ := fun X => by
    have := L.norm_iteratedFDeriv_comp_left (f := w) (x := X) (n := n) hw.1.contDiffAt
      (by exact_mod_cast le_top)
    exact this
  have hJ : ∀ X : Vel 3, 0 ≤ bracket X ^ (η + 2 * (n : ℝ)) := fun X =>
    (Real.rpow_pos_of_pos (bracket_pos X) _).le
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) *
        ‖iteratedFDeriv ℝ n (fun X => Background.fmCoef (w X) i) X‖ ^ 2)
      ≤ ∫⁻ X, ENNReal.ofReal (‖L‖ ^ 2) *
          ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n w X‖ ^ 2) :=
        lintegral_mono fun X => by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := pow_le_pow_left₀ (norm_nonneg _) (hle X) 2
          rw [mul_pow] at this
          nlinarith [hJ X]
    _ = ENNReal.ofReal (‖L‖ ^ 2) *
          ∫⁻ X, ENNReal.ofReal (bracket X ^ (η + 2 * (n : ℝ)) * ‖iteratedFDeriv ℝ n w X‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw.2 n)

/-- **`τ ↦ F_M(w)` is a regular family** for macro-regular `w` (all times, negative included). -/
theorem Background.isRegularFamily_FM_rf (B : Background) {η : ℝ} {w : MacroField}
    (hw : IsMacroRegular η w) : IsRegularFamily η (fun τ Y U => B.FM τ w Y U) := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun X => Background.fmCoef (w X) i) := fun i =>
    (fmCoefL_bs i).contDiff.comp hw.1
  have r : ∀ i : Fin 5, IsRegularFamily η
      (fun τ Y U => Background.fmCoef (w Y) i * B.basis i τ Y U) := fun i =>
    B.isRegularFamily_mulX_basis_rf i (hc i) (lintegral_fmCoef_lt_top_rf hw i)
  have e : (fun τ Y U => B.FM τ w Y U) = fun τ Y U =>
      Background.fmCoef (w Y) 0 * B.basis 0 τ Y U + Background.fmCoef (w Y) 1 * B.basis 1 τ Y U +
        Background.fmCoef (w Y) 2 * B.basis 2 τ Y U +
        Background.fmCoef (w Y) 3 * B.basis 3 τ Y U +
        Background.fmCoef (w Y) 4 * B.basis 4 τ Y U := by
    funext τ Y U; rw [B.FM_eq_sum, Fin.sum_univ_five]
  rw [e]
  exact ((((r 0).add_rf (r 1)).add_rf (r 2)).add_rf (r 3)).add_rf (r 4)

end KineticTheory.Implosion

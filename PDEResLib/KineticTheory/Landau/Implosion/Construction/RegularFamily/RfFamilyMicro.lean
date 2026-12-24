import PDEResLib.KineticTheory.Landau.Implosion.Construction.Augmented.AugmentedDtBound

/-!
# Regular families: `P_m` of a regular family is a regular family

The content of `rf_projMicro_family` (`Reformulation.lean`): for a regular family `G`,
`P_m G(s) = G(s) − Σᵢ cᵢ(s) Φᵢ(s)` is a regular family (`rf_projMicro_regular`, all time orders):
`∂_s^j P_m G` is `∂_s^j G` plus products `(∂_s^l cᵢ) ∂_s^{j−l} Φᵢ` (`aug_iterDtF_projMicro`), each
with an integrable majorant uniform in time (`rf_mulXT_maj`, the time-dependent version of
`lintegral_sup_mulX_lt_top_rf`, by the same Leibniz/Cauchy–Schwarz bound).
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_nonneg bracket_weight_split)

open PhaseCalc in
/-- The Leibniz splittings `(lX α, []) :: partsNR (lX α)` of `∂^α_X (c h)`. -/
def rfLL (α : MI) : List (List (Fin 3) × List (Fin 3)) := (lX α, []) :: partsNR (lX α)

open PhaseCalc in
/-- The pointwise Leibniz/Cauchy–Schwarz bound for `∂^α_X ∂^β_V (c h)` (as in
`lintegral_sup_mulX_lt_top_rf`). -/
theorem rf_mulX_pt (B : Background) (η : ℝ) {c : Vel 3 → ℝ} (hc : ContDiff ℝ ∞ c)
    {h : PhaseFn} (hh : Sm h) (α β : MI) (m : ℕ) (K bb : MI → ℝ)
    (hbnd : ∀ a : MI, ∀ X V, |pdXV a β h X V| ≤
      K a * (bracket X)⁻¹ ^ a.abs * Real.exp (-(bb a * ‖V - B.Ubar X‖ ^ 2))) (X V : Vel 3) :
    bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * pdXV α β (mulX c h) X V ^ 2 ≤
      ∑ k : Fin (rfLL α).length, ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
        (bracket X ^ (η + 2 * (((rfLL α)[k.1]).1.length : ℝ)) *
          ‖iteratedFDeriv ℝ ((rfLL α)[k.1]).1.length c X‖ ^ 2) *
        (bracket V ^ m * Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖V - B.Ubar X‖ ^ 2))) := by
  have hJV := bracket_pos V
  have hna : ∀ k : Fin (rfLL α).length,
      ((rfLL α)[k.1]).1.length + (cnt ((rfLL α)[k.1]).2).abs = α.abs := fun k =>
    spec_parts_rf α _ (List.getElem_mem k.2)
  have e : pdXV α β (mulX c h) X V = ∑ k : Fin (rfLL α).length,
      dXL ((rfLL α)[k.1]).1 c X * pdXV (cnt ((rfLL α)[k.1]).2) β h X V :=
    pdXV_mulX_eq_sum_rf hc hh α β X V
  rw [e]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (rfLL α).length)))
    (f := fun k => dXL ((rfLL α)[k.1]).1 c X * pdXV (cnt ((rfLL α)[k.1]).2) β h X V)
  rw [Finset.card_univ, Fintype.card_fin] at hCS
  have hw : 0 ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m :=
    mul_nonneg (bracket_rpow_nonneg X _) (pow_nonneg hJV.le _)
  refine (mul_le_mul_of_nonneg_left hCS hw).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨q, hq⟩ : ∃ q, q = (rfLL α)[k.1] := ⟨_, rfl⟩
  rw [← hq]
  have hnq : q.1.length + (cnt q.2).abs = α.abs := hq ▸ hna k
  have h1 : |dXL q.1 c X| ≤ ‖iteratedFDeriv ℝ q.1.length c X‖ := abs_dXL_le hc _ X
  have h2 := hbnd (cnt q.2) X V
  have h3 : (dXL q.1 c X * pdXV (cnt q.2) β h X V) ^ 2 ≤
      ‖iteratedFDeriv ℝ q.1.length c X‖ ^ 2 * (K (cnt q.2) * (bracket X)⁻¹ ^ (cnt q.2).abs *
        Real.exp (-(bb (cnt q.2) * ‖V - B.Ubar X‖ ^ 2))) ^ 2 := by
    rw [mul_pow, ← sq_abs (dXL _ c X), ← sq_abs (pdXV _ β h X V)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
  have hexp : Real.exp (-(bb (cnt q.2) * ‖V - B.Ubar X‖ ^ 2)) ^ 2 =
      Real.exp (-(2 * bb (cnt q.2) * ‖V - B.Ubar X‖ ^ 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hwt : bracket X ^ (η + 2 * (α.abs : ℝ)) * ((bracket X)⁻¹ ^ (cnt q.2).abs) ^ 2 =
      bracket X ^ (η + 2 * (q.1.length : ℝ)) := by
    have h0 := bracket_weight_split X η q.1.length (cnt q.2).abs
    rwa [hnq] at h0
  calc bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * ((rfLL α).length *
        (dXL q.1 c X * pdXV (cnt q.2) β h X V) ^ 2)
      ≤ bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m * ((rfLL α).length *
        (‖iteratedFDeriv ℝ q.1.length c X‖ ^ 2 * (K (cnt q.2) * (bracket X)⁻¹ ^ (cnt q.2).abs *
          Real.exp (-(bb (cnt q.2) * ‖V - B.Ubar X‖ ^ 2))) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) hw
    _ = (rfLL α).length * K (cnt q.2) ^ 2 * ((bracket X ^ (η + 2 * (α.abs : ℝ)) *
          ((bracket X)⁻¹ ^ (cnt q.2).abs) ^ 2) * ‖iteratedFDeriv ℝ q.1.length c X‖ ^ 2) *
          (bracket V ^ m * Real.exp (-(bb (cnt q.2) * ‖V - B.Ubar X‖ ^ 2)) ^ 2) := by ring
    _ = _ := by rw [hexp, hwt]

open PhaseCalc in
/-- **Majorant for products `c(s, X) h(s, X, V)`** with a time-dependent coefficient: if
`⟨X⟩^{η+2n}|∇ⁿ c(s)|²` has the uniform majorant (`RfMaj`) and
`|∂^a_X ∂^β_V h(s)| ≲ ⟨X⟩^{−|a|} e^{−b|V − Ū|²}` on `[−T, T]`, then the weighted
`|∂^α_X ∂^β_V (c h)(s)|²` have a uniform integrable majorant in `(X, V)` (the time-dependent
version of `lintegral_sup_mulX_lt_top_rf`). -/
theorem rf_mulXT_maj (B : Background) {η T : ℝ} {c : ℝ → Vel 3 → ℝ}
    (hcs : ∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c σ)) (hc : RfMaj η T c)
    {h : ℝ → PhaseFn} (hh : ∀ σ, Sm (h σ)) (β : MI)
    (hb : ∀ a : MI, ∃ K b : ℝ, 0 < b ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV a β (h σ) X V| ≤ K * (bracket X)⁻¹ ^ a.abs * Real.exp (-(b * ‖V - B.Ubar X‖ ^ 2)))
    (α : MI) (m : ℕ) :
    ∃ Φ : Vel 3 × Vel 3 → ℝ≥0∞, Measurable Φ ∧ ∫⁻ X, ∫⁻ V, Φ (X, V) < ⊤ ∧
      ∀ σ ∈ Icc (-T) T, ∀ X V, ENNReal.ofReal (bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m *
        pdXV α β (mulX (c σ) (h σ)) X V ^ 2) ≤ Φ (X, V) := by
  choose K bb hbb hbnd using hb
  choose Ψ hΨm hΨi hΨ using hc
  obtain ⟨KU, hKU⟩ := B.Ubar_bounded_rf
  have hM := fun k : Fin (rfLL α).length => lintegral_gauss_weight_le_rf m
    (b := 2 * bb (cnt ((rfLL α)[k.1]).2)) (by have := hbb (cnt ((rfLL α)[k.1]).2); positivity)
    KU
  choose M hMtop hMle using hM
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have cU : Continuous B.Ubar := B.contDiff_Ubar.continuous
  have cg : ∀ k : Fin (rfLL α).length, Continuous fun q : Vel 3 × Vel 3 => bracket q.2 ^ m *
      Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖q.2 - B.Ubar q.1‖ ^ 2)) := fun k => by
    fun_prop
  refine ⟨fun q => ∑ k : Fin (rfLL α).length,
      ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
      Ψ ((rfLL α)[k.1]).1.length q.1 * ENNReal.ofReal (bracket q.2 ^ m *
        Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖q.2 - B.Ubar q.1‖ ^ 2))), ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun k _ =>
      (((hΨm _).comp measurable_fst).const_mul _).mul
        (ENNReal.measurable_ofReal.comp (cg k).measurable)
  · have hmg : ∀ (k : Fin (rfLL α).length) (X : Vel 3), Measurable fun V =>
        ENNReal.ofReal (bracket V ^ m *
          Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖V - B.Ubar X‖ ^ 2))) := fun k X =>
      ENNReal.measurable_ofReal.comp ((cg k).comp (Continuous.prodMk_right X)).measurable
    calc ∫⁻ X, ∫⁻ V, ∑ k : Fin (rfLL α).length,
          ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
          Ψ ((rfLL α)[k.1]).1.length X * ENNReal.ofReal (bracket V ^ m *
            Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖V - B.Ubar X‖ ^ 2)))
        = ∫⁻ X, ∑ k : Fin (rfLL α).length,
            ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
            Ψ ((rfLL α)[k.1]).1.length X * ∫⁻ V, ENNReal.ofReal (bracket V ^ m *
              Real.exp (-(2 * bb (cnt ((rfLL α)[k.1]).2) * ‖V - B.Ubar X‖ ^ 2))) := by
          refine lintegral_congr fun X => ?_
          rw [lintegral_finsetSum _ fun k _ => (hmg k X).const_mul _]
          exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hmg k X)
      _ ≤ ∫⁻ X, ∑ k : Fin (rfLL α).length,
            ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
            Ψ ((rfLL α)[k.1]).1.length X * M k :=
          lintegral_mono fun X => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hMle k (B.Ubar X) (hKU X)) zero_le
      _ = ∑ k : Fin (rfLL α).length,
            ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) *
            (∫⁻ X, Ψ ((rfLL α)[k.1]).1.length X) * M k := by
          rw [lintegral_finsetSum _ fun k _ => ((hΨm _).const_mul _).mul_const _]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_mul_const _ ((hΨm _).const_mul _), lintegral_const_mul _ (hΨm _)]
      _ < ⊤ := ENNReal.sum_lt_top.2 fun k _ => by
        have hcoef : ENNReal.ofReal ((rfLL α).length * K (cnt ((rfLL α)[k.1]).2) ^ 2) < ⊤ :=
          ENNReal.ofReal_lt_top
        have hψ : (∫⁻ X, Ψ ((rfLL α)[k.1]).1.length X) < ⊤ := hΨi ((rfLL α)[k.1]).1.length
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hcoef hψ) (hMtop k)
  · intro σ hσ X V
    have hJV := bracket_pos V
    have hpt := rf_mulX_pt B η (hcs σ hσ) (hh σ) α β m K bb (fun a X V => hbnd a σ hσ X V) X V
    refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (bracket_rpow_nonneg X _) (sq_nonneg _)))
      (mul_nonneg (pow_nonneg hJV.le _) (Real.exp_pos _).le)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (bracket_rpow_nonneg X _) (sq_nonneg _))),
      ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΨ _ σ hσ X) zero_le) zero_le

/-- The Gaussian bounds of `∂^a_X ∂^β_V ∂_s^j Φᵢ` on a window (all `j`). -/
theorem rf_basis_gauss' (B : Background) (i : Fin 5) (T : ℝ) {j : ℕ} (β : MI)
    (α : MI) : ∃ K a : ℝ, 0 < a ∧ ∀ σ ∈ Icc (-T) T, ∀ X V,
      |pdXV α β (iterDtF j (fun τ => B.basis i τ) σ) X V| ≤
        K * (bracket X)⁻¹ ^ α.abs * Real.exp (-(a * ‖V - B.Ubar X‖ ^ 2)) := by
  obtain ⟨K, a, -, ha, h⟩ := SymCalcT.basis_iterDt_bound B T i j α β
  exact ⟨K, a, ha, fun σ hσ X V => h σ hσ X V⟩

open PhaseCalc in
/-- `∂^α_X ∂^β_V` of a finite sum of smooth functions. -/
theorem rf_pdXV_fsum {ι : Type*} [Fintype ι] (h : ι → PhaseFn) (hs : ∀ k, Sm (h k)) (α β : MI)
    (X V : Vel 3) :
    pdXV α β (fun Y U => ∑ k, h k Y U) X V = ∑ k, pdXV α β (h k) X V := by
  classical
  have hsS : ∀ S : Finset ι, Sm (fun Y U => ∑ k ∈ S, h k Y U) := fun S => by
    have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => ∑ k ∈ S, h k p.1 p.2) :=
      ContDiff.sum fun k _ => hs k
    exact this
  have key : ∀ S : Finset ι, pdXV α β (fun Y U => ∑ k ∈ S, h k Y U) =
      fun Y U => ∑ k ∈ S, pdXV α β (h k) Y U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun Y U => ∑ k ∈ (∅ : Finset ι), h k Y U) = (0 : ℝ) • (0 : PhaseFn) := by
        funext Y U; simp
      rw [h0, KineticTheory.Landau.Implosion.pdXV_smul]
      funext Y U; simp
    | insert a S ha ih =>
      have e : (fun Y U => ∑ k ∈ insert a S, h k Y U) = h a + fun Y U => ∑ k ∈ S, h k Y U := by
        funext Y U; simp [Finset.sum_insert ha]
      rw [e, pdXV_add (hs a) (hsS S), ih]
      funext Y U; simp [Finset.sum_insert ha]
  exact congrFun (congrFun (key Finset.univ) X) V

open PhaseCalc in
/-- **`P_m` of a regular family is a regular family** (all time orders). By
`aug_iterDtF_projMicro`, `∂_s^j P_m G = ∂_s^j G + Σᵢ Σ_{p ∈ L_j} (−∂_s^{p₁} cᵢ) ∂_s^{p₂} Φᵢ`; the
coefficients `∂_s^{p₁} cᵢ` have uniform weighted majorants on every window (`aug_mom_maj`,
`RfMaj.listSum`), the `∂_s^{p₂} Φᵢ` Gaussian bounds (`rf_basis_gauss'`), so each product has an
integrable majorant (`rf_mulXT_maj`); then `(a + Σₖ bₖ)² ≤ 2a² + 2N Σₖ bₖ²`. -/
theorem rf_projMicro_regular (B' : Background) {η : ℝ} {G : ℝ → PhaseFn}
    (hG : IsRegularFamily η G) :
    IsRegularFamily η (fun s => B'.projMicro s (G s)) := by
  -- joint smoothness: `P_m G = G + Σᵢ (−cᵢ) Φᵢ`
  have hsi (i : Fin 5) : SmT (fun τ Y U => -rfCoef B' G i τ Y * B'.basis i τ Y U) := by
    have hproj : ContDiff ℝ ∞ (fun p : ℝ × (Vel 3 × Vel 3) => (p.1, p.2.1)) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have hcoef : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => -rfCoef B' G i p.1 p.2) :=
      (rf_contDiff_coef B' hG i).neg
    have hc : ContDiff ℝ ∞ ((fun p : ℝ × Vel 3 => -rfCoef B' G i p.1 p.2) ∘
        (fun p : ℝ × (Vel 3 × Vel 3) => (p.1, p.2.1))) := hcoef.comp hproj
    have hb : ContDiff ℝ ∞ (fun p : ℝ × (Vel 3 × Vel 3) => B'.basis i p.1 p.2.1 p.2.2) :=
      SymCalcT.smT_basis B' i
    exact hc.mul hb
  have e : (fun s => B'.projMicro s (G s)) = fun τ Y U =>
      G τ Y U + -rfCoef B' G 0 τ Y * B'.basis 0 τ Y U + -rfCoef B' G 1 τ Y * B'.basis 1 τ Y U +
        -rfCoef B' G 2 τ Y * B'.basis 2 τ Y U + -rfCoef B' G 3 τ Y * B'.basis 3 τ Y U +
        -rfCoef B' G 4 τ Y * B'.basis 4 τ Y U := by
    funext τ Y U
    simp only [Background.projMicro, Background.projMacro, Fin.sum_univ_five, rfCoef]
    ring
  have hS : SmT (fun s => B'.projMicro s (G s)) := by
    rw [e]; exact ((((hG.1.add (hsi 0)).add (hsi 1)).add (hsi 2)).add (hsi 3)).add (hsi 4)
  refine ⟨hS, fun T α β m j => ?_⟩
  set N := (augL j).length
  -- the coefficient and the leaf of the term `k = (i, t)`
  set c : Fin 5 × Fin N → ℝ → Vel 3 → ℝ :=
    fun k σ X => -augSum B' G k.1 (augL ((augL j)[k.2]).1) σ X with hc
  set b : Fin 5 × Fin N → ℝ → PhaseFn :=
    fun k => iterDtF ((augL j)[k.2]).2 (fun τ => B'.basis k.1 τ) with hb
  have hcm : ∀ k, (∀ σ ∈ Icc (-T) T, ContDiff ℝ ∞ (c k σ)) ∧ RfMaj η T (c k) := fun k => by
    have h := RfMaj.listSum (augL ((augL j)[k.2]).1)
      (fun p _ => (aug_mom_maj B' hG k.1 p T).2) (fun p _ => (aug_mom_maj B' hG k.1 p T).1)
    refine ⟨fun σ hσ => (h.2 σ hσ).neg, ?_⟩
    have h' := h.1.clm h.2 (-(ContinuousLinearMap.id ℝ ℝ))
    simpa [hc, augSum] using h'
  have hbm : ∀ k : Fin 5 × Fin N, ∀ σ, Sm (b k σ) := fun k => rf_sm_iterDt_basis B' k.1 _
  choose Φ hΦm hΦi hΦ using fun k : Fin 5 × Fin N => rf_mulXT_maj B' (hcm k).1 (hcm k).2
    (hbm k) β (rf_basis_gauss' B' k.1 T β) α m
  -- the pointwise identity
  have hpt : ∀ σ ∈ Icc (-T) T, ∀ X V,
      iteratedDeriv j (fun τ => pdXV α β (B'.projMicro τ (G τ)) X V) σ =
        iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ +
          ∑ k, pdXV α β (mulX (c k σ) (b k σ)) X V := by
    intro σ hσ X V
    have hsm : ∀ k, Sm (mulX (c k σ) (b k σ)) := fun k => (hbm k σ).mulX ((hcm k).1 σ hσ)
    have e1 : iterDtF j (fun τ => B'.projMicro τ (G τ)) σ =
        iterDtF j G σ + fun Y U => ∑ k, mulX (c k σ) (b k σ) Y U := by
      funext Y U
      rw [aug_iterDtF_projMicro B' hG j σ Y U]
      simp only [Pi.add_apply]
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Fin.sum_univ_fun_getElem]
      rfl
    have hsum : Sm (fun Y U => ∑ k, mulX (c k σ) (b k σ) Y U) := by
      have : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => ∑ k, mulX (c k σ) (b k σ) p.1 p.2) :=
        ContDiff.sum fun k _ => hsm k
      exact this
    rw [← rf_pdXV_iterDtF hS j α β σ X V, ← rf_pdXV_iterDtF hG.1 j α β σ X V, e1,
      pdXV_add ((aug_smT_iterDtF hG.1 j).slice σ) hsum]
    simp only [Pi.add_apply]
    rw [rf_pdXV_fsum _ hsm]
  -- the majorant
  set w : Vel 3 → Vel 3 → ℝ := fun X V => bracket X ^ (η + 2 * (α.abs : ℝ)) * bracket V ^ m with hw
  have hw0 : ∀ X V, 0 ≤ w X V := fun X V =>
    mul_nonneg (bracket_rpow_nonneg X _) (pow_nonneg (bracket_pos V).le _)
  set SG : Vel 3 × Vel 3 → ℝ≥0∞ := fun q => ⨆ σ ∈ Icc (-T) T, ENNReal.ofReal (w q.1 q.2 *
    iteratedDeriv j (fun τ => pdXV α β (G τ) q.1 q.2) σ ^ 2) with hSG
  have cJ : Continuous fun V : Vel 3 => bracket V := by unfold bracket; fun_prop
  have cw : Continuous fun q : Vel 3 × Vel 3 => w q.1 q.2 :=
    ((cJ.comp continuous_fst).rpow_const fun q => Or.inl (bracket_pos _).ne').mul
      ((cJ.comp continuous_snd).pow m)
  have mSG : Measurable SG :=
    (lowerSemicontinuous_biSup fun σ _ => (ENNReal.continuous_ofReal.comp (cw.mul
      ((continuous_iteratedDeriv_pdXV_rf hG.1 α β (j := j) σ).pow 2))).lowerSemicontinuous
      ).measurable
  set K : ℝ := 2 * (Fintype.card (Fin 5 × Fin N) : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set F : Vel 3 × Vel 3 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal 2 * SG q + ENNReal.ofReal K * ∑ k, Φ k q with hF
  have mF : Measurable F :=
    (mSG.const_mul _).add ((Finset.measurable_sum _ fun k _ => hΦm k).const_mul _)
  have hptb : ∀ σ ∈ Icc (-T) T, ∀ X V, ENNReal.ofReal (w X V *
      iteratedDeriv j (fun τ => pdXV α β (B'.projMicro τ (G τ)) X V) σ ^ 2) ≤ F (X, V) := by
    intro σ hσ X V
    rw [hpt σ hσ X V]
    set a := iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ
    set u : Fin 5 × Fin N → ℝ := fun k => pdXV α β (mulX (c k σ) (b k σ)) X V with hu
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5 × Fin N))) (f := u)
    rw [Finset.card_univ] at hcs
    have hr : w X V * (a + ∑ k, u k) ^ 2 ≤ 2 * (w X V * a ^ 2) + K * ∑ k, w X V * u k ^ 2 := by
      have h1 : (a + ∑ k, u k) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ k, u k) ^ 2 := by
        nlinarith [sq_nonneg (a - ∑ k, u k)]
      rw [← Finset.mul_sum, hK]
      nlinarith [hw0 X V, mul_le_mul_of_nonneg_left h1 (hw0 X V),
        mul_le_mul_of_nonneg_left hcs (hw0 X V)]
    refine (ENNReal.ofReal_le_ofReal hr).trans ?_
    have hy : ∀ k, 0 ≤ w X V * u k ^ 2 := fun k => mul_nonneg (hw0 X V) (sq_nonneg _)
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (hw0 X V) (sq_nonneg _)))
      (mul_nonneg hK0 (Finset.sum_nonneg fun k _ => hy k)),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_mul hK0,
      ENNReal.ofReal_sum_of_nonneg fun k _ => hy k]
    show _ ≤ ENNReal.ofReal 2 * SG (X, V) + ENNReal.ofReal K * ∑ k, Φ k (X, V)
    gcongr with k
    · exact le_iSup₂ (f := fun σ (_ : σ ∈ Icc (-T) T) => ENNReal.ofReal (w X V *
        iteratedDeriv j (fun τ => pdXV α β (G τ) X V) σ ^ 2)) σ hσ
    · exact hΦ k σ hσ X V
  refine lt_of_le_of_lt (lintegral_mono fun X => lintegral_mono fun V =>
    iSup₂_le fun σ hσ => hptb σ hσ X V) ?_
  rw [← lintegral_prod _ mF.aemeasurable]
  simp only [hF]
  rw [lintegral_add_left (mSG.const_mul _), lintegral_const_mul _ mSG,
    lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hΦm k),
    lintegral_finsetSum _ fun k _ => hΦm k]
  have hSGi : ∫⁻ q, SG q ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ mSG.aemeasurable]; exact hG.2 T α β m j
  have hΦi' : ∀ k, ∫⁻ q, Φ k q ∂(volume.prod volume) < ⊤ := fun k => by
    rw [lintegral_prod _ (hΦm k).aemeasurable]; exact hΦi k
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSGi,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun k _ => hΦi' k)⟩

end KineticTheory.Landau.Implosion

end

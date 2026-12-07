import PDEResearchLib.KineticTheory.Implosion.Bootstrap.Setup.Interface
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Split
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.ErrorForcing

/-!
# Proposition 9.5, (9.66): regularity of the forcing terms of the micro equation

Part of `KineticTheory/Implosion/Bootstrap.lean`, used for `boot_bar_deriv_bs`
(`Prop95Bar.lean`). BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

To split the pairing `⟨∂_sF̃_m − L_mic F̃_m, F̃_m⟩_{Y^k_η}` along the micro equation of (9.39)
(`CrossAux.YkInner_add`) every summand needs smoothness and finite `Y_η` norms of all its
weighted derivatives `D_{a,b}`:

* the error forcing `P_m[M₁^{−1/2}E_M]` for `η ≤ η̄` (from the pointwise bound
  `deriv_errorForcing_le`, `|D_{a,b}| ≲ ⟨X⟩^{−r}C̄_s³⟨V̊⟩^N M₁^{1/2}`, and `r < 3/2`):
  `Background.yfin_errorForcing_bs`;
* the two pieces `P_m[V·∇_X F_M]`, `P_m[(2d_M + d̃_M)F_M]` of the macro forcing, and the
  splitting of `P_m` (the data of the proof of `CrossAux.YkInner_macroForcing_split`):
  `Background.macroForcing_pieces_bs`.
-/

open MeasureTheory Real Set Finset Metric Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow one_le_bracket)

namespace Background

open PhaseCalc

/-- **Finite `Y_η` norms of `D_{a,b}P_m[M₁^{−1/2}E_M]`** for `η ≤ η̄` (uniformly over siblings and
`s ≥ 0`; uses `r < 3/2`). -/
theorem yfin_errorForcing_bs (B : Background) (Wt : SpatialWeight) {η : ℝ}
    (hη : η ≤ etaBar B.r) (a b : MI) : ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
      YNormSq η (B'.Dab Wt s a b (B'.errorForcing s)) < ⊤ := by
  obtain ⟨N, C, hC⟩ := B.deriv_errorForcing_le Wt a b
  obtain ⟨K, hK, hKs⟩ := B.Cs_le_uniform
  have hr := B.r_lt_three_halves
  have hp : η - 2 * B.r < -3 := by unfold etaBar at hη; linarith
  intro B' hB s hs
  set I := ∫⁻ W : Vel 3, ENNReal.ofReal (bracket W ^ (2 * N) * mu W)
  have hI : I < ⊤ := FMAux.lintegral_bracket_pow_mu_lt_top N
  set A : ℝ := C ^ 2 * K ^ 6
  have hA : 0 ≤ A := by positivity
  refine lt_of_le_of_lt (b := ENNReal.ofReal A * I *
    ∫⁻ X : Vel 3, ENNReal.ofReal (bracket X ^ (η - 2 * B.r))) ?_
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
      (lintegral_bracket_rpow_lt_top hp))
  unfold YNormSq
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne)]
  refine lintegral_mono fun X => ?_
  have hc := B'.Cs_pos s X
  set c := B'.Cs s X with hcdef
  set U := B'.Ubar X
  have hj := bracket_pos X
  have hcK : c ≤ K := hKs B' hB s hs X
  have hV : ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a b (B'.errorForcing s) X V ^ 2) ≤
      ENNReal.ofReal (A * bracket X ^ (-2 * B.r)) * I := by
    rw [FMAux.lintegral_affine hc U, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun W => ?_
    have hVr : B'.Vring s X (U + c • W) = W := by
      simp only [Vring, c, U, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hM : B'.M1 s X (U + c • W) = c⁻¹ ^ 3 * mu W := by rw [M1_eq_mu, hVr]
    have hmu : 0 ≤ mu W := by unfold mu maxwellian; positivity
    have hb := hC B' hB s hs X (U + c • W)
    rw [hVr, hM] at hb
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set D := B'.Dab Wt s a b (B'.errorForcing s) X (U + c • W)
    have hsq : D ^ 2 ≤ (C * bracket X ^ (-B.r) * c ^ 3 * bracket W ^ N * √(c⁻¹ ^ 3 * mu W)) ^ 2 :=
        by
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hrpow : (bracket X ^ (-B.r)) ^ 2 = bracket X ^ (-2 * B.r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; congr 1; push_cast; ring
    have he : c ^ 3 * (C * bracket X ^ (-B.r) * c ^ 3 * bracket W ^ N * √(c⁻¹ ^ 3 * mu W)) ^ 2 =
        C ^ 2 * c ^ 6 * bracket X ^ (-2 * B.r) * (bracket W ^ (2 * N) * mu W) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow]
      field_simp
      ring
    have hc6 : c ^ 6 ≤ K ^ 6 := pow_le_pow_left₀ hc.le hcK 6
    have hJ : 0 ≤ bracket X ^ (-2 * B.r) := Real.rpow_nonneg hj.le _
    have hw : 0 ≤ bracket W ^ (2 * N) * mu W := mul_nonneg (pow_nonneg (bracket_pos W).le _) hmu
    calc c ^ 3 * D ^ 2
        ≤ c ^ 3 * (C * bracket X ^ (-B.r) * c ^ 3 * bracket W ^ N * √(c⁻¹ ^ 3 * mu W)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C ^ 2 * c ^ 6 * bracket X ^ (-2 * B.r) * (bracket W ^ (2 * N) * mu W) := he
      _ ≤ C ^ 2 * K ^ 6 * bracket X ^ (-2 * B.r) * (bracket W ^ (2 * N) * mu W) := by gcongr
      _ = A * bracket X ^ (-2 * B.r) * (bracket W ^ (2 * N) * mu W) := rfl
  calc ENNReal.ofReal (bracket X ^ η) *
        ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s a b (B'.errorForcing s) X V ^ 2)
      ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (A * bracket X ^ (-2 * B.r)) * I) := by
        gcongr
    _ = ENNReal.ofReal A * I * ENNReal.ofReal (bracket X ^ (η - 2 * B.r)) := by
        rw [ENNReal.ofReal_mul hA, show η - 2 * B.r = η + -2 * B.r by ring,
          Real.rpow_add hj, ENNReal.ofReal_mul (Real.rpow_nonneg hj.le _)]
        ring

namespace CrossAux

/-- **The two pieces of the macro forcing** (the data of the proof of
`YkInner_macroForcing_split`): `P_m[V·∇_X F_M]` and `P_m[(2d_M + d̃_M)F_M]` are smooth with
finite `Y_η` norms of all `D_{a,b}`, and `P_m[(V·∇_X + 2d_M + d̃_M)F_M]` is their sum. -/
theorem macroForcing_pieces_bs (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) :
    Sm (B'.projMicro s (freeTransport (B'.FM s W))) ∧
    Sm (B'.projMicro s fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) ∧
    (∀ a b : MI, YNormSq η (B'.Dab Wt s a b (B'.projMicro s (freeTransport (B'.FM s W)))) < ⊤) ∧
    (∀ a b : MI, YNormSq η (B'.Dab Wt s a b (B'.projMicro s fun X V =>
      (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V)) < ⊤) ∧
    B'.macroForcing s (B'.FM s W) = fun X V =>
      B'.projMicro s (freeTransport (B'.FM s W)) X V +
        B'.projMicro s (fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V := by
  have hB' : B'.Sibling B' := ⟨rfl, rfl⟩
  choose m K0 hK0 hGs hm using gsym_Gf B' Wt
  set w : Option (Fin 3) × Fin 5 → Vel 3 → ℝ := fun t => dXL t.1.toList (FMAux.wc W t.2)
  have hw : ∀ t, ContDiff ℝ ∞ (w t) := fun t => contDiff_dXL (FMAux.contDiff_wc hW.1 _) _
  set G : Option (Fin 3) × Fin 5 → PhaseFn := fun t => Gf t (B', s)
  have hGL : ∀ t l X, Integrable fun V => G t X V * B'.basis l s X V := fun t l X =>
    (ldx_gsym_basis B' Wt (hGs t) (hK0 t) (hm t) hB' hs l).integrable X
  set H : Option (Fin 3) × Fin 5 → PhaseFn := fun t => B'.projMicro s (G t)
  have hH : ∀ t, GaussB Wt B' s (H t) := fun t =>
    gaussB_projMicro B' Wt (hGs t) (hK0 t) (hm t) hB' hs
  -- the transport piece
  have hA : B'.projMicro s (freeTransport (B'.FM s W)) =
      fun X V => ∑ t, mulX (w t) (H t) X V := by
    funext X V
    have e : freeTransport (B'.FM s W) = fun X V => ∑ t, w t X * G t X V :=
      funext fun X => funext fun V => ft_FM_eq B' s hW.1 X V
    rw [e]
    exact projMicro_sum_mulX B' s w G hGL X V
  -- the `d_M` piece
  set Ψ : Fin 5 → PhaseFn := fun i => B'.ddMicro s i
  have hΨ : ∀ i, GaussB Wt B' s (Ψ i) := by
    intro i
    refine ⟨B'.sm_ddMicro s i, fun a b => ?_⟩
    obtain ⟨K, hK⟩ := B'.deriv_ddMicro_le Wt i a b
    obtain ⟨c, Kc, hc, hKc, hb⟩ := SpAux.Cs_bounds B'
    refine ⟨|K| * Kc, b.abs + 2 * a.abs + 5, fun X V => (hK B' hB' s hs X V).trans ?_⟩
    have hCs := (hb B' hB' s X).2 hs
    have hJ := one_le_bracket X
    have hC := B'.Cs_pos s X
    have hq : B'.Cs s X * (bracket X)⁻¹ ≤ Kc :=
      (mul_le_of_le_one_right hC.le (inv_le_one_of_one_le₀ hJ)).trans hCs
    have := bracket_pos (B'.Vring s X V)
    have hM := Real.sqrt_nonneg (B'.M1 s X V)
    calc K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs + 5) *
          √(B'.M1 s X V)
        ≤ |K| * Kc * bracket (B'.Vring s X V) ^ (b.abs + 2 * a.abs + 5) * √(B'.M1 s X V) := by
          gcongr
          · exact le_abs_self _
    _ = _ := rfl
  have hD : (B'.projMicro s fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) =
      fun X V => ∑ i, mulX (FMAux.wc W i) (Ψ i) X V := by
    funext X V
    rw [B'.projMicro_dd_FM_eq s W X V]
    rfl
  -- `P_m` is additive here
  have hmf : B'.macroForcing s (B'.FM s W) = fun X V =>
      B'.projMicro s (freeTransport (B'.FM s W)) X V +
        B'.projMicro s (fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V := by
    funext X V
    have iA : ∀ l, Integrable fun V => freeTransport (B'.FM s W) X V * B'.basis l s X V := by
      intro l
      refine (integrable_finsetSum Finset.univ fun t _ => (hGL t l X).const_mul (w t X)).congr
        (Filter.Eventually.of_forall fun V => ?_)
      simp only [ft_FM_eq B' s hW.1 X V, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by simp only [w, G]; ring
    have iD : ∀ l, Integrable fun V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V *
        B'.basis l s X V := by
      intro l
      refine (integrable_finsetSum Finset.univ fun i _ =>
        (B'.integrable_dd_basis_ml s X i l).const_mul (FMAux.wc W i X)).congr
        (Filter.Eventually.of_forall fun V => ?_)
      simp only [B'.FM_eq_sum s W X V, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [FMAux.wc]; ring
    have hp : ∀ l, pairV (fun V => freeTransport (B'.FM s W) X V +
        (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) (B'.basis l s X) =
        pairV (freeTransport (B'.FM s W) X) (B'.basis l s X) +
          pairV (fun V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V)
            (B'.basis l s X) := by
      intro l
      unfold pairV
      rw [← integral_add (iA l) (iD l)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun V => by simp only; ring)
    simp only [macroForcing, projMicro, projMacro, hp]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hSA : Sm (fun X V => ∑ t, mulX (w t) (H t) X V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ t, mulX (w t) (H t) q.1 q.2) :=
      ContDiff.sum fun t _ => ((hH t).1.mulX (hw t))
    exact this
  have hSD : Sm (fun X V => ∑ i, mulX (FMAux.wc W i) (Ψ i) X V) := by
    have : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ∑ i, mulX (FMAux.wc W i) (Ψ i) q.1 q.2) :=
      ContDiff.sum fun i _ => ((hΨ i).1.mulX (FMAux.contDiff_wc hW.1 i))
    exact this
  refine ⟨hA ▸ hSA, hD ▸ hSD, fun a b => ?_, fun a b => ?_, hmf⟩
  · rw [hA]
    exact yfin_of_sum Wt B' s w H hw hH a b fun t =>
      lintegral_En_lt_top Wt (scalarReg_wc hW t.2) _ _
  · rw [hD]
    exact yfin_of_sum Wt B' s (fun i => FMAux.wc W i) Ψ (fun i => FMAux.contDiff_wc hW.1 i) hΨ
      a b fun i => by
        have := lintegral_En_lt_top Wt (scalarReg_wc hW i) a.abs []
        simpa [dXL] using this

end CrossAux

/-! ### Linearity of the `Y^k_η` pairing in the first argument -/

/-- `‖a + b‖²_{Y_η} ≤ 2‖a‖²_{Y_η} + 2‖b‖²_{Y_η}` for continuous `a`. -/
theorem YNormSq_add_le_bs (η : ℝ) {a b : PhaseFn}
    (ha : Continuous fun p : Vel 3 × Vel 3 => a p.1 p.2) :
    YNormSq η (fun X V => a X V + b X V) ≤ 2 * YNormSq η a + 2 * YNormSq η b := by
  have hmV : ∀ {h : PhaseFn}, Continuous (fun p : Vel 3 × Vel 3 => h p.1 p.2) → ∀ X,
      Measurable fun V => ENNReal.ofReal (h X V ^ 2) := fun hh X =>
    ((hh.comp (Continuous.prodMk_right X)).pow 2).measurable.ennreal_ofReal
  have hmeas : ∀ {h : PhaseFn}, Continuous (fun p : Vel 3 × Vel 3 => h p.1 p.2) →
      Measurable fun X => ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (h X V ^ 2) := by
    intro h hh
    refine (contDiff_bracket_rpow η).continuous.measurable.ennreal_ofReal.mul ?_
    exact ((hh.pow 2).measurable.ennreal_ofReal).lintegral_prod_right'
  unfold YNormSq
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal ((a X V + b X V) ^ 2)
      ≤ ∫⁻ X, (2 * (ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (a X V ^ 2)) +
          2 * (ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal (b X V ^ 2))) := by
        refine lintegral_mono fun X => ?_
        have hV : ∫⁻ V, ENNReal.ofReal ((a X V + b X V) ^ 2) ≤
            2 * (∫⁻ V, ENNReal.ofReal (a X V ^ 2)) + 2 * ∫⁻ V, ENNReal.ofReal (b X V ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            ← lintegral_add_left ((hmV ha X).const_mul _)]
          refine lintegral_mono fun V => ?_
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a X V - b X V)])
        calc _ ≤ ENNReal.ofReal (bracket X ^ η) * (2 * (∫⁻ V, ENNReal.ofReal (a X V ^ 2)) +
              2 * ∫⁻ V, ENNReal.ofReal (b X V ^ 2)) := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_add_left ((hmeas ha).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]

/-- **The summands for which `⟨·, g⟩_{Y^k_η}` is linear**: smooth, with finite `Y_η` norms of all
weighted derivatives `D_{a,b}` (at `B'`, `s`). -/
def YLin (B' : Background) (Wt : SpatialWeight) (s η : ℝ) (f : PhaseFn) : Prop :=
  Sm f ∧ ∀ a b : MI, YNormSq η (B'.Dab Wt s a b f) < ⊤

/-- The linear weighted phase class is closed under constant scalar multiplication. -/
theorem YLin.const_mul {B' : Background} {Wt : SpatialWeight} {s η : ℝ} {f : PhaseFn}
    (hf : YLin B' Wt s η f) (c : ℝ) : YLin B' Wt s η (fun X V => c * f X V) := by
  refine ⟨hf.1.smul c, fun a b => ?_⟩
  have e : B'.Dab Wt s a b (fun X V => c * f X V) = fun X V => c * B'.Dab Wt s a b f X V :=
    funext fun X => funext fun V => B'.Dab_const_mul_ml Wt s hf.1 c a b X V
  rw [e, PairSplit.YNormSq_const_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf.2 a b)

/-- The linear weighted phase class is closed under addition. -/
theorem YLin.add {B' : Background} {Wt : SpatialWeight} {s η : ℝ} {f h : PhaseFn}
    (hf : YLin B' Wt s η f) (hh : YLin B' Wt s η h) :
    YLin B' Wt s η (fun X V => f X V + h X V) := by
  refine ⟨hf.1.add hh.1, fun a b => ?_⟩
  have e : B'.Dab Wt s a b (fun X V => f X V + h X V) =
      fun X V => B'.Dab Wt s a b f X V + B'.Dab Wt s a b h X V :=
    funext fun X => funext fun V => B'.Dab_add_ml Wt s hf.1 hh.1 a b X V
  rw [e]
  refine lt_of_le_of_lt (YNormSq_add_le_bs η (SpAux.continuous_Dab B' Wt s a b hf.1)) ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (hf.2 a b),
    ENNReal.mul_lt_top (by simp) (hh.2 a b)⟩

/-- `⟨cf, g⟩_{Y^k_η} = c⟨f, g⟩_{Y^k_η}` for smooth `f`. -/
theorem YkInner_const_mul_bs (B' : Background) (Wt : SpatialWeight) (s ν : ℝ) (k : ℕ) (η : ℝ)
    {f : PhaseFn} (hf : Sm f) (c : ℝ) (g : PhaseFn) :
    B'.YkInner Wt s ν k η (fun X V => c * f X V) g = c * B'.YkInner Wt s ν k η f g := by
  unfold YkInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : ∀ X, ∫ V, B'.Dab Wt s p.1 p.2 (fun X V => c * f X V) X V * B'.Dab Wt s p.1 p.2 g X V =
      c * ∫ V, B'.Dab Wt s p.1 p.2 f X V * B'.Dab Wt s p.1 p.2 g X V := fun X => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only [B'.Dab_const_mul_ml Wt s hf c]
    ring
  simp_rw [e]
  rw [show (fun X => bracket X ^ η * (c * ∫ V, B'.Dab Wt s p.1 p.2 f X V *
      B'.Dab Wt s p.1 p.2 g X V)) = fun X => c * (bracket X ^ η *
      ∫ V, B'.Dab Wt s p.1 p.2 f X V * B'.Dab Wt s p.1 p.2 g X V) from
      funext fun X => by ring, integral_const_mul]
  ring

/-- `⟨f + h, g⟩_{Y^k_η} = ⟨f, g⟩ + ⟨h, g⟩` on `YLin` summands (`CrossAux.YkInner_add`). -/
theorem YkInner_add_bs (B' : Background) (Wt : SpatialWeight) {s : ℝ} (hs : 0 ≤ s) (ν : ℝ)
    (k : ℕ) {η : ℝ} {f h g : PhaseFn} (hf : YLin B' Wt s η f) (hh : YLin B' Wt s η h)
    (hg : IsPhaseRegular η g) :
    B'.YkInner Wt s ν k η (fun X V => f X V + h X V) g =
      B'.YkInner Wt s ν k η f g + B'.YkInner Wt s ν k η h g :=
  CrossAux.YkInner_add Wt B' s ν k hf.1 hh.1 hg hs (fun p _ => hf.2 p.1 p.2)
    (fun p _ => hh.2 p.1 p.2)

end Background

end KineticTheory.Implosion

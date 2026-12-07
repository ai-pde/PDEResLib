import PDEResearchLib.KineticTheory.Implosion.CrossTerms.MicroForcing
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Split
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.TopIBPCalc

/-!
# Top-order cross terms: measure-theoretic glue

Part of the proof of `CrossAux.top_cross_ibp` (`CrossTerms/Main.lean`):

* `TopIBP.LDX.mulX'`, `TopIBP.LDX.add`: locally dominated phase functions (differentiation
  under the velocity integral) are stable under multiplication by smooth functions of `X` and sums;
* `TopIBP.integrable_of_bd`: integrability from a bound `⟨X⟩^η P^{1/2} Q^{1/2}`;
* `TopIBP.Jl`, `TopIBP.abs_int_le_Jl`: the error functional
  `J = ∫ ⟨X⟩^η E_m(c(W))^{1/2} ‖D^{≤m}g‖_Λ` and `|∫ F| ≤ C J` from a pointwise bound;
* `TopIBP.wreg_wc`, `TopIBP.wreg_mf`: the coefficients of `W` and of the micro forcing are
  weighted square integrable with all derivatives.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace TopIBP

open PhaseCalc CrossAux

/-- The unit vector in the indicated coordinate direction. -/
local notation "ê" i => (EuclideanSpace.single i (1 : ℝ) : Vel 3)

/-! ### Locally dominated phase functions -/

/-- Multiplication by a spatial coefficient with the stated derivative bounds preserves the
locally dominated phase estimates. -/
theorem ldx_mulX_bound : ∀ (l : List (Fin 3)) {w : Vel 3 → ℝ}, ContDiff ℝ ∞ w →
    ∀ {h : PhaseFn}, FMAux.LDX h → ∀ X₀ : Vel 3, ∃ C, ∀ Y ∈ Metric.ball X₀ 1, ∀ W,
      bracket W ^ 4 * |ddL (l.map eX) (mulX w h) Y W| ≤ C := by
  intro l
  induction l with
  | nil =>
    intro w hw h hh X₀
    obtain ⟨Ch, hCh⟩ := hh.2 [] X₀
    obtain ⟨Mw, hMw⟩ := (isCompact_closedBall X₀ 1).exists_bound_of_continuousOn
      hw.continuous.continuousOn
    refine ⟨|Mw| * Ch, fun Y hY W => ?_⟩
    have h1 := hCh Y hY W
    have h2 : |w Y| ≤ |Mw| := ((hMw Y (Metric.ball_subset_closedBall hY)).trans
      (le_abs_self _))
    simp only [List.map_nil] at h1 ⊢
    show bracket W ^ 4 * |w Y * h Y W| ≤ _
    rw [abs_mul]
    have hJ : 0 ≤ bracket W ^ 4 := by have := bracket_pos W; positivity
    calc bracket W ^ 4 * (|w Y| * |h Y W|) = |w Y| * (bracket W ^ 4 * |ddL [] h Y W|) := by
          simp only [ddL, List.foldr_nil]; ring
      _ ≤ |Mw| * Ch := mul_le_mul h2 h1 (by positivity) (abs_nonneg _)
  | cons i l ih =>
    intro w hw h hh X₀
    have hS : Sm (mulX w h) := hh.1.mulX hw
    have hd1 : ContDiff ℝ ∞ (dX (eX (dv := 3) i).1 w) := contDiff_dX hw _
    obtain ⟨C1, hC1⟩ := ih hd1 hh X₀
    obtain ⟨C2, hC2⟩ := ih hw (hh.dd i) X₀
    refine ⟨C1 + C2, fun Y hY W => ?_⟩
    have e : ddL ((i :: l).map eX) (mulX w h) =
        ddL (l.map eX) (mulX (dX (eX (dv := 3) i).1 w) h) +
          ddL (l.map eX) (mulX w (dd (eX i) h)) := by
      rw [ddL_perm hS (show ((i :: l).map eX).Perm (l.map eX ++ [eX i]) by
        simpa using (List.perm_append_singleton (eX (dv := 3) i) (l.map eX)).symm),
        ddL_append]
      show ddL (l.map eX) (dd (eX i) (mulX w h)) = _
      rw [dd_mulX hw hh.1, ddL_add (hh.1.mulX hd1) ((hh.1.deriv _).mulX hw)]
    rw [e, Pi.add_apply, Pi.add_apply]
    have hJ : 0 ≤ bracket W ^ 4 := by have := bracket_pos W; positivity
    calc bracket W ^ 4 * |ddL (l.map eX) (mulX (dX (eX (dv := 3) i).1 w) h) Y W +
          ddL (l.map eX) (mulX w (dd (eX i) h)) Y W|
        ≤ bracket W ^ 4 * |ddL (l.map eX) (mulX (dX (eX (dv := 3) i).1 w) h) Y W| +
          bracket W ^ 4 * |ddL (l.map eX) (mulX w (dd (eX i) h)) Y W| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hJ
      _ ≤ C1 + C2 := add_le_add (hC1 Y hY W) (hC2 Y hY W)

/-- Assume `w` is smooth and `h` is smooth with spatial derivatives locally dominated by an
integrable velocity weight. Then `fun X V => w X * h X V` is smooth with spatial derivatives
locally dominated by an integrable velocity weight. -/
theorem LDX.mulX' {w : Vel 3 → ℝ} (hw : ContDiff ℝ ∞ w) {h : PhaseFn} (hh : FMAux.LDX h) :
    FMAux.LDX (fun X V => w X * h X V) :=
  ⟨hh.1.mulX hw, fun l X₀ => ldx_mulX_bound l hw hh X₀⟩

/-- Assume `f` is smooth with spatial derivatives locally dominated by an integrable velocity
weight and `g` is smooth with spatial derivatives locally dominated by an integrable velocity
weight. Then `fun X V => f X V + g X V` is smooth with spatial derivatives locally dominated by an
integrable velocity weight. -/
theorem LDX.add {f g : PhaseFn} (hf : FMAux.LDX f) (hg : FMAux.LDX g) :
    FMAux.LDX (fun X V => f X V + g X V) := by
  refine ⟨hf.1.add hg.1, fun l X₀ => ?_⟩
  obtain ⟨C1, hC1⟩ := hf.2 l X₀
  obtain ⟨C2, hC2⟩ := hg.2 l X₀
  refine ⟨C1 + C2, fun Y hY W => ?_⟩
  show bracket W ^ 4 * |ddL (l.map eX) (f + g) Y W| ≤ _
  rw [ddL_add hf.1 hg.1, Pi.add_apply, Pi.add_apply]
  have hJ : 0 ≤ bracket W ^ 4 := by have := bracket_pos W; positivity
  calc bracket W ^ 4 * |ddL (l.map eX) f Y W + ddL (l.map eX) g Y W|
      ≤ bracket W ^ 4 * |ddL (l.map eX) f Y W| + bracket W ^ 4 * |ddL (l.map eX) g Y W| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hJ
    _ ≤ C1 + C2 := add_le_add (hC1 Y hY W) (hC2 Y hY W)

/-- If `∀ i, FMAux.LDX (F i)`, then `(fun X V => ∑ i, F i X V)` is smooth with spatial derivatives
locally dominated by an integrable velocity weight. -/
theorem LDX.sum5 {F : Fin 5 → PhaseFn} (hF : ∀ i, FMAux.LDX (F i)) :
    FMAux.LDX (fun X V => ∑ i, F i X V) := by
  have h := LDX.add (LDX.add (LDX.add (LDX.add (hF 0) (hF 1)) (hF 2)) (hF 3)) (hF 4)
  have e : (fun X V => ∑ i, F i X V) =
      fun X V => F 0 X V + F 1 X V + F 2 X V + F 3 X V + F 4 X V := by
    funext X V; rw [Fin.sum_univ_five]
  rw [e]; exact h

/-- `Σⱼ ∂_{Xⱼ}(Vⱼ f G) = (V·∇_X f) G + f (V·∇_X G)`. -/
theorem sum_pdX_H {f G : PhaseFn} (hf : Sm f) (hG : Sm G) (X V : Vel 3) :
    ∑ j : Fin 3, pdX j (fun Y W => W j * (f Y W * G Y W)) X V =
      freeTransport f X V * G X V + f X V * freeTransport G X V := by
  have hfW : DifferentiableAt ℝ (fun Y => f Y V) X :=
    ((FMAux.contDiff_sliceX hf V).differentiable (by simp)) X
  have hGW : DifferentiableAt ℝ (fun Y => G Y V) X :=
    ((FMAux.contDiff_sliceX hG V).differentiable (by simp)) X
  have hfg : DifferentiableAt ℝ (fun Y => f Y V * G Y V) X := hfW.mul hGW
  have e : ∀ j : Fin 3, pdX j (fun Y W => W j * (f Y W * G Y W)) X V =
      V j * fderiv ℝ (fun Y => f Y V * G Y V) X (ê j) := by
    intro j
    show fderiv ℝ (fun Y => V j * (f Y V * G Y V)) X (ê j) = _
    rw [fderiv_const_mul hfg]; rfl
  simp_rw [e]
  have h2 : ∑ j : Fin 3, V j * fderiv ℝ (fun Y => f Y V * G Y V) X (ê j) =
      fderiv ℝ (fun Y => f Y V * G Y V) X V := by
    have h := congrArg (fderiv ℝ (fun Y => f Y V * G Y V) X) (Background.vec_eq_sum V)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h.symm
  rw [h2, fderiv_fun_mul hfW hGW]
  simp only [add_apply, smul_apply, smul_eq_mul,
    freeTransport]
  ring

/-! ### Integrability and the error functional -/

/-- **Integrability from a product bound** `|F| ≤ C ⟨X⟩^η P^{1/2} Q^{1/2}`. -/
theorem integrable_of_bd {η : ℝ} {F : Vel 3 → ℝ} (hF : AEStronglyMeasurable F)
    {P : Vel 3 → ℝ} (hP : Measurable P) (hP0 : ∀ X, 0 ≤ P X)
    (hPf : ∫⁻ X, ENNReal.ofReal (bracket X ^ η * P X) < ⊤)
    {Qe : Vel 3 → ℝ≥0∞} (hQf : ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * Qe X < ⊤) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ X, |F X| ≤ C * (bracket X ^ η * (√(P X) * √((Qe X).toReal)))) :
    Integrable F := by
  refine ⟨hF, ?_⟩
  have hpt : ∀ X, ‖F X‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (bracket X ^ η * P X) + ENNReal.ofReal (bracket X ^ η) * Qe X) := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    have hq := ENNReal.toReal_nonneg (a := Qe X)
    have hs : √(P X) * √((Qe X).toReal) ≤ P X + (Qe X).toReal := by
      have := Real.sq_sqrt (hP0 X); have := Real.sq_sqrt hq
      nlinarith [sq_nonneg (√(P X) - √((Qe X).toReal)), Real.sqrt_nonneg (P X),
        Real.sqrt_nonneg ((Qe X).toReal)]
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |F X| ≤ ENNReal.ofReal (C * (bracket X ^ η * P X + bracket X ^ η *
          (Qe X).toReal)) := by
          refine ENNReal.ofReal_le_ofReal ((h X).trans ?_)
          rw [← mul_add]; gcongr
      _ = ENNReal.ofReal C * (ENNReal.ofReal (bracket X ^ η * P X) +
          ENNReal.ofReal (bracket X ^ η * (Qe X).toReal)) := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg hJ (hP0 X))
            (mul_nonneg hJ hq)]
      _ ≤ _ := by
          gcongr
          rw [ENNReal.ofReal_mul hJ]
          gcongr
          exact ENNReal.ofReal_toReal_le
  refine (lintegral_mono hpt).trans_lt ?_
  have hm : Measurable fun X => ENNReal.ofReal (bracket X ^ η * P X) :=
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.measurable.mul hP)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hPf, hQf⟩)

/-- `PW = Σᵢ E_m(cᵢ(W))`. -/
def PW (m : ℕ) (W : MacroField) (X : Vel 3) : ℝ := ∑ i, FMAux.En Wt m (FMAux.wc W i) X

/-- `PW Wt m W X` is nonnegative. -/
theorem PW_nonneg (m : ℕ) (W : MacroField) (X : Vel 3) : 0 ≤ PW Wt m W X :=
  Finset.sum_nonneg fun _ _ => FMAux.En_nonneg _ _ _ _

/-- If `W` is smooth, then `PW Wt m W` is continuous. -/
theorem continuous_PW (m : ℕ) {W : MacroField} (hW : ContDiff ℝ ∞ W) :
    Continuous (PW Wt m W) :=
  continuous_finsetSum _ fun i _ => FMAux.continuous_En Wt m (FMAux.contDiff_wc hW i)

/-- If `g` is jointly smooth, then `B'.DleLamSq Q Wt s m g` is measurable. -/
theorem measurable_DleLamSq (B' : Background) (s : ℝ) (m : ℕ) {g : PhaseFn} (hg : Sm g) :
    Measurable (B'.DleLamSq Q Wt s m g) := by
  unfold DleLamSq
  refine Finset.measurable_sum _ fun p _ => Measurable.ennreal_toReal ?_
  have hc : Continuous fun q : Vel 3 × Vel 3 =>
      B'.Lam Q s q.1 q.2 * B'.Dab Wt s p.1 p.2 g q.1 q.2 ^ 2 :=
    (B'.continuous_Lam_ml Q s).mul ((SpAux.continuous_Dab B' Wt s p.1 p.2 hg).pow 2)
  exact (ENNReal.measurable_ofReal.comp hc.measurable).lintegral_prod_right'

/-- The error functional `J = ∫ ⟨X⟩^η PW^{1/2} ‖D^{≤m}g‖_Λ`. -/
def Jl (B' : Background) (s η : ℝ) (m : ℕ) (W : MacroField) (g : PhaseFn) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (bracket X ^ η * (√(PW Wt m W X) * √(B'.DleLamSq Q Wt s m g X)))

/-- If `W` is a regular macro field at weight exponent `η`, then `∫⁻ X, ENNReal.ofReal (bracket X
^ η * PW Wt m W X)` is finite. -/
theorem lint_PW_lt_top {η : ℝ} (m : ℕ) {W : MacroField} (hW : IsMacroRegular η W) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * PW Wt m W X) < ⊤ := by
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * PW Wt m W X) =
      ∑ i, ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m (FMAux.wc W i) X) := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    rw [PW, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg hJ (FMAux.En_nonneg _ _ _ _)]
  simp_rw [hpt]
  have hm : ∀ i, Measurable fun X => ENNReal.ofReal (bracket X ^ η * FMAux.En Wt m
      (FMAux.wc W i) X) := fun i => ENNReal.measurable_ofReal.comp
    ((contDiff_bracket_rpow η).continuous.mul (FMAux.continuous_En Wt m
      (FMAux.contDiff_wc hW.1 i))).measurable
  rw [lintegral_finsetSum _ fun i _ => hm i]
  exact ENNReal.sum_lt_top.2 fun i _ => by
    have := lintegral_En_lt_top Wt (scalarReg_wc hW i) m []
    simpa [dXL] using this

/-- If `0 ≤ s` and `g` belongs to the phase regularity class of spatial weight exponent `η`, then
`∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X)` is finite. -/
theorem lint_Lam_lt_top (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (m : ℕ) {g : PhaseFn}
    (hg : IsPhaseRegular η g) :
    ∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X) < ⊤ := by
  obtain ⟨Cl, hCl0, hCl⟩ := CrossAux.lintegral_DleLamSq_le Q Wt
  refine (hCl B' s hs one_pos le_rfl m η g hg).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ?_)
  exact ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs)

/-- If `W` is smooth and `g` is jointly smooth, then `Jl Q Wt B' s η m W g` is bounded above by
`(∫⁻ X, ENNReal.ofReal (bracket X ^ η * PW Wt m W X)) ^ (1 / 2 : ℝ) * (∫⁻ X, ENNReal.ofReal
(bracket X ^ η * B'.DleLamSq Q Wt s m g X)) ^ (1 / 2 : ℝ)`. -/
theorem Jl_le (B' : Background) (s η : ℝ) (m : ℕ) {W : MacroField} (hW : ContDiff ℝ ∞ W)
    {g : PhaseFn} (hg : Sm g) :
    Jl Q Wt B' s η m W g ≤ (∫⁻ X, ENNReal.ofReal (bracket X ^ η * PW Wt m W X)) ^ (1 / 2 : ℝ) *
      (∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X)) ^ (1 / 2 : ℝ) := by
  unfold Jl
  have hm1 : Measurable fun X => ENNReal.ofReal (bracket X ^ η * PW Wt m W X) :=
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.measurable.mul
      (continuous_PW Wt m hW).measurable)
  have hm2 : Measurable fun X => ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X) :=
    ENNReal.measurable_ofReal.comp ((contDiff_bracket_rpow η).continuous.measurable.mul
      (measurable_DleLamSq Q Wt B' s m hg))
  refine le_trans (lintegral_mono fun X => ?_) (ENNReal.lintegral_mul_norm_pow_le
    hm1.aemeasurable hm2.aemeasurable (by norm_num) (by norm_num) (by norm_num))
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  have h1 := PW_nonneg Wt m W X
  have h2 := CrossAux.DleLamSq_nonneg Q Wt B' s m g X
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hJ h1) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hJ h2) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hJ h1) _), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hJ, Real.sqrt_mul hJ]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := Real.mul_self_sqrt hJ
  calc bracket X ^ η * (√(PW Wt m W X) * √(B'.DleLamSq Q Wt s m g X))
      = (√(bracket X ^ η) * √(bracket X ^ η)) * (√(PW Wt m W X) * √(B'.DleLamSq Q Wt s m g X)) := by
        rw [this]
    _ = _ := by ring

/-- Assume `0 ≤ s`, `W` is a regular macro field at weight exponent `η`, and `g` belongs to the
phase regularity class of spatial weight exponent `η`. Then `Jl Q Wt B' s η m W g` is finite. -/
theorem Jl_lt_top (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (m : ℕ) {W : MacroField}
    (hW : IsMacroRegular η W) {g : PhaseFn} (hg : IsPhaseRegular η g) :
    Jl Q Wt B' s η m W g < ⊤ :=
  (Jl_le Q Wt B' s η m hW.1 hg.1).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lint_PW_lt_top Wt m hW).ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lint_Lam_lt_top Q Wt B' hs m hg).ne))

/-- `|∫ F| ≤ C J` from a pointwise bound (no integrability of `F` needed). -/
theorem abs_int_le_Jl (B' : Background) {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (m : ℕ) {W : MacroField}
    (hW : IsMacroRegular η W) {g : PhaseFn} (hg : IsPhaseRegular η g) {F : Vel 3 → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ X, |F X| ≤ C * (bracket X ^ η * (√(PW Wt m W X) *
      √(B'.DleLamSq Q Wt s m g X)))) :
    |∫ X, F X| ≤ C * (Jl Q Wt B' s η m W g).toReal := by
  have hfin := Jl_lt_top Q Wt B' hs m hW hg
  have h1 : ENNReal.ofReal |∫ X, F X| ≤ ENNReal.ofReal C * Jl Q Wt B' s η m W g := by
    calc ENNReal.ofReal |∫ X, F X| = ‖∫ X, F X‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ X, ‖F X‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ X, ENNReal.ofReal C * ENNReal.ofReal (bracket X ^ η * (√(PW Wt m W X) *
          √(B'.DleLamSq Q Wt s m g X))) := by
          refine lintegral_mono fun X => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (h X)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg)] at h1
  exact h1

/-! ### Weighted regularity of the coefficients -/

/-- The components of a regular macro field have weighted square-integrable derivatives. -/
theorem wreg_wc {η : ℝ} {W : MacroField} (hW : IsMacroRegular η W) (i : Fin 5) :
    WReg Wt η (FMAux.wc W i) :=
  ⟨FMAux.contDiff_wc hW.1 i, fun l => lintegral_dXL_sq_lt_top Wt (scalarReg_wc hW i) l le_rfl⟩

include Q in
/-- The components of the microscopic forcing satisfy the weighted derivative bounds under the
phase regularity assumptions. -/
theorem wreg_mf (hQ : TransportAdmissible Q B.r) {B' : Background} (hB' : B.Sibling B')
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 5) :
    WReg Wt η (FMAux.wc (B'.microForcing s g) i) := by
  have hmf := CrossAux.contDiff_microForcing B Wt hB' hs hg
  refine ⟨FMAux.contDiff_wc hmf i, fun l => ?_⟩
  obtain ⟨C, hC0, hC⟩ := CrossAux.wc_deriv_le B Q Wt hQ l.length
  have hfin := lint_Lam_lt_top Q Wt B' hs (l.length + 1) hg
  refine lt_of_le_of_lt (lintegral_mono fun X => ?_) (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin :
      ∫⁻ X, ENNReal.ofReal (C ^ 2) *
        ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s (l.length + 1) g X) < ⊤)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hC B' hB' s hs η g hg i X l.get
  rw [List.ofFn_get] at h
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  have hD := CrossAux.DleLamSq_nonneg Q Wt B' s (l.length + 1) g X
  have h2 : (Wt.φ X ^ l.length * dXL l (FMAux.wc (B'.microForcing s g) i) X) ^ 2 ≤
      C ^ 2 * B'.DleLamSq Q Wt s (l.length + 1) g X := by
    rw [← sq_abs]
    calc |Wt.φ X ^ l.length * dXL l (FMAux.wc (B'.microForcing s g) i) X| ^ 2
        ≤ (C * √(B'.DleLamSq Q Wt s (l.length + 1) g X)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hD]
  calc bracket X ^ η * (Wt.φ X ^ l.length * dXL l (FMAux.wc (B'.microForcing s g) i) X) ^ 2
      ≤ bracket X ^ η * (C ^ 2 * B'.DleLamSq Q Wt s (l.length + 1) g X) :=
        mul_le_mul_of_nonneg_left h2 hJ
    _ = _ := by ring

end TopIBP

end Background

end KineticTheory.Implosion

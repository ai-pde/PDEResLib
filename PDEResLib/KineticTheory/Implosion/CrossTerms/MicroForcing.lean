import PDEResLib.KineticTheory.Implosion.CrossTerms.Moments
import PDEResLib.KineticTheory.Implosion.CrossTerms.FMBounds

/-!
# Cross terms: the macro forcing by the micro part loses one derivative (BCGJVY (7.1c))

Part of `KineticTheory/Implosion/CrossTerms.lean`. Cauchy–Schwarz for the `X^k_η` pairing, and
`CrossAux.XnSq_microForcing_le`: `‖(−I₁, −I₂, I₂)(g)‖²_{X^k_η} ≲ ‖g‖²_{Y^{k+1}_{Λ,η}}`. The moments
are combinations of `μᵢ(g)` (`momentI1_eq`, `momentI2_eq`), whose weighted derivatives of order `m`
are `≲ (Σ_{|a| ≤ m+1} ∫ Λ (D_a g)²)^{1/2}` (`mu_deriv_le`, from `mu_core` and `main_le`).
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open PDEResLib (bracket bracket_pos contDiff_bracket_rpow measurable_ofReal_bracket)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

namespace CrossAux

/-! ### Cauchy–Schwarz for the `X^k_η` pairing -/

/-- Cauchy–Schwarz for the `X^k_η` pairing: the weighted sum of the two pairings is bounded by
the product of the square roots of the corresponding weighted squares. -/
theorem abs_add_le_sqrt_mul_sqrt {c₁ c₂ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (u v u' v' : Vel 3)
    (p q b d p' q' b' d' : ℝ) :
    |c₁ * (⟪u, v⟫ + p * q + 3 / 2 * (b * d)) + c₂ * (⟪u', v'⟫ + p' * q' + 3 / 2 * (b' * d'))| ≤
      √(c₁ * (⟪u, u⟫ + p * p + 3 / 2 * (b * b)) + c₂ * (⟪u', u'⟫ + p' * p' + 3 / 2 * (b' * b'))) *
      √(c₁ * (⟪v, v⟫ + q * q + 3 / 2 * (d * d)) +
        c₂ * (⟪v', v'⟫ + q' * q' + 3 / 2 * (d' * d'))) := by
  have k : ∀ (u v : Vel 3) (p q b d : ℝ), |⟪u, v⟫ + p * q + 3 / 2 * (b * d)| ≤
      ‖u‖ * ‖v‖ + |p| * |q| + 3 / 2 * (|b| * |d|) := by
    intro u v p q b d
    have hi := abs_le.1 (abs_real_inner_le_norm u v)
    have hpq := abs_le.1 (le_of_eq (abs_mul p q))
    have hbd := abs_le.1 (le_of_eq (abs_mul b d))
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self (p * q), neg_abs_le (p * q), le_abs_self (b * d),
      neg_abs_le (b * d), abs_mul p q, abs_mul b d]
  have hS : |c₁ * (⟪u, v⟫ + p * q + 3 / 2 * (b * d)) + c₂ * (⟪u', v'⟫ + p' * q' + 3 / 2 *
      (b' * d'))| ≤ c₁ * (‖u‖ * ‖v‖ + |p| * |q| + 3 / 2 * (|b| * |d|)) +
        c₂ * (‖u'‖ * ‖v'‖ + |p'| * |q'| + 3 / 2 * (|b'| * |d'|)) := by
    have e1 := mul_le_mul_of_nonneg_left (k u v p q b d) h1
    have e2 := mul_le_mul_of_nonneg_left (k u' v' p' q' b' d') h2
    rw [← abs_of_nonneg h1] at e1
    rw [← abs_of_nonneg h2] at e2
    rw [← abs_mul] at e1 e2
    rw [abs_of_nonneg h1] at e1
    rw [abs_of_nonneg h2] at e2
    rw [abs_le]
    constructor <;> linarith [le_abs_self (c₁ * (⟪u, v⟫ + p * q + 3 / 2 * (b * d))),
      neg_abs_le (c₁ * (⟪u, v⟫ + p * q + 3 / 2 * (b * d))),
      le_abs_self (c₂ * (⟪u', v'⟫ + p' * q' + 3 / 2 * (b' * d'))),
      neg_abs_le (c₂ * (⟪u', v'⟫ + p' * q' + 3 / 2 * (b' * d')))]
  set x : Fin 6 → ℝ := ![√c₁ * ‖u‖, √c₁ * |p|, √(3 / 2 * c₁) * |b|, √c₂ * ‖u'‖, √c₂ * |p'|,
    √(3 / 2 * c₂) * |b'|]
  set y : Fin 6 → ℝ := ![√c₁ * ‖v‖, √c₁ * |q|, √(3 / 2 * c₁) * |d|, √c₂ * ‖v'‖, √c₂ * |q'|,
    √(3 / 2 * c₂) * |d'|]
  have hc1 := Real.sq_sqrt h1
  have hc2 := Real.sq_sqrt h2
  have hc3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / 2 * c₁)
  have hc4 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 / 2 * c₂)
  have hxy : ∑ i, x i * y i = c₁ * (‖u‖ * ‖v‖ + |p| * |q| + 3 / 2 * (|b| * |d|)) +
      c₂ * (‖u'‖ * ‖v'‖ + |p'| * |q'| + 3 / 2 * (|b'| * |d'|)) := by
    simp only [x, y, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    linear_combination (‖u‖ * ‖v‖ + |p| * |q|) * hc1 + (|b| * |d|) * hc3 +
      (‖u'‖ * ‖v'‖ + |p'| * |q'|) * hc2 + (|b'| * |d'|) * hc4
  have hxx : ∑ i, x i ^ 2 = c₁ * (⟪u, u⟫ + p * p + 3 / 2 * (b * b)) +
      c₂ * (⟪u', u'⟫ + p' * p' + 3 / 2 * (b' * b')) := by
    simp only [x, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    linear_combination (‖u‖ ^ 2 + p ^ 2) * hc1 + b ^ 2 * hc3 + (‖u'‖ ^ 2 + p' ^ 2) * hc2 +
      b' ^ 2 * hc4
  have hyy : ∑ i, y i ^ 2 = c₁ * (⟪v, v⟫ + q * q + 3 / 2 * (d * d)) +
      c₂ * (⟪v', v'⟫ + q' * q' + 3 / 2 * (d' * d')) := by
    simp only [y, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    linear_combination (‖v‖ ^ 2 + q ^ 2) * hc1 + d ^ 2 * hc3 + (‖v'‖ ^ 2 + q' ^ 2) * hc2 +
      d' ^ 2 * hc4
  rw [← hxx, ← hyy]
  exact hS.trans (hxy ▸ Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

/-- The integrand of `⟨W_a, W_b⟩_{X^n_η}`. -/
def xI (Wt : SpatialWeight) (n : ℕ) (η ϖ : ℝ) (Wa Wb : MacroField) (X : Vel 3) : ℝ :=
  bracket X ^ η * (Wt.φ X ^ (2 * n) * topPair n Wa Wb X + ϖ * macroPair id id Wa Wb X)

/-- Pointwise Cauchy–Schwarz for the `X^n_η` integrand, `n` even, `ϖ ≥ 0`. -/
theorem abs_xI_le (Wt : SpatialWeight) {n : ℕ} (hn : Even n) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (Wa Wb : MacroField) (X : Vel 3) :
    |xI Wt n η ϖ Wa Wb X| ≤ √(xI Wt n η ϖ Wa Wa X) * √(xI Wt n η ϖ Wb Wb X) := by
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  have hφ : 0 ≤ Wt.φ X ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have e : ∀ Wc Wd : MacroField, xI Wt n η ϖ Wc Wd X =
      (bracket X ^ η * Wt.φ X ^ (2 * n)) * topPair n Wc Wd X +
        (bracket X ^ η * ϖ) * macroPair id id Wc Wd X := fun Wc Wd => by unfold xI; ring
  simp only [e, topPair, if_pos hn, macroPair, id]
  exact abs_add_le_sqrt_mul_sqrt (mul_nonneg hJ hφ) (mul_nonneg hJ hϖ) _ _ _ _ _ _ _ _ _ _ _ _

/-- If `0 ≤ ϖ`, then `xI Wt n η ϖ W W X` is nonnegative. -/
theorem xI_nonneg (Wt : SpatialWeight) {n : ℕ} (hn : Even n) (η : ℝ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (W : MacroField) (X : Vel 3) : 0 ≤ xI Wt n η ϖ W W X := by
  have := abs_xI_le Wt hn η hϖ W W X
  by_contra hneg; rw [not_le] at hneg
  rw [Real.sqrt_eq_zero'.2 hneg.le, mul_zero] at this
  linarith [abs_nonneg (xI Wt n η ϖ W W X), abs_pos.2 hneg.ne]

/-- `|⟨W_a, W_b⟩_{X^n_η}| ≤ ‖W_a‖_{X^n_η} ‖W_b‖_{X^n_η}` for even `n` and integrable diagonal
integrands. -/
theorem abs_XnInner_le (Wt : SpatialWeight) {n : ℕ} (hn : Even n) (η : ℝ) {ϖ : ℝ}
    (hϖ : 0 ≤ ϖ) {Wa Wb : MacroField} (ha : Integrable (xI Wt n η ϖ Wa Wa))
    (hb : Integrable (xI Wt n η ϖ Wb Wb)) :
    |XnInner Wt n η ϖ Wa Wb| ≤ XnNorm Wt n η ϖ Wa * XnNorm Wt n η ϖ Wb := by
  have h0 : ∀ (Wc : MacroField) X, 0 ≤ xI Wt n η ϖ Wc Wc X := fun Wc X =>
    (abs_nonneg _).trans ((abs_xI_le Wt hn η hϖ Wc Wc X).trans (le_of_eq
      (Real.mul_self_sqrt (by
        have := abs_xI_le Wt hn η hϖ Wc Wc X
        by_contra hneg; rw [not_le] at hneg
        rw [Real.sqrt_eq_zero'.2 hneg.le, mul_zero] at this
        linarith [abs_nonneg (xI Wt n η ϖ Wc Wc X), abs_pos.2 hneg.ne]))))
  have hXa : XnInner Wt n η ϖ Wa Wa = ∫ X, xI Wt n η ϖ Wa Wa X := rfl
  have hXb : XnInner Wt n η ϖ Wb Wb = ∫ X, xI Wt n η ϖ Wb Wb X := rfl
  have hint : ∀ {Wc : MacroField}, Integrable (xI Wt n η ϖ Wc Wc) →
      ∫⁻ X, ENNReal.ofReal (xI Wt n η ϖ Wc Wc X) = ENNReal.ofReal (XnInner Wt n η ϖ Wc Wc) :=
    fun {Wc} h => (ofReal_integral_eq_lintegral_ofReal h
      (Filter.Eventually.of_forall (h0 Wc))).symm
  have key : ENNReal.ofReal |XnInner Wt n η ϖ Wa Wb| ≤
      ENNReal.ofReal (XnNorm Wt n η ϖ Wa * XnNorm Wt n η ϖ Wb) := by
    calc ENNReal.ofReal |XnInner Wt n η ϖ Wa Wb|
        = ‖∫ X, xI Wt n η ϖ Wa Wb X‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ X, ‖xI Wt n η ϖ Wa Wb X‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ X, ENNReal.ofReal (xI Wt n η ϖ Wa Wa X) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (xI Wt n η ϖ Wb Wb X) ^ (1 / 2 : ℝ) := by
          refine lintegral_mono fun X => ?_
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (h0 _ X) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (h0 _ X) (by norm_num), ← ENNReal.ofReal_mul
              (Real.rpow_nonneg (h0 _ X) _), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          exact ENNReal.ofReal_le_ofReal (abs_xI_le Wt hn η hϖ Wa Wb X)
      _ ≤ (∫⁻ X, ENNReal.ofReal (xI Wt n η ϖ Wa Wa X)) ^ (1 / 2 : ℝ) *
          (∫⁻ X, ENNReal.ofReal (xI Wt n η ϖ Wb Wb X)) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_norm_pow_le ha.1.aemeasurable.ennreal_ofReal
            hb.1.aemeasurable.ennreal_ofReal (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by
          have hA0 : 0 ≤ XnInner Wt n η ϖ Wa Wa := integral_nonneg (h0 Wa)
          have hB0 : 0 ≤ XnInner Wt n η ϖ Wb Wb := integral_nonneg (h0 Wb)
          rw [hint ha, hint hb, ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0 _), ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow]
          rfl
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).1 key

/-! ### The moments as combinations of `μᵢ` -/

open SymCalc PhaseCalc

include Wt in
/-- Assume `0 ≤ s`, `g` belongs to the phase regularity class of spatial weight exponent `η`, and
`B.Sibling B'`. Then `fun V => freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V * refPoly i
(B'.Vring s X V)` is integrable. -/
theorem integrable_ft_P {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 5) (X : Vel 3) :
    Integrable (fun V => freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V *
      refPoly i (B'.Vring s X V)) := by
  have hk : ∀ k, Integrable (fun W => pdX k g X W * mulV k (B'.basis i s) X W) := fun k =>
    (FMAux.LDX_mul' (PairSplit.isPhaseRegular_pdX hg k) (sm_VPhi B Wt hB' hs i k) 5
      (hGb_VPhi B Wt hB' hs i k)).integrable X
  have hH : Integrable (fun W => g X W * Hk B' s i X W) :=
    (FMAux.LDX_mul' hg (sm_Hk B Wt hB' hs i) 5 (hGb_Hk B Wt hB' hs i)).integrable X
  exact ((integrable_finsetSum _ fun k _ => hk k).add hH).congr
    (Filter.Eventually.of_forall fun V => (ft_decomp B' s hg.1 i X V).symm)

include Wt in
/-- `I₁,ⱼ = κ^{−1/2} μ_{j+1}`. -/
theorem momentI1_eq {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (X : Vel 3) (j : Fin 3) (i : Fin 5)
    (hij : ∀ v : Vel 3, refPoly i v = √kappa * v j) :
    B'.momentI1 s g X j = (√kappa)⁻¹ * muMom B' s g i X := by
  set D : Vel 3 → ℝ := fun V => freeTransport (fun Y W => √(B'.M1 s Y W) * g Y W) X V
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have hcomp : ∀ m : Fin 3, Integrable (fun V => D V * B'.Vring s X V m) := by
    intro m
    obtain ⟨i', hi'⟩ : ∃ i' : Fin 5, ∀ v : Vel 3, refPoly i' v = √kappa * v m := by
      fin_cases m
      · exact ⟨1, fun v => rfl⟩
      · exact ⟨2, fun v => rfl⟩
      · exact ⟨3, fun v => rfl⟩
    refine ((integrable_ft_P B Wt hB' hs hg i' X).const_mul (√kappa)⁻¹).congr
      (Filter.Eventually.of_forall fun V => ?_)
    simp only [D, hi']
    field_simp
  have hF : Integrable (fun V => D V • B'.Vring s X V) := by
    refine (integrable_finsetSum Finset.univ fun m _ => (hcomp m).smul_const
      (EuclideanSpace.single m (1 : ℝ))).congr (Filter.Eventually.of_forall fun V => ?_)
    simp only
    conv_rhs => rw [Background.vec_eq_sum (D V • B'.Vring s X V)]
    simp only [PiLp.smul_apply, smul_eq_mul]
  have e : B'.momentI1 s g X j = ∫ V, D V * B'.Vring s X V j := by
    have h := (EuclideanSpace.proj j : Vel 3 →L[ℝ] ℝ).integral_comp_comm hF
    simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] at h
    rw [h]; rfl
  rw [e, muMom, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [D, hij]
  field_simp

include Wt in
/-- `I₂ = (√6/(3κ)) μ₄ + κ⁻¹ μ₀`. -/
theorem momentI2_eq {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (X : Vel 3) :
    B'.momentI2 s g X = √6 / (3 * kappa) * muMom B' s g 4 X + kappa⁻¹ * muMom B' s g 0 X := by
  have h4 := (integrable_ft_P B Wt hB' hs hg 4 X).const_mul (√6 / (3 * kappa))
  have h0 := (integrable_ft_P B Wt hB' hs hg 0 X).const_mul kappa⁻¹
  rw [muMom, muMom, ← integral_const_mul, ← integral_const_mul, ← integral_add h4 h0, momentI2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  have h6 : √6 ≠ 0 := by positivity
  simp only [freeTransport, refPoly]
  field_simp
  ring

/-- The coefficients `cᵢ` of the micro forcing, in terms of `μ`. -/
def mfM : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, -1, 0],
    ![-(3 / √6), 0, 0, 0, -1]]

/-- The absolute value of `mfM i l` is bounded above by `2`. -/
theorem abs_mfM_le (i l : Fin 5) : |mfM i l| ≤ 2 := by
  have h6 : (3 : ℝ) / √6 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]
  have h6' : (0 : ℝ) ≤ 3 / √6 := by positivity
  fin_cases i <;> fin_cases l <;> norm_num [mfM, abs_of_nonneg h6', h6]

include Wt in
/-- Assume `0 ≤ s`, `g` belongs to the phase regularity class of spatial weight exponent `η`, and
`B.Sibling B'`. Then `FMAux.wc (B'.microForcing s g) i` is given pointwise by `fun X => ∑ l, mfM i
l * muMom B' s g l X`. -/
theorem wc_microForcing {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    {g : PhaseFn} (hg : IsPhaseRegular η g) (i : Fin 5) :
    FMAux.wc (B'.microForcing s g) i = fun X => ∑ l, mfM i l * muMom B' s g l X := by
  funext X
  have hk : √kappa ≠ 0 := by unfold kappa; positivity
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  have h6 : √6 ≠ 0 := by positivity
  have hk2 : √kappa * √kappa = kappa := Real.mul_self_sqrt (by unfold kappa; norm_num)
  have h62 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have e0 := momentI1_eq B Wt hB' hs hg X 0 1 fun v => rfl
  have e1 := momentI1_eq B Wt hB' hs hg X 1 2 fun v => rfl
  have e2 := momentI1_eq B Wt hB' hs hg X 2 3 fun v => rfl
  have e4 := momentI2_eq B Wt hB' hs hg X
  simp only [FMAux.wc, microForcing, fmCoef, Fin.sum_univ_five, mfM]
  fin_cases i <;> simp [e0, e1, e2, e4, kappa] <;> field_simp
  ring_nf

include Wt in
/-- Assume `0 ≤ s`, `g` belongs to the phase regularity class of spatial weight exponent `η`, and
`B.Sibling B'`. Then `B'.microForcing s g` is smooth. -/
theorem contDiff_microForcing {B' : Background} (hB' : B.Sibling B') {s : ℝ} (hs : 0 ≤ s)
    {η : ℝ} {g : PhaseFn} (hg : IsPhaseRegular η g) :
    ContDiff ℝ ∞ (B'.microForcing s g) := by
  have hm := fun i => contDiff_muMom B Wt hB' hs hg i
  have hI1 : B'.momentI1 s g = fun X => ∑ j : Fin 3,
      ((√kappa)⁻¹ * muMom B' s g (![1, 2, 3] j) X) • EuclideanSpace.single j (1 : ℝ) := by
    funext X
    conv_lhs => rw [Background.vec_eq_sum (B'.momentI1 s g X)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases j
    · exact momentI1_eq B Wt hB' hs hg X 0 1 fun v => rfl
    · exact momentI1_eq B Wt hB' hs hg X 1 2 fun v => rfl
    · exact momentI1_eq B Wt hB' hs hg X 2 3 fun v => rfl
  have hI2 : B'.momentI2 s g = fun X =>
      √6 / (3 * kappa) * muMom B' s g 4 X + kappa⁻¹ * muMom B' s g 0 X :=
    funext fun X => momentI2_eq B Wt hB' hs hg X
  have c1 : ContDiff ℝ ∞ (B'.momentI1 s g) := by
    rw [hI1]
    exact ContDiff.sum fun j _ => (contDiff_const.mul (hm _)).smul contDiff_const
  have c2 : ContDiff ℝ ∞ (B'.momentI2 s g) := by
    rw [hI2]; exact (contDiff_const.mul (hm 4)).add (contDiff_const.mul (hm 0))
  exact c1.neg.prodMk (c2.neg.prodMk c2)

/-- **Weighted derivatives of `μᵢ`**: `|φ₁^m ∂^r μᵢ| ≲ (Σ_{|a| ≤ m+1} ∫ Λ (D_a g)²)^{1/2}`. -/
theorem mu_deriv_le (hQ : TransportAdmissible Q B.r) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X (r : Fin m → Fin 3),
      |Wt.φ X ^ m * dXL (List.ofFn r) (muMom B' s g i) X| ≤
        C * √(B'.DleLamSq Q Wt s (m + 1) g X) := by
  choose Cc hCc0 hcore using fun r : Fin m → Fin 3 => mu_core B Q Wt hQ (List.ofFn r)
  choose Cm hCm0 hmain using fun r : Fin m → Fin 3 => main_le B Q Wt hQ (List.ofFn r)
  refine ⟨∑ r, (Cc r + Cm r), Finset.sum_nonneg fun r _ => add_nonneg (hCc0 r) (hCm0 r),
    fun B' hB' s hs η g hg i X r => ?_⟩
  have h1 := hcore r B' hB' s hs η g hg i X
  have h2 := hmain r B' hB' s hs η g hg i X
  rw [List.length_ofFn] at h1 h2
  have hmono := DleLamSq_mono Q Wt B' s (Nat.le_succ m) g X
  have hs1 : √(B'.DleLamSq Q Wt s m g X) ≤ √(B'.DleLamSq Q Wt s (m + 1) g X) :=
    Real.sqrt_le_sqrt hmono
  have hr : Cc r + Cm r ≤ ∑ r, (Cc r + Cm r) := Finset.single_le_sum
    (f := fun r => Cc r + Cm r) (fun r _ => add_nonneg (hCc0 r) (hCm0 r)) (Finset.mem_univ r)
  have hD := Real.sqrt_nonneg (B'.DleLamSq Q Wt s (m + 1) g X)
  have hcc := hCc0 r
  calc |Wt.φ X ^ m * dXL (List.ofFn r) (muMom B' s g i) X|
      ≤ |Wt.φ X ^ m * dXL (List.ofFn r) (muMom B' s g i) X -
          ∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt (List.ofFn r)) 0 (pdX k g) X W *
            mulV k (B'.basis i s) X W| +
        |∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt (List.ofFn r)) 0 (pdX k g) X W *
            mulV k (B'.basis i s) X W| := by
        have := abs_add_le (Wt.φ X ^ m * dXL (List.ofFn r) (muMom B' s g i) X -
          ∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt (List.ofFn r)) 0 (pdX k g) X W *
            mulV k (B'.basis i s) X W) (∑ k : Fin 3, ∫ W, B'.Dab Wt s (cnt (List.ofFn r)) 0
              (pdX k g) X W * mulV k (B'.basis i s) X W)
        rwa [sub_add_cancel] at this
    _ ≤ Cc r * √(B'.DleLamSq Q Wt s (m + 1) g X) +
          Cm r * √(B'.DleLamSq Q Wt s (m + 1) g X) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left hs1 hcc)
    _ ≤ (∑ r, (Cc r + Cm r)) * √(B'.DleLamSq Q Wt s (m + 1) g X) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hr hD


include Q in
/-- `|φ₁^m ∂^r cᵢ(microForcing g)| ≲ (Σ_{|a| ≤ m+1} ∫ Λ (D_a g)²)^{1/2}`. -/
theorem wc_deriv_le (hQ : TransportAdmissible Q B.r) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∀ (i : Fin 5) X (r : Fin m → Fin 3),
      |Wt.φ X ^ m * dXL (List.ofFn r) (FMAux.wc (B'.microForcing s g) i) X| ≤
        C * √(B'.DleLamSq Q Wt s (m + 1) g X) := by
  obtain ⟨Cd, hCd0, hd⟩ := mu_deriv_le B Q Wt hQ m
  refine ⟨10 * Cd, by positivity, fun B' hB' s hs η g hg i X r => ?_⟩
  have hm := fun l => contDiff_muMom B Wt hB' hs hg l
  rw [wc_microForcing B Wt hB' hs hg i, WEAux.dXL_finsum _ fun l => contDiff_const.mul (hm l)]
  simp only [dXL_const_mul (hm _)]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hD := Real.sqrt_nonneg (B'.DleLamSq Q Wt s (m + 1) g X)
  calc ∑ l, |Wt.φ X ^ m * (mfM i l * dXL (List.ofFn r) (muMom B' s g l) X)|
      ≤ ∑ _l : Fin 5, 2 * (Cd * √(B'.DleLamSq Q Wt s (m + 1) g X)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [show Wt.φ X ^ m * (mfM i l * dXL (List.ofFn r) (muMom B' s g l) X) =
          mfM i l * (Wt.φ X ^ m * dXL (List.ofFn r) (muMom B' s g l) X) by ring, abs_mul]
        exact mul_le_mul (abs_mfM_le i l) (hd B' hB' s hs η g hg l X r) (abs_nonneg _)
          (by norm_num)
    _ = _ := by simp; ring

include Q in
/-- **Pointwise (7.1c)**: `xI(mf, mf) ≲ ⟨X⟩^η Σ_{|a| ≤ k+1} ∫ Λ (D_a g)²`. -/
theorem xI_microForcing_le (hQ : TransportAdmissible Q B.r) (n : ℕ) (η ϖ : ℝ) (hϖ : 0 ≤ ϖ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g → ∀ X,
      xI Wt (2 * n) η ϖ (B'.microForcing s g) (B'.microForcing s g) X ≤
        A * (bracket X ^ η * B'.DleLamSq Q Wt s (2 * n + 1) g X) := by
  obtain ⟨Cd, hCd0, hd⟩ := wc_deriv_le B Q Wt hQ (2 * n)
  obtain ⟨C0, hC00, h0⟩ := wc_deriv_le B Q Wt hQ 0
  set A := 3 / 5 * 5 * (9 ^ n * 3 ^ (2 * n) * 3 ^ (2 * n) * Cd ^ 2) + ϖ * (3 / 5 * 5 * C0 ^ 2)
  refine ⟨A, by positivity, fun B' hB' s hs g hg X => ?_⟩
  set mf := B'.microForcing s g
  have hmf := contDiff_microForcing B Wt hB' hs hg
  set D := B'.DleLamSq Q Wt s (2 * n + 1) g X
  have hD0 : 0 ≤ D := DleLamSq_nonneg Q Wt B' s _ g X
  have hφ := (phi_pos Wt X).le
  have hJ := Real.rpow_nonneg (bracket_pos X).le η
  -- top order
  have htop : ∀ i, Wt.φ X ^ (2 * (2 * n)) * lapIter n (FMAux.wc mf i) X ^ 2 ≤
      9 ^ n * 3 ^ (2 * n) * 3 ^ (2 * n) * Cd ^ 2 * D := by
    intro i
    have hw := FMAux.contDiff_wc hmf i
    have h1 := LapAux.norm_lapIter_le hw n X
    rw [Real.norm_eq_abs] at h1
    have h2 := FMAux.norm_iteratedFDeriv_sq_le hw (2 * n) X
    have h3 : ∀ r : Fin (2 * n) → Fin 3, (Wt.φ X ^ (2 * n) *
        dXL (List.ofFn r) (FMAux.wc mf i) X) ^ 2 ≤ Cd ^ 2 * D := by
      intro r
      have := hd B' hB' s hs η g hg i X r
      rw [← sq_abs]
      calc |Wt.φ X ^ (2 * n) * dXL (List.ofFn r) (FMAux.wc mf i) X| ^ 2
          ≤ (Cd * √D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = Cd ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hD0]
    have h4 : Wt.φ X ^ (2 * (2 * n)) * ‖iteratedFDeriv ℝ (2 * n) (FMAux.wc mf i) X‖ ^ 2 ≤
        3 ^ (2 * n) * (3 ^ (2 * n) * (Cd ^ 2 * D)) := by
      calc Wt.φ X ^ (2 * (2 * n)) * ‖iteratedFDeriv ℝ (2 * n) (FMAux.wc mf i) X‖ ^ 2
          ≤ Wt.φ X ^ (2 * (2 * n)) * (3 ^ (2 * n) * ∑ r : Fin (2 * n) → Fin 3,
              dXL (List.ofFn r) (FMAux.wc mf i) X ^ 2) := by gcongr
        _ = 3 ^ (2 * n) * ∑ r : Fin (2 * n) → Fin 3,
              (Wt.φ X ^ (2 * n) * dXL (List.ofFn r) (FMAux.wc mf i) X) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ 3 ^ (2 * n) * ∑ _r : Fin (2 * n) → Fin 3, Cd ^ 2 * D := by
            gcongr with r; exact h3 r
        _ = 3 ^ (2 * n) * (3 ^ (2 * n) * (Cd ^ 2 * D)) := by
            simp [Finset.card_univ]
    calc Wt.φ X ^ (2 * (2 * n)) * lapIter n (FMAux.wc mf i) X ^ 2
        ≤ Wt.φ X ^ (2 * (2 * n)) * (3 ^ n * ‖iteratedFDeriv ℝ (2 * n) (FMAux.wc mf i) X‖) ^ 2 := by
          rw [← sq_abs (lapIter n _ X)]
          gcongr
      _ = 9 ^ n * (Wt.φ X ^ (2 * (2 * n)) *
            ‖iteratedFDeriv ℝ (2 * n) (FMAux.wc mf i) X‖ ^ 2) := by
          rw [mul_pow, ← pow_mul, show (3 : ℝ) ^ (n * 2) = 9 ^ n by
            rw [pow_mul']; norm_num]; ring
      _ ≤ 9 ^ n * (3 ^ (2 * n) * (3 ^ (2 * n) * (Cd ^ 2 * D))) := by gcongr
      _ = _ := by ring
  -- zeroth order
  have hzero : ∀ i, FMAux.wc mf i X ^ 2 ≤ C0 ^ 2 * D := by
    intro i
    have := h0 B' hB' s hs η g hg i X Fin.elim0
    simp only [pow_zero, one_mul, List.ofFn_zero] at this
    have hmono := DleLamSq_mono Q Wt B' s (show 0 + 1 ≤ 2 * n + 1 by omega) g X
    rw [← sq_abs]
    calc |FMAux.wc mf i X| ^ 2 ≤ (C0 * √(B'.DleLamSq Q Wt s (0 + 1) g X)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = C0 ^ 2 * B'.DleLamSq Q Wt s (0 + 1) g X := by
          rw [mul_pow, Real.sq_sqrt (DleLamSq_nonneg Q Wt B' s _ g X)]
      _ ≤ C0 ^ 2 * D := by gcongr
  unfold xI
  rw [FMAux.topPair_eq hmf n X, FMAux.macroPair_eq]
  have hT : Wt.φ X ^ (2 * (2 * n)) * (3 / 5 * ∑ i, lapIter n (FMAux.wc mf i) X ^ 2) ≤
      3 / 5 * 5 * (9 ^ n * 3 ^ (2 * n) * 3 ^ (2 * n) * Cd ^ 2 * D) := by
    have e : Wt.φ X ^ (2 * (2 * n)) * (3 / 5 * ∑ i, lapIter n (FMAux.wc mf i) X ^ 2) =
        3 / 5 * ∑ i, Wt.φ X ^ (2 * (2 * n)) * lapIter n (FMAux.wc mf i) X ^ 2 := by
      rw [← Finset.mul_sum]; ring
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htop i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    rw [e]
    linarith
  have hZ : 3 / 5 * ∑ i, FMAux.wc mf i X ^ 2 ≤ 3 / 5 * 5 * (C0 ^ 2 * D) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hzero i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    linarith
  calc bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) * (3 / 5 * ∑ i, lapIter n (FMAux.wc mf i) X ^ 2) +
        ϖ * (3 / 5 * ∑ i, FMAux.wc mf i X ^ 2))
      ≤ bracket X ^ η * (3 / 5 * 5 * (9 ^ n * 3 ^ (2 * n) * 3 ^ (2 * n) * Cd ^ 2 * D) +
        ϖ * (3 / 5 * 5 * (C0 ^ 2 * D))) := by gcongr
    _ = _ := by simp only [A]; ring

/-- `∫ ⟨X⟩^η Σ_{|a|+|b| ≤ m} ∫ Λ (D_{a,b}g)² ≲ ‖g‖²_{Y^m_{Λ,η}}` (`ν ≤ 1`). -/
theorem lintegral_DleLamSq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B' : Background) (s : ℝ), 0 ≤ s →
    ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 → ∀ (m : ℕ) (η : ℝ) (g : PhaseFn), IsPhaseRegular η g →
      ∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X) ≤
        ENNReal.ofReal C * B'.YkLamNormSq Q Wt s ν m η g := by
  obtain ⟨Cl, hCl, hlam⟩ := lintegral_lam_le_sigma Q
  refine ⟨Cl, hCl.le, fun B' s hs ν hν hν1 m η g hg => ?_⟩
  set L : MI × MI → Vel 3 → ℝ≥0∞ := fun p X =>
    ∫⁻ V, ENNReal.ofReal (B'.Lam Q s X V * B'.Dab Wt s p.1 p.2 g X V ^ 2)
  have hLm : ∀ p, Measurable (L p) := by
    intro p
    have hc : Continuous fun q : Vel 3 × Vel 3 =>
        B'.Lam Q s q.1 q.2 * B'.Dab Wt s p.1 p.2 g q.1 q.2 ^ 2 :=
      (B'.continuous_Lam_ml Q s).mul ((SpAux.continuous_Dab B' Wt s p.1 p.2 hg.1).pow 2)
    exact (ENNReal.measurable_ofReal.comp hc.measurable).lintegral_prod_right'
  have hpt : ∀ X : Vel 3, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s m g X) =
      ∑ p ∈ miPairs m, ENNReal.ofReal (bracket X ^ η) * L p X := by
    intro X
    have hJ := Real.rpow_nonneg (bracket_pos X).le η
    rw [ENNReal.ofReal_mul hJ, DleLamSq, ENNReal.ofReal_sum_of_nonneg
      fun p _ => ENNReal.toReal_nonneg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_toReal (lam_lt_top Q Wt B' s hg p.1 p.2 X).ne]
  simp_rw [hpt]
  rw [lintegral_finsetSum (f := fun p X => ENNReal.ofReal (bracket X ^ η) * L p X) _
    fun p _ => (measurable_ofReal_bracket η).mul (hLm p)]
  rw [YkLamNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hy := one_le_yCoeff hν hν1 hp
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * L p X
      ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal Cl *
          B'.sigmaNormSq Q s X (B'.Dab Wt s p.1 p.2 g X)) := by
        refine lintegral_mono fun X => ?_
        gcongr
        exact hlam B' s X _ (FMAux.isSchwartzFn_Dab_reg B' Wt s hg p.1 p.2 X)
    _ = ENNReal.ofReal Cl * B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g) := by
        rw [YLamNormSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun X => by ring
    _ ≤ ENNReal.ofReal Cl * (ENNReal.ofReal (yCoeff ν m p.1 p.2) *
          B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)) := by
        gcongr
        calc B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)
            = 1 * B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g) := (one_mul _).symm
          _ ≤ _ := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy

/-- **Helper (BCGJVY (7.1c), the moments lose one derivative).** For even `k`,
`‖(−I₁, −I₂, I₂)(g)‖²_{X^k_η} ≲ ‖g‖²_{Y^{k+1}_{Λ,η}}` (with the integrand integrable):
`D^γ_X I₁(g) = ⟨V·∇_X D^γ_X(M₁^{1/2} g), V̊⟩_V + (commutators)` loses one `X`-derivative of `g`
(weighted by `φ₁⁻¹ ≍ ⟨X⟩⁻¹`), and `∫ |V|²⟨V̊⟩^m M₁ Λ⁻¹ dV ≲ ⟨X⟩²` by `|V|⟨X⟩⁻¹ ≲ Λ^{1/2}` (6.1b),
so Cauchy–Schwarz in `V` gives `|φ₁^{|γ|} D^γ_X I(g)| ≲ ‖D^{≤|γ|+1}g‖_σ`; `Δⁿ` is a combination
of the `D^γ_X`, `|γ| = 2n`. -/
theorem XnSq_microForcing_le (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)
    (hQ : TransportAdmissible Q B.r) {k : ℕ} (hk : Even k) (η ν ϖ : ℝ) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hϖ : 0 ≤ ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ g, IsPhaseRegular η g →
      Integrable (xI Wt k η ϖ (B'.microForcing s g) (B'.microForcing s g)) ∧
      XnInner Wt k η ϖ (B'.microForcing s g) (B'.microForcing s g) ≤
        C * B'.YkLamNorm Q Wt s ν (k + 1) η g ^ 2 := by
  obtain ⟨n, rfl⟩ := hk
  obtain ⟨A, hA0, hA⟩ := xI_microForcing_le B Q Wt hQ n η ϖ hϖ
  obtain ⟨Cl, hCl0, hCl⟩ := lintegral_DleLamSq_le Q Wt
  refine ⟨A * Cl, by positivity, fun B' hB' s hs g hg => ?_⟩
  rw [show n + n = 2 * n by ring]
  set mf := B'.microForcing s g
  have hmf := contDiff_microForcing B Wt hB' hs hg
  have hnn : ∀ X, 0 ≤ xI Wt (2 * n) η ϖ mf mf X :=
    xI_nonneg Wt (even_two_mul n) η hϖ mf
  have hxe : xI Wt (2 * n) η ϖ mf mf = fun X => bracket X ^ η * (Wt.φ X ^ (2 * (2 * n)) *
      (3 / 5 * ∑ i, lapIter n (FMAux.wc mf i) X ^ 2) +
        ϖ * (3 / 5 * ∑ i, FMAux.wc mf i X ^ 2)) := by
    funext X; unfold xI; rw [FMAux.topPair_eq hmf n X, FMAux.macroPair_eq]
  have hcont : Continuous (xI Wt (2 * n) η ϖ mf mf) := by
    have htop : Continuous (fun X => ∑ i, lapIter n (FMAux.wc mf i) X ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ =>
        (FMAux.contDiff_lapIter_wc hmf n i).continuous.pow 2
    have hmacro : Continuous (fun X => ∑ i, FMAux.wc mf i X ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ => (FMAux.contDiff_wc hmf i).continuous.pow 2
    rw [hxe]
    exact (contDiff_bracket_rpow η).continuous.mul (((Wt.contDiff.continuous.pow _).mul
      (continuous_const.mul htop)).add (continuous_const.mul (continuous_const.mul hmacro)))
  have hfin : B'.YkLamNormSq Q Wt s ν (2 * n + 1) η g < ⊤ :=
    ENNReal.sum_lt_top.2 fun p _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs)
  have hlin : ∫⁻ X, ENNReal.ofReal (xI Wt (2 * n) η ϖ mf mf X) ≤
      ENNReal.ofReal (A * Cl) * B'.YkLamNormSq Q Wt s ν (2 * n + 1) η g := by
    calc ∫⁻ X, ENNReal.ofReal (xI Wt (2 * n) η ϖ mf mf X)
        ≤ ∫⁻ X, ENNReal.ofReal A *
            ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s (2 * n + 1) g X) := by
          refine lintegral_mono fun X => ?_
          rw [← ENNReal.ofReal_mul hA0]
          exact ENNReal.ofReal_le_ofReal (hA B' hB' s hs g hg X)
      _ = ENNReal.ofReal A *
            ∫⁻ X, ENNReal.ofReal (bracket X ^ η * B'.DleLamSq Q Wt s (2 * n + 1) g X) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal Cl * B'.YkLamNormSq Q Wt s ν (2 * n + 1) η g) := by
          gcongr; exact hCl B' s hs hν hν1 _ η g hg
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hA0]
  have hlt : ∫⁻ X, ENNReal.ofReal (xI Wt (2 * n) η ϖ mf mf X) < ⊤ :=
    hlin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hint : Integrable (xI Wt (2 * n) η ϖ mf mf) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnn _)]
    exact hlt
  refine ⟨hint, ?_⟩
  have hX : XnInner Wt (2 * n) η ϖ mf mf = ∫ X, xI Wt (2 * n) η ϖ mf mf X := rfl
  rw [hX, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hcont.aestronglyMeasurable, YkLamNorm, Real.sq_sqrt ENNReal.toReal_nonneg]
  calc (∫⁻ X, ENNReal.ofReal (xI Wt (2 * n) η ϖ mf mf X)).toReal
      ≤ (ENNReal.ofReal (A * Cl) * B'.YkLamNormSq Q Wt s ν (2 * n + 1) η g).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne hlin
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end CrossAux

end Background

end KineticTheory.Implosion

end

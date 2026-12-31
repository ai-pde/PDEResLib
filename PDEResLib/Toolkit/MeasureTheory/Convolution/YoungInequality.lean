import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Young's convolution inequality and the necessity of `1 + 1/q = 1/p + 1/r`

Let `G` be a finite-dimensional real normed space with an additive Haar measure `μ` (e.g. `ℝⁿ`
with Lebesgue measure) and let `k ⋆ f = ∫ k(t) f(· − t) dμ(t)` be Mathlib's convolution
(`k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f`) of real-valued functions.

## Sufficiency (Young's inequality)

* `YoungConvolution.eLpNorm_convolution_le` — for real exponents `1 ≤ p, r`, `0 < q` with
  `1/p + 1/r = 1 + 1/q`: `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. The proof is the three-factor
  Hölder inequality (`ENNReal.lintegral_prod_norm_pow_le`) applied pointwise to
  `|k(t)| |f(x−t)| = (|k(t)|^r |f(x−t)|^p)^{1/q} (|k(t)|^r)^{1/r−1/q} (|f(x−t)|^p)^{1/p−1/q}`,
  followed by Tonelli and translation invariance.
* `YoungConvolution.eLpNorm_convolution_le_top` (`q = ∞`, `1/p + 1/r = 1`, Hölder),
  `eLpNorm_convolution_le_top_left` (`r = ∞`, `p = 1`) and
  `eLpNorm_convolution_le_top_right` (`p = ∞`, `r = 1`): the endpoint cases.
* `YoungConvolution.eLpNorm_convolution_le_of_inv_add_inv` — the unified statement for
  exponents `p, r, q ∈ [1, ∞]` (in `ℝ≥0∞`) with `p⁻¹ + r⁻¹ = 1 + q⁻¹`.

## Necessity (scaling)

* `YoungConvolution.inv_add_inv_eq_of_convolution_bound` — if for some `C` the bound
  `‖k ⋆ f‖_{L^q} ≤ C ‖k‖_{L^r} ‖f‖_{L^p}` holds for all `k ∈ L^r`, `f ∈ L^p`, then
  `p⁻¹ + r⁻¹ = 1 + q⁻¹`. The proof applies the bound to the dilates `k(ρ·)`, `f(ρ·)` of a fixed
  pair of normalized bump functions, using `(k_ρ ⋆ f_ρ)(x) = ρ^{−d} (k ⋆ f)(ρx)`
  (`convolution_dilate`) and `‖g(ρ·)‖_{L^s} = ρ^{−d/s} ‖g‖_{L^s}` (`eLpNorm_dilate`), and compares
  powers of `ρ`.
-/

open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-! ### The pointwise bound for the convolution -/

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖(k ⋆ f)(x)‖ₑ ≤ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`. -/
theorem enorm_convolution_le (k f : G → ℝ) (x : G) :
    ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ≤ ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun t ↦ ?_
  simp [eNorm_mul]

/-- For a convergent convolution of nonnegative real functions, its norm
equals the positive convolution integral in the reversed variable. -/
theorem enorm_convolution_eq_lintegral_of_nonneg {k f : G → ℝ} (x : G)
    (hk : ∀ t, 0 ≤ k t) (hf : ∀ t, 0 ≤ f t)
    (h : ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ =
      ∫⁻ y, ENNReal.ofReal (k (x - y) * f y) ∂μ := by
  have hn : ∀ t, 0 ≤ k t * f (x - t) := fun t ↦ mul_nonneg (hk _) (hf _)
  change Integrable (fun t ↦ k t * f (x - t)) μ at h
  rw [convolution_def]
  change ‖∫ t, k t * f (x - t) ∂μ‖ₑ = _
  rw [Real.eNorm_eq_ofReal (integral_nonneg hn),
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hn)]
  let F := fun y ↦ ENNReal.ofReal (k (x - y) * f y)
  have hs : (fun t ↦ ENNReal.ofReal (k t * f (x - t))) = fun t ↦ F (x - t) := by
    funext t
    simp [F]
  rw [hs]
  exact (μ.measurePreserving_sub_left x).lintegral_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding F

/-! ### Young's inequality, finite exponents -/

section Finite

variable {K F : G → ℝ≥0∞}

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow (hK : AEMeasurable K μ) (hF : AEMeasurable F μ) {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : G) :
    ∫⁻ t, K t * F (x - t) ∂μ ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) ^ (1 / q) * (∫⁻ t, K t ^ r ∂μ) ^ (1 / r - 1 / q) *
        (∫⁻ t, F t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw1 : 0 ≤ 1 / q := by positivity
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  have hFx : AEMeasurable (fun t ↦ F (x - t)) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  -- the pointwise factorization
  have hfac : ∀ t, K t * F (x - t) =
      (K t ^ r * F (x - t) ^ p) ^ (1 / q) * (K t ^ r) ^ (1 / r - 1 / q) *
        (F (x - t) ^ p) ^ (1 / p - 1 / q) := by
    intro t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hw1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e1 : K t ^ (r * (1 / q)) * F (x - t) ^ (p * (1 / q)) * K t ^ (r * (1 / r - 1 / q)) *
        F (x - t) ^ (p * (1 / p - 1 / q)) =
        (K t ^ (r * (1 / q)) * K t ^ (r * (1 / r - 1 / q))) *
          (F (x - t) ^ (p * (1 / q)) * F (x - t) ^ (p * (1 / p - 1 / q))) := by ring
    rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have e2 : r * (1 / q) + r * (1 / r - 1 / q) = 1 := by field_simp; ring
    have e3 : p * (1 / q) + p * (1 / p - 1 / q) = 1 := by field_simp; ring
    rw [e2, e3, ENNReal.rpow_one, ENNReal.rpow_one]
  -- generalized Hölder with three factors
  set f3 : Fin 3 → G → ℝ≥0∞ :=
    ![fun t ↦ K t ^ r * F (x - t) ^ p, fun t ↦ K t ^ r, fun t ↦ F (x - t) ^ p] with hf3
  set w3 : Fin 3 → ℝ := ![1 / q, 1 / r - 1 / q, 1 / p - 1 / q] with hw3def
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (f3 i) μ := by
    intro i _
    fin_cases i
    · exact (hK.pow_const r).mul (hFx.pow_const p)
    · exact hK.pow_const r
    · exact hFx.pow_const p
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w3 i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w3 i := by
    intro i _
    fin_cases i
    · exact hw1
    · exact hw2
    · exact hw3
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ hmeas hsum hnn
  rw [Fin.prod_univ_three] at h
  simp only [hf3, hw3def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  have hFint : ∫⁻ t, F (x - t) ^ p ∂μ = ∫⁻ t, F t ^ p ∂μ :=
    lintegral_sub_left_eq_self (fun t ↦ F t ^ p) x
  rw [hFint] at h
  calc ∫⁻ t, K t * F (x - t) ∂μ
      = ∫⁻ t, (K t ^ r * F (x - t) ^ p) ^ (1 / q) * (K t ^ r) ^ (1 / r - 1 / q) *
          (F (x - t) ^ p) ^ (1 / p - 1 / q) ∂μ := lintegral_congr hfac
    _ ≤ _ := by
        refine le_trans (le_of_eq ?_) h
        refine lintegral_congr fun t ↦ ?_
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- **Young's convolution inequality** (finite exponents): for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (ENNReal.ofReal q) μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set K : G → ℝ≥0∞ := fun t ↦ ‖k t‖ₑ with hKdef
  set F : G → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ with hFdef
  have hK : AEMeasurable K μ := hk.eNorm
  have hF : AEMeasurable F μ := hf.eNorm
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
  -- the norms in terms of `A`, `B`
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = A ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
      (by fun_prop),
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (by fun_prop),
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    (by fun_prop),
    ENNReal.toReal_ofReal hq.le]
  -- pointwise bound raised to the power `q`
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ≤
      (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C := by
    intro x
    have h1 := (enorm_convolution_le μ k f x).trans (lintegral_mul_le_rpow μ hK hF hp hr hq hpqr x)
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  -- the double integral by Tonelli and translation invariance
  have hprod : AEMeasurable (fun z : G × G ↦ K z.2 ^ r * F (z.1 - z.2) ^ p) (μ.prod μ) :=
    (hK.comp_snd.pow_const r).mul
      ((hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, K t ^ r * F (x - t) ^ p ∂μ = K t ^ r * B := by
      intro t
      have hm : AEMeasurable (fun x ↦ F (x - t) ^ p) μ :=
        (hF.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving).pow_const p
      rw [lintegral_const_mul'' _ hm, hB, lintegral_sub_right_eq_self (fun x ↦ F x ^ p) t]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (hK.pow_const r)]
  have hint : ∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ ≤
      A ^ (q / r) * B ^ (q / p) := by
    calc ∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ) * C :=
          lintegral_mul_const'' _ hprod.lintegral_prod_right'
      _ = A * B * C := by rw [hdouble]
      _ = A ^ (q / r) * B ^ (q / p) := by
          rw [hC]
          have e1 : A * B * (A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q)) =
              (A ^ (1 : ℝ) * A ^ ((1 / r - 1 / q) * q)) *
                (B ^ (1 : ℝ) * B ^ ((1 / p - 1 / q) * q)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
          rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
            ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
          congr 2 <;> (field_simp; ring)
  calc (∫⁻ x, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (A ^ (q / r) * B ^ (q / p)) ^ (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = A ^ (1 / r) * B ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

end Finite

/-! ### The endpoint cases -/

section Endpoints

/-- **Young's inequality, `q = ∞`** (Hölder): for conjugate exponents `1/p + 1/r = 1`,
`‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_top {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤
      eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := hpr.pos
  have hr0 : 0 < r := hpr.symm.pos
  have hK : AEMeasurable (fun t ↦ ‖k t‖ₑ) μ := hk.eNorm
  have hF : AEMeasurable (fun t ↦ ‖f t‖ₑ) μ := hf.eNorm
  have hkA : eLpNorm k (ENNReal.ofReal r) μ = (∫⁻ t, ‖k t‖ₑ ^ r ∂μ) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
      (by fun_prop),
      ENNReal.toReal_ofReal hr0.le]
  have hfB : eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ t, ‖f t‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (by fun_prop),
      ENNReal.toReal_ofReal hp0.le]
  rw [hkA, hfB, eLpNorm_exponent_top (by fun_prop)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hFx : AEMeasurable (fun t ↦ ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm (f := fun t ↦ ‖k t‖ₑ)
    (g := fun t ↦ ‖f (x - t)‖ₑ) hK hFx
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact lintegral_sub_left_eq_self (fun t ↦ ‖f t‖ₑ ^ p) x

/-- **Young's inequality, `r = ∞`, `p = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^∞} ‖f‖_{L^1}`. -/
theorem eLpNorm_convolution_le_top_left {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤ eLpNorm k ∞ μ * eLpNorm f 1 μ := by
  have hF : AEMeasurable (fun t ↦ ‖f t‖ₑ) μ := hf.eNorm
  rw [eLpNorm_exponent_top (hk.convolution _ hf), eLpNorm_exponent_top hk,
    eLpNorm_one_eq_lintegral_eNorm hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hFx : AEMeasurable (fun t ↦ ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, eLpNormEssSup k μ * ‖f (x - t)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := k) (μ := μ)] with t ht
        gcongr
    _ = eLpNormEssSup k μ * ∫⁻ t, ‖f t‖ₑ ∂μ := by
        rw [lintegral_const_mul'' _ hFx, lintegral_sub_left_eq_self (fun t ↦ ‖f t‖ₑ) x]

/-- **Young's inequality, `p = ∞`, `r = 1`**: `‖k ⋆ f‖_{L^∞} ≤ ‖k‖_{L^1} ‖f‖_{L^∞}`. -/
theorem eLpNorm_convolution_le_top_right {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ∞ μ ≤ eLpNorm k 1 μ * eLpNorm f ∞ μ := by
  have hK : AEMeasurable (fun t ↦ ‖k t‖ₑ) μ := hk.eNorm
  rw [eLpNorm_exponent_top (hk.convolution _ hf), eLpNorm_exponent_top hf,
    eLpNorm_one_eq_lintegral_eNorm hk]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le μ k f x).trans ?_
  have hae : ∀ᵐ t ∂μ, ‖f (x - t)‖ₑ ≤ eLpNormEssSup f μ :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := f) (μ := μ))
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, ‖k t‖ₑ * eLpNormEssSup f μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        gcongr
    _ = (∫⁻ t, ‖k t‖ₑ ∂μ) * eLpNormEssSup f μ := lintegral_mul_const'' _ hK

end Endpoints

/-! ### Young's inequality for exponents in `[1, ∞]` -/

section Unified

/-- **Young's convolution inequality** for exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q` (in `ℝ≥0∞`, `1/∞ = 0`): `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_of_inv_add_inv {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  -- a helper: if `1 + q⁻¹ ≤ 1` then `q = ∞`
  have hqtop : 1 + q⁻¹ ≤ 1 → q = ∞ := by
    intro h
    have h1 : q⁻¹ ≤ 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (h.trans (le_of_eq (add_zero _).symm))
      exact this
    exact ENNReal.inv_eq_zero.mp (le_antisymm h1 zero_le)
  by_cases hpt : p = ∞
  · -- `p = ∞` forces `r = 1`, `q = ∞`
    subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hrinv)
    have hr1 : r = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hr1
    exact eLpNorm_convolution_le_top_right μ hk hf
  by_cases hrt : r = ∞
  · -- `r = ∞` forces `p = 1`, `q = ∞`
    subst hrt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hpinv)
    have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hp1
    exact eLpNorm_convolution_le_top_left μ hk hf
  -- both `p`, `r` finite
  have hpR : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hrR : 1 ≤ r.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hrt hr
  have hpR0 : 0 < p.toReal := by linarith
  have hrR0 : 0 < r.toReal := by linarith
  have hsum : (p⁻¹ + r⁻¹).toReal = 1 / p.toReal + 1 / r.toReal := by
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, one_div, one_div]
  by_cases hqt : q = ∞
  · -- `q = ∞`: conjugate exponents
    subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hsum1 : 1 / p.toReal + 1 / r.toReal = 1 := by
      rw [← hsum, hpqr, ENNReal.toReal_one]
    have hp1 : 1 < p.toReal := by
      rcases eq_or_lt_of_le hpR with h | h
      · exfalso
        rw [← h, div_one] at hsum1
        have : 1 / r.toReal = 0 := by linarith
        rw [one_div, inv_eq_zero] at this
        exact hrR0.ne' this
      · exact h
    have hconj : p.toReal.HolderConjugate r.toReal := by
      rw [Real.holderConjugate_iff]
      exact ⟨hp1, by rw [← one_div, ← one_div]; exact hsum1⟩
    have h := eLpNorm_convolution_le_top μ hk hf hconj
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt] at h
  · -- all exponents finite
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, ENNReal.inv_zero, add_top] at hpqr
      exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
    have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
      rw [← hsum, hpqr, ENNReal.toReal_add one_ne_top (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
    have h := eLpNorm_convolution_le μ hk hf hpR hrR hqR0 hrel
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt, ENNReal.ofReal_toReal hqt] at h

end Unified

/-! ### Necessity of the exponent relation (scaling) -/

section Scaling

/-- The dilation `g_ρ(x) = g(ρ x)`. -/
def dilate (ρ : ℝ) (g : G → ℝ) : G → ℝ := fun x ↦ g (ρ • x)

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- A dilate of a continuous function is continuous. -/
theorem continuous_dilate {ρ : ℝ} {g : G → ℝ} (hg : Continuous g) : Continuous (dilate ρ g) :=
  hg.comp (continuous_const.smul continuous_id)

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- A dilate of a compactly supported function has compact support. -/
theorem hasCompactSupport_dilate {ρ : ℝ} (hρ : ρ ≠ 0) {g : G → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (dilate ρ g) :=
  hg.comp_smul hρ

/-- **`L^s` scaling**: `‖g(ρ ·)‖_{L^s} = (ρ^d)^{−1/s} ‖g‖_{L^s}` (`d = dim G`). -/
theorem eLpNorm_dilate {ρ : ℝ} (hρ : 0 < ρ) {g : G → ℝ} (hg : AEStronglyMeasurable g μ)
    (s : ℝ≥0∞) :
    eLpNorm (dilate ρ g) s μ =
      ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ (1 / s).toReal * eLpNorm g s μ := by
  have hmap : Measure.map (ρ • ·) μ = ENNReal.ofReal (|(ρ ^ Module.finrank ℝ G)⁻¹|) • μ :=
    Measure.map_addHaar_smul μ hρ.ne'
  have hg' : AEStronglyMeasurable g (Measure.map (ρ • ·) μ) := by
    rw [hmap]
    exact hg.smul_measure _
  have h := eLpNorm_map_measure (p := s) hg' (measurable_const_smul ρ).aemeasurable
  have hc : ENNReal.ofReal (|(ρ ^ Module.finrank ℝ G)⁻¹|) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_of_pos (by positivity)]
    positivity
  rw [hmap, eLpNorm_smul_measure_of_ne_zero hc g s μ, smul_eq_mul,
    abs_of_pos (by positivity)] at h
  exact h.symm

/-- **Dilation of a convolution**: `(k_ρ ⋆ f_ρ)(x) = ρ^{−d} (k ⋆ f)(ρ x)`. -/
theorem convolution_dilate (ρ : ℝ) (k f : G → ℝ) (x : G) :
    (dilate ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] dilate ρ f) x =
      |(ρ ^ Module.finrank ℝ G)⁻¹| • (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (ρ • x) := by
  simp only [convolution_def, dilate, ContinuousLinearMap.lsmul_apply, smul_eq_mul, smul_sub]
  exact Measure.integral_comp_smul μ (fun s ↦ k s * f (ρ • x - s)) ρ

/-- The convolution of two dilates is a multiple of the dilate of the convolution. -/
theorem convolution_dilate_eq (ρ : ℝ) (k f : G → ℝ) :
    (dilate ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] dilate ρ f) =
      |(ρ ^ Module.finrank ℝ G)⁻¹| • dilate ρ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
  funext x
  rw [convolution_dilate]
  rfl

/-- `‖k_ρ ⋆ f_ρ‖_{L^q} = ρ^{−d} (ρ^d)^{−1/q} ‖k ⋆ f‖_{L^q}`. -/
theorem eLpNorm_convolution_dilate {ρ : ℝ} (hρ : 0 < ρ) (k f : G → ℝ)
    (hkf : AEStronglyMeasurable (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) μ) (q : ℝ≥0∞) :
    eLpNorm (dilate ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] dilate ρ f) q μ =
      ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) *
        (ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ (1 / q).toReal *
          eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ) := by
  rw [convolution_dilate_eq, eLpNorm_const_smul, eLpNorm_dilate μ hρ hkf,
    Real.eNorm_eq_ofReal_abs, abs_abs, abs_of_pos (by positivity)]

/-- A real power `r ^ e` bounded above on `(0, ∞)` has exponent `e = 0`. -/
theorem rpow_exponent_eq_zero_of_bounded_above {e M : ℝ} (h : ∀ r : ℝ, 0 < r → r ^ e ≤ M) :
    e = 0 := by
  by_contra he
  have hM : 0 ≤ M := (Real.rpow_nonneg zero_le_one e).trans (h 1 one_pos)
  have h1 := h ((M + 1) ^ e⁻¹) (Real.rpow_pos_of_pos (by linarith) _)
  rw [Real.rpow_inv_rpow (by linarith) he] at h1
  linarith

end Scaling

section Necessity

variable [Nontrivial G]

/-- The normalized bump `g = φ.normed μ` with `φ` the standard bump of radii `1 < 2`. -/
noncomputable def bump (μ : Measure G) : G → ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : G)).normed μ

omit [μ.IsAddHaarMeasure] [Nontrivial G] [BorelSpace G] in
/-- The bump function is continuous. -/
theorem continuous_bump : Continuous (bump μ) := ContDiffBump.continuous_normed _

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The bump function has compact support. -/
theorem hasCompactSupport_bump [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    HasCompactSupport (bump μ) :=
  ContDiffBump.hasCompactSupport_normed _

omit [μ.IsAddHaarMeasure] [Nontrivial G] [BorelSpace G] in
/-- The bump function is nonnegative. -/
theorem bump_nonneg (x : G) : 0 ≤ bump μ x := ContDiffBump.nonneg_normed _ x

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The bump function has integral `1`. -/
theorem integral_bump [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    ∫ x, bump μ x ∂μ = 1 := ContDiffBump.integral_normed _

omit [μ.IsAddHaarMeasure] [Nontrivial G] [BorelSpace G] in
/-- The bump function is even. -/
theorem bump_neg (x : G) : bump μ (-x) = bump μ x := ContDiffBump.normed_neg _ x

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The bump function is nonzero exactly on the open ball of radius `2`. -/
theorem support_bump [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    Function.support (bump μ) = Metric.ball (0 : G) 2 :=
  ContDiffBump.support_normed_eq _

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The bump function is in every `L^s`. -/
theorem memLp_bump [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (s : ℝ≥0∞) : MemLp (bump μ) s μ :=
  (continuous_bump μ).memLp_of_hasCompactSupport (hasCompactSupport_bump μ)

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- `‖g‖_{L^s} ≠ 0`, since `∫ g = 1`. -/
theorem eLpNorm_bump_ne_zero [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (s : ℝ≥0∞) (hs : s ≠ 0) : eLpNorm (bump μ) s μ ≠ 0 := by
  intro h
  rw [eLpNorm_eq_zero_iff hs] at h
  have := integral_eq_zero_of_ae h
  rw [integral_bump] at this
  exact one_ne_zero this

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The convolution of the bump function with itself is continuous. -/
theorem continuous_bump_convolution [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    Continuous (bump μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] bump μ) :=
  HasCompactSupport.continuous_convolution_right _ (hasCompactSupport_bump μ)
    (continuous_bump μ).locallyIntegrable (continuous_bump μ)

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- The convolution of the bump function with itself has compact support. -/
theorem hasCompactSupport_bump_convolution [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    HasCompactSupport (bump μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] bump μ) :=
  HasCompactSupport.convolution _ (hasCompactSupport_bump μ) (hasCompactSupport_bump μ)

omit [Nontrivial G] [μ.IsAddHaarMeasure] in
/-- `(g ⋆ g)(0) = ∫ g² > 0`. -/
theorem bump_convolution_zero_pos [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    0 < (bump μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] bump μ) 0 := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub, bump_neg]
  have hnn : 0 ≤ fun t ↦ bump μ t * bump μ t := fun t ↦
    mul_nonneg (bump_nonneg μ t) (bump_nonneg μ t)
  have hint : Integrable (fun t ↦ bump μ t * bump μ t) μ :=
    ((continuous_bump μ).mul (continuous_bump μ)).integrable_of_hasCompactSupport
      (hasCompactSupport_bump μ).mul_left
  rw [integral_pos_iff_support_of_nonneg hnn hint, Function.support_mul, Set.inter_self,
    support_bump]
  exact Metric.measure_ball_pos μ 0 two_pos

omit [Nontrivial G] in
/-- The convolution of the bump function with itself has nonzero `L^q` norm. -/
theorem eLpNorm_bump_convolution_ne_zero (q : ℝ≥0∞) (hq : q ≠ 0) :
    eLpNorm (bump μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] bump μ) q μ ≠ 0 := by
  intro h
  rw [eLpNorm_eq_zero_iff hq] at h
  have h' := ((continuous_bump_convolution μ).ae_eq_iff_eq μ continuous_zero).mp h
  have := bump_convolution_zero_pos μ
  rw [h'] at this
  exact lt_irrefl _ this

omit [Nontrivial G] in
/-- The convolution of the bump function with itself is in every `L^q`. -/
theorem memLp_bump_convolution (q : ℝ≥0∞) :
    MemLp (bump μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] bump μ) q μ :=
  (continuous_bump_convolution μ).memLp_of_hasCompactSupport (hasCompactSupport_bump_convolution μ)

/-- **Necessity of `1/p + 1/r = 1 + 1/q`.** If `‖k ⋆ f‖_{L^q} ≤ C ‖k‖_{L^r} ‖f‖_{L^p}` for all
`k ∈ L^r`, `f ∈ L^p` (exponents in `[1, ∞]`), then `p⁻¹ + r⁻¹ = 1 + q⁻¹`. -/
theorem inv_add_inv_eq_of_convolution_bound {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 1 ≤ q)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k f : G → ℝ, MemLp k r μ → MemLp f p μ →
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) q μ ≤
        ENNReal.ofReal C * (eLpNorm k r μ * eLpNorm f p μ)) :
    p⁻¹ + r⁻¹ = 1 + q⁻¹ := by
  have hd : 0 < Module.finrank ℝ G := Module.finrank_pos
  set g := bump μ with hg
  set c := g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g with hc
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  set a := (1 / p).toReal with ha_def
  set b := (1 / r).toReal with hb_def
  set e := (1 / q).toReal with he_def
  set M := (eLpNorm g p μ).toReal with hM_def
  set M' := (eLpNorm g r μ).toReal with hM'_def
  set N := (eLpNorm c q μ).toReal with hN_def
  have hM : 0 < M :=
    ENNReal.toReal_pos (eLpNorm_bump_ne_zero μ p hp0) (memLp_bump μ p).eLpNorm_ne_top
  have hM' : 0 < M' :=
    ENNReal.toReal_pos (eLpNorm_bump_ne_zero μ r hr0) (memLp_bump μ r).eLpNorm_ne_top
  have hN : 0 < N :=
    ENNReal.toReal_pos (eLpNorm_bump_convolution_ne_zero μ q hq0)
      (memLp_bump_convolution μ q).eLpNorm_ne_top
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  -- Step 1: the scaled inequality, in real numbers, with `s = ρ^d`
  have key : ∀ ρ : ℝ, 0 < ρ →
      (ρ ^ Module.finrank ℝ G)⁻¹ * (((ρ ^ Module.finrank ℝ G)⁻¹) ^ e * N) ≤
        C * (((ρ ^ Module.finrank ℝ G)⁻¹) ^ b * M' * (((ρ ^ Module.finrank ℝ G)⁻¹) ^ a * M)) := by
    intro ρ hρ
    have hs : 0 < ρ ^ Module.finrank ℝ G := pow_pos hρ _
    have hsi : 0 < (ρ ^ Module.finrank ℝ G)⁻¹ := inv_pos.mpr hs
    have hk : MemLp (dilate ρ g) r μ :=
      (continuous_dilate (continuous_bump μ)).memLp_of_hasCompactSupport
        (hasCompactSupport_dilate hρ.ne' (hasCompactSupport_bump μ))
    have hf : MemLp (dilate ρ g) p μ :=
      (continuous_dilate (continuous_bump μ)).memLp_of_hasCompactSupport
        (hasCompactSupport_dilate hρ.ne' (hasCompactSupport_bump μ))
    have h1 := h _ _ hk hf
    rw [eLpNorm_convolution_dilate μ hρ g g (continuous_bump_convolution μ).aestronglyMeasurable,
      eLpNorm_dilate μ hρ (continuous_bump μ).aestronglyMeasurable,
      eLpNorm_dilate μ hρ (continuous_bump μ).aestronglyMeasurable] at h1
    have hne : ENNReal.ofReal C * (ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ b * eLpNorm g r μ *
        (ENNReal.ofReal ((ρ ^ Module.finrank ℝ G)⁻¹) ^ a * eLpNorm g p μ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hb0 ENNReal.ofReal_ne_top)
          (memLp_bump μ r).eLpNorm_ne_top)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha0 ENNReal.ofReal_ne_top)
          (memLp_bump μ p).eLpNorm_ne_top))
    have h2 := ENNReal.toReal_mono hne h1
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal hsi.le] at h2
    exact h2
  -- Step 2: `ρ^{d (a + b - 1 - e)} ≤ C M M' / N`
  have key2 : ∀ ρ : ℝ, 0 < ρ →
      ρ ^ ((Module.finrank ℝ G : ℝ) * (a + b - 1 - e)) ≤ C * M * M' / N := by
    intro ρ hρ
    set s := ρ ^ Module.finrank ℝ G with hs_def
    have hs : 0 < s := pow_pos hρ _
    have h1 := key ρ hρ
    have hsa : 0 < s ^ a := Real.rpow_pos_of_pos hs a
    have hsb : 0 < s ^ b := Real.rpow_pos_of_pos hs b
    have hse : 0 < s ^ e := Real.rpow_pos_of_pos hs e
    rw [Real.inv_rpow hs.le, Real.inv_rpow hs.le, Real.inv_rpow hs.le] at h1
    -- multiply through by `s^a s^b`
    have h2 : s ^ a * s ^ b * s⁻¹ * (s ^ e)⁻¹ * N ≤ C * M * M' := by
      have := mul_le_mul_of_nonneg_left h1 (mul_pos hsa hsb).le
      calc s ^ a * s ^ b * s⁻¹ * (s ^ e)⁻¹ * N
          = s ^ a * s ^ b * (s⁻¹ * ((s ^ e)⁻¹ * N)) := by ring
        _ ≤ s ^ a * s ^ b * (C * ((s ^ b)⁻¹ * M' * ((s ^ a)⁻¹ * M))) := this
        _ = C * M * M' := by field_simp
    have h3 : s ^ a * s ^ b * s⁻¹ * (s ^ e)⁻¹ =
        ρ ^ ((Module.finrank ℝ G : ℝ) * (a + b - 1 - e)) := by
      rw [Real.rpow_mul hρ.le, Real.rpow_natCast, ← hs_def, ← Real.rpow_neg_one s,
        ← Real.rpow_neg hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
    rw [h3] at h2
    rw [le_div_iff₀ hN]
    exact h2
  -- Step 3: the exponent vanishes
  have hexp : (Module.finrank ℝ G : ℝ) * (a + b - 1 - e) = 0 :=
    rpow_exponent_eq_zero_of_bounded_above key2
  have hd' : (Module.finrank ℝ G : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hreal : a + b = 1 + e := by
    have := (mul_eq_zero.mp hexp).resolve_left hd'
    linarith
  -- Step 4: back to `ℝ≥0∞`
  have hpinv : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
  have hrinv : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hr0
  have hqinv : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hpinv, hrinv⟩)
    (ENNReal.add_ne_top.mpr ⟨one_ne_top, hqinv⟩), ENNReal.toReal_add hpinv hrinv,
    ENNReal.toReal_add one_ne_top hqinv, ENNReal.toReal_one]
  simp only [ha_def, hb_def, he_def, one_div] at hreal
  exact hreal

end Necessity

/-- The `L^q` bound for the positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` of two nonnegative
functions (the integrated form of Young's inequality):
`∫⁻ (∫⁻ K(t) F(x−t) dt)^q dx ≤ (∫⁻ K^r)^{q/r} (∫⁻ F^p)^{q/p}`. -/
theorem lintegral_rpow_lintegral_mul_le {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ ≤
      (∫⁻ t, K t ^ r ∂μ) ^ (q / r) * (∫⁻ t, F t ^ p ∂μ) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ≤ (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C := by
    intro x
    have h1 := lintegral_mul_le_rpow μ hK hF hp hr hq hpqr x
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  have hprod : AEMeasurable (fun z : G × G ↦ K z.2 ^ r * F (z.1 - z.2) ^ p) (μ.prod μ) :=
    (hK.comp_snd.pow_const r).mul
      ((hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, K t ^ r * F (x - t) ^ p ∂μ = K t ^ r * B := by
      intro t
      have hm : AEMeasurable (fun x ↦ F (x - t) ^ p) μ :=
        (hF.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving).pow_const p
      rw [lintegral_const_mul'' _ hm, hB, lintegral_sub_right_eq_self (fun x ↦ F x ^ p) t]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (hK.pow_const r)]
  calc ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ
      ≤ ∫⁻ x, (∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, ∫⁻ t, K t ^ r * F (x - t) ^ p ∂μ ∂μ) * C :=
        lintegral_mul_const'' _ hprod.lintegral_prod_right'
    _ = A * B * C := by rw [hdouble]
    _ = A ^ (q / r) * B ^ (q / p) := by
        rw [hC]
        have e1 : A * B * (A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q)) =
            (A ^ (1 : ℝ) * A ^ ((1 / r - 1 / q) * q)) *
              (B ^ (1 : ℝ) * B ^ ((1 / p - 1 / q) * q)) := by
          rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
        rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)]
        congr 2 <;> (field_simp; ring)

omit [μ.IsAddHaarMeasure] in
/-- The positive convolution `x ↦ ∫⁻ K(t) F(x − t) dt` is a.e.-measurable. -/
theorem aemeasurable_lintegral_mul_sub [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) :
    AEMeasurable (fun x ↦ ∫⁻ t, K t * F (x - t) ∂μ) μ := by
  have hprod : AEMeasurable (fun z : G × G ↦ K z.2 * F (z.1 - z.2)) (μ.prod μ) :=
    hK.comp_snd.mul (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
  exact hprod.lintegral_prod_right'

/-- For `k ∈ L^r`, `f ∈ L^p` with `1/p + 1/r = 1 + 1/q` (`q < ∞`), the convolution integral
`∫ k(t) f(x − t) dt` converges for a.e. `x`. -/
theorem ae_convolutionExistsAt {k f : G → ℝ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (hkr : ∫⁻ t, ‖k t‖ₑ ^ r ∂μ ≠ ∞)
    (hfp : ∫⁻ t, ‖f t‖ₑ ^ p ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
  have hK : AEMeasurable (fun t ↦ ‖k t‖ₑ) μ := hk.eNorm
  have hF : AEMeasurable (fun t ↦ ‖f t‖ₑ) μ := hf.eNorm
  have hmeas := aemeasurable_lintegral_mul_sub μ hK hF
  have hfin : ∫⁻ x, (∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ) ^ q ∂μ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_rpow_lintegral_mul_le μ hK hF hp hr hq hpqr) ?_)
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hkr)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfp)
  have hae := ae_lt_top' (hmeas.pow_const q) hfin
  filter_upwards [hae] with x hx
  refine ⟨hk.convolution_integrand_snd _ hf x, ?_⟩
  rw [HasFiniteIntegral]
  have hlt : ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos hq] at hx
    exact lt_irrefl _ hx
  refine lt_of_le_of_lt (le_of_eq ?_) hlt
  refine lintegral_congr fun t ↦ ?_
  simp [eNorm_mul]

/-- Positive convolution as a lower integral almost everywhere under the finite-exponent
Young hypotheses. -/
theorem ae_enorm_convolution_eq_lintegral_of_nonneg {k f : G → ℝ} {p r q : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q)
    (hk : MemLp k (ENNReal.ofReal r) μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hk₀ : ∀ t, 0 ≤ k t) (hf₀ : ∀ t, 0 ≤ f t) :
    ∀ᵐ x ∂μ, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x‖ₑ =
      ∫⁻ y, ENNReal.ofReal (k (x - y) * f y) ∂μ := by
  have hfinite {g : G → ℝ} {a : ℝ} (ha : 0 < a)
      (hg : MemLp g (ENNReal.ofReal a) μ) : (∫⁻ t, ‖g t‖ₑ ^ a ∂μ) ≠ ⊤ := by
    have h := hg.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [ha]) (by simp)
      hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal ha.le] at h
    intro htop
    exact h (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr ha)])
  filter_upwards [ae_convolutionExistsAt μ hk.aestronglyMeasurable hf.aestronglyMeasurable
    hp hr hq hpqr (hfinite (by linarith) hk) (hfinite (by linarith) hf)] with x hx
  exact enorm_convolution_eq_lintegral_of_nonneg μ x hk₀ hf₀ hx

end YoungConvolution

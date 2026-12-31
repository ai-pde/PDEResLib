import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Young's convolution inequality for vector-valued functions and bilinear pairings

Let `G` be a finite-dimensional real normed space with an additive Haar measure `μ`. Young's
inequality is proved for Mathlib's general convolution `k ⋆[L, μ] f = ∫ L (k t) (f (· − t)) dμ(t)`
with an arbitrary continuous bilinear map `L : E →L[ℝ] F →L[ℝ] E'`, with the factor `‖L‖`. The
real-valued case is in `YoungInequality.lean`.

* `YoungConvolution.eLpNorm_convolution_le_bilin` — for `p, r, q ∈ [1, ∞]` with
  `1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`;
* `YoungConvolution.eLpNorm_convolution_mul_le` — the complex-valued case `L = mul ℂ ℂ`
  (`‖mul ℂ ℂ‖ ≤ 1`): `‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}` for `k, f : G → ℂ`;
* `YoungConvolution.convolution_mul_apply` — `(k ⋆ f)(x) = ∫ k(x − y) f(y) dy`, the form in which
  convolutions appear in the Fourier-analytic modules.

The proofs only use the pointwise bound `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`
(`enorm_convolution_le_bilin`) and the `ℝ≥0∞`-valued positive Young inequality
`YoungConvolution.lintegral_rpow_lintegral_mul_le` (finite exponents), resp. Hölder and the
translation invariance of `μ` (endpoints). The positive inequality is the three-factor Hölder
inequality (`ENNReal.lintegral_prod_norm_pow_le`) applied pointwise to
`K(t) F(x−t) = (K(t)^r F(x−t)^p)^{1/q} (K(t)^r)^{1/r−1/q} (F(x−t)^p)^{1/p−1/q}`, followed by Tonelli
and translation invariance.
-/

open MeasureTheory ENNReal Filter
open scoped ENNReal Convolution

namespace YoungConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-! ### The positive convolution -/

/-- The pointwise three-factor Hölder inequality behind Young's inequality. -/
theorem lintegral_mul_le_rpow {K F : G → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hF : AEMeasurable F μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) (x : G) :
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

variable {E F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] F →L[ℝ] E')

/-! ### The pointwise bound -/

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖L a b‖ₑ ≤ ‖L‖ₑ ‖a‖ₑ ‖b‖ₑ`. -/
theorem enorm_bilin_apply_le (a : E) (b : F) : ‖L a b‖ₑ ≤ ‖L‖ₑ * (‖a‖ₑ * ‖b‖ₑ) := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  exact L.le_opNorm₂ a b

omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- `‖(k ⋆[L] f)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ ‖k(t)‖ₑ ‖f(x − t)‖ₑ dt`. -/
theorem enorm_convolution_le_bilin (k : G → E) (f : G → F) (x : G) :
    ‖(k ⋆[L, μ] f) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ := by
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_mono fun t ↦ enorm_bilin_apply_le L _ _

/-! ### Finite exponents -/

/-- **Young's inequality for bilinear pairings, finite exponents**: for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`, `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_of_real {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) {p r q : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (k ⋆[L, μ] f) (ENNReal.ofReal q) μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  set K : G → ℝ≥0∞ := fun t ↦ ‖k t‖ₑ with hKdef
  set F : G → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ with hFdef
  have hK : AEMeasurable K μ := hk.eNorm
  have hF : AEMeasurable F μ := hf.eNorm
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, F t ^ p ∂μ with hB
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
  have hpt : ∀ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ≤ ‖L‖ₑ ^ q * (∫⁻ t, K t * F (x - t) ∂μ) ^ q := by
    intro x
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact ENNReal.rpow_le_rpow (enorm_convolution_le_bilin μ L k f x) hq.le
  have hint : ∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ ≤ ‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p)) := by
    calc ∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ
        ≤ ∫⁻ x, ‖L‖ₑ ^ q * (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ := lintegral_mono hpt
      _ = ‖L‖ₑ ^ q * ∫⁻ x, (∫⁻ t, K t * F (x - t) ∂μ) ^ q ∂μ := lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top)
      _ ≤ ‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p)) := by
          gcongr
          exact lintegral_rpow_lintegral_mul_le μ hK hF hp hr hq hpqr
  calc (∫⁻ x, ‖(k ⋆[L, μ] f) x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (‖L‖ₑ ^ q * (A ^ (q / r) * B ^ (q / p))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ‖L‖ₑ * (A ^ (1 / r) * B ^ (1 / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        congr 3 <;> field_simp

/-! ### Endpoints -/

/-- **`q = ∞`** (Hölder): for conjugate exponents `1/p + 1/r = 1`,
`‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin_top {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r : ℝ} (hpr : p.HolderConjugate r) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤
      ‖L‖ₑ * (eLpNorm k (ENNReal.ofReal r) μ * eLpNorm f (ENNReal.ofReal p) μ) := by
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
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hFx : AEMeasurable (fun t ↦ ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm (f := fun t ↦ ‖k t‖ₑ)
    (g := fun t ↦ ‖f (x - t)‖ₑ) hK hFx
  simp only [Pi.mul_apply] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact lintegral_sub_left_eq_self (fun t ↦ ‖f t‖ₑ ^ p) x

/-- **`r = ∞`, `p = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L^∞} ‖f‖_{L¹}`. -/
theorem eLpNorm_convolution_le_bilin_top_left {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k ∞ μ * eLpNorm f 1 μ) := by
  have hF : AEMeasurable (fun t ↦ ‖f t‖ₑ) μ := hf.eNorm
  rw [eLpNorm_exponent_top (hk.convolution _ hf), eLpNorm_exponent_top hk,
    eLpNorm_one_eq_lintegral_eNorm hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hFx : AEMeasurable (fun t ↦ ‖f (x - t)‖ₑ) μ :=
    hF.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, eLpNormEssSup k μ * ‖f (x - t)‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_le_eLpNormEssSup (f := k) (μ := μ)] with t ht
        gcongr
    _ = eLpNormEssSup k μ * ∫⁻ t, ‖f t‖ₑ ∂μ := by
        rw [lintegral_const_mul'' _ hFx, lintegral_sub_left_eq_self (fun t ↦ ‖f t‖ₑ) x]

/-- **`p = ∞`, `r = 1`**: `‖k ⋆[L] f‖_{L^∞} ≤ ‖L‖ ‖k‖_{L¹} ‖f‖_{L^∞}`. -/
theorem eLpNorm_convolution_le_bilin_top_right {k : G → E} {f : G → F}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (k ⋆[L, μ] f) ∞ μ ≤ ‖L‖ₑ * (eLpNorm k 1 μ * eLpNorm f ∞ μ) := by
  have hK : AEMeasurable (fun t ↦ ‖k t‖ₑ) μ := hk.eNorm
  rw [eLpNorm_exponent_top (hk.convolution _ hf), eLpNorm_exponent_top hf,
    eLpNorm_one_eq_lintegral_eNorm hk]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  refine (enorm_convolution_le_bilin μ L k f x).trans ?_
  gcongr
  have hae : ∀ᵐ t ∂μ, ‖f (x - t)‖ₑ ≤ eLpNormEssSup f μ :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae
      (ae_le_eLpNormEssSup (f := f) (μ := μ))
  calc ∫⁻ t, ‖k t‖ₑ * ‖f (x - t)‖ₑ ∂μ ≤ ∫⁻ t, ‖k t‖ₑ * eLpNormEssSup f μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        gcongr
    _ = (∫⁻ t, ‖k t‖ₑ ∂μ) * eLpNormEssSup f μ := lintegral_mul_const'' _ hK

/-! ### The unified statement -/

/-- **Young's convolution inequality for bilinear pairings**, exponents `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q`: `‖k ⋆[L] f‖_{L^q} ≤ ‖L‖ ‖k‖_{L^r} ‖f‖_{L^p}`. -/
theorem eLpNorm_convolution_le_bilin {k : G → E} {f : G → F} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[L, μ] f) q μ ≤ ‖L‖ₑ * (eLpNorm k r μ * eLpNorm f p μ) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hpinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hrinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
  have hqtop : 1 + q⁻¹ ≤ 1 → q = ∞ := by
    intro h
    have h1 : q⁻¹ ≤ 0 := by
      have := (ENNReal.add_le_add_iff_left one_ne_top).mp (h.trans (le_of_eq (add_zero _).symm))
      exact this
    exact ENNReal.inv_eq_zero.mp (le_antisymm h1 zero_le)
  by_cases hpt : p = ∞
  · subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hrinv)
    have hr1 : r = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hr1
    exact eLpNorm_convolution_le_bilin_top_right μ L hk hf
  by_cases hrt : r = ∞
  · subst hrt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hq : q = ∞ := hqtop (hpqr ▸ hpinv)
    have hp1 : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpqr
      exact ENNReal.inv_eq_one.mp hpqr
    subst hq; subst hp1
    exact eLpNorm_convolution_le_bilin_top_left μ L hk hf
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
  · subst hqt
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
    have h := eLpNorm_convolution_le_bilin_top μ L hk hf hconj
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt] at h
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, ENNReal.inv_zero, add_top] at hpqr
      exact absurd hpqr (ne_of_lt (lt_of_le_of_lt (add_le_add hpinv hrinv) (by simp)))
    have hqR0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    have hrel : 1 / p.toReal + 1 / r.toReal = 1 + 1 / q.toReal := by
      rw [← hsum, hpqr, ENNReal.toReal_add one_ne_top (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_one, ENNReal.toReal_inv, one_div]
    have h := eLpNorm_convolution_le_bilin_of_real μ L hk hf hpR hrR hqR0 hrel
    rwa [ENNReal.ofReal_toReal hrt, ENNReal.ofReal_toReal hpt, ENNReal.ofReal_toReal hqt] at h

/-! ### Complex-valued functions -/

/-- **Young's inequality for complex-valued functions**: for `k, f : G → ℂ` and exponents
`p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`,
`‖k ⋆ f‖_{L^q} ≤ ‖k‖_{L^r} ‖f‖_{L^p}`, where `(k ⋆ f)(x) = ∫ k(t) f(x − t) dt`. -/
theorem eLpNorm_convolution_mul_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  refine (eLpNorm_convolution_le_bilin μ (ContinuousLinearMap.mul ℝ ℂ) hk hf hp hr hpqr).trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
      _ = 1 := ENNReal.ofReal_one
  calc ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * (eLpNorm k r μ * eLpNorm f p μ)
      ≤ 1 * (eLpNorm k r μ * eLpNorm f p μ) := by gcongr
    _ = eLpNorm k r μ * eLpNorm f p μ := one_mul _

/-- The complex convolution `∫ k(x − y) f(y) dy` in the "`x − y` in the kernel" form equals
Mathlib's `k ⋆[mul ℝ ℂ] f`. -/
theorem convolution_mul_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ := by
  rw [convolution_def]
  change ∫ t, k t * f (x - t) ∂μ = _
  rw [← integral_sub_left_eq_self (fun t ↦ k t * f (x - t)) μ x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change k (x - y) * f (x - (x - y)) = k (x - y) * f y
  rw [_root_.sub_sub_cancel]


omit [NormedSpace ℝ G] [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The `ℂ`-bilinear and `ℝ`-bilinear multiplication pairings define the same convolution. -/
theorem convolution_mulC_eq (k f : G → ℂ) :
    k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f = k ⋆[ContinuousLinearMap.mul ℝ ℂ, μ] f := by
  funext x
  rw [convolution_def, convolution_def]
  rfl

/-- **Young's inequality for complex-valued functions**, with Mathlib's `ℂ`-bilinear pairing
`mul ℂ ℂ` (the one appearing in `Real.fourier_mul_convolution_eq`). -/
theorem eLpNorm_convolution_mulC_le {k f : G → ℂ} (hk : AEStronglyMeasurable k μ)
    (hf : AEStronglyMeasurable f μ) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) q μ ≤ eLpNorm k r μ * eLpNorm f p μ := by
  rw [convolution_mulC_eq]
  exact eLpNorm_convolution_mul_le μ hk hf hp hr hpqr

/-- `(k ⋆[mul ℂ ℂ] f)(x) = ∫ k(x − y) f(y) dy`. -/
theorem convolution_mulC_apply (k f : G → ℂ) (x : G) :
    (k ⋆[ContinuousLinearMap.mul ℂ ℂ, μ] f) x = ∫ y, k (x - y) * f y ∂μ := by
  rw [convolution_mulC_eq, convolution_mul_apply]

end YoungConvolution

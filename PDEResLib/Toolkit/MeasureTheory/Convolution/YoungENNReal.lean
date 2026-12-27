import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungInequality

/-!
# Young's convolution inequality for `ℝ≥0∞`-valued functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`. For
`K, G : E → ℝ≥0∞` and real exponents `1 ≤ p, r`, `0 < q` with `1/p + 1/r = 1 + 1/q`,

  `‖∫ K(t) G(· - t) dt‖_{L^q} ≤ ‖K‖_{L^r} ‖G‖_{Lᵖ}`,

with lower integrals throughout, so no integrability is assumed. The pointwise three-factor
Hölder step is `YoungConvolution.lintegral_mul_le_rpow`
(`Toolkit/MeasureTheory/Convolution/YoungInequality.lean`).

## Main results

* `PDEResLib.eLpNorm_lintegral_mul_sub_le`: Young's convolution inequality for lower integrals.
  The case `p = q = 2`, `r = 1` is `PDEResLib.eLpNorm_two_lintegral_mul_sub_le`
  (`Sobolev/Bessel/Products/Basic.lean`), squared `PDEResLib.lintegral_convolution_sq_le`
  (`Sobolev/Bessel/Products/Multiplication.lean`).
* `PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le`: the case `r = 1` for `1 ≤ p ≤ ∞`, under an a.e.
  pointwise bound `‖F x‖ ≤ ∫ K (x - y) ‖g y‖ dμ(y)` with vector-valued `F`, `g`:
  `‖F‖_{Lᵖ} ≤ (∫ K) ‖g‖_{Lᵖ}`.
* `PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul` (any measure space): Hölder for a positive
  kernel, `(∫ k g)^q ≤ (∫ k)^{q-1} ∫ k g^q` for `q ≥ 1`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Young's convolution inequality for lower integrals**: for `K, G : E → ℝ≥0∞`, `1 ≤ p, r`,
`0 < q` with `1/p + 1/r = 1 + 1/q`, the function `x ↦ ∫ K(t) G(x - t) dt` satisfies
`‖∫ K(t) G(· - t) dt‖_{L^q} ≤ ‖K‖_{L^r} ‖G‖_{Lᵖ}`. No integrability is assumed. -/
theorem eLpNorm_lintegral_mul_sub_le {K G : E → ℝ≥0∞} (hK : AEMeasurable K μ)
    (hG : AEMeasurable G μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    eLpNorm (fun x => ∫⁻ t, K t * G (x - t) ∂μ) (ENNReal.ofReal q) μ ≤
      eLpNorm K (ENNReal.ofReal r) μ * eLpNorm G (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
  have hw2 : 0 ≤ 1 / r - 1 / q := by linarith
  have hw3 : 0 ≤ 1 / p - 1 / q := by linarith
  set A := ∫⁻ t, K t ^ r ∂μ with hA
  set B := ∫⁻ t, G t ^ p ∂μ with hB
  have hKG := hK.comp_snd.mul (hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
  have hm : AEStronglyMeasurable (fun x => ∫⁻ t, K t * G (x - t) ∂μ) μ :=
    hKG.lintegral_prod_right'.aestronglyMeasurable
  have hKA : eLpNorm K (ENNReal.ofReal r) μ = A ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top
      hK.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
    rfl
  have hGB : eLpNorm G (ENNReal.ofReal p) μ = B ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    rfl
  rw [hKA, hGB, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  set C := A ^ ((1 / r - 1 / q) * q) * B ^ ((1 / p - 1 / q) * q) with hC
  have hpt : ∀ x, (∫⁻ t, K t * G (x - t) ∂μ) ^ q ≤ (∫⁻ t, K t ^ r * G (x - t) ^ p ∂μ) * C := by
    intro x
    refine (ENNReal.rpow_le_rpow
      (YoungConvolution.lintegral_mul_le_rpow μ hK hG hp hr hq hpqr x) hq.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, hC, mul_assoc]
  have hprod : AEMeasurable (fun z : E × E => K z.2 ^ r * G (z.1 - z.2) ^ p) (μ.prod μ) :=
    (hK.comp_snd.pow_const r).mul
      ((hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).pow_const p)
  have hdouble : ∫⁻ x, ∫⁻ t, K t ^ r * G (x - t) ^ p ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ t, ∫⁻ x, K t ^ r * G (x - t) ^ p ∂μ = K t ^ r * B := by
      intro t
      have hm : AEMeasurable (fun x => G (x - t) ^ p) μ :=
        (hG.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving).pow_const p
      rw [lintegral_const_mul'' _ hm, hB, lintegral_sub_right_eq_self (fun x => G x ^ p) t]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (hK.pow_const r)]
  have hint : ∫⁻ x, (∫⁻ t, K t * G (x - t) ∂μ) ^ q ∂μ ≤ A ^ (q / r) * B ^ (q / p) := by
    calc ∫⁻ x, (∫⁻ t, K t * G (x - t) ∂μ) ^ q ∂μ
        ≤ ∫⁻ x, (∫⁻ t, K t ^ r * G (x - t) ^ p ∂μ) * C ∂μ := lintegral_mono hpt
      _ = (∫⁻ x, ∫⁻ t, K t ^ r * G (x - t) ^ p ∂μ ∂μ) * C :=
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
  calc (∫⁻ x, (∫⁻ t, K t * G (x - t) ∂μ) ^ q ∂μ) ^ (1 / q)
      ≤ (A ^ (q / r) * B ^ (q / p)) ^ (1 / q) := ENNReal.rpow_le_rpow hint (by positivity)
    _ = A ^ (1 / r) * B ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- Hölder for the kernel: `(∫ k g)^q ≤ (∫ k)^{q-1} ∫ k g^q` for `q ≥ 1`. -/
theorem lintegral_mul_rpow_le_lintegral_rpow_mul {α : Type*} {m : MeasurableSpace α}
    {ν : Measure α} {k g : α → ℝ≥0∞} (hk : AEMeasurable k ν) (hg : AEMeasurable g ν) {q : ℝ}
    (hq : 1 ≤ q) :
    (∫⁻ z, k z * g z ∂ν) ^ q ≤ (∫⁻ z, k z ∂ν) ^ (q - 1) * ∫⁻ z, k z * g z ^ q ∂ν := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp
  have hq0 : 0 < q := by linarith
  set q' := Real.conjExponent q
  have hconj : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have hsum : 1 / q' + 1 / q = 1 := by simpa [one_div] using hconj.inv_add_inv_eq_one
  have hsplit : ∀ z, k z * g z = k z ^ (1 / q') * (k z ^ (1 / q) * g z) := fun z => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.2 hconj.pos.le)
      (one_div_nonneg.2 hq0.le), hsum, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj (hk.pow_const (1 / q'))
    ((hk.pow_const (1 / q)).mul hg)
  simp only [Pi.mul_apply, ← hsplit] at h
  have e1 : ∀ z, (k z ^ (1 / q')) ^ q' = k z := fun z => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.pos.ne', ENNReal.rpow_one]
  have e2 : ∀ z, (k z ^ (1 / q) * g z) ^ q = k z * g z ^ q := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  simp only [e1, e2] at h
  calc (∫⁻ z, k z * g z ∂ν) ^ q
      ≤ ((∫⁻ z, k z ∂ν) ^ (1 / q') * (∫⁻ z, k z * g z ^ q ∂ν) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow h hq0.le
    _ = (∫⁻ z, k z ∂ν) ^ (q - 1) * ∫⁻ z, k z * g z ^ q ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        congr 2
        have : q - 1 ≠ 0 := by linarith
        simp only [q', Real.conjExponent]; field_simp

/-- Young's inequality for a positive **measurable** kernel (see
`PDEResLib.eLpNorm_le_lintegral_mul_of_enorm_le`). -/
private theorem eLpNorm_le_lintegral_mul_of_enorm_le_of_measurable {G H : Type*}
    [NormedAddCommGroup G] [NormedAddCommGroup H] {K : E → ℝ≥0∞} (hK : Measurable K) {g : E → H}
    (hg : AEStronglyMeasurable g μ) {F : E → G} (hFm : AEStronglyMeasurable F μ)
    (hF : ∀ x, ‖F x‖ₑ ≤ ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm F p μ ≤ (∫⁻ z, K z ∂μ) * eLpNorm g p μ := by
  set M := ∫⁻ z, K z ∂μ
  have hKx : ∀ x, ∫⁻ y, K (x - y) ∂μ = M := fun x => lintegral_sub_left_eq_self K x
  have hKy : ∀ y, ∫⁻ x, K (x - y) ∂μ = M := fun y => lintegral_sub_right_eq_self K y
  have hkm : ∀ x, Measurable fun y : E => K (x - y) := fun x =>
    hK.comp (measurable_const.sub measurable_id)
  have hgm : AEMeasurable (fun y => ‖g y‖ₑ) μ := hg.enorm
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [eLpNorm_exponent_top hFm, eLpNorm_exponent_top hg]
    have hae : ∀ᵐ y ∂μ, ‖g y‖ₑ ≤ eLpNormEssSup g μ := ae_le_eLpNormEssSup
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => (hF x).trans ?_)
    calc ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ ≤ ∫⁻ y, K (x - y) * eLpNormEssSup g μ ∂μ :=
          lintegral_mono_ae (hae.mono fun y hy => mul_le_mul_right hy _)
      _ = M * eLpNormEssSup g μ := by rw [lintegral_mul_const _ (hkm x), hKx]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q := p.toReal
  have hq : 1 ≤ q := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
  have hq0 : 0 < q := by linarith
  have hpt' : ∀ x, ‖F x‖ₑ ^ q ≤ M ^ (q - 1) * ∫⁻ y, K (x - y) * ‖g y‖ₑ ^ q ∂μ := fun x =>
    (ENNReal.rpow_le_rpow (hF x) hq0.le).trans
      ((lintegral_mul_rpow_le_lintegral_rpow_mul (hkm x).aemeasurable hgm hq).trans
        (le_of_eq (by rw [hKx])))
  have hprod : AEMeasurable (Function.uncurry fun x y => K (x - y) * ‖g y‖ₑ ^ q) (μ.prod μ) :=
    (hK.comp measurable_sub).aemeasurable.mul ((hgm.pow_const q).comp_snd (μ := μ))
  have hswap : ∫⁻ x, ∫⁻ y, K (x - y) * ‖g y‖ₑ ^ q ∂μ ∂μ = M * ∫⁻ y, ‖g y‖ₑ ^ q ∂μ := by
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ y, ∫⁻ x, K (x - y) * ‖g y‖ₑ ^ q ∂μ ∂μ = ∫⁻ y, M * ‖g y‖ₑ ^ q ∂μ :=
          lintegral_congr fun y => by
            rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le enorm_ne_top), hKy]
      _ = M * ∫⁻ y, ‖g y‖ₑ ^ q ∂μ := lintegral_const_mul'' _ (hgm.pow_const q)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hFm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hg]
  calc (∫⁻ x, ‖F x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ (M ^ (q - 1) * (M * ∫⁻ y, ‖g y‖ₑ ^ q ∂μ)) ^ (1 / q) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc _ ≤ ∫⁻ x, M ^ (q - 1) * ∫⁻ y, K (x - y) * ‖g y‖ₑ ^ q ∂μ ∂μ := lintegral_mono hpt'
          _ = M ^ (q - 1) * ∫⁻ x, ∫⁻ y, K (x - y) * ‖g y‖ₑ ^ q ∂μ ∂μ :=
              lintegral_const_mul'' _ hprod.lintegral_prod_right'
          _ = _ := by rw [hswap]
    _ = M * (∫⁻ y, ‖g y‖ₑ ^ q ∂μ) ^ (1 / q) := by
        have hMq : M ^ (q - 1) * M = M ^ q := by
          calc M ^ (q - 1) * M = M ^ (q - 1) * M ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = M ^ q := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]; ring_nf
        rw [← mul_assoc, hMq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **Young's inequality** (`L¹ ⋆ Lᵖ → Lᵖ`) for a pointwise bound by a positive convolution: if
`‖F x‖ ≤ ∫ K (x - y) ‖g y‖ dμ(y)` for a.e. `x`, then `‖F‖_p ≤ (∫ K) ‖g‖_p`, `1 ≤ p ≤ ∞` (for an
additive Haar measure, `K` a.e.-measurable). This is the `r = 1` case of
`PDEResLib.eLpNorm_lintegral_mul_sub_le`, extended to `p = ∞` and stated with a pointwise bound
and vector values. -/
theorem eLpNorm_le_lintegral_mul_of_enorm_le {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p) {F : E → G}
    (hFm : AEStronglyMeasurable F μ) {K : E → ℝ≥0∞} (hK : AEMeasurable K μ) {g : E → H} (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, ‖F x‖ₑ ≤ ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ) :
    eLpNorm F p μ ≤ (∫⁻ t, K t ∂μ) * eLpNorm g p μ := by
  -- replace `F` by the a.e. equal `S.indicator F`, `S` the set where the bound holds
  set S := {x | ‖F x‖ₑ ≤ ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ}
  have hF : ∀ x, ‖S.indicator F x‖ₑ ≤ ∫⁻ y, K (x - y) * ‖g y‖ₑ ∂μ := fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hx
    · simp [hx]
  have hFS : F =ᵐ[μ] S.indicator F :=
    h.mono fun x hx => (indicator_of_mem (show x ∈ S from hx) F).symm
  rw [eLpNorm_congr_ae hFS]
  set K' := hK.mk K
  -- `y ↦ K (x - y)` and `y ↦ K' (x - y)` agree a.e., by reflection invariance
  have hrefl : ∀ x, ∀ᵐ y ∂μ, K (x - y) = K' (x - y) := by
    intro x
    set N := toMeasurable μ {z | K z ≠ K' z}
    have hN : μ N = 0 := by rw [measure_toMeasurable]; exact hK.ae_eq_mk
    have h0 : ∫⁻ y, N.indicator 1 (x - y) ∂μ = 0 := by
      rw [lintegral_sub_left_eq_self (μ := μ) (N.indicator 1) x,
        lintegral_indicator_one (measurableSet_toMeasurable _ _), hN]
    have hm : Measurable fun y => N.indicator (1 : E → ℝ≥0∞) (x - y) :=
      (measurable_one.indicator (measurableSet_toMeasurable _ _)).comp
        (measurable_const.sub measurable_id)
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with y hy
    by_contra hne
    have : x - y ∈ N := subset_toMeasurable _ _ hne
    simp [indicator_of_mem this] at hy
  refine (eLpNorm_le_lintegral_mul_of_enorm_le_of_measurable hK.measurable_mk hg
    (F := S.indicator F) (hFm.congr hFS)
    (fun x => (hF x).trans (le_of_eq (lintegral_congr_ae ((hrefl x).mono fun y hy => by
      simp only [hy]; rfl)))) hp).trans (le_of_eq ?_)
  rw [lintegral_congr_ae hK.ae_eq_mk.symm]

end PDEResLib

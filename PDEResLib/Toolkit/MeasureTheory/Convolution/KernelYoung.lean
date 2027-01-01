import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Young's inequality for integral operators with a positive kernel

Let `ν` and `μ` be s-finite measures, `K : α → β → ℝ≥0∞` a kernel all of whose slices `K x ·` and
`K · t` have `Lᵖ` norm at most `B`. Then, for `p, r, q ∈ [1, ∞]` with `1/p + 1/r = 1 + 1/q`,

  `‖∫ f(t) K(·, t) dμ(t)‖_{L^q(ν)} ≤ ‖f‖_{L^r(μ)} B`.

The case `p = 1`, `q = r` is the **Schur test**. For `K(x, t) = F(x - t)` and an invariant measure
this is Young's convolution inequality.

## Main results

* `PDEResLib.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le`: the inequality above.
* `PDEResLib.lintegral_rpow_lintegral_mul_le_of_ae_lintegral_rpow_le`: its integrated form for
  finite exponents, `∫ (∫ f K(x, ·))^q dν(x) ≤ (∫ f^r)^{q/r} B^{q/p}` if `∫ K^p ≤ B` on slices.
* `PDEResLib.eLpNorm_lintegral_mul_le_of_forall_lintegral_le`: the Schur test.
* `PDEResLib.lintegral_rpow_mul_rpow_mul_rpow_le`: Hölder's inequality for three functions,
  `∫ f^a g^b h^c ≤ (∫ f)^a (∫ g)^b (∫ h)^c`, `a + b + c = 1`.
* `PDEResLib.lintegral_mul_rpow_le_lintegral_rpow_mul`: Hölder's inequality for a positive weight,
  `(∫ k g)^q ≤ (∫ k)^{q-1} ∫ k g^q`, `q ≥ 1`; the case `k = 1` is
  `PDEResLib.lintegral_rpow_le_measure_univ_rpow_mul`.
* `PDEResLib.measure_univ_mul_rpow_le`: averaging a bound `c ≤ f + ∫ g` over the measure space.
* `PDEResLib.ae_lt_top_of_eLpNorm_ne_top`: functions with finite `Lᵖ` norm are finite a.e.

The proof is the pointwise three-factor Hölder inequality for
`f K = (f^r K^p)^{1/q} (f^r)^{1/r - 1/q} (K^p)^{1/p - 1/q}`, followed by Tonelli.
-/

open MeasureTheory
open scoped ENNReal

namespace PDEResLib

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {μ : Measure β}

/-- Hölder for the kernel: `(∫ k g)^q ≤ (∫ k)^{q-1} ∫ k g^q` for `q ≥ 1`. -/
theorem lintegral_mul_rpow_le_lintegral_rpow_mul {α : Type*} {m : MeasurableSpace α}
    {ν : Measure α} {k g : α → ℝ≥0∞} (hk : AEMeasurable k ν) (hg : AEMeasurable g ν) {q : ℝ}
    (hq : 1 ≤ q) :
    (∫⁻ z, k z * g z ∂ν) ^ q ≤ (∫⁻ z, k z ∂ν) ^ (q - 1) * ∫⁻ z, k z * g z ^ q ∂ν := by
  have hq0 : 0 < q := by linarith
  have hac := withDensity_absolutelyContinuous ν k
  have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one hq
    (hg.mono_ac hac).aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, div_one] at h
  rw [lintegral_withDensity_eq_lintegral_mul₀ hk hg,
    lintegral_withDensity_eq_lintegral_mul₀ hk (hg.pow_const q), withDensity_apply _ .univ,
    Measure.restrict_univ] at h
  refine (ENNReal.rpow_le_rpow h hq0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, sub_mul, one_div_mul_cancel hq0.ne', one_mul,
    mul_comm]
  rfl

/-- **Jensen's inequality on a measure space**: `(∫ g)^q ≤ ν(univ)^{q-1} ∫ g^q` for `q ≥ 1`. -/
theorem lintegral_rpow_le_measure_univ_rpow_mul {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) {q : ℝ}
    (hq : 1 ≤ q) : (∫⁻ z, g z ∂ν) ^ q ≤ ν Set.univ ^ (q - 1) * ∫⁻ z, g z ^ q ∂ν := by
  simpa using lintegral_mul_rpow_le_lintegral_rpow_mul (aemeasurable_const (b := 1)) hg hq

/-- **Averaging a pointwise bound**: if `c ≤ f + ∫ g` a.e., then for `q ≥ 1`
`ν(univ) c^q ≤ 2^{q-1} (∫ f^q + ν(univ)^q ∫ g^q)`. -/
theorem measure_univ_mul_rpow_le {c : ℝ≥0∞} {f g : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) (h : ∀ᵐ z ∂ν, c ≤ f z + ∫⁻ y, g y ∂ν) {q : ℝ} (hq : 1 ≤ q) :
    ν Set.univ * c ^ q ≤
      2 ^ (q - 1) * (∫⁻ z, f z ^ q ∂ν + ν Set.univ ^ q * ∫⁻ z, g z ^ q ∂ν) := by
  have hν : ν Set.univ ^ q = ν Set.univ * ν Set.univ ^ (q - 1) := by
    nth_rw 2 [← ENNReal.rpow_one (ν Set.univ)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), add_sub_cancel]
  calc _ = ∫⁻ _, c ^ q ∂ν := by rw [lintegral_const, mul_comm]
    _ ≤ ∫⁻ z, 2 ^ (q - 1) * (f z ^ q + ν Set.univ ^ (q - 1) * ∫⁻ z, g z ^ q ∂ν) ∂ν :=
      lintegral_mono_ae (h.mono fun z hz ↦ (ENNReal.rpow_le_rpow hz (by linarith)).trans
        ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq).trans
          (by gcongr; exact lintegral_rpow_le_measure_univ_rpow_mul hg hq)))
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        ENNReal.ofNat_ne_top), lintegral_add_left' (hf.pow_const q), lintegral_const, hν]
      ring

/-- **Hölder's inequality for three functions**: `∫ f^a g^b h^c ≤ (∫ f)^a (∫ g)^b (∫ h)^c` for
`a, b, c ≥ 0` with `a + b + c = 1`. -/
theorem lintegral_rpow_mul_rpow_mul_rpow_le {f g h : β → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (habc : a + b + c = 1) :
    ∫⁻ t, f t ^ a * g t ^ b * h t ^ c ∂μ ≤
      (∫⁻ t, f t ∂μ) ^ a * (∫⁻ t, g t ∂μ) ^ b * (∫⁻ t, h t ∂μ) ^ c := by
  simpa [Fin.prod_univ_three] using
    ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ (f := ![f, g, h]) (p := ![a, b, c])
      (by simp [Fin.forall_fin_succ, hf, hg, hh]) (by simpa [Fin.sum_univ_three] using habc)
      (by simp [Fin.forall_fin_succ, ha, hb, hc])

/-- The Hölder step behind Young's inequality: for `1 ≤ p, r`, `0 < q` with `1/p + 1/r = 1 + 1/q`,
`∫ f g ≤ (∫ f^r g^p)^{1/q} (∫ f^r)^{1/r - 1/q} (∫ g^p)^{1/p - 1/q}`. -/
theorem lintegral_mul_le_rpow_mul_rpow_mul_rpow {f g : β → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    ∫⁻ t, f t * g t ∂μ ≤ (∫⁻ t, f t ^ r * g t ^ p ∂μ) ^ (1 / q) *
      (∫⁻ t, f t ^ r ∂μ) ^ (1 / r - 1 / q) * (∫⁻ t, g t ^ p ∂μ) ^ (1 / p - 1 / q) := by
  have hp1 : 1 / p ≤ 1 := by rwa [div_le_one (by linarith)]
  have hr1 : 1 / r ≤ 1 := by rwa [div_le_one (by linarith)]
  have hq0 : 0 ≤ 1 / q := by positivity
  have hsplit (X : ℝ≥0∞) {s : ℝ} (hs : 1 ≤ s) (h : 0 ≤ 1 / s - 1 / q) :
      X = (X ^ s) ^ (1 / q) * (X ^ s) ^ (1 / s - 1 / q) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hq0 h, add_sub_cancel, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by linarith), ENNReal.rpow_one]
  refine le_trans (lintegral_mono fun t ↦ ?_) (lintegral_rpow_mul_rpow_mul_rpow_le
    ((hf.pow_const r).mul (hg.pow_const p)) (hf.pow_const r) (hg.pow_const p) hq0
    (by linarith) (by linarith) (by linarith))
  refine (congrArg₂ (· * ·) (hsplit (f t) hr (by linarith))
    (hsplit (g t) hp (by linarith))).trans_le (le_of_eq ?_)
  rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hq0, mul_mul_mul_comm, ← mul_assoc]

/-- `∫ g^p ≤ B^p` if and only if `‖g‖_{Lᵖ} ≤ B`, for `0 < p < ∞`. -/
private theorem lintegral_rpow_toReal_le_iff {g : β → ℝ≥0∞} {p B : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ t, g t ^ p.toReal ∂μ ≤ B ^ p.toReal ↔ eLpNorm g p μ ≤ B := by
  simp [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg,
    ENNReal.rpow_inv_le_iff (ENNReal.toReal_pos hp0 hp)]

variable [SFinite ν] [SFinite μ] {f : β → ℝ≥0∞} {K : α → β → ℝ≥0∞} {B : ℝ≥0∞}

/-- **Young's inequality for a positive kernel**, finite exponents: if `∫ K(x, t)^p dμ(t) ≤ B` for
a.e. `x` and `∫ K(x, t)^p dν(x) ≤ B` for a.e. `t`, then
`∫ (∫ f(t) K(x, t) dμ(t))^q dν(x) ≤ (∫ f^r)^{q/r} B^{q/p}` for `1 ≤ p, r`, `0 < q` with
`1/p + 1/r = 1 + 1/q`. -/
theorem lintegral_rpow_lintegral_mul_le_of_ae_lintegral_rpow_le (hf : AEMeasurable f μ)
    (hK : AEMeasurable (Function.uncurry K) (ν.prod μ)) {p r q : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 + 1 / q) (hB : ∀ᵐ x ∂ν, ∫⁻ t, K x t ^ p ∂μ ≤ B)
    (hB' : ∀ᵐ t ∂μ, ∫⁻ x, K x t ^ p ∂ν ≤ B) :
    ∫⁻ x, (∫⁻ t, f t * K x t ∂μ) ^ q ∂ν ≤ (∫⁻ t, f t ^ r ∂μ) ^ (q / r) * B ^ (q / p) := by
  have hp1 : 1 / p ≤ 1 := by rwa [div_le_one (by linarith)]
  have hr1 : 1 / r ≤ 1 := by rwa [div_le_one (by linarith)]
  have hp2 : 0 ≤ 1 / p - 1 / q := by linarith
  have hr2 : 0 ≤ 1 / r - 1 / q := by linarith
  set A := ∫⁻ t, f t ^ r ∂μ
  have hexp (X : ℝ≥0∞) {s : ℝ} (h : 0 ≤ 1 / s - 1 / q) :
      X * (X ^ (1 / s - 1 / q)) ^ q = X ^ (q / s) := by
    nth_rw 1 [← ENNReal.rpow_one X]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity), sub_mul,
      one_div_mul_cancel hq.ne', add_sub_cancel, one_div_mul_eq_div]
  have hm : AEMeasurable (fun z : α × β ↦ f z.2 ^ r * K z.1 z.2 ^ p) (ν.prod μ) :=
    (hf.comp_snd.pow_const r).mul (hK.pow_const p)
  have hpt : ∀ᵐ x ∂ν, (∫⁻ t, f t * K x t ∂μ) ^ q ≤ (∫⁻ t, f t ^ r * K x t ^ p ∂μ) *
      ((A ^ (1 / r - 1 / q)) ^ q * (B ^ (1 / p - 1 / q)) ^ q) := by
    filter_upwards [hB, hK.aestronglyMeasurable.prodMk_left] with x hx hKx
    have h := ENNReal.rpow_le_rpow ((lintegral_mul_le_rpow_mul_rpow_mul_rpow hf hKx.aemeasurable
      hp hr hq hpqr).trans (mul_le_mul_right (ENNReal.rpow_le_rpow hx hp2) _)) hq.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul _ (1 / q), one_div_mul_cancel hq.ne', ENNReal.rpow_one, mul_assoc] at h
  have hdouble : ∫⁻ x, ∫⁻ t, f t ^ r * K x t ^ p ∂μ ∂ν ≤ A * B := by
    rw [lintegral_lintegral_swap hm, ← lintegral_mul_const'' _ (hf.pow_const r)]
    refine lintegral_mono_ae ?_
    filter_upwards [hB', hK.aestronglyMeasurable.prodMk_right] with t ht hKt
    exact (lintegral_const_mul'' _ (hKt.aemeasurable.pow_const p)).trans_le (mul_le_mul_right ht _)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_mul_const'' _ hm.lintegral_prod_right', ← hexp A hr2, ← hexp B hp2,
    ← mul_mul_mul_comm]
  gcongr

/-- **Young's inequality for a positive kernel**: if `‖K(x, ·)‖_{Lᵖ(μ)} ≤ B` for a.e. `x` and
`‖K(·, t)‖_{Lᵖ(ν)} ≤ B` for a.e. `t`, then
`‖∫ f(t) K(·, t) dμ(t)‖_{L^q(ν)} ≤ ‖f‖_{L^r(μ)} B` for `p, r, q ∈ [1, ∞]` with
`1/p + 1/r = 1 + 1/q`. -/
theorem eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le (hf : AEMeasurable f μ)
    (hK : AEMeasurable (Function.uncurry K) (ν.prod μ)) {p r q : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hB : ∀ᵐ x ∂ν, eLpNorm (K x) p μ ≤ B)
    (hB' : ∀ᵐ t ∂μ, eLpNorm (fun x ↦ K x t) p ν ≤ B) :
    eLpNorm (fun x ↦ ∫⁻ t, f t * K x t ∂μ) q ν ≤ eLpNorm f r μ * B := by
  have hm : AEStronglyMeasurable (fun x ↦ ∫⁻ t, f t * K x t ∂μ) ν :=
    (hf.comp_snd.mul hK).lintegral_prod_right'.aestronglyMeasurable
  by_cases hq : q = ∞
  · subst hq
    have : r.HolderTriple p 1 := ⟨by simpa [add_comm] using hpqr⟩
    refine (eLpNorm_exponent_top hm).trans_le (essSup_le_of_ae_le _ ?_)
    filter_upwards [hB, hK.aestronglyMeasurable.prodMk_left] with x hx hKx
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := r) (q := p) (r := 1)
      hf.aestronglyMeasurable hKx
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.mul hKx.aemeasurable).aestronglyMeasurable] at h
    exact h.trans (mul_le_mul_right hx _)
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ r) := ⟨hr⟩
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hr0 : r ≠ 0 := (one_pos.trans_le hr).ne'
  have hlt : 1 < p⁻¹ + r⁻¹ :=
    hpqr ▸ ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 hq)
  have hpt : p ≠ ∞ := by rintro rfl; simp [(ENNReal.inv_le_one.2 hr).not_gt] at hlt
  have hrt : r ≠ ∞ := by rintro rfl; simp [(ENNReal.inv_le_one.2 hp).not_gt] at hlt
  have hq0 : q ≠ 0 := by rintro rfl; simp [ENNReal.add_eq_top, hp0, hr0] at hpqr
  have hrel := congrArg ENNReal.toReal hpqr
  rw [ENNReal.toReal_add (by simpa) (by simpa), ENNReal.toReal_add ENNReal.one_ne_top (by simpa),
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ← one_div,
    ← one_div, ← one_div] at hrel
  have hp' := ENNReal.toReal_pos hp0 hpt
  have hq' := ENNReal.toReal_pos hq0 hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hf.aestronglyMeasurable, one_div,
    ENNReal.rpow_inv_le_iff hq', ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul,
    one_div_mul_eq_div]
  have h := lintegral_rpow_lintegral_mul_le_of_ae_lintegral_rpow_le hf hK
    ((ENNReal.dichotomy p).resolve_left hpt) ((ENNReal.dichotomy r).resolve_left hrt) hq' hrel
    (hB.mp (hK.aestronglyMeasurable.prodMk_left.mono fun _ h h' ↦
      (lintegral_rpow_toReal_le_iff hp0 hpt h).2 h'))
    (hB'.mp (hK.aestronglyMeasurable.prodMk_right.mono fun _ h h' ↦
      (lintegral_rpow_toReal_le_iff hp0 hpt h).2 h'))
  rwa [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp'.ne'] at h

omit [SFinite μ] in
/-- A function with finite `Lᵖ` norm, `p ≠ 0`, is finite almost everywhere. -/
theorem ae_lt_top_of_eLpNorm_ne_top {g : β → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : eLpNorm g p μ ≠ ∞) : ∀ᵐ t ∂μ, g t < ∞ := by
  have hg := aestronglyMeasurable_of_eLpNorm_ne_top h
  by_cases hpt : p = ∞
  · subst hpt
    rw [eLpNorm_exponent_top hg] at h
    exact (ae_le_eLpNormEssSup (f := g)).mono fun t ht ↦ ht.trans_lt h.lt_top
  · filter_upwards [ae_lt_top' (hg.aemeasurable.pow_const _)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp hpt h.lt_top).ne] with t ht
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hpt)).1 ht

/-- The exponent relation `1/p + 1/r = 1 + 1/q` for positive real numbers, in `ℝ≥0∞`. -/
theorem inv_ofReal_add_inv_ofReal {p r q : ℝ} (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q) :
    (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 + (ENNReal.ofReal q)⁻¹ := by
  simp only [one_div] at hpqr
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity), hpqr]

/-- **The Schur test**: if `∫ k(x, z) dσ(z) ≤ M` for every `x` and `∫ k(x, z) dν(x) ≤ M` for every
`z`, then `‖∫ k(·, z) g(z) dσ(z)‖_{Lᵖ(ν)} ≤ M ‖g‖_{Lᵖ(σ)}` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_lintegral_mul_le_of_forall_lintegral_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {σ : Measure β} [SFinite ν] [SFinite σ]
    {k : α → β → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) {M : ℝ≥0∞}
    (hM : ∀ x, ∫⁻ z, k x z ∂σ ≤ M) (hM' : ∀ z, ∫⁻ x, k x z ∂ν ≤ M) {g : β → ℝ≥0∞}
    (hg : AEMeasurable g σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ z, k x z * g z ∂σ) p ν ≤ M * eLpNorm g p σ := by
  simpa only [mul_comm] using eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le hg hk.aemeasurable le_rfl
    hp (by rw [inv_one]) (.of_forall fun x ↦ (eLpNorm_one_eq_lintegral_eNorm
      (hk.comp measurable_prodMk_left).aestronglyMeasurable).trans_le (hM x))
    (.of_forall fun z ↦ (eLpNorm_one_eq_lintegral_eNorm
      (hk.comp measurable_prodMk_right).aestronglyMeasurable).trans_le (hM' z))

end PDEResLib

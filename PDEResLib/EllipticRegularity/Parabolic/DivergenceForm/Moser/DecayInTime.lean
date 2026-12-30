import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A bound for solutions of a quadratic differential inequality

If `W` is nonincreasing and `W' ≤ −c W²` at the times of a set `G`, then `W(T) ≤ 16/(c |G|)`,
with no condition on the initial value of `W`. In Moser's method `W` is the mean value of the
logarithm of a supersolution, and `G` is the set of times at which the supersolution is not small on
a fixed fraction of the ball.

## Main results

* `le_of_forall_add_sq_mul_le`: the bound, for a function defined at almost every time.
* `le_of_forall_add_integral_le`: the same bound with an energy term.
* `rpow_le_of_forall_add_rpow_mul_le`: the decay of solutions of `y' ≤ −c y^{1+p}`.
* `exists_good_slices`: a set that fills a fraction of a product set has many large time slices.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The measure of the part of a set after the time `t` is continuous in `t`. -/
private theorem continuous_measureReal_inter_Ioc {G : Set ℝ} (hG : MeasurableSet G) {a T : ℝ} :
    ContinuousOn (fun t ↦ volume.real (G ∩ Ioc t T)) (Icc a T) := by
  have h1 (t : ℝ) (ht : t ∈ Icc a T) :
      volume.real (G ∩ Ioc t T) = ∫ s in t..T, G.indicator (fun _ ↦ (1 : ℝ)) s := by
    rw [intervalIntegral.integral_of_le ht.2, integral_indicator hG, Measure.restrict_restrict hG,
      setIntegral_const, smul_eq_mul, mul_one]
  have h2 (c d : ℝ) : IntervalIntegrable (G.indicator fun _ ↦ (1 : ℝ)) volume c d := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (measurable_const.indicator hG).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    exact norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) s
  have h3 : Continuous fun t ↦ ∫ s in t..T, G.indicator (fun _ ↦ (1 : ℝ)) s := by
    have h4 : (fun t ↦ ∫ s in t..T, G.indicator (fun _ ↦ (1 : ℝ)) s) =
        fun t ↦ -∫ s in T..t, G.indicator (fun _ ↦ (1 : ℝ)) s :=
      funext fun t ↦ intervalIntegral.integral_symm T t
    rw [h4]
    exact (intervalIntegral.continuous_primitive h2 T).neg
  exact h3.continuousOn.congr h1

/-- An almost everywhere defined set of times meets every open interval on which a property holds
near a point. -/
private theorem exists_mem_of_eventually {S : Set ℝ} {a T s₀ : ℝ}
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hs₀ : s₀ ∈ Ioo a T) {p : ℝ → Prop}
    (hp : ∀ᶠ s in 𝓝 s₀, p s) : ∃ s ∈ S, s ∈ Ioo a T ∧ p s := by
  obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.1 (hp.and (isOpen_Ioo.mem_nhds hs₀))
  by_contra! h
  have h1 : ∀ᵐ t, t ∉ O := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hS] with t ht htO
    exact h t (ht (hO t htO).2) (hO t htO).2 (hO t htO).1
  exact (hOo.measure_pos volume ⟨s₀, hsO⟩).ne' (measure_eq_zero_iff_ae_notMem.2 h1)

/-- **A quadratic differential inequality in integrated form**: let
`W(t₂) + c X² |G ∩ (t₁, t₂]| ≤ W(t₁)` for all times `t₁ ≤ t₂` of a set `S` of full measure and all
`0 ≤ X ≤ W(t₂)`. Then `W(T) ≤ 16 / (c |G ∩ (a, T]|)`. -/
theorem le_of_forall_add_sq_mul_le {S G : Set ℝ} (hG : MeasurableSet G) {W : ℝ → ℝ} {a T c : ℝ}
    (haT : a < T) (hc : 0 < c) (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hT : T ∈ S)
    (hGm : 0 < volume.real (G ∩ Ioc a T))
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T → ∀ X, 0 ≤ X → X ≤ W t₂ →
      W t₂ + c * X ^ 2 * volume.real (G ∩ Ioc t₁ t₂) ≤ W t₁) :
    W T ≤ 16 / (c * volume.real (G ∩ Ioc a T)) := by
  set M := volume.real (G ∩ Ioc a T) with hM
  set m := M / 2 with hm
  have hm0 : 0 < m := by positivity
  set g : ℝ → ℝ := fun t ↦ volume.real (G ∩ Ioc t T)
  have hgc : ContinuousOn g (Icc a T) := continuous_measureReal_inter_Ioc hG
  have hg0 (t : ℝ) : 0 ≤ g t := measureReal_nonneg
  have hgT : g T = 0 := by simp [g]
  have hsplit {t s : ℝ} (hts : t ≤ s) (hs : s ≤ T) :
      g t = volume.real (G ∩ Ioc t s) + g s := by
    have hfin (x y : ℝ) : volume (G ∩ Ioc x y) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
    simp only [g]
    rw [← Ioc_union_Ioc_eq_Ioc hts hs, inter_union_distrib_left]
    refine measureReal_union ?_ (hG.inter measurableSet_Ioc) (hfin _ _) (hfin _ _)
    exact (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  by_contra! hlt
  set X := W T
  have hX : 0 < X := lt_of_le_of_lt (by positivity) hlt
  have hX8 : 8 ≤ c * X * m := by
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [hm]
    linarith
  -- the doubling argument
  have key (k : ℕ) : ∀ t ∈ S, a < t → t ≤ T → m * (1 - (1 / 2) ^ k) ≤ g t → 2 ^ k * X ≤ W t := by
    induction k with
    | zero =>
      intro t ht hat htT _
      simpa using h t ht T hT hat htT le_rfl 0 le_rfl hX.le
    | succ k ih =>
      intro t ht hat htT hgt
      have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ] at hgt
      set y := m * (1 - (1 / 2) ^ k) + m * (1 / 2) ^ k / 8 with hy
      have hmp : 0 < m * (1 / 2) ^ k := by positivity
      have hy0 : 0 < y := by
        have : 0 ≤ m * (1 - (1 / 2) ^ k) := mul_nonneg hm0.le (by linarith)
        linarith
      have hyt : y < g t := by
        refine lt_of_lt_of_le ?_ hgt
        rw [hy]
        linarith
      obtain ⟨s₀, hs₀, hgs⟩ := intermediate_value_Icc' htT
        (hgc.mono (Icc_subset_Icc_left hat.le)) (show y ∈ Icc (g T) (g t) from
          ⟨by rw [hgT]; exact hy0.le, hyt.le⟩)
      have hs1 : t < s₀ := hs₀.1.lt_of_ne fun e ↦ by rw [e] at hyt; exact hyt.ne hgs.symm
      have hs2 : s₀ < T := hs₀.2.lt_of_ne fun e ↦ by rw [e, hgT] at hgs; exact hy0.ne hgs
      have hcs : ContinuousAt g s₀ := hgc.continuousAt (Icc_mem_nhds (hat.trans hs1) hs2)
      have hev : ∀ᶠ s in 𝓝 s₀, m * (1 - (1 / 2) ^ k) < g s ∧
          g s < m * (1 - (1 / 2) ^ k) + m * (1 / 2) ^ k / 4 :=
        hcs.eventually (Ioo_mem_nhds (by rw [hgs, hy]; linarith) (by rw [hgs, hy]; linarith))
      obtain ⟨s, hsS, hsT, h1, h2⟩ := exists_mem_of_eventually
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hat.le) hS) ⟨hs1, hs2⟩ hev
      have h3 := ih s hsS (hat.trans hsT.1) hsT.2.le h1.le
      have h4 := h t ht s hsS hat hsT.1.le hsT.2.le (2 ^ k * X) (by positivity) h3
      have h5 : m * (1 / 2) ^ k / 4 ≤ volume.real (G ∩ Ioc t s) := by
        have := hsplit hsT.1.le hsT.2.le
        linarith
      have h6 : 2 ^ k * X ≤ c * (2 ^ k * X) ^ 2 * volume.real (G ∩ Ioc t s) := by
        have h7 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc 2 ^ k * X ≤ 2 ^ k * X * (c * X * m / 4) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
          _ = c * (2 ^ k * X) ^ 2 * (m * (1 / 2) ^ k / 4) := by
              linear_combination (-(c * X ^ 2 * 2 ^ k * m / 4)) * h7
          _ ≤ _ := by gcongr
      rw [pow_succ]
      linarith
  -- the conclusion
  have hga : g a = M := rfl
  have hev : ∀ᶠ s in 𝓝[>] a, m < g s := by
    have h1 : ContinuousWithinAt g (Ioi a) a :=
      (hgc a ⟨le_rfl, haT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT haT)
    exact h1.eventually (lt_mem_nhds (by rw [hga]; linarith))
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and (Ioo_mem_nhdsGT haT))
  have hab : a < b := hb
  obtain ⟨t, htS, htT, h1⟩ := exists_mem_of_eventually
    (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_right b T)) hS) (s₀ := (a + min b T) / 2)
      ⟨by linarith [lt_min hab haT], by linarith [lt_min hab haT]⟩ (p := fun _ ↦ True)
      (.of_forall fun _ ↦ trivial)
  have h2 := hbs ⟨htT.1, htT.2.trans_le (min_le_left _ _)⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (W t / X) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hX] at hk
  refine absurd (key k t htS htT.1 h2.2.2.le (le_trans ?_ h2.1.le)) (not_le.2 hk)
  exact mul_le_of_le_one_right hm0.le (by linarith [show (0 : ℝ) < (1 / 2) ^ k by positivity])

/-- **Decay with an energy term**: let `y(t₂) + ∫_{t₁}^{t₂} e ≤ y(t₁) + M (t₂ − t₁)` for all times
`t₁ ≤ t₂` of a set `S` of full measure, and let `c y² ≤ e` at almost all times of a set `G`. Then
`y(T) ≤ 16 / (c |G ∩ (a, T]|) + M (T − a)`. -/
theorem le_of_forall_add_integral_le {S G : Set ℝ} (hG : MeasurableSet G) {y e : ℝ → ℝ}
    {a T c M : ℝ} (haT : a < T) (hc : 0 < c) (hM : 0 ≤ M)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hT : T ∈ S)
    (hGm : 0 < volume.real (G ∩ Ioc a T)) (he : IntegrableOn e (Ioc a T)) (he0 : ∀ t, 0 ≤ e t)
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ + ∫ t in Ioc t₁ t₂, e t ≤ y t₁ + M * (t₂ - t₁))
    (hye : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ G → c * y t ^ 2 ≤ e t) :
    y T ≤ 16 / (c * volume.real (G ∩ Ioc a T)) + M * (T - a) := by
  have key := le_of_forall_add_sq_mul_le (W := fun t ↦ y t - M * (t - a)) hG haT hc hS hT hGm
    fun t₁ h1 t₂ h2 ha1 h12 h2T X hX0 hX ↦ ?_
  · linarith
  have hsub : Ioc t₁ t₂ ⊆ Ioc a T := Ioc_subset_Ioc ha1.le h2T
  have h3 : c * X ^ 2 * volume.real (G ∩ Ioc t₁ t₂) ≤ ∫ t in Ioc t₁ t₂, e t := by
    calc c * X ^ 2 * volume.real (G ∩ Ioc t₁ t₂) = ∫ _ in G ∩ Ioc t₁ t₂, c * X ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in G ∩ Ioc t₁ t₂, e t := by
          refine integral_mono_ae (integrableOn_const
            ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne)
            (he.mono_set (inter_subset_right.trans hsub)) ?_
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hS hye
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hsub) hS,
            ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hsub) hye,
            ae_restrict_mem (hG.inter measurableSet_Ioc)] with t j1 j2 j3
          refine le_trans ?_ (j2 j3.1)
          have h4 := h t j1 t₂ h2 (ha1.trans j3.2.1) j3.2.2 h2T
          have h5 : 0 ≤ ∫ t in Ioc t t₂, e t := integral_nonneg he0
          have h6 : 0 ≤ M * (t - a) := mul_nonneg hM (by linarith [j3.2.1])
          have h7 : X ≤ y t := by linarith
          gcongr
      _ ≤ ∫ t in Ioc t₁ t₂, e t :=
          setIntegral_mono_set (he.mono_set hsub) (.of_forall he0)
            (.of_forall fun _ hx ↦ hx.2)
  linarith [h t₁ h1 t₂ h2 ha1 h12 h2T]

/-- **Decay of solutions of `y' ≤ −c y^{1+p}`** in integrated form: if
`y(t₂) + c y(t₂)^{1+p} (t₂ − t₁) ≤ y(t₁)` for all times `t₁ ≤ t₂` of a set of full measure, then
`y(T)^p ≤ 2 / (c (1 − 2^{−p}) (T − a))`, with no condition on the initial value. -/
theorem rpow_le_of_forall_add_rpow_mul_le {S : Set ℝ} {y : ℝ → ℝ} {a T c p : ℝ} (haT : a < T)
    (hc : 0 < c) (hp : 0 < p) (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hT : T ∈ S)
    (hy : ∀ t ∈ S, 0 ≤ y t)
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      y t₂ + c * y t₂ ^ (1 + p) * (t₂ - t₁) ≤ y t₁) :
    y T ^ p ≤ 2 / (c * (1 - 2 ^ (-p)) * (T - a)) := by
  set q : ℝ := 2 ^ (-p) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hp)
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hTa : 0 < T - a := sub_pos.2 haT
  rcases (hy T hT).eq_or_lt with h0 | hY
  · rw [← h0, Real.zero_rpow hp.ne']
    positivity
  set Y := y T
  have hYp : 0 < Y ^ p := Real.rpow_pos_of_pos hY p
  by_contra! hlt
  set δ : ℝ := (c * Y ^ p)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδT : 2 * δ / (1 - q) < T - a := by
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_lt_iff₀ h1q, hδ, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  -- the doubling argument
  have key (k : ℕ) : ∃ t ∈ S, t ≤ T ∧ T - 2 * δ * (1 - q ^ k) / (1 - q) ≤ t ∧ 2 ^ k * Y ≤ y t := by
    induction k with
    | zero => exact ⟨T, hT, le_rfl, by simp, by simp [Y]⟩
    | succ k ih =>
      obtain ⟨t, htS, htT, hta, hyt⟩ := ih
      have hqk : 0 < q ^ k := by positivity
      have e1 : 2 * δ * (1 - q ^ (k + 1)) / (1 - q) =
          2 * δ * (1 - q ^ k) / (1 - q) + 2 * δ * q ^ k := by
        field_simp
        ring
      have h2 : 2 * δ * (1 - q ^ (k + 1)) / (1 - q) ≤ 2 * δ / (1 - q) := by
        refine div_le_div_of_nonneg_right ?_ h1q.le
        exact mul_le_of_le_one_right (by positivity) (by linarith [pow_pos hq0 (k + 1)])
      have h3 : 0 < δ * q ^ k := by positivity
      have hsub : Ioo (t - 2 * δ * q ^ k) (t - δ * q ^ k) ⊆ Ioo a T := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have : (ae (volume.restrict (Ioo (t - 2 * δ * q ^ k) (t - δ * q ^ k)))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
        linarith
      obtain ⟨s, hsS, hs⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hS).and
        (ae_restrict_mem measurableSet_Ioo)).exists
      refine ⟨s, hsS, (hsub hs).2.le, by rw [e1]; linarith [hs.1], ?_⟩
      have h4 := h s hsS t htS (hsub hs).1 (by linarith [hs.2]) htT
      have h5 : 0 < 2 ^ k * Y := by positivity
      have h6 : 2 ^ k * Y ≤ c * y t ^ (1 + p) * (t - s) := by
        have e2 : ((2 : ℝ) ^ k) ^ p * q ^ k = 1 := by
          rw [hq, ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (2 ^ (-p)) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          simp [mul_comm]
        calc 2 ^ k * Y = 2 ^ k * Y * (((2 : ℝ) ^ k) ^ p * q ^ k) := by rw [e2, mul_one]
          _ = c * (2 ^ k * Y * (2 ^ k * Y) ^ p) * (δ * q ^ k) := by
              rw [hδ, Real.mul_rpow (by positivity) hY.le]
              field_simp
          _ ≤ c * (y t * y t ^ p) * (t - s) := by
              have h7 : δ * q ^ k ≤ t - s := by linarith [hs.2]
              have h8 : 0 ≤ y t := h5.le.trans hyt
              gcongr
          _ = _ := by rw [Real.rpow_add (h5.trans_le hyt), Real.rpow_one]
      rw [pow_succ]
      linarith
  -- a time before all the times of the doubling argument
  have hL : a < T - 2 * δ / (1 - q) := by linarith
  have : (ae (volume.restrict (Ioo a (T - 2 * δ / (1 - q))))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have h7 : 0 < 2 * δ / (1 - q) := by positivity
  have hsub : Ioo a (T - 2 * δ / (1 - q)) ⊆ Ioo a T := Ioo_subset_Ioo_right (by linarith)
  obtain ⟨s, hsS, hs⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hS).and
    (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y s / Y) (one_lt_two (α := ℝ))
  obtain ⟨t, htS, htT, hta, hyt⟩ := key k
  have h8 : 2 * δ * (1 - q ^ k) / (1 - q) ≤ 2 * δ / (1 - q) := by
    refine div_le_div_of_nonneg_right ?_ h1q.le
    exact mul_le_of_le_one_right (by positivity) (by linarith [pow_pos hq0 k])
  have hst : s ≤ t := by linarith [hs.2]
  have h9 := h s hsS t htS hs.1 hst htT
  have h10 : 0 ≤ c * y t ^ (1 + p) * (t - s) :=
    mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hy t htS) _)) (by linarith)
  rw [div_lt_iff₀ hY] at hk
  linarith

/-- A bound for the integrals over `(T, s]`, for almost every `s < t`, is a bound for the integral
over `(T, t)`. -/
theorem lintegral_Ioo_le_of_ae {F : ℝ → ℝ≥0∞} {T t : ℝ} (hTt : T < t) {K : ℝ≥0∞}
    (h : ∀ᵐ s ∂volume.restrict (Ioo T t), ∫⁻ τ in Ioc T s, F τ ≤ K) :
    ∫⁻ τ in Ioo T t, F τ ≤ K := by
  have h1 (r : ℝ) (hr : r < t) : ∃ s, r < s ∧ s < t ∧ ∫⁻ τ in Ioc T s, F τ ≤ K := by
    have h2 : Ioo (max T r) t ⊆ Ioo T t := Ioo_subset_Ioo_left (le_max_left _ _)
    have : (ae (volume.restrict (Ioo (max T r) t))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le,
        sub_pos]
      exact max_lt hTt hr
    obtain ⟨s, hs, hs'⟩ := ((ae_restrict_of_ae_restrict_of_subset h2 h).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨s, (le_max_right _ _).trans_lt hs'.1, hs'.2, hs⟩
  choose! s hs1 hs2 hs3 using h1
  set σ : ℕ → ℝ := fun n ↦ s (t - 1 / (n + 1))
  have hlt (n : ℕ) : t - 1 / ((n : ℝ) + 1) < t := sub_lt_self _ (by positivity)
  have hU : Ioo T t ⊆ ⋃ n, Ioc T (σ n) := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hτ.2)
    exact mem_iUnion.2 ⟨n, hτ.1, by linarith [hs1 _ (hlt n)]⟩
  refine (lintegral_mono_set hU).trans ?_
  rw [setLIntegral_iUnion_of_directed]
  · exact iSup_le fun n ↦ hs3 _ (hlt n)
  · intro m n
    rcases le_total (σ m) (σ n) with h | h
    · exact ⟨n, Ioc_subset_Ioc_right h, Subset.rfl⟩
    · exact ⟨m, Subset.rfl, Ioc_subset_Ioc_right h⟩

/-- **Good time slices**: if a set `P` fills a fraction `μ₀` of `I × B`, then the times at which its
slice fills a fraction `μ₀/2` of `B` have measure at least `μ₀/2 |I|`. -/
theorem exists_good_slices {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {P : Set (ℝ × Y)} (hP : MeasurableSet P) {I : Set ℝ} (hI : MeasurableSet I)
    (hIt : volume I ≠ ⊤) {B : Set Y} (hB : MeasurableSet B) (hB0 : ν B ≠ 0) (hBt : ν B ≠ ⊤)
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (h : ENNReal.ofReal μ₀ * (volume.prod ν) (I ×ˢ B) ≤ (volume.prod ν) (I ×ˢ B ∩ P)) :
    ∃ G ⊆ I, MeasurableSet G ∧ ENNReal.ofReal (μ₀ / 2) * volume I ≤ volume G ∧
      ∀ t ∈ G, ENNReal.ofReal (μ₀ / 2) * ν B ≤ ν (B ∩ Prod.mk t ⁻¹' P) := by
  set m : ℝ → ℝ≥0∞ := fun t ↦ ν (B ∩ Prod.mk t ⁻¹' P) with hm
  have hmm : Measurable m := by
    have := measurable_measure_prodMk_left (ν := ν) ((MeasurableSet.univ.prod hB).inter hP)
    convert this using 3
    ext x
    simp
  set c := ENNReal.ofReal (μ₀ / 2) * ν B
  set G := I ∩ {t | c ≤ m t}
  have hG : MeasurableSet G := hI.inter (measurableSet_le measurable_const hmm)
  refine ⟨G, inter_subset_left, hG, ?_, fun t ht ↦ ht.2⟩
  have h1 : (volume.prod ν) (I ×ˢ B ∩ P) = ∫⁻ t in I, m t := by
    rw [Measure.prod_apply ((hI.prod hB).inter hP), ← lintegral_indicator hI]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      congr 1
      ext x
      simp [ht]
    · rw [indicator_of_notMem ht]
      convert measure_empty (μ := ν)
      ext x
      simp [ht]
  have h2 : ∫⁻ t in I, m t ≤ ν B * volume G + c * volume I := by
    calc ∫⁻ t in I, m t ≤ ∫⁻ t in I, (G.indicator (fun _ ↦ ν B) t + c) := by
          refine setLIntegral_mono' hI fun t ht ↦ ?_
          by_cases h3 : c ≤ m t
          · rw [indicator_of_mem (show t ∈ G from ⟨ht, h3⟩)]
            exact (measure_mono inter_subset_left).trans le_self_add
          · exact (not_le.1 h3).le.trans le_add_self
      _ ≤ _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
          gcongr
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator_const hG]
  have h3 : ν B * (ENNReal.ofReal (μ₀ / 2) * volume I) + c * volume I ≤
      ν B * volume G + c * volume I := by
    refine le_trans (le_of_eq ?_) (h.trans (h1.trans_le h2))
    rw [Measure.prod_prod, show μ₀ = μ₀ / 2 + μ₀ / 2 by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [c, add_halves]
    ring
  exact (ENNReal.mul_le_mul_iff_right hB0 hBt).1 ((ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt) hIt)).1 h3)

end EllipticRegularity.Parabolic

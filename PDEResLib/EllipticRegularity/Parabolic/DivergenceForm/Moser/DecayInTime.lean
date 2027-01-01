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
* `rpow_le_of_forall_add_rpow_mul_measure_le`: the bound for `W' ≤ −c W^{1+p}` on a set of times.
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
private theorem continuous_measureReal_inter_Ioc {G : Set ℝ} {T : ℝ} :
    Continuous fun t ↦ volume.real (G ∩ Ioc t T) := by
  refine (LipschitzWith.of_le_add fun t s ↦ ?_).continuous
  have h1 : G ∩ Ioc t T ⊆ (G ∩ Ioc s T) ∪ Ioc t s := fun x hx ↦
    (le_or_gt x s).elim (fun h ↦ .inr ⟨hx.2.1, h⟩) fun h ↦ .inl ⟨hx.1, h, hx.2.2⟩
  have h2 : volume ((G ∩ Ioc s T) ∪ Ioc t s) ≠ ⊤ := measure_union_ne_top
    (measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne) measure_Ioc_lt_top.ne
  refine (measureReal_mono h1 h2).trans ((measureReal_union_le _ _).trans ?_)
  rw [Real.volume_real_Ioc, dist_comm, Real.dist_eq]
  exact add_le_add le_rfl (max_le (le_abs_self _) (abs_nonneg _))

/-- A property that holds at almost every time of `(a, T)` holds at some time of each interval
`(b, c) ⊆ (a, T)`. -/
theorem exists_between_of_ae_Ioo {a T b c : ℝ} {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Ioo a T), p t) (hab : a ≤ b) (hbc : b < c) (hcT : c ≤ T) :
    ∃ t, b < t ∧ t < c ∧ p t := by
  obtain ⟨t, ht, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simpa using hbc) (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hab hcT) hp)
  exact ⟨t, ht.1, ht.2, h⟩

/-- For a set `S` of almost all times, the measure of `G ∩ (s, T]` takes values in each interval
`(α, β) ⊆ [0, |G ∩ (a, T]|]` at times `s` of `S`. -/
private theorem exists_mem_measureReal_inter_Ioc_mem_Ioo {S G : Set ℝ} {a T α β : ℝ} (haT : a < T)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ volume.real (G ∩ Ioc a T)) :
    ∃ s ∈ S, s ∈ Ioo a T ∧ volume.real (G ∩ Ioc s T) ∈ Ioo α β := by
  have hg : Continuous fun t ↦ volume.real (G ∩ Ioc t T) := continuous_measureReal_inter_Ioc
  obtain ⟨y, hαy, hyβ⟩ := exists_between hαβ
  obtain ⟨s₀, hs₀, rfl⟩ := intermediate_value_Ioo' haT.le hg.continuousOn
    (show y ∈ Ioo _ _ from ⟨by simpa using hα.trans_lt hαy, hyβ.trans_le hβ⟩)
  obtain ⟨b, c, hbc, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hg.tendsto s₀).eventually (Ioo_mem_nhds hαy hyβ) |>.and (Ioo_mem_nhds hs₀.1 hs₀.2))
  have h1 : Ioo b c ⊆ Ioo a T := fun s hs ↦ (hsub hs).2
  obtain ⟨s, hs, hsS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simpa using hbc.1.trans hbc.2) (ae_restrict_of_ae_restrict_of_subset h1 hS)
  exact ⟨s, hsS, h1 hs, (hsub hs).1⟩

/-- The doubled values `2^k Y` for the equation `y' = −c y^{1+p}` and the time `δ = 1/(c Y^p)`:
`2^k Y = c (2^k Y)^{1+p} δ 2^{−pk}`. -/
private theorem two_pow_mul_eq_mul_rpow {c p Y δ : ℝ} (hY : 0 < Y) (hδ : c * Y ^ p * δ = 1)
    (k : ℕ) : 2 ^ k * Y = c * (2 ^ k * Y) ^ (1 + p) * (δ * (2 ^ (-p)) ^ k) := by
  have h : ((2 : ℝ) ^ k) ^ p * (2 ^ (-p)) ^ k = 1 := by
    rw [← Real.rpow_pow_comm zero_le_two, ← mul_pow, ← Real.rpow_add two_pos, add_neg_cancel,
      Real.rpow_zero, one_pow]
  rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by positivity) hY.le]
  linear_combination (-(2 ^ k * Y)) * (h + ((2 : ℝ) ^ k) ^ p * (2 ^ (-p)) ^ k * hδ)

/-- **The differential inequality `y' ≤ −c y^{1+p}` on a set of times**, in integrated form: let
`y(t₂) + c X^{1+p} |G ∩ (t₁, t₂]| ≤ y(t₁)` for all times `t₁ ≤ t₂` of a set `S` of full measure and
all `0 ≤ X ≤ y(t₂)`. If `y(T) > 0`, then `y(T)^p ≤ 2 / (c (1 − 2^{−p}) |G ∩ (a, T]|)`, with no
condition on the initial value. -/
theorem rpow_le_of_forall_add_rpow_mul_measure_le {S G : Set ℝ} (hG : MeasurableSet G) {y : ℝ → ℝ}
    {a T c p : ℝ} (haT : a < T) (hc : 0 < c) (hp : 0 < p)
    (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hT : T ∈ S) (hyT : 0 < y T)
    (hGm : 0 < volume.real (G ∩ Ioc a T))
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T → ∀ X, 0 ≤ X → X ≤ y t₂ →
      y t₂ + c * X ^ (1 + p) * volume.real (G ∩ Ioc t₁ t₂) ≤ y t₁) :
    y T ^ p ≤ 2 / (c * (1 - 2 ^ (-p)) * volume.real (G ∩ Ioc a T)) := by
  set Y := y T
  set q : ℝ := 2 ^ (-p)
  set g : ℝ → ℝ := fun t ↦ volume.real (G ∩ Ioc t T)
  have hq0 : 0 < q := by positivity
  have h1q : 0 < 1 - q :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hp))
  have hg0 (t : ℝ) : 0 ≤ g t := measureReal_nonneg
  have hfin (t s : ℝ) : volume (G ∩ Ioc t s) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne
  have hanti {t s : ℝ} (hts : t ≤ s) : g s ≤ g t :=
    measureReal_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_left hts)) (hfin _ _)
  by_contra! hlt
  obtain ⟨δ, hδ, hδY⟩ : ∃ δ, 0 < δ ∧ c * Y ^ p * δ = 1 :=
    ⟨(c * Y ^ p)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have hδM : 2 * δ / (1 - q) < g a := by
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_lt_iff₀ h1q]
    calc 2 * δ < Y ^ p * (c * (1 - q) * g a) * δ := by gcongr
      _ = _ := by linear_combination g a * (1 - q) * hδY
  have hB (k : ℕ) : 2 * δ * (1 - q ^ k) / (1 - q) ≤ 2 * δ / (1 - q) := by
    refine div_le_div_of_nonneg_right ?_ h1q.le
    exact mul_le_of_le_one_right (by positivity) (by linarith [pow_pos hq0 k])
  -- the doubling argument
  have key (k : ℕ) : ∃ t ∈ S, a < t ∧ t ≤ T ∧ g t ≤ 2 * δ * (1 - q ^ k) / (1 - q) ∧
      2 ^ k * Y ≤ y t := by
    induction k with
    | zero => exact ⟨T, hT, haT, le_rfl, by simp [g], by simp [Y]⟩
    | succ k ih =>
      obtain ⟨t, htS, hat, htT, hgt, hyt⟩ := ih
      have e1 : 2 * δ * (1 - q ^ (k + 1)) / (1 - q) =
          2 * δ * (1 - q ^ k) / (1 - q) + 2 * δ * q ^ k := by
        field_simp
        ring
      have h3 : 0 < δ * q ^ k := by positivity
      obtain ⟨s, hsS, hs, h4, h5⟩ := exists_mem_measureReal_inter_Ioc_mem_Ioo (G := G)
        (α := g t + δ * q ^ k) (β := g t + 2 * δ * q ^ k) haT hS (add_nonneg (hg0 t) h3.le)
        (by linarith) (by linarith [hB (k + 1)])
      have hst : s ≤ t := (lt_of_not_ge fun h ↦ by linarith [hanti h]).le
      refine ⟨s, hsS, hs.1, hs.2.le, by linarith, ?_⟩
      have h6 : g s = volume.real (G ∩ Ioc s t) + g t := by
        rw [← measureReal_union ((Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right
          inter_subset_right) (hG.inter measurableSet_Ioc) (hfin _ _) (hfin _ _),
          ← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc hst htT]
      have h8 : 2 ^ k * Y ≤ c * (2 ^ k * Y) ^ (1 + p) * volume.real (G ∩ Ioc s t) := by
        refine (two_pow_mul_eq_mul_rpow hyT hδY k).trans_le ?_
        gcongr
        linarith
      rw [pow_succ]
      linarith [h s hsS t htS hs.1 hst htT _ (by positivity) hyt]
  -- a time before all the times of the doubling argument
  obtain ⟨s, hsS, hs, h1, -⟩ := exists_mem_measureReal_inter_Ioc_mem_Ioo haT hS
    (by positivity) hδM le_rfl
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y s / Y) (one_lt_two (α := ℝ))
  obtain ⟨t, htS, -, htT, hgt, hyt⟩ := key k
  have hst : s ≤ t := (lt_of_not_ge fun h ↦ by linarith [hanti h, hB k]).le
  have h2 := h s hsS t htS hs.1 hst htT 0 le_rfl (hyt.trans' (by positivity))
  rw [Real.zero_rpow (by positivity), mul_zero, zero_mul, add_zero] at h2
  rw [div_lt_iff₀ hyT] at hk
  linarith

/-- **A quadratic differential inequality in integrated form**: let
`W(t₂) + c X² |G ∩ (t₁, t₂]| ≤ W(t₁)` for all times `t₁ ≤ t₂` of a set `S` of full measure and all
`0 ≤ X ≤ W(t₂)`. Then `W(T) ≤ 16 / (c |G ∩ (a, T]|)`. -/
theorem le_of_forall_add_sq_mul_le {S G : Set ℝ} (hG : MeasurableSet G) {W : ℝ → ℝ} {a T c : ℝ}
    (haT : a < T) (hc : 0 < c) (hS : ∀ᵐ t ∂volume.restrict (Ioo a T), t ∈ S) (hT : T ∈ S)
    (hGm : 0 < volume.real (G ∩ Ioc a T))
    (h : ∀ t₁ ∈ S, ∀ t₂ ∈ S, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T → ∀ X, 0 ≤ X → X ≤ W t₂ →
      W t₂ + c * X ^ 2 * volume.real (G ∩ Ioc t₁ t₂) ≤ W t₁) :
    W T ≤ 16 / (c * volume.real (G ∩ Ioc a T)) := by
  rcases le_or_gt (W T) 0 with h0 | h0
  · exact h0.trans (by positivity)
  have h1 := rpow_le_of_forall_add_rpow_mul_measure_le (p := 1) hG haT hc one_pos hS hT h0 hGm
    fun t₁ h1 t₂ h2 ha h12 h2T X hX hXW ↦ by
      simpa [one_add_one_eq_two] using h t₁ h1 t₂ h2 ha h12 h2T X hX hXW
  rw [Real.rpow_one] at h1
  refine h1.trans ((div_le_div_iff₀ (by norm_num; positivity) (by positivity)).2 ?_)
  norm_num [Real.rpow_neg_one]
  nlinarith [mul_pos hc hGm]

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
  rcases (hy T hT).eq_or_lt with h0 | h0
  · have : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hp)
    rw [← h0, Real.zero_rpow hp.ne']
    exact div_nonneg two_pos.le (mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith))
  have e {t s : ℝ} (hts : t ≤ s) : volume.real (univ ∩ Ioc t s) = s - t := by
    rw [univ_inter, Real.volume_real_Ioc_of_le hts]
  rw [← e haT.le]
  refine rpow_le_of_forall_add_rpow_mul_measure_le .univ haT hc hp hS hT h0
    (by rw [e haT.le]; linarith) fun t₁ h1 t₂ h2 ha h12 h2T X hX hXy ↦ ?_
  rw [e h12]
  refine (h t₁ h1 t₂ h2 ha h12 h2T).trans' ?_
  have := sub_nonneg.2 h12
  gcongr

/-- A bound for the integrals over `(T, s]`, for almost every `s < t`, is a bound for the integral
over `(T, t)`. -/
theorem lintegral_Ioo_le_of_ae {F : ℝ → ℝ≥0∞} {T t : ℝ} (hTt : T < t) {K : ℝ≥0∞}
    (h : ∀ᵐ s ∂volume.restrict (Ioo T t), ∫⁻ τ in Ioc T s, F τ ≤ K) :
    ∫⁻ τ in Ioo T t, F τ ≤ K := by
  choose σ h1 _ h3 using fun n : ℕ ↦ exists_between_of_ae_Ioo h (le_max_left T (t - 1 / (n + 1)))
    (max_lt hTt (sub_lt_self t (by positivity))) le_rfl
  have hU : Ioo T t ⊆ ⋃ n, Ioc T (σ n) := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hτ.2)
    exact mem_iUnion.2 ⟨n, hτ.1, by linarith [(le_max_right _ _).trans_lt (h1 n)]⟩
  have hd := (Std.Total.directed (r := (· ≤ ·)) σ).mono_comp _ (rb := (· ⊆ ·)) (g := Ioc T)
    fun _ _ h ↦ Ioc_subset_Ioc_right h
  exact (lintegral_mono_set hU).trans
    ((setLIntegral_iUnion_of_directed _ hd).trans_le (iSup_le h3))

/-- **Good time slices**: if a set `P` fills a fraction `μ₀` of `I × B`, then the times at which its
slice fills a fraction `μ₀/2` of `B` have measure at least `μ₀/2 |I|`. -/
theorem exists_good_slices {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {P : Set (ℝ × Y)} (hP : MeasurableSet P) {I : Set ℝ} (hI : MeasurableSet I)
    (hIt : volume I ≠ ⊤) {B : Set Y} (hB : MeasurableSet B) (hB0 : ν B ≠ 0) (hBt : ν B ≠ ⊤)
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (h : ENNReal.ofReal μ₀ * (volume.prod ν) (I ×ˢ B) ≤ (volume.prod ν) (I ×ˢ B ∩ P)) :
    ∃ G ⊆ I, MeasurableSet G ∧ ENNReal.ofReal (μ₀ / 2) * volume I ≤ volume G ∧
      ∀ t ∈ G, ENNReal.ofReal (μ₀ / 2) * ν B ≤ ν (B ∩ Prod.mk t ⁻¹' P) := by
  set m : ℝ → ℝ≥0∞ := fun t ↦ ν (B ∩ Prod.mk t ⁻¹' P)
  have hm : m = fun t ↦ ν.restrict B (Prod.mk t ⁻¹' P) := funext fun t ↦ by
    rw [Measure.restrict_apply' hB, inter_comm]
  set c := ENNReal.ofReal (μ₀ / 2) * ν B
  have hc : MeasurableSet {t | c ≤ m t} :=
    measurableSet_le measurable_const (hm ▸ measurable_measure_prodMk_left hP)
  set G := I ∩ {t | c ≤ m t}
  refine ⟨G, inter_subset_left, hI.inter hc, ?_, fun t ht ↦ ht.2⟩
  have h1 : (volume.prod ν) (I ×ˢ B ∩ P) = ∫⁻ t in I, m t := by
    rw [inter_comm, ← Measure.restrict_apply hP, ← Measure.prod_restrict, Measure.prod_apply hP, hm]
  have h2 : ∫⁻ t in I, m t ≤ ν B * volume G + c * volume I := by
    rw [← lintegral_inter_add_sdiff m I hc, ← setLIntegral_const, ← setLIntegral_const]
    exact add_le_add (lintegral_mono fun t ↦ measure_mono inter_subset_left)
      ((setLIntegral_mono' (hI.diff hc) fun t ht ↦ (not_le.1 ht.2).le).trans
        (lintegral_mono_set sdiff_subset))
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

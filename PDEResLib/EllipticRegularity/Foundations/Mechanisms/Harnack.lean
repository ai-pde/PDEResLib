import PDEResLib.EllipticRegularity.Foundations.Covering.Covering
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The `L^ε` lemma and the Harnack inequality

The abstract half of Krylov–Safonov theory, on any `DyadicSystem`. The method-specific input is the
**dyadic point estimate** with constants `M > 1`, `0 < μ < 1`: whenever `u ≤ t` at some point of the
parent of a dyadic cube `Q`, then `u ≤ M t` on a fraction `μ` of `Q`. (Viscosity methods derive it
from ABP and barriers, energy methods from De Giorgi's lemmas, in both cases by scaling a unit-size
estimate.)

The estimate comes in a measure-theoretic form (`DyadicPointEstimate`, for a.e.-defined functions,
e.g. energy methods) and a pointwise form (`DyadicPointEstimatePointwise`, for continuous viscosity
solutions), which implies the former; the theorems below take the measure-theoretic form.

* `measure_gt_pow_le` — **measure decay**: for `u` with the dyadic point estimate and
  `|{u ≤ M} ∩ Q₀| ≥ μ |Q₀|`, `|{u > Mᵏ} ∩ Q₀| ≤ (1 − μ)ᵏ |Q₀|` for all `k` (by the covering lemma
  `measure_le_mul_of_dyadic`, with `E = {u > M^{k+1}}`, `F = {u > Mᵏ}`);
* `measure_gt_le_rpow` — the **`L^ε` lemma**: `|{u > t} ∩ Q₀| ≤ C t^{−ε} |Q₀|` for all `t > 0`,
  `ε = log(1/(1−μ)) / log M`;
* `setLIntegral_rpow_le_of_measure_gt_le` — **layer cake**: such a distribution bound gives
  `⨍_A u^{ε/2} ≤ C'`, the form used in the weak Harnack inequality;
* `exists_setLIntegral_rpow_le_of_measure_gt_pow_le`: the same for geometric decay, with an exponent
  at most `1`;
* `ae_le_mul_of_setAverage_rpow_le_of_le_setAverage_rpow` — **Harnack from its two halves**: a weak
  Harnack bound
  `(⨍_A u^ε)^{1/ε} ≤ C₁ u` a.e. on `A⁺` and a local bound `u ≤ C₂ (⨍_A u^ε)^{1/ε}` a.e. on `A⁻` give
  `u(x) ≤ C₁ C₂ u(y)` for a.e. `x ∈ A⁻`, `y ∈ A⁺`. (`A⁻`, `A⁺` are arbitrary: the same cylinder in
  the elliptic case, a past and a future cylinder in the parabolic and kinetic cases.)

The time-shifted ("stacked") covering lemma used for the parabolic and kinetic `L^ε` lemmas, and
Harnack chains over connected sets, will be added with the first papers that need them.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory

noncomputable section

namespace EllipticRegularity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **dyadic point estimate** with constants `M, μ₀` for `u`, measure-theoretic form: if
`{u ≤ t}` has positive measure in the parent of a dyadic cube `Q`, then `u ≤ M t` on a fraction `μ₀`
of `Q`. -/
def DyadicPointEstimate (D : DyadicSystem X μ) (u : X → ℝ) (M μ₀ : ℝ) : Prop :=
  ∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t : ℝ, 0 < t → 0 < μ {x | x ∈ D.parent Q ∧ u x ≤ t} →
    ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ M * t}

/-- The **dyadic point estimate**, pointwise form: if `u ≤ t` at some point of the parent of a
dyadic cube `Q`, then `u ≤ M t` on a fraction `μ₀` of `Q`. -/
def DyadicPointEstimatePointwise (D : DyadicSystem X μ) (u : X → ℝ) (M μ₀ : ℝ) : Prop :=
  ∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t : ℝ, 0 < t → (∃ x ∈ D.parent Q, u x ≤ t) →
    ENNReal.ofReal μ₀ * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ M * t}

/-- The pointwise form implies the measure-theoretic form. -/
theorem DyadicPointEstimatePointwise.toDyadicPointEstimate {D : DyadicSystem X μ} {u : X → ℝ}
    {M μ₀ : ℝ} (h : DyadicPointEstimatePointwise D u M μ₀) : DyadicPointEstimate D u M μ₀ :=
  fun k Q hQ t ht hpos ↦ h k Q hQ t ht (nonempty_of_measure_ne_zero hpos.ne')

/-- If `u ≤ L` on a fraction `c` of `Q` (of finite measure), then `u > L` on at most a fraction
`1 − c` of `Q`. -/
lemma measure_gt_le_of_measure_le {Q : Set X} (hQ : μ Q ≠ ⊤) {u : X → ℝ} (hu : Measurable u)
    {L c : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c * μ Q ≤ μ {y | y ∈ Q ∧ u y ≤ L}) :
    μ {y | y ∈ Q ∧ L < u y} ≤ ENNReal.ofReal (1 - c) * μ Q := by
  convert measure_sdiff_le_of_le_measure_inter hQ (measurableSet_le hu measurable_const) hc h
    using 2
  ext y
  simp

namespace DyadicSystem

variable (D : DyadicSystem X μ)

/-- The top cube is measurable. -/
lemma measurableSet_top : MeasurableSet D.top :=
  D.measurableSet_of_mem 0 D.top (by rw [D.cubes_zero]; rfl)

/-- Every dyadic cube lies in the top cube. -/
lemma subset_top {k : ℕ} {Q : Set X} (hQ : Q ∈ D.cubes k) : Q ⊆ D.top :=
  D.sUnion_cubes k ▸ Set.subset_sUnion_of_mem hQ

end DyadicSystem

/-- One step of the measure decay for two sets `A`, `B`: if `B` fills a fraction `c` of `Q₀`, and of
every dyadic cube whose parent meets `A` in positive measure, then `|Q₀ \ B| ≤ (1 − c) |Q₀ \ A|`. -/
lemma measure_top_sdiff_le (D : DyadicSystem X μ) {A B : Set X} (hB : MeasurableSet B) {c : ℝ}
    (hc : 0 < c) (htop : ENNReal.ofReal c * μ D.top ≤ μ (D.top ∩ B))
    (h : ∀ k, ∀ Q ∈ D.cubes (k + 1), μ (D.parent Q ∩ A) ≠ 0 →
      ENNReal.ofReal c * μ Q ≤ μ (Q ∩ B)) :
    μ (D.top \ B) ≤ ENNReal.ofReal (1 - c) * μ (D.top \ A) := by
  refine measure_le_mul_of_dyadic_ae D (D.measurableSet_top.diff hB) Set.sdiff_subset
    (by linarith) (measure_sdiff_le_of_le_measure_inter D.measure_top_lt_top.ne hB hc.le htop)
    fun k Q hQ hbad ↦ ?_
  have hnull : μ (D.parent Q ∩ A) = 0 := by
    by_contra hne
    refine hbad.not_ge (le_trans (measure_mono ?_)
      (measure_sdiff_le_of_le_measure_inter (measure_ne_top_of_subset (D.subset_top hQ)
        D.measure_top_lt_top.ne) hB hc.le (h k Q hQ hne)))
    exact fun y hy ↦ ⟨hy.2, hy.1.2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxP
  exact ⟨D.subset_top (D.parent_mem k Q hQ) hxP, fun hxA ↦ hx ⟨hxP, hxA⟩⟩

/-- **Measure decay for a sequence of sets.** If `A (k + 1)` fills a fraction `c` of `Q₀`, and of
every dyadic cube whose parent meets `A k` in positive measure, then
`|Q₀ \ A k| ≤ (1 − c)ᵏ |Q₀|`. -/
lemma measure_top_sdiff_le_pow (D : DyadicSystem X μ) {A : ℕ → Set X}
    (hA : ∀ k, MeasurableSet (A k)) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (htop : ∀ k, ENNReal.ofReal c * μ D.top ≤ μ (D.top ∩ A (k + 1)))
    (h : ∀ n k, ∀ Q ∈ D.cubes (k + 1), μ (D.parent Q ∩ A n) ≠ 0 →
      ENNReal.ofReal c * μ Q ≤ μ (Q ∩ A (n + 1))) (k : ℕ) :
    μ (D.top \ A k) ≤ ENNReal.ofReal ((1 - c) ^ k) * μ D.top := by
  induction k with
  | zero => simpa using measure_mono Set.sdiff_subset
  | succ k ih =>
    refine (measure_top_sdiff_le D (hA _) hc (htop k) (h k)).trans ?_
    rw [pow_succ', ENNReal.ofReal_mul (by linarith), mul_assoc]
    gcongr

/-- One step of the measure decay: `|{u > M^{k+1}} ∩ Q₀| ≤ (1 − μ₀) |{u > Mᵏ} ∩ Q₀|`. -/
lemma measure_gt_pow_succ_le (D : DyadicSystem X μ) {u : X → ℝ} (hu : Measurable u)
    {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hpt : DyadicPointEstimate D u M μ₀)
    (htop : ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M}) (k : ℕ) :
    μ {y | y ∈ D.top ∧ M ^ (k + 1) < u y} ≤
      ENNReal.ofReal (1 - μ₀) * μ {y | y ∈ D.top ∧ M ^ k < u y} := by
  have hset (L : ℝ) : {y | y ∈ D.top ∧ L < u y} = D.top \ {y | u y ≤ L} := by ext; simp
  rw [hset, hset]
  refine measure_top_sdiff_le D (measurableSet_le hu measurable_const) hμ₀ (htop.trans ?_)
    fun j Q hQ hne ↦ ?_
  · exact measure_mono fun y hy ↦ ⟨hy.1, hy.2.trans (le_self_pow₀ hM.le k.succ_ne_zero)⟩
  · rw [pow_succ']
    exact hpt j Q hQ (M ^ k) (by positivity) (pos_iff_ne_zero.2 hne)

/-- **Measure decay** from the dyadic point estimate. -/
theorem measure_gt_pow_le (D : DyadicSystem X μ) {u : X → ℝ} (hu : Measurable u)
    {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) (hpt : DyadicPointEstimate D u M μ₀)
    (htop : ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M}) (k : ℕ) :
    μ {y | y ∈ D.top ∧ M ^ k < u y} ≤ ENNReal.ofReal ((1 - μ₀) ^ k) * μ D.top := by
  induction k with
  | zero => simpa using measure_mono (Set.sep_subset D.top _)
  | succ k ih =>
    refine (measure_gt_pow_succ_le D hu hM hμ₀ hpt htop k).trans ?_
    rw [pow_succ', ENNReal.ofReal_mul (by linarith), mul_assoc]
    gcongr

/-- **The `L^ε` lemma.** -/
theorem measure_gt_le_rpow {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (D : DyadicSystem X μ) (u : X → ℝ), Measurable u →
      DyadicPointEstimate D u M μ₀ →
      ENNReal.ofReal μ₀ * μ D.top ≤ μ {y | y ∈ D.top ∧ u y ≤ M} →
      ∀ t : ℝ, 0 < t → μ {y | y ∈ D.top ∧ t < u y} ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ D.top := by
  obtain ⟨ε, hε, h⟩ := exists_le_rpow_neg_of_pow_le hM (sub_pos.2 hμ₀') (by linarith) le_rfl
  refine ⟨ε, 1 / (1 - μ₀), hε, one_div_pos.2 (sub_pos.2 hμ₀'), fun D u hu hpt htop ↦
    h _ _ (fun t ↦ measure_mono fun y hy ↦ hy.1) fun k t hk ↦ ?_⟩
  rw [one_mul]
  refine le_trans (measure_mono ?_) (measure_gt_pow_le D hu hM hμ₀ hμ₀' hpt htop k)
  exact fun y hy ↦ ⟨hy.1, hk.trans_lt hy.2⟩

/-- **The `L^ε` lemma for a growing family of sets.** Let `G t` be increasing in `t`. If, whenever
`G t` meets the parent of a dyadic cube `Q`, the set `G (M t)` fills a fraction `μ₀` of `Q`, then
the measure of the complement of `G t` decays like a power of `t`. -/
theorem measure_sdiff_le_rpow {M μ₀ : ℝ} (hM : 1 < M) (hμ₀ : 0 < μ₀) (hμ₀' : μ₀ < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (D : DyadicSystem X μ) (G : ℝ → Set X),
      (∀ t, 1 ≤ t → MeasurableSet (G t)) → Monotone G →
      (∀ k, ∀ Q ∈ D.cubes (k + 1), ∀ t, 1 ≤ t → (D.parent Q ∩ G t).Nonempty →
        ENNReal.ofReal μ₀ * μ Q ≤ μ (Q ∩ G (M * t))) →
      ENNReal.ofReal μ₀ * μ D.top ≤ μ (D.top ∩ G M) →
      ∀ t : ℝ, 0 < t → μ (D.top \ G t) ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ D.top := by
  obtain ⟨ε, hε, h⟩ := exists_le_rpow_neg_of_pow_le hM (sub_pos.2 hμ₀') (by linarith) le_rfl
  refine ⟨ε, 1 / (1 - μ₀), hε, one_div_pos.2 (sub_pos.2 hμ₀'), fun D G hG hmono hpt htop ↦
    h _ _ (fun t ↦ measure_mono Set.sdiff_subset) fun k t hk ↦ ?_⟩
  have h1 (k : ℕ) : 1 ≤ M ^ k := one_le_pow₀ hM.le
  rw [one_mul]
  refine (measure_mono (Set.sdiff_subset_sdiff_right (hmono hk))).trans
    (measure_top_sdiff_le_pow D (A := fun k ↦ G (M ^ k)) (fun k ↦ hG _ (h1 k)) hμ₀ hμ₀'
      (fun k ↦ htop.trans ?_) (fun n k Q hQ hne ↦ ?_) k)
  · gcongr
    exact hmono (le_self_pow₀ hM.le k.succ_ne_zero)
  · simpa only [pow_succ'] using hpt k Q hQ _ (h1 n) (nonempty_of_measure_ne_zero hne)

/-- `∫_{(1, ∞)} C s^{−2} ds = C`. -/
lemma lintegral_Ioi_one_mul_rpow_neg_two {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ s in Set.Ioi (1 : ℝ), ENNReal.ofReal (C * s ^ (-2 : ℝ)) = ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦
      mul_nonneg hC (Real.rpow_nonneg (zero_lt_one.trans hs).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- **Layer cake**: a distribution bound `|{u > t} ∩ A| ≤ C t^{−ε} |A|` gives `⨍_A u^{ε/2} ≤ C'`. -/
theorem setLIntegral_rpow_le_of_measure_gt_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (A : Set X) (u : X → ℝ), MeasurableSet A → Measurable u →
      (∀ y ∈ A, 0 ≤ u y) →
      (∀ t : ℝ, 0 < t → μ {y | y ∈ A ∧ t < u y} ≤ ENNReal.ofReal (C * t ^ (-ε)) * μ A) →
      ∫⁻ y in A, ENNReal.ofReal (u y ^ (ε / 2)) ∂μ ≤ ENNReal.ofReal C' * μ A := by
  refine ⟨1 + C, by linarith, fun A u hA hu hu0 hdist ↦ ?_⟩
  have hv : Measurable fun y ↦ u y ^ (ε / 2) := hu.pow_const _
  -- the distribution function of `u^{ε/2}` is `≤ C s^{−2} |A|`
  have hbound : ∀ s : ℝ, 0 < s → μ.restrict A {y | s < u y ^ (ε / 2)} ≤
      ENNReal.ofReal (C * s ^ (-2 : ℝ)) * μ A := by
    intro s hs
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hv)]
    have hsub : {y | s < u y ^ (ε / 2)} ∩ A ⊆ {y | y ∈ A ∧ s ^ (2 / ε) < u y} := fun y hy ↦
      ⟨hy.2, by rw [← Real.lt_rpow_inv_iff_of_pos hs.le (hu0 y hy.2) (by positivity), inv_div]
                exact hy.1⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := hdist _ (Real.rpow_pos_of_pos hs _)
      _ = _ := by rw [← Real.rpow_mul hs.le, show 2 / ε * -ε = -2 by field_simp]
  calc ∫⁻ y in A, ENNReal.ofReal (u y ^ (ε / 2)) ∂μ
        = ∫⁻ s in Set.Ioi 0, μ.restrict A {y | s < u y ^ (ε / 2)} :=
          lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_forall_mem hA fun y hy ↦
            Real.rpow_nonneg (hu0 y hy) _) hv.aemeasurable
    _ = (∫⁻ s in Set.Ioc 0 1, μ.restrict A {y | s < u y ^ (ε / 2)}) +
          ∫⁻ s in Set.Ioi 1, μ.restrict A {y | s < u y ^ (ε / 2)} := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
            lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    _ ≤ (∫⁻ _ in Set.Ioc (0 : ℝ) 1, μ A) +
          ∫⁻ s in Set.Ioi 1, ENNReal.ofReal (C * s ^ (-2 : ℝ)) * μ A := by
          refine add_le_add (lintegral_mono fun s ↦ ?_)
            (setLIntegral_mono' measurableSet_Ioi fun s (hs : 1 < s) ↦
              hbound s (zero_lt_one.trans hs))
          exact (measure_mono (Set.subset_univ _)).trans (Measure.restrict_apply_univ A).le
    _ = ENNReal.ofReal (1 + C) * μ A := by
          rw [setLIntegral_const, Real.volume_Ioc, lintegral_mul_const _ (by fun_prop),
            lintegral_Ioi_one_mul_rpow_neg_two hC.le, ENNReal.ofReal_add zero_le_one hC.le]
          simp [add_mul]

/-- **From geometric decay to a power**: if `|{u > Mᵏ} ∩ A| ≤ C rᵏ |A|` for all `k`, where
`r < 1 < M`, then `⨍_A u^ε ≤ C'` for some `ε ≤ 1`. -/
theorem exists_setLIntegral_rpow_le_of_measure_gt_pow_le {M r C : ℝ} (hM : 1 < M) (hr : 0 < r)
    (hr1 : r < 1) (hC : 1 ≤ C) : ∃ ε C' : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < C' ∧ ∀ (A : Set X) (u : X → ℝ),
      MeasurableSet A → Measurable u → (∀ y ∈ A, 0 ≤ u y) →
      (∀ k : ℕ, μ {y | y ∈ A ∧ M ^ k < u y} ≤ ENNReal.ofReal (C * r ^ k) * μ A) →
      ∫⁻ y in A, ENNReal.ofReal (u y ^ ε) ∂μ ≤ ENNReal.ofReal C' * μ A := by
  obtain ⟨ε, hε, hpow⟩ := exists_le_rpow_neg_of_pow_le hM hr hr1 hC
  have hCr : 1 ≤ C / r := (one_le_div hr).2 (hr1.le.trans hC)
  obtain ⟨C', hC', hcake⟩ := setLIntegral_rpow_le_of_measure_gt_le (μ := μ)
    (lt_min hε one_pos) (one_pos.trans_le hCr)
  refine ⟨min ε 1 / 2, C', by positivity, by linarith [min_le_right ε 1], hC',
    fun A u hA hu hu0 h ↦ hcake A u hA hu hu0 fun t ht ↦ ?_⟩
  have hA' (t : ℝ) : μ {y | y ∈ A ∧ t < u y} ≤ μ A := measure_mono fun y hy ↦ hy.1
  rcases le_total t 1 with ht1 | ht1
  · refine (hA' t).trans (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_))
    exact one_le_mul_of_one_le_of_one_le hCr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (neg_nonpos.2 (by positivity)))
  · refine (hpow (fun t ↦ μ {y | y ∈ A ∧ t < u y}) _ hA' (fun k t hk ↦ (measure_mono ?_).trans
      (h k)) t ht).trans ?_
    · exact fun y hy ↦ ⟨hy.1, hk.trans_lt hy.2⟩
    · gcongr
      exact min_le_left _ _

/-- **Harnack from weak Harnack and a local bound.** -/
theorem ae_le_mul_of_setAverage_rpow_le_of_le_setAverage_rpow {A Aminus Aplus : Set X} {u : X → ℝ}
    {ε C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hweak : ∀ᵐ y ∂μ.restrict Aplus,
      (⨍ x in A, u x ^ ε ∂μ) ^ (1 / ε) ≤ C₁ * u y)
    (hlocal : ∀ᵐ x ∂μ.restrict Aminus, u x ≤ C₂ * (⨍ x' in A, u x' ^ ε ∂μ) ^ (1 / ε)) :
    ∀ᵐ x ∂μ.restrict Aminus, ∀ᵐ y ∂μ.restrict Aplus, u x ≤ C₁ * C₂ * u y := by
  filter_upwards [hlocal] with x hx
  filter_upwards [hweak] with y hy
  calc u x ≤ C₂ * (⨍ x' in A, u x' ^ ε ∂μ) ^ (1 / ε) := hx
    _ ≤ C₂ * (C₁ * u y) := mul_le_mul_of_nonneg_left hy hC₂
    _ = C₁ * C₂ * u y := by ring

end EllipticRegularity

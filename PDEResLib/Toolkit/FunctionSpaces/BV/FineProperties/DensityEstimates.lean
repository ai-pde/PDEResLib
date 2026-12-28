import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import PDEResLib.Toolkit.FunctionSpaces.BV.Calculus.BallCutoff
import PDEResLib.Toolkit.FunctionSpaces.BV.FineProperties.ReducedBoundary
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Isoperimetric

/-!
# Density estimates at the reduced boundary

Let `n = dim E ≥ 2` and let `x` be a point of the reduced boundary of a set `A` of finite perimeter.
For all small `r`, the volumes of `A ∩ B_r(x)` and of `B_r(x) \ A` are at least `c r ^ n`, and
`c r ^ (n - 1) ≤ |D1_A|(B_r(x)) ≤ C r ^ (n - 1)`, with constants depending only on `E` and `μ`
(De Giorgi; Ambrosio–Fusco–Pallara, Theorem 3.59; Evans–Gariepy, Section 5.7, Lemma 5.3).

The lower bounds follow from a differential inequality for the volume `m(r)` of `A ∩ B_r`:
integration by parts gives `|D1_A|(B_r) ≤ 2 m'(r)`, so that the isoperimetric inequality for
`A ∩ B_r` gives `m ^ (1 - 1/n) ≤ C m'`.

## Main results

* `PDEResLib.HasInnerNormal.eventually_perimeterMeasure_le`: the upper bound for the perimeter.
* `PDEResLib.exists_le_measure_inter_closedBall`: the lower volume bound, from the differential
  inequality.
* `PDEResLib.exists_density_estimates`: all lower bounds.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A D : Set E} {x ν : E} {ρ : ℝ}

/-- **Upper bound for the perimeter**: `|D1_A|(B_r(x)) ≤ 2 n ω r ^ (n - 1)` for small `r`, at every
point `x` of the reduced boundary; `ω` is the volume of the unit ball. -/
theorem HasInnerNormal.eventually_perimeterMeasure_le (h : HasInnerNormal μ Ω A x ν) (hx : x ∈ Ω)
    (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (perimeterMeasure μ Ω A).real (closedBall x r) ≤
      2 * (finrank ℝ E * r ^ (finrank ℝ E - 1) * μ.real (ball (0 : E) 1)) := by
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  filter_upwards [h.eventually_le_setIntegral hu (ε := 1 / 2) (by norm_num), Ioo_mem_nhdsGT hρ]
    with r hr hrρ
  have h1 := (le_abs_self _).trans (hu.abs_setIntegral_inner_gradDensity_le_of_norm_le hb hrρ
    (M := 1) (fun y ↦ ?_) ν (1 : ℝ))
  · rw [h.1, norm_one, one_mul, one_mul, one_mul] at h1
    have h2 := hr.trans h1
    linarith
  · by_cases hy : y ∈ A
    · simp [hy]
    · simp [hy]

/-! ### The differential inequality -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The integral of `|1_D|` over a ball is a volume. -/
theorem setIntegral_norm_indicator_one (hD : NullMeasurableSet D (μ.restrict (ball x ρ))) {s : ℝ}
    (hs : s < ρ) : ∫ y in closedBall x s, ‖D.indicator (fun _ ↦ (1 : ℝ)) y‖ ∂μ =
      μ.real (D ∩ closedBall x s) := by
  have hD' : NullMeasurableSet D (μ.restrict (closedBall x s)) :=
    NullMeasurableSet.mono hD (Measure.restrict_mono (closedBall_subset_ball hs) le_rfl)
  have h (y : E) : ‖D.indicator (fun _ ↦ (1 : ℝ)) y‖ = D.indicator (fun _ ↦ (1 : ℝ)) y :=
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  simp only [h]
  rw [integral_indicator₀ hD', setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    measureReal_def, Measure.restrict_apply₀ hD']

variable (μ) in
/-- **The lower volume bound**: there is `c > 0`, depending only on `E` and `μ`, such that
`c r ^ n ≤ μ(D ∩ B_r(x))` for `r < ρ / 2`, for every set `D` of finite perimeter in `B_ρ(x)` which
has positive volume in all balls `B_r(x)` and satisfies `|D1_D|(B_r(x)) ≤ 2 m'(r)` for a.e. `r`,
where `m(r) = μ(D ∩ B_r(x))`. -/
theorem exists_le_measure_inter_closedBall (hn : 2 ≤ finrank ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : E) (ρ : ℝ) (D : Set E), 0 < ρ →
      NullMeasurableSet D (μ.restrict (ball x ρ)) →
      perimeter μ ⟨ball x ρ, isOpen_ball⟩ D < ⊤ →
      (∀ r ∈ Ioo 0 ρ, 0 < μ.real (D ∩ closedBall x r)) →
      (∀ r ∈ Ioo 0 ρ, ∀ L, HasDerivAt (fun s ↦ μ.real (D ∩ closedBall x s)) L r →
        (perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D).real (closedBall x r) ≤ 2 * L) →
      ∀ r ∈ Ioo 0 (ρ / 2), c * r ^ finrank ℝ E ≤ μ.real (D ∩ closedBall x r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC⟩ := exists_min_measure_rpow_le_perimeter_ball μ hn
  set n := finrank ℝ E
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) < 1 / n := by positivity
  set K : ℝ := 3 * (C + 1)
  have hK : 0 < K := by positivity
  refine ⟨(1 / (n * K)) ^ n, by positivity, fun x ρ D hρ hD hP hpos hder r hr ↦ ?_⟩
  set m : ℝ → ℝ := fun s ↦ μ.real (D ∩ closedBall x s) with hm
  have hfin (s : ℝ) : μ (D ∩ closedBall x s) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hmono : Monotone m := fun s t hst ↦
    measureReal_mono (inter_subset_inter_right _ (closedBall_subset_closedBall hst)) (hfin t)
  have hB : MemBV μ ⟨ball x ρ, isOpen_ball⟩ (D.indicator fun _ ↦ (1 : ℝ)) :=
    (memBV_indicator_iff hD).2 ⟨(measure_mono (subset_univ D)).trans_lt (by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top), hP⟩
  have hfinP : IsFiniteMeasure (perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D) :=
    hB.isFiniteMeasure_variationMeasure
  -- the isoperimetric inequality for `D ∩ B_s`
  have key (s : ℝ) (hs : s ∈ Ioo 0 (ρ / 2)) (L : ℝ) (hL : HasDerivAt m L s) :
      m s ^ (1 - 1 / (n : ℝ)) ≤ K * L := by
    have hs2 : 2 * s < ρ := by linarith [hs.2]
    have hsρ : s ∈ Ioo 0 ρ := ⟨hs.1, by linarith [hs.1]⟩
    have hL0 : 0 ≤ L := hL.nonneg_of_monotone hmono
    have hsub : ball x (2 * s) ⊆ ball x ρ := ball_subset_ball hs2.le
    have hDs : NullMeasurableSet (D ∩ closedBall x s) (μ.restrict (ball x ρ)) :=
      hD.inter measurableSet_closedBall.nullMeasurableSet
    have h1 := hC x (2 * s) (by linarith [hs.1]) (D ∩ closedBall x s)
      (NullMeasurableSet.mono hDs (Measure.restrict_mono hsub le_rfl))
    have e1 : ball x (2 * s) ∩ (D ∩ closedBall x s) = D ∩ closedBall x s :=
      inter_eq_right.2 fun y hy ↦ closedBall_subset_ball (by linarith [hs.1]) hy.2
    have e2 : μ (D ∩ closedBall x s) ≤ μ (ball x (2 * s) \ (D ∩ closedBall x s)) := by
      refine (measure_mono inter_subset_right).trans (le_trans ?_
        (measure_mono (sdiff_subset_sdiff_right inter_subset_right)))
      rw [measure_sdiff (closedBall_subset_ball (by linarith [hs.1]))
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
      refine ENNReal.le_sub_of_add_le_left measure_closedBall_lt_top.ne ?_
      rw [Measure.addHaar_closedBall μ x hs.1.le, Measure.addHaar_ball μ x (by linarith [hs.1]),
        ← add_mul, ← ENNReal.ofReal_add (by have := hs.1; positivity)
          (by have := hs.1; positivity)]
      gcongr
      have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ (by norm_num) (by omega)
      have h3 : 0 ≤ s ^ n := by have := hs.1; positivity
      rw [mul_pow]
      nlinarith
    rw [e1, min_eq_left e2] at h1
    -- the perimeter of the intersection
    have hL' : HasDerivAt (fun t ↦ ∫ y in closedBall x t, ‖D.indicator (fun _ ↦ (1 : ℝ)) y‖ ∂μ)
        L s := by
      refine hL.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hsρ.2] with t ht using setIntegral_norm_indicator_one hD ht
    obtain ⟨ρ', h3, h4⟩ := exists_between hsρ.2
    have h2 := hB.variation_indicator_closedBall_le (closedBall_subset_ball h4) ⟨hs.1, h3⟩ hL'
    have e3 : (closedBall x s).indicator (D.indicator fun _ ↦ (1 : ℝ)) =
        (D ∩ closedBall x s).indicator fun _ ↦ (1 : ℝ) := by
      rw [indicator_indicator, inter_comm]
    rw [e3] at h2
    have h5 : perimeter μ ⟨ball x (2 * s), isOpen_ball⟩ (D ∩ closedBall x s) ≤
        ENNReal.ofReal (3 * L) := by
      refine (perimeter_mono (Ω := ⟨ball x ρ, isOpen_ball⟩) hsub).trans (h2.trans ?_)
      have h6 := hder s hsρ L hL
      have h7 : perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D (closedBall x s) ≤
          ENNReal.ofReal (2 * L) := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
            (by positivity)).2 h6
      refine (add_le_add h7 le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) hL0]
      congr 1
      ring
    have h8 : μ (D ∩ closedBall x s) ^ (1 - 1 / (n : ℝ)) ≤ ENNReal.ofReal (K * L) := by
      refine h1.trans ((mul_le_mul_right h5 _).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [C.coe_nonneg]
    have h9 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h8
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at h9
  -- integration of the differential inequality
  set g : ℝ → ℝ := fun s ↦ m s ^ (1 / (n : ℝ))
  have hg : Monotone g := fun s t hst ↦
    Real.rpow_le_rpow measureReal_nonneg (hmono hst) hn1.le
  have hgd : ∀ᵐ s, s ∈ Ioc 0 r → 1 / (n * K) ≤ deriv g s := by
    filter_upwards [hmono.ae_differentiableAt] with s hs hsr
    have hs' : s ∈ Ioo 0 (ρ / 2) := ⟨hsr.1, hsr.2.trans_lt hr.2⟩
    have hms : 0 < m s := hpos s ⟨hs'.1, by linarith [hs'.1, hs'.2]⟩
    have h1 := key s hs' _ hs.hasDerivAt
    have h2 := hs.hasDerivAt.rpow_const (p := 1 / (n : ℝ)) (.inl hms.ne')
    rw [h2.deriv]
    have h3 : 0 < m s ^ (1 - 1 / (n : ℝ)) := Real.rpow_pos_of_pos hms _
    have h4 : m s ^ (1 / (n : ℝ) - 1) = (m s ^ (1 - 1 / (n : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hms.le, neg_sub]
    rw [h4, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = m s ^ (1 - 1 / (n : ℝ)) * (m s ^ (1 - 1 / (n : ℝ)))⁻¹ :=
          (mul_inv_cancel₀ h3.ne').symm
      _ ≤ K * deriv m s * (m s ^ (1 - 1 / (n : ℝ)))⁻¹ := by gcongr
      _ = _ := by field_simp
  have hint := (hg.monotoneOn (uIcc 0 r)).intervalIntegral_deriv_mem_uIcc
  have hii := (hg.monotoneOn (uIcc 0 r)).intervalIntegrable_deriv
  have h1 : 1 / (n * K) * r ≤ ∫ s in (0 : ℝ)..r, deriv g s := by
    have h2 : ∫ _ in (0 : ℝ)..r, 1 / (n * K) = 1 / (n * K) * r := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [← h2, intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
    exact setIntegral_mono_on_ae (integrableOn_const measure_Ioc_lt_top.ne)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).1 hii) measurableSet_Ioc hgd
  have h0 : 0 ≤ g 0 := Real.rpow_nonneg measureReal_nonneg _
  rw [uIcc_of_le (sub_nonneg.2 (hg hr.1.le))] at hint
  have h3 : 1 / (n * K) * r ≤ g r := by linarith [hint.2]
  calc (1 / (n * K)) ^ n * r ^ n = (1 / (n * K) * r) ^ n := (mul_pow _ _ _).symm
    _ ≤ g r ^ n := by
        gcongr
        exact mul_nonneg (by positivity) hr.1.le
    _ = m r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg, one_div,
          inv_mul_cancel₀ hn0.ne', Real.rpow_one]

omit [μ.IsAddHaarMeasure] in
/-- The perimeter measure of a ball inside `Ω` can be computed in a larger ball. -/
private theorem perimeterMeasure_ball_apply (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hρ : ball x ρ ⊆ Ω) {S : Set E} (hS : S ⊆ ball x ρ) :
    perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ A S = perimeterMeasure μ Ω A S := by
  rw [← perimeterMeasure_restrict hu (Ω' := ⟨ball x ρ, isOpen_ball⟩) hρ, Opens.coe_mk,
    Measure.restrict_apply' measurableSet_ball, inter_eq_left.2 hS]

/-- The lower volume bound for a set `D` with `1_D = |1_A - a|` and the same perimeter measure as
`A`; this covers `A` and its complement. -/
private theorem eventually_le_measure_inter {c : ℝ}
    (hc : ∀ (x : E) (ρ : ℝ) (D : Set E), 0 < ρ →
      NullMeasurableSet D (μ.restrict (ball x ρ)) →
      perimeter μ ⟨ball x ρ, isOpen_ball⟩ D < ⊤ →
      (∀ r ∈ Ioo 0 ρ, 0 < μ.real (D ∩ closedBall x r)) →
      (∀ r ∈ Ioo 0 ρ, ∀ L, HasDerivAt (fun s ↦ μ.real (D ∩ closedBall x s)) L r →
        (perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D).real (closedBall x r) ≤ 2 * L) →
      ∀ r ∈ Ioo 0 (ρ / 2), c * r ^ finrank ℝ E ≤ μ.real (D ∩ closedBall x r))
    (h : HasInnerNormal μ Ω A x ν) (hx : x ∈ Ω) (hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hD : NullMeasurableSet D (μ.restrict Ω)) {a : ℝ}
    (hDa : ∀ y, ‖A.indicator (fun _ ↦ (1 : ℝ)) y - a‖ = ‖D.indicator (fun _ ↦ (1 : ℝ)) y‖)
    (hDP : ∀ V : Opens E, V ≤ Ω → perimeter μ V D = perimeter μ V A)
    (hDP' : ∀ V : Opens E, V ≤ Ω → perimeterMeasure μ V D = perimeterMeasure μ V A) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ finrank ℝ E ≤ μ.real (D ∩ closedBall x r) := by
  obtain ⟨ρ₁, hρ₁, hb⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  obtain ⟨ρ₂, hρ₂, hhalf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h.eventually_le_setIntegral hu (ε := 1 / 2) (by norm_num))
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hcb : closedBall x ρ ⊆ Ω := (closedBall_subset_closedBall (min_le_left _ _)).trans hb
  have hbΩ : ball x ρ ⊆ Ω := ball_subset_closedBall.trans hcb
  have hDb : NullMeasurableSet D (μ.restrict (ball x ρ)) :=
    NullMeasurableSet.mono hD (Measure.restrict_mono hbΩ le_rfl)
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr
  refine hc x ρ D hρ hDb ?_ (fun s hs ↦ ?_) (fun s hs L hL ↦ ?_) r hr
  · rw [hDP _ hbΩ]
    exact (perimeter_mono (Ω := Ω) hbΩ).trans_lt hu.2
  · -- positivity of the volume
    refine (ENNReal.toReal_pos_iff.2 ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_,
      measure_lt_top_of_subset inter_subset_right measure_closedBall_lt_top.ne⟩)
    have hsΩ : ball x s ⊆ Ω := (ball_subset_ball hs.2.le).trans hbΩ
    have h1 : perimeter μ ⟨ball x s, isOpen_ball⟩ D = 0 := by
      refine perimeter_of_measure_eq_zero ?_
      rw [Opens.coe_mk, Measure.restrict_apply' measurableSet_ball]
      exact measure_mono_null (inter_subset_inter_right _ ball_subset_closedBall) h0
    rw [hDP _ hsΩ] at h1
    have h2 := perimeterMeasure_apply_of_isOpen hA ⟨ball x s, isOpen_ball⟩
    rw [inf_eq_left.2 (show (⟨ball x s, isOpen_ball⟩ : Opens E) ≤ Ω from hsΩ), h1,
      Opens.coe_mk] at h2
    exact h.2.1 (s / 2) (half_pos hs.1)
      (measure_mono_null (closedBall_subset_ball (half_lt_self hs.1)) h2)
  · -- the differential inequality
    have hL' : HasDerivAt (fun t ↦ ∫ y in closedBall x t,
        ‖A.indicator (fun _ ↦ (1 : ℝ)) y - a‖ ∂μ) L s := by
      simp only [hDa]
      refine hL.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs.2] with t ht using setIntegral_norm_indicator_one hDb ht
    have h1 := (le_abs_self _).trans
      (hu.abs_setIntegral_inner_gradDensity_le hcb hs hL' ν (1 : ℝ))
    have h2 := (hhalf ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩).trans h1
    rw [h.1, norm_one, one_mul, one_mul] at h2
    rw [hDP' _ hbΩ, measureReal_def,
      perimeterMeasure_ball_apply hu hbΩ (closedBall_subset_ball hs.2), ← measureReal_def]
    linarith

variable (μ) in
/-- **Density estimates at the reduced boundary**: there is `c > 0`, depending only on `E` and `μ`,
such that for every set `A` of finite perimeter and every point `x` of its reduced boundary, for all
small `r`, the volumes of `A ∩ B_r(x)` and `B_r(x) \ A` are at least `c r ^ n` and
`|D1_A|(B_r(x)) ≥ c r ^ (n - 1)`. -/
theorem exists_density_estimates (hn : 2 ≤ finrank ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Opens E) (A : Set E), NullMeasurableSet A (μ.restrict Ω) →
      MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) → ∀ x ∈ reducedBoundary μ Ω A,
        ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ finrank ℝ E ≤ μ.real (A ∩ closedBall x r) ∧
          c * r ^ finrank ℝ E ≤ μ.real (closedBall x r \ A) ∧
          c * r ^ (finrank ℝ E - 1) ≤ (perimeterMeasure μ Ω A).real (closedBall x r) := by
  obtain ⟨c, hc0, hc⟩ := exists_le_measure_inter_closedBall μ hn
  obtain ⟨C, hC⟩ := exists_min_measure_rpow_le_perimeter_ball μ hn
  set n := finrank ℝ E
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set p : ℝ := 1 - 1 / (n : ℝ)
  have hp : 0 ≤ p := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  set c' : ℝ := c ^ p * (1 / 2) ^ (n - 1) / (C + 1)
  have hc' : 0 < c' := by
    have := Real.rpow_pos_of_pos hc0 p
    positivity
  refine ⟨min c c', lt_min hc0 hc', fun Ω A hA hu x ⟨hx, ν, h⟩ ↦ ?_⟩
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  have hmono {V : Opens E} (hV : V ≤ Ω) : NullMeasurableSet A (μ.restrict V) :=
    NullMeasurableSet.mono hA (Measure.restrict_mono hV le_rfl)
  have ev1 := eventually_le_measure_inter hc h hx hu hA hA (a := 0) (fun y ↦ by rw [sub_zero])
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have ev2 := eventually_le_measure_inter hc h hx hu hA hA.compl (a := 1) (fun y ↦ by
      by_cases hy : y ∈ A
      · simp [hy]
      · simp [hy]) (fun V hV ↦ perimeter_compl (hmono hV)) fun V hV ↦
    perimeterMeasure_compl_set (hmono hV) ((perimeter_mono hV).trans_lt hu.2)
  obtain ⟨ρ₁, hρ₁, hb⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  obtain ⟨ρ₂, hρ₂, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (ev1.and ev2)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₁ (show (0 : ℝ) < ρ₂ from hρ₂))] with r hr
  have hr2 : r < ρ₂ := hr.2.trans_le (min_le_right _ _)
  have hr1 : r < ρ₁ := hr.2.trans_le (min_le_left _ _)
  have hr0 : 0 < r := hr.1
  have hV := hev ⟨hr0, hr2⟩
  have hV2 := hev ⟨half_pos hr0, (half_lt_self hr0).trans hr2⟩
  have hrn : 0 ≤ r ^ n := by positivity
  have hle : min c c' * r ^ n ≤ c * r ^ n := by
    gcongr
    exact min_le_left _ _
  have e1 : Aᶜ ∩ closedBall x r = closedBall x r \ A := by rw [inter_comm, sdiff_eq]
  refine ⟨hle.trans hV.1, hle.trans (hV.2.trans_eq (by rw [e1])), ?_⟩
  -- the relative isoperimetric inequality
  have hbΩ : ball x r ⊆ Ω := (ball_subset_ball hr1.le).trans hb
  have h1 := hC x r hr0 A (hmono (V := ⟨ball x r, isOpen_ball⟩) hbΩ)
  have h2 := perimeterMeasure_apply_of_isOpen hA ⟨ball x r, isOpen_ball⟩
  rw [inf_eq_left.2 (show (⟨ball x r, isOpen_ball⟩ : Opens E) ≤ Ω from hbΩ), Opens.coe_mk] at h2
  rw [← h2] at h1
  have hsub : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr0)
  have h3 : ENNReal.ofReal (c * (r / 2) ^ n) ≤ min (μ (ball x r ∩ A)) (μ (ball x r \ A)) := by
    refine le_min ?_ ?_
    · refine le_trans ?_ (measure_mono (fun y hy ↦ ⟨hsub hy.2, hy.1⟩ :
        A ∩ closedBall x (r / 2) ⊆ ball x r ∩ A))
      exact ENNReal.ofReal_le_of_le_toReal hV2.1
    · refine le_trans ?_ (measure_mono (fun y hy ↦ ⟨hsub hy.2, hy.1⟩ :
        Aᶜ ∩ closedBall x (r / 2) ⊆ ball x r \ A))
      exact ENNReal.ofReal_le_of_le_toReal hV2.2
  have h4 : ENNReal.ofReal (c * (r / 2) ^ n) ^ p ≤
      ENNReal.ofReal (C * (perimeterMeasure μ Ω A).real (closedBall x r)) := by
    refine (ENNReal.rpow_le_rpow h3 hp).trans (h1.trans ?_)
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    gcongr
    exact ball_subset_closedBall
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have e2 : (c * (r / 2) ^ n) ^ p = c ^ p * (1 / 2) ^ (n - 1) * r ^ (n - 1) := by
    rw [Real.mul_rpow hc0.le (by positivity), ← Real.rpow_natCast (r / 2) n,
      ← Real.rpow_mul (by positivity), show (n : ℝ) * p = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, mul_one_div_cancel hn0.ne', mul_one],
      Real.rpow_natCast, div_eq_mul_one_div r 2, mul_pow]
    ring
  rw [e2] at h4
  have hP0 : 0 ≤ (perimeterMeasure μ Ω A).real (closedBall x r) := measureReal_nonneg
  calc min c c' * r ^ (n - 1) ≤ c' * r ^ (n - 1) := by
        gcongr
        exact min_le_right _ _
    _ = c ^ p * (1 / 2) ^ (n - 1) * r ^ (n - 1) / (C + 1) := by ring
    _ ≤ (perimeterMeasure μ Ω A).real (closedBall x r) := by
        rw [div_le_iff₀ (by positivity)]
        linarith

end PDEResLib

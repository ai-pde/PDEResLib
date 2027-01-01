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

/-- **Integration of the differential inequality** `m ^ (1 - q) ≤ K m'`: if `m` is nondecreasing and
positive on `(0, r]` and satisfies the inequality at every point of differentiability, then
`q r / K ≤ m(r) ^ q`. -/
theorem mul_le_rpow_of_rpow_le_mul_deriv {m : ℝ → ℝ} (hm : Monotone m) {q K r : ℝ} (hq : 0 < q)
    (hK : 0 < K) (hr : 0 ≤ r) (h0 : 0 ≤ m 0) (hpos : ∀ s ∈ Ioc 0 r, 0 < m s)
    (h : ∀ s ∈ Ioc 0 r, ∀ L, HasDerivAt m L s → m s ^ (1 - q) ≤ K * L) :
    q / K * r ≤ m r ^ q := by
  have hg : MonotoneOn (fun s ↦ m s ^ q) (uIcc 0 r) := fun s hs t _ hst ↦ by
    rw [uIcc_of_le hr] at hs
    exact Real.rpow_le_rpow (h0.trans (hm hs.1)) (hm hst) hq.le
  have hgd : ∀ᵐ s, s ∈ Ioc 0 r → q / K ≤ deriv (fun s ↦ m s ^ q) s := by
    filter_upwards [hm.ae_differentiableAt] with s hs hsr
    have hms := hpos s hsr
    rw [(hs.hasDerivAt.rpow_const (p := q) (.inl hms.ne')).deriv, ← neg_sub 1 q,
      Real.rpow_neg hms.le, ← div_eq_mul_inv, div_le_div_iff₀ hK (by positivity)]
    nlinarith [h s hsr _ hs.hasDerivAt]
  have h1 := hg.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hg left_mem_uIcc right_mem_uIcc hr))] at h1
  refine le_trans ?_ (h1.2.trans (sub_le_self _ (Real.rpow_nonneg h0 _)))
  rw [intervalIntegral.integral_of_le hr]
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on_ae (integrableOn_const measure_Ioc_lt_top.ne)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1 hg.intervalIntegrable_deriv)
      measurableSet_Ioc hgd)
  simp [hr, mul_comm]

/-- The **isoperimetric inequality for `D ∩ B_s(x)`** in terms of the perimeter of `D` in `B_s(x)`
and of the derivative `L` of the volume: `m(s) ^ (1 - 1 / n) ≤ C (|D1_D|(B_s(x)) + L)`. -/
private theorem measure_rpow_le_perimeterMeasure_add (hn : 2 ≤ finrank ℝ E) {C : ℝ≥0}
    (hC : ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ A : Set E, NullMeasurableSet A (μ.restrict (ball x₀ r)) →
      min (μ (ball x₀ r ∩ A)) (μ (ball x₀ r \ A)) ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
        C * perimeter μ ⟨ball x₀ r, isOpen_ball⟩ A)
    (hD : NullMeasurableSet D (μ.restrict (ball x ρ)))
    (hB : MemBV μ ⟨ball x ρ, isOpen_ball⟩ (D.indicator fun _ ↦ (1 : ℝ))) {s L : ℝ}
    (hs : s ∈ Ioo 0 (ρ / 2)) (hL : HasDerivAt (fun s ↦ μ.real (D ∩ closedBall x s)) L s) :
    μ (D ∩ closedBall x s) ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
      C * (perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D (closedBall x s) + ENNReal.ofReal L) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨hs0, hs2⟩ := hs
  have hsρ : s < ρ := by linarith
  have hsub : ball x (2 * s) ⊆ ball x ρ := ball_subset_ball (by linarith)
  have h1 := hC x (2 * s) (by linarith) (D ∩ closedBall x s) (NullMeasurableSet.mono
    (hD.inter measurableSet_closedBall.nullMeasurableSet) (Measure.restrict_mono hsub le_rfl))
  -- the volume of `B_s` is at most the volume of `B_{2s} \ B_s`
  have h2 : μ (D ∩ closedBall x s) ≤ μ (ball x (2 * s) \ (D ∩ closedBall x s)) := by
    refine (measure_mono inter_subset_right).trans (le_trans ?_
      (measure_mono (sdiff_subset_sdiff_right inter_subset_right)))
    rw [measure_sdiff (closedBall_subset_ball (by linarith))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
    refine ENNReal.le_sub_of_add_le_left measure_closedBall_lt_top.ne ?_
    rw [Measure.addHaar_closedBall μ x hs0.le, Measure.addHaar_ball μ x (by linarith), ← two_mul,
      ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_pow]
    gcongr
    exact le_self_pow₀ one_le_two (by omega)
  rw [inter_eq_right.2 (inter_subset_right.trans (closedBall_subset_ball (by linarith))),
    min_eq_left h2] at h1
  refine h1.trans (mul_le_mul_right ((perimeter_mono (Ω := ⟨ball x ρ, isOpen_ball⟩) hsub).trans ?_)
    _)
  obtain ⟨ρ', h3, h4⟩ := exists_between hsρ
  rw [perimeter, inter_comm, ← indicator_indicator]
  refine hB.variation_indicator_closedBall_le (closedBall_subset_ball h4) ⟨hs0, h3⟩
    (hL.congr_of_eventuallyEq ?_)
  filter_upwards [Iio_mem_nhds hsρ] with t ht using setIntegral_norm_indicator_one hD ht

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
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set K : ℝ := 3 * (C + 1)
  refine ⟨(1 / n / K) ^ n, by positivity, fun x ρ D hρ hD hP hpos hder r hr ↦ ?_⟩
  have hfin (s : ℝ) : μ (D ∩ closedBall x s) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hmono : Monotone fun s ↦ μ.real (D ∩ closedBall x s) := fun s t hst ↦
    measureReal_mono (inter_subset_inter_right _ (closedBall_subset_closedBall hst)) (hfin t)
  have hB : MemBV μ ⟨ball x ρ, isOpen_ball⟩ (D.indicator fun _ ↦ (1 : ℝ)) :=
    (memBV_indicator_iff hD).2 ⟨(measure_mono (subset_univ D)).trans_lt
      (by simpa using measure_ball_lt_top), hP⟩
  have hfinP : IsFiniteMeasure (perimeterMeasure μ ⟨ball x ρ, isOpen_ball⟩ D) :=
    hB.isFiniteMeasure_variationMeasure
  have key := mul_le_rpow_of_rpow_le_mul_deriv hmono (q := 1 / (n : ℝ)) (K := K) (by positivity)
    (by positivity) hr.1.le measureReal_nonneg
    (fun s hs ↦ hpos s ⟨hs.1, by linarith [hs.1, hs.2, hr.2]⟩) fun s hs L hL ↦ by
      have hs' : s ∈ Ioo 0 (ρ / 2) := ⟨hs.1, hs.2.trans_lt hr.2⟩
      have hL0 : 0 ≤ L := hL.nonneg_of_monotone hmono
      have h1 := ENNReal.toReal_mono (by finiteness)
        (measure_rpow_le_perimeterMeasure_add hn hC hD hB hs' hL)
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness)
        (by finiteness), ENNReal.toReal_ofReal hL0] at h1
      have h2 := hder s ⟨hs.1, by linarith [hs'.2, hs.1]⟩ L hL
      rw [measureReal_def] at h2
      refine h1.trans ?_
      rw [ENNReal.coe_toReal]
      nlinarith [C.coe_nonneg, mul_le_mul_of_nonneg_left h2 C.coe_nonneg]
  calc (1 / n / K) ^ n * r ^ n = (1 / n / K * r) ^ n := (mul_pow _ _ _).symm
    _ ≤ (μ.real (D ∩ closedBall x r) ^ (1 / (n : ℝ))) ^ n := by
        gcongr
        exact mul_nonneg (by positivity) hr.1.le
    _ = _ := by rw [one_div, Real.rpow_inv_natCast_pow measureReal_nonneg (by omega)]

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
/-- **The relative isoperimetric inequality for sets of density**: there is `C > 0`, depending only
on `E` and `μ`, such that, if `A` has finite perimeter in `Ω ⊇ B_r(x)` and both `A` and its
complement have volume at least `c r ^ n` in the ball, then
`c ^ (1 - 1 / n) r ^ (n - 1) ≤ C |D1_A|(B_r(x))`. -/
theorem exists_rpow_mul_pow_le_perimeterMeasure (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (A : Set E), NullMeasurableSet A (μ.restrict Ω) →
      MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) → ∀ (x : E) (r : ℝ), 0 < r → ball x r ⊆ Ω →
        ∀ c : ℝ, 0 ≤ c → c * r ^ finrank ℝ E ≤ μ.real (A ∩ closedBall x r) →
          c * r ^ finrank ℝ E ≤ μ.real (closedBall x r \ A) →
          c ^ (1 - 1 / (finrank ℝ E : ℝ)) * r ^ (finrank ℝ E - 1) ≤
            C * (perimeterMeasure μ Ω A).real (closedBall x r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC⟩ := exists_min_measure_rpow_le_perimeter_ball μ hn
  refine ⟨C + 1, by positivity, fun Ω A hA hu x r hr hb c hc h1 h2 ↦ ?_⟩
  have hfin : IsFiniteMeasure (perimeterMeasure μ Ω A) := hu.isFiniteMeasure_variationMeasure
  set n := finrank ℝ E
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.2 ((div_le_one (by linarith)).2 hn1)
  have h3 := hC x r hr A (NullMeasurableSet.mono hA (Measure.restrict_mono hb le_rfl))
  have h4 := perimeterMeasure_apply_of_isOpen hA ⟨ball x r, isOpen_ball⟩
  rw [inf_eq_left.2 (show (⟨ball x r, isOpen_ball⟩ : Opens E) ≤ Ω from hb), Opens.coe_mk] at h4
  have hae : (ball x r : Set E) =ᵐ[μ] closedBall x r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball μ x r).le measurableSet_ball.nullMeasurableSet
      measure_closedBall_lt_top.ne
  rw [← h4, measure_congr (ae_eq_set_inter hae .rfl), measure_congr (ae_eq_set_sdiff hae .rfl),
    inter_comm] at h3
  have h5 := (ENNReal.rpow_le_rpow (le_min (ENNReal.ofReal_le_of_le_toReal h1)
    (ENNReal.ofReal_le_of_le_toReal h2)) hp).trans
      (h3.trans (mul_le_mul_right (measure_mono ball_subset_closedBall) _))
  rw [← ofReal_measureReal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.mul_rpow hc (by positivity),
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_sub, mul_one,
    mul_one_div_cancel (by positivity), ← Nat.cast_pred (by omega), Real.rpow_natCast] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)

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
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_pow_le_perimeterMeasure μ hn
  set n := finrank ℝ E
  refine ⟨min c (c ^ (1 - 1 / (n : ℝ)) / C), lt_min hc0 (by positivity),
    fun Ω A hA hu x ⟨hx, ν, h⟩ ↦ ?_⟩
  have hmono {V : Opens E} (hV : V ≤ Ω) : NullMeasurableSet A (μ.restrict V) :=
    NullMeasurableSet.mono hA (Measure.restrict_mono hV le_rfl)
  have ev1 := eventually_le_measure_inter hc h hx hu hA hA (a := 0) (fun y ↦ by rw [sub_zero])
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have ev2 := eventually_le_measure_inter hc h hx hu hA hA.compl (a := 1) (fun y ↦ by
      by_cases hy : y ∈ A
      · simp [hy]
      · simp [hy]) (fun V hV ↦ perimeter_compl (hmono hV)) fun V hV ↦
    perimeterMeasure_compl_set (hmono hV) ((perimeter_mono hV).trans_lt hu.2)
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_ball.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  filter_upwards [ev1, ev2, Ioo_mem_nhdsGT hρ] with r h1 h2 hr
  have hr0 : 0 < r := hr.1
  rw [show Aᶜ ∩ closedBall x r = closedBall x r \ A by rw [inter_comm, sdiff_eq]] at h2
  have hle : min c (c ^ (1 - 1 / (n : ℝ)) / C) * r ^ n ≤ c * r ^ n :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  refine ⟨hle.trans h1, hle.trans h2, ?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' hC0]
  exact hC Ω A hA hu x r hr0 ((ball_subset_ball hr.2.le).trans hb) c hc0.le h1 h2

end PDEResLib

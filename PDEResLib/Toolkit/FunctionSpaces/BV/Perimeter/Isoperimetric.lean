import PDEResLib.Toolkit.FunctionSpaces.BV.Embeddings.Poincare
import PDEResLib.Toolkit.FunctionSpaces.BV.Perimeter.Basic

/-!
# Isoperimetric inequalities

Let `n = dim E ≥ 2`.

## Main results

* `PDEResLib.exists_measure_rpow_le_perimeter`: the **isoperimetric inequality**
  `μ(A)^{1 - 1/n} ≤ C P(A; E)` for sets of finite measure (Evans–Gariepy §5.6, Theorem 2). The
  constant is not the optimal one.
* `PDEResLib.exists_min_measure_rpow_le_perimeter_ball`: the **relative isoperimetric inequality**
  `min(μ(B ∩ A), μ(B \ A))^{1 - 1/n} ≤ C P(A; B)` on all balls `B`, with `C` independent of `B`, and
  `PDEResLib.min_measure_rpow_mul_measure_le_perimeter_of_convex` on convex sets.
* `PDEResLib.perimeter_eq_zero_iff`: a set has perimeter `0` in a connected open set `Ω` iff it is
  null or of full measure in `Ω`.

The first is the Sobolev inequality in `BV` for `1_A`. The second is the Poincaré inequality for
`1_A`, which vanishes on `Ω \ A`: it gives
`μ(Ω ∩ A) μ(Ω \ A)^{1-1/n} ≤ C Dⁿ P(A; Ω)`, and one of `Ω ∩ A`, `Ω \ A` has at least half of the
measure of `Ω`.
-/

open MeasureTheory TopologicalSpace Set Module Metric
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {A : Set E}

/-- **Sets of zero perimeter**: in a connected open set `Ω`, a set has perimeter `0` iff it is a null
set or of full measure in `Ω`. -/
theorem perimeter_eq_zero_iff (hΩ : IsPreconnected (Ω : Set E))
    (hA : NullMeasurableSet A (μ.restrict Ω)) :
    perimeter μ Ω A = 0 ↔ μ.restrict Ω A = 0 ∨ μ.restrict Ω Aᶜ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (variation_eq_zero_iff_exists_ae_eq_const hΩ
      (locallyIntegrableOn_indicator_one hA)).1 h
    by_cases hc0 : c = 0
    · left
      refine measure_mono_null (fun x hx ↦ ?_) hc
      simp [hx, hc0]
    · right
      refine measure_mono_null (fun x (hx : x ∉ A) ↦ ?_) hc
      simp [hx, Ne.symm hc0]
  · rintro (h | h)
    · exact perimeter_of_measure_eq_zero h
    · rw [← perimeter_compl hA, perimeter_of_measure_eq_zero h]

variable (μ) in
/-- **The isoperimetric inequality**, `n = dim E ≥ 2`: `μ(A)^{1 - 1/n} ≤ C P(A; E)` for every
measurable `A` of finite measure, with `C` depending only on `E` and `μ`. -/
theorem exists_measure_rpow_le_perimeter (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ A : Set E, NullMeasurableSet A μ → μ A ≠ ⊤ →
      μ A ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤ C * perimeter μ ⊤ A := by
  refine ⟨eLpNormLESNormFDerivOfEqInnerConst μ 1 + 1, fun A hA hAt ↦ ?_⟩
  rcases eq_or_ne (perimeter μ ⊤ A) ⊤ with hP | hP
  · rw [hP, ENNReal.mul_top (by simp)]
    exact le_top
  have hn1 : (1 : ℝ≥0) < finrank ℝ E := by exact_mod_cast hn
  have hu : MemBV μ ⊤ (A.indicator fun _ ↦ (1 : ℝ)) :=
    (memBV_indicator_iff (by simpa using hA)).2 ⟨by simpa using hAt.lt_top, hP.lt_top⟩
  have h := hu.eLpNorm_sobolevConjugate_le_variation hn
  have h0 := (sobolevConjugate_pos (n := finrank ℝ E) one_pos hn1).ne'
  rw [eLpNorm_indicator_const₀ hA (ENNReal.coe_ne_zero.2 h0) ENNReal.coe_ne_top, eNorm_one,
    one_mul, ENNReal.coe_toReal, one_div, inv_sobolevConjugate one_pos hn1, NNReal.coe_one,
    inv_one] at h
  rw [one_div]
  refine h.trans ?_
  change _ * perimeter μ ⊤ A ≤ _
  gcongr
  exact mod_cast le_self_add

/-- The product form of the relative isoperimetric inequality on a convex set `Ω` of diameter at
most `D`: `μ(Ω ∩ A) μ(Ω \ A)^{1 - 1/n} ≤ C Dⁿ P(A; Ω)` if `μ(Ω \ A) > 0`, with
`C = 2 (n μ(B(0,1)) + 2) / n`. -/
theorem measure_inter_mul_measure_diff_rpow_le_perimeter (hn : 0 < finrank ℝ E)
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D)
    (hA : NullMeasurableSet A (μ.restrict Ω)) (hZ : μ (Ω \ A) ≠ 0) :
    μ (Ω ∩ A) * μ (Ω \ A) ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
      ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
        D ^ finrank ℝ E) * perimeter μ Ω A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hb : Bornology.IsBounded (Ω : Set E) :=
    isBounded_iff.2 ⟨D, fun x hx y hy ↦ by rw [dist_eq_norm]; exact hdiam x hx y hy⟩
  have hD : 0 < D := by
    by_contra hD
    refine hZ (Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) μ)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hdiam x hx.1 y hy.1).trans (not_lt.1 hD)))
  have hnR : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  rcases eq_or_ne (perimeter μ Ω A) ⊤ with hP | hP
  · rw [hP, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hAr : μ.restrict Ω A = μ (Ω ∩ A) := by
    rw [Measure.restrict_apply₀ hA, inter_comm]
  have hu : MemBV μ Ω (A.indicator fun _ ↦ (1 : ℝ)) := (memBV_indicator_iff hA).2
    ⟨hAr ▸ (measure_mono inter_subset_left).trans_lt hb.measure_lt_top, hP.lt_top⟩
  have hZt : μ (Ω \ A) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hb.measure_lt_top).ne
  have hZm : NullMeasurableSet (Ω \ A) (μ.restrict Ω) :=
    Ω.isOpen.measurableSet.nullMeasurableSet.diff hA
  have hu0 : ∀ᵐ x ∂μ.restrict (Ω \ A), A.indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
    have h1 : ∀ᵐ x ∂(μ.restrict Ω).restrict (Ω \ A), x ∈ (Ω : Set E) \ A := ae_restrict_mem₀ hZm
    rw [Measure.restrict_restrict_of_subset sdiff_subset] at h1
    filter_upwards [h1] with x hx
    simp [hx.2]
  have h := hu.eLpNorm_le_of_convex_of_ae_eq_zero hn hconv hdiam sdiff_subset hZ hu0
  rw [eLpNorm_one_eq_lintegral_eNorm hu.memLp.aestronglyMeasurable,
    lintegral_eNorm_indicator_one hA, hAr] at h
  set s : ℝ := 1 - 1 / (finrank ℝ E : ℝ)
  calc μ (Ω ∩ A) * μ (Ω \ A) ^ s
      ≤ _ * μ (Ω \ A) ^ (-s) * perimeter μ Ω A * μ (Ω \ A) ^ s := by gcongr; exact h
    _ = _ * perimeter μ Ω A * (μ (Ω \ A) ^ (-s) * μ (Ω \ A) ^ s) := by ring
    _ = _ := by rw [← ENNReal.rpow_add _ _ hZ hZt, neg_add_cancel, ENNReal.rpow_zero, mul_one]

/-- **The relative isoperimetric inequality on a convex set** `Ω` of diameter at most `D`,
`n = dim E ≥ 2`: `min(μ(Ω ∩ A), μ(Ω \ A))^{1 - 1/n} μ(Ω) ≤ 2 C Dⁿ P(A; Ω)` with
`C = 2 (n μ(B(0,1)) + 2) / n`. -/
theorem min_measure_rpow_mul_measure_le_perimeter_of_convex (hn : 2 ≤ finrank ℝ E)
    (hconv : Convex ℝ (Ω : Set E)) {D : ℝ}
    (hdiam : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ D)
    (hA : NullMeasurableSet A (μ.restrict Ω)) :
    min (μ (Ω ∩ A)) (μ (Ω \ A)) ^ (1 - 1 / (finrank ℝ E : ℝ)) * μ Ω ≤
      2 * ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
        D ^ finrank ℝ E) * perimeter μ Ω A := by
  have hnR : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hs : 0 < 1 - 1 / (finrank ℝ E : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (finrank ℝ E * μ.real (ball (0 : E) 1) + 2) / finrank ℝ E *
    D ^ finrank ℝ E)
  -- the case that the first set is the larger one
  have key : ∀ S : Set E, NullMeasurableSet S (μ.restrict Ω) → μ (Ω \ S) ≤ μ (Ω ∩ S) →
      μ (Ω \ S) ^ (1 - 1 / (finrank ℝ E : ℝ)) * μ Ω ≤
        2 * C * perimeter μ Ω S := fun S hS hle ↦ by
    rcases eq_or_ne (μ (Ω \ S)) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hs, zero_mul]
      exact zero_le
    have hΩ : μ Ω ≤ 2 * μ (Ω ∩ S) := by
      rw [two_mul]
      refine le_trans ?_ (add_le_add_right hle _)
      exact (measure_mono (inter_union_sdiff (Ω : Set E) S).ge).trans (measure_union_le _ _)
    calc _ ≤ μ (Ω \ S) ^ (1 - 1 / (finrank ℝ E : ℝ)) * (2 * μ (Ω ∩ S)) := by gcongr
      _ = 2 * (μ (Ω ∩ S) * μ (Ω \ S) ^ (1 - 1 / (finrank ℝ E : ℝ))) := by ring
      _ ≤ 2 * (C * perimeter μ Ω S) := by
          gcongr 2 * ?_
          exact measure_inter_mul_measure_diff_rpow_le_perimeter (by omega) hconv hdiam hS h0
      _ = _ := by ring
  rcases le_total (μ (Ω \ A)) (μ (Ω ∩ A)) with h | h
  · rw [min_eq_right h]
    exact key A hA h
  · rw [min_eq_left h]
    have := key Aᶜ hA.compl (by rwa [Set.sdiff_compl, ← Set.sdiff_eq])
    rw [Set.sdiff_compl, perimeter_compl hA] at this
    exact this

variable (μ) in
/-- **The relative isoperimetric inequality on balls**, `n = dim E ≥ 2`: there is `C`, depending
only on `E` and `μ`, with `min(μ(B ∩ A), μ(B \ A))^{1 - 1/n} ≤ C P(A; B)` for all balls `B` and all
measurable `A`. -/
theorem exists_min_measure_rpow_le_perimeter_ball (hn : 2 ≤ finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (x₀ : E) (r : ℝ), 0 < r → ∀ A : Set E,
      NullMeasurableSet A (μ.restrict (ball x₀ r)) →
        min (μ (ball x₀ r ∩ A)) (μ (ball x₀ r \ A)) ^ (1 - 1 / (finrank ℝ E : ℝ)) ≤
          C * perimeter μ ⟨ball x₀ r, isOpen_ball⟩ A := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set n := finrank ℝ E
  set K : ℝ := 2 * (n * μ.real (ball (0 : E) 1) + 2) / n
  have hK : 0 ≤ K := by positivity
  have hω0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hωt : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(2 * ENNReal.ofReal (K * 2 ^ n) * (μ (ball (0 : E) 1))⁻¹).toNNReal,
    fun x₀ r hr A hA ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 hω0))]
  have h := min_measure_rpow_mul_measure_le_perimeter_of_convex (μ := μ)
    (Ω := ⟨ball x₀ r, isOpen_ball⟩) hn (convex_ball x₀ r) (D := 2 * r) (fun x hx y hy ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy]) hA
  have hB0 : μ (ball x₀ r) ≠ 0 := (measure_ball_pos μ x₀ hr).ne'
  have hBt : μ (ball x₀ r) ≠ ⊤ := measure_ball_lt_top.ne
  refine ((ENNReal.le_div_iff_mul_le (.inl hB0) (.inl hBt)).2 h).trans (le_of_eq ?_)
  have hrn : ENNReal.ofReal (r ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hr n)).ne'
  change 2 * ENNReal.ofReal (K * (2 * r) ^ n) * _ / μ (ball x₀ r) = _
  rw [Measure.addHaar_ball μ x₀ hr.le, mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
    div_eq_mul_inv, ENNReal.mul_inv (.inl hrn) (.inl ENNReal.ofReal_ne_top)]
  calc _ = 2 * ENNReal.ofReal (K * 2 ^ n) * (μ (ball (0 : E) 1))⁻¹ * perimeter μ _ A *
        (ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (r ^ n))⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hrn ENNReal.ofReal_ne_top, mul_one]

end PDEResLib

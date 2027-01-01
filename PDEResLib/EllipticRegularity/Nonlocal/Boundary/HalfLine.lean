import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import PDEResLib.Toolkit.Calculus.Differentiation.SecondDifferenceRpow

/-!
# The function `t₊^s` on the half line

The second differences of `t ↦ t₊^s` at `t = 1` satisfy
`∫₀^∞ ((1 + t)^s + (1 − t)₊^s − 2) t^{−1−2s} dt = 0` for `0 < s < 1`: the function `t₊^s` is a
solution of the equation of order `2s` on the half line.

## Main results

* `integral_halfLine_eq_zero`: the identity.

## Proof
 The substitution `t = w/(1 − w)` transforms the integral of `(1 + t)^s t^{−1−2s}` over `(ε, ∞)` to
the integral of `(1 − w)^{s−1} w^{−1−2s}` over `(ε/(1 + ε), 1)`, and the sum `((1 − w)^{s−1} + (1 −
w)^s) w^{−1−2s}` is the derivative of `−w^{−2s} (1 − w)^s / s`.

## References

* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {s : ℝ}

/-- The second difference `(1 + t)^s + (1 − t)₊^s − 2` of `t₊^s` at the point `1`. -/
def halfLineDiff (s t : ℝ) : ℝ := (1 + t) ^ s + max (1 - t) 0 ^ s - 2

/-- The antiderivative of `((1 − w)^{s−1} + (1 − w)^s) w^{−1−2s}`. -/
private theorem hasDerivAt_antideriv (hs : s ≠ 0) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt (fun w ↦ -(w ^ (-(2 * s)) * (1 - w) ^ s / s))
      ((1 - w) ^ (s - 1) * w ^ (-1 - 2 * s) + (1 - w) ^ s * w ^ (-1 - 2 * s)) w := by
  have h1 : HasDerivAt (fun w : ℝ ↦ w ^ (-(2 * s))) (-(2 * s) * w ^ (-(2 * s) - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
  have h2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ s) (-1 * s * (1 - w) ^ (s - 1)) w :=
    ((hasDerivAt_id' w).const_sub 1).rpow_const (Or.inl (by linarith))
  refine ((h1.fun_mul h2).div_const s).fun_neg.congr_deriv ?_
  have e1 : w ^ (-(2 * s)) = w ^ (-1 - 2 * s) * w := by
    rw [← Real.rpow_add_one hw0.ne']; congr 1; ring
  have e2 : (1 - w) ^ s = (1 - w) ^ (s - 1) * (1 - w) := by
    rw [← Real.rpow_add_one (by linarith), sub_add_cancel]
  rw [show -(2 * s) - 1 = -1 - 2 * s by ring, e1, e2]
  field_simp
  ring

/-- The substitution `t = w/(1 − w)`. -/
private theorem integral_one_add_rpow (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi a, (1 + t) ^ s * t ^ (-1 - 2 * s) =
      ∫ w in Ioo (a / (1 + a)) 1, (1 - w) ^ (s - 1) * w ^ (-1 - 2 * s) := by
  have himg : (fun w : ℝ ↦ w / (1 - w)) '' Ioo (a / (1 + a)) 1 = Ioi a := by
    ext t
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [mem_Ioi, lt_div_iff₀ (by linarith)]
      linarith
    · rw [mem_Ioi] at ht
      have h1 : 0 < 1 + t := by linarith
      refine ⟨t / (1 + t), ⟨?_, (div_lt_one h1).2 (by linarith)⟩, by field_simp; ring⟩
      rw [div_lt_div_iff₀ (by linarith) h1]
      linarith
  have hder (w : ℝ) (hw : w ∈ Ioo (a / (1 + a)) 1) :
      HasDerivWithinAt (fun w : ℝ ↦ w / (1 - w)) ((1 - w) ^ 2)⁻¹ (Ioo (a / (1 + a)) 1) w := by
    have h1 : 1 - w ≠ 0 := by linarith [hw.2]
    refine (((hasDerivAt_id' w).fun_div ((hasDerivAt_id' w).const_sub 1) h1).congr_deriv
      ?_).hasDerivWithinAt
    field_simp
    ring
  have hinj : InjOn (fun w : ℝ ↦ w / (1 - w)) (Ioo (a / (1 + a)) 1) := by
    rintro w ⟨-, h1⟩ v ⟨-, h2⟩ h
    simp only at h
    rw [div_eq_div_iff (by linarith) (by linarith)] at h
    linarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  have hw0 : 0 < w := (by positivity : 0 < a / (1 + a)).trans hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have e1 : 1 + w / (1 - w) = (1 - w)⁻¹ := by field_simp; ring
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity), e1, Real.div_rpow hw0.le hw1.le, Real.inv_rpow hw1.le,
    ← Real.rpow_neg hw1.le, ← Real.rpow_natCast, ← Real.rpow_neg hw1.le, div_eq_mul_inv,
    ← Real.rpow_neg hw1.le, show s - 1 = -((2 : ℕ) : ℝ) + -s + -(-1 - 2 * s) by push_cast; ring,
    Real.rpow_add hw1, Real.rpow_add hw1]
  ring

/-- The second difference is quadratic near `0`. -/
theorem abs_halfLineDiff_le (hs : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |halfLineDiff s t| ≤ 4 * t ^ 2 := by
  have h1 := SecondDifference.abs_rpow_add_sub_sub_le hs hs1 one_pos (x := t) (by simpa using ht)
  have h2 := SecondDifference.abs_rpow_add_sub_sub_le hs hs1 one_pos (x := -t) (by simpa using ht)
  simp only [Real.one_rpow, neg_sq, mul_one] at h1 h2
  have h3 : halfLineDiff s t = ((1 + t) ^ s - 1 - s * t) + ((1 + -t) ^ s - 1 - s * -t) := by
    rw [halfLineDiff, max_eq_left (by linarith [(abs_le.1 ht).2])]
    ring_nf
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith)

/-- The bound `|(1 + t)^β + (1 − t)₊^β − 2| ≤ 16 min(t², t^β)`. -/
theorem abs_halfLineDiff_le_min {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |halfLineDiff β t| ≤ 16 * min (t ^ (2 : ℝ)) (t ^ β) := by
  rw [Real.rpow_two, mul_min_of_nonneg _ _ (by norm_num)]
  rcases le_or_gt t (1 / 2) with h | h
  · have h1 := abs_halfLineDiff_le hβ hβ1 (t := t) (by rwa [abs_of_nonneg ht])
    have h2 : t ^ 2 ≤ t ^ β := by
      rcases ht.eq_or_lt with rfl | ht0
      · rw [zero_pow two_ne_zero]
        positivity
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith)
    have := sq_nonneg t
    exact le_min (by linarith) (by linarith)
  have h1 := Real.rpow_add_le_add_rpow (p := β) zero_le_one ht hβ hβ1
  rw [Real.one_rpow] at h1
  have h2 : (1 + t) ^ β ≤ 1 + t := Real.rpow_le_self_of_one_le (by linarith) hβ1
  have h3 : max (1 - t) 0 ^ β ≤ 1 :=
    Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) hβ
  have h4 : 0 ≤ max (1 - t) 0 ^ β := Real.rpow_nonneg (le_max_right _ _) _
  have h5 : 1 ≤ (1 + t) ^ β := Real.one_le_rpow (by linarith) hβ
  have h6 : 1 / 2 ≤ t ^ β := by
    calc (1 / 2 : ℝ) ≤ (1 / 2) ^ β :=
          Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hβ1
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h.le hβ
  rw [halfLineDiff]
  exact le_min (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The second difference is integrable against `t^{−1−2s}`. -/
theorem integrableOn_halfLineDiff (hs : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s)) (Ioi 0) := by
  have hm : Measurable fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s) := by
    unfold halfLineDiff
    fun_prop
  have hle {t : ℝ} (ht : 0 < t) : ‖halfLineDiff s t * t ^ (-1 - 2 * s)‖ ≤
      min (16 * t ^ (1 - 2 * s)) (16 * t ^ (-1 - s)) := by
    have hw : 0 < t ^ (-1 - 2 * s) := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hw.le, show 1 - 2 * s =
      2 + (-1 - 2 * s) by ring, show -1 - s = s + (-1 - 2 * s) by ring, Real.rpow_add ht,
      Real.rpow_add ht, ← mul_assoc, ← mul_assoc, ← min_mul_of_nonneg _ _ hw.le,
      ← mul_min_of_nonneg _ _ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (abs_halfLineDiff_le_min hs.le hs1.le ht.le) hw.le
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · exact (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul 16).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        (hle ht.1).trans (min_le_left _ _))
  · exact ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 16).mono'
      hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        (hle (one_pos.trans ht)).trans (min_le_right _ _))

/-- The function `(1 − w)^{s−1} w^{−1−2s}` is integrable on `(δ, 1)`. -/
private theorem intervalIntegrable_aux (hs : 0 < s) (r : ℝ) (hr : s - 1 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ r * w ^ (-1 - 2 * s)) volume δ 1 := by
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ r) volume δ 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - δ) (b := 0) (r := r)
      (by linarith)).comp_sub_left 1
    simpa using h
  refine h1.mul_continuousOn fun w hw ↦ ?_
  rw [uIcc_of_le hδ1.le] at hw
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (hδ.trans_le hw.1).ne')).continuousWithinAt

/-- The integral of the derivative in `hasDerivAt_antideriv`. -/
private theorem integral_antideriv (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∫ w in δ..1, (1 - w) ^ (s - 1) * w ^ (-1 - 2 * s)) +
      ∫ w in δ..1, (1 - w) ^ s * w ^ (-1 - 2 * s) = δ ^ (-(2 * s)) * (1 - δ) ^ s / s := by
  have j1 := intervalIntegrable_aux hs (s - 1) le_rfl hδ hδ1
  have j2 := intervalIntegrable_aux hs s (by linarith) hδ hδ1
  have hc : ContinuousOn (fun w : ℝ ↦ -(w ^ (-(2 * s)) * (1 - w) ^ s / s)) (Icc δ 1) :=
    fun w hw ↦ (((Real.continuousAt_rpow_const _ _ (.inl (hδ.trans_le hw.1).ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (.inr hs.le))).div_const
        s).neg.continuousWithinAt
  rw [← intervalIntegral.integral_add j1 j2, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hδ1.le hc (fun w hw ↦ hasDerivAt_antideriv hs.ne' (hδ.trans hw.1) hw.2) (j1.add j2), sub_self,
    Real.zero_rpow hs.ne']
  ring

/-- The integral over `(δ/(1 − δ), ∞)`. -/
private theorem setIntegral_halfLineDiff (hs : 0 < s) (hs1 : s < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    ∫ t in Ioi (δ / (1 - δ)), halfLineDiff s t * t ^ (-1 - 2 * s) =
      δ ^ (-(2 * s)) * (1 - δ) ^ s / s - (δ / (1 - δ)) ^ (-(2 * s)) / s -
        ∫ w in δ..(δ / (1 - δ)), (1 - w) ^ s * w ^ (-1 - 2 * s) := by
  have hδ' : 0 < 1 - δ := by linarith
  set ε := δ / (1 - δ) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one hδ']; linarith
  have hδε : ε / (1 + ε) = δ := by rw [hε]; field_simp; ring
  have hC := integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) hε0
  -- the three integrals
  have iB : IntegrableOn (fun t : ℝ ↦ max (1 - t) 0 ^ s * t ^ (-1 - 2 * s)) (Ioi ε) := by
    refine hC.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := hε0.trans ht
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (-1 - 2 * s)),
      Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) hs.le)
  have iT := (integrableOn_halfLineDiff hs hs1).mono_set (Ioi_subset_Ioi hε0.le)
  have hsum : ∫ t in Ioi ε, halfLineDiff s t * t ^ (-1 - 2 * s) =
      (∫ t in Ioi ε, (1 + t) ^ s * t ^ (-1 - 2 * s)) +
        (∫ t in Ioi ε, max (1 - t) 0 ^ s * t ^ (-1 - 2 * s)) -
          2 * ∫ t in Ioi ε, t ^ (-1 - 2 * s) := by
    have e (t : ℝ) : (1 + t) ^ s * t ^ (-1 - 2 * s) = halfLineDiff s t * t ^ (-1 - 2 * s) -
        max (1 - t) 0 ^ s * t ^ (-1 - 2 * s) + 2 * t ^ (-1 - 2 * s) := by
      rw [halfLineDiff]
      ring
    simp only [e]
    rw [integral_add (iT.fun_sub iB) (hC.const_mul 2), integral_sub iT iB, integral_const_mul]
    ring
  have hB : ∫ t in Ioi ε, max (1 - t) 0 ^ s * t ^ (-1 - 2 * s) =
      ∫ w in ε..1, (1 - w) ^ s * w ^ (-1 - 2 * s) := by
    rw [intervalIntegral.integral_of_le hε1.le]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_)
    · have h1 : 1 < t := not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩
      rw [max_eq_right (by linarith), Real.zero_rpow hs.ne', zero_mul]
    · rw [max_eq_left (by linarith [ht.2])]
  have hA : ∫ t in Ioi ε, (1 + t) ^ s * t ^ (-1 - 2 * s) =
      ∫ w in δ..1, (1 - w) ^ (s - 1) * w ^ (-1 - 2 * s) := by
    rw [integral_one_add_rpow s hε0, hδε, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
  have h2 : 2 * (-ε ^ (-(2 * s)) / -(2 * s)) = ε ^ (-(2 * s)) / s := by field_simp
  have j4 := intervalIntegrable_aux hs s (by linarith) hε0 hε1
  rw [hsum, hA, hB, integral_Ioi_rpow_of_lt (by linarith) hε0,
    show -1 - 2 * s + 1 = -(2 * s) by ring, h2]
  linarith [integral_antideriv hs hδ (by linarith), intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_aux hs s (by linarith) hδ (by linarith)).trans j4.symm) j4]

/-- Bounds of the integral of `(1 − w)^s w^{−1−2s}` over `(δ, ε)`. -/
private theorem integral_Ioc_bounds (hs : 0 < s) (hs1 : s < 1) {δ ε : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hε : ε < 1) :
    (ε - δ) * ((1 - ε) * ε ^ (-1 - 2 * s)) ≤ ∫ w in δ..ε, (1 - w) ^ s * w ^ (-1 - 2 * s) ∧
      ∫ w in δ..ε, (1 - w) ^ s * w ^ (-1 - 2 * s) ≤ (ε - δ) * δ ^ (-1 - 2 * s) := by
  have hint : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ s * w ^ (-1 - 2 * s)) volume δ ε :=
    (intervalIntegrable_aux hs s (by linarith) hδ (by linarith)).mono_set (by
      rw [uIcc_of_le hδε, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hε.le)
  rw [← smul_eq_mul, ← smul_eq_mul (ε - δ), ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_const]
  refine ⟨intervalIntegral.integral_mono_on hδε intervalIntegrable_const hint fun w hw ↦ ?_,
    intervalIntegral.integral_mono_on hδε hint intervalIntegrable_const fun w hw ↦ ?_⟩
  · have hw0 : 0 < w := hδ.trans_le hw.1
    have hw1 : 0 < 1 - w := by linarith [hw.2]
    have h1 := Real.self_le_rpow_of_le_one hw1.le (by linarith) hs1.le
    exact mul_le_mul (by linarith [hw.2]) (Real.rpow_le_rpow_of_nonpos hw0 hw.2 (by linarith))
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  · have hw0 : 0 < w := hδ.trans_le hw.1
    exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by linarith [hw.2])
      (by linarith) hs.le)).trans (Real.rpow_le_rpow_of_nonpos hδ hw.1 (by linarith))

/-- The cancellation of the terms of first order in `δ`, where `P` stands for `(1 − δ)^s`, `D` for
`δ^{−2s}` and `J` for the integral over `(δ, ε)`. -/
private theorem abs_sub_sub_le_mul_sq (hs : 0 < s) {δ ε P D J : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hε : ε * (1 - δ) = δ) (hD : 0 < D) (hP1 : P ≤ 1 - s * δ) (hP2 : 1 - δ ≤ P)
    (hP3 : 1 - s * δ - 2 * δ ^ 2 ≤ P) (hJ1 : J ≤ D * ε)
    (hJ2 : D * (P * P) * ((1 - ε) * δ) ≤ J) :
    |D * P / s - D * (P * P) / s - J| ≤ (2 / s + 6) * (D * δ ^ 2) := by
  have hδ' : 0 < 1 - δ := by linarith
  have hP0 : 0 < P := by linarith
  have f1 : P * (1 - P) / s ≤ δ + 2 / s * δ ^ 2 := by
    rw [div_le_iff₀ hs, show (δ + 2 / s * δ ^ 2) * s = s * δ + 2 * δ ^ 2 by field_simp]
    linarith [sq_nonneg (1 - P)]
  have f2 : (1 - δ) * δ ≤ P * (1 - P) / s := by
    rw [le_div_iff₀ hs]
    linarith [mul_le_mul hP2 (by linarith : s * δ ≤ 1 - P) (by positivity) hP0.le]
  have k0 : ε ≤ 2 * δ := by nlinarith
  have k1 : ε ≤ δ + 2 * δ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right k0 hδ.le]
  have k2 : δ - 4 * δ ^ 2 ≤ P * P * ((1 - ε) * δ) := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul hP2 hP2 hδ'.le hP0.le) (mul_le_mul_of_nonneg_right
      (by linarith : 1 - 2 * δ ≤ 1 - ε) hδ.le) (mul_nonneg (by linarith) hδ.le) (by positivity))
    have h4 : 0 ≤ δ ^ 3 * (5 - 2 * δ) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hsD : 0 ≤ 2 / s * (D * δ ^ 2) := by positivity
  have hD2 : 0 ≤ D * δ ^ 2 := by positivity
  have g1 := mul_le_mul_of_nonneg_left f1 hD.le
  have g2 := mul_le_mul_of_nonneg_left f2 hD.le
  have g3 := mul_le_mul_of_nonneg_left k1 hD.le
  have g4 := mul_le_mul_of_nonneg_left k2 hD.le
  rw [show D * P / s - D * (P * P) / s = D * (P * (1 - P) / s) by ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The integral over `(δ/(1 − δ), ∞)` is of order `δ^{2−2s}`. -/
private theorem abs_setIntegral_halfLineDiff_le (hs : 0 < s) (hs1 : s < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    |∫ t in Ioi (δ / (1 - δ)), halfLineDiff s t * t ^ (-1 - 2 * s)| ≤
      (2 / s + 6) * δ ^ (2 - 2 * s) := by
  rw [setIntegral_halfLineDiff hs hs1 hδ (by linarith)]
  have hδ' : 0 < 1 - δ := by linarith
  set ε := δ / (1 - δ) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε * (1 - δ) = δ := div_mul_cancel₀ _ hδ'.ne'
  have hδε : δ ≤ ε := le_div_self hδ.le hδ' (by linarith)
  have hP1 := rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) hs.le hs1.le
  rw [← sub_eq_add_neg] at hP1
  have hP2 := Real.self_le_rpow_of_le_one hδ'.le (by linarith) hs1.le
  have hP3 := SecondDifference.abs_rpow_add_sub_sub_le hs.le hs1.le one_pos (x := -δ)
    (by rw [abs_neg, abs_of_pos hδ]; linarith)
  simp only [Real.one_rpow, neg_sq, mul_one, ← sub_eq_add_neg] at hP3
  have hεD : ε ^ (-(2 * s)) = δ ^ (-(2 * s)) * ((1 - δ) ^ s * (1 - δ) ^ s) := by
    rw [hε, Real.div_rpow hδ.le hδ'.le, Real.rpow_neg hδ'.le, div_inv_eq_mul, two_mul,
      Real.rpow_add hδ']
  have epow (a : ℝ) (ha : 0 < a) : a ^ (-(2 * s)) = a ^ (-1 - 2 * s) * a := by
    rw [← Real.rpow_add_one ha.ne']
    ring_nf
  have hpow : δ ^ (2 - 2 * s) = δ ^ (-(2 * s)) * δ ^ 2 := by
    rw [sub_eq_neg_add, Real.rpow_add hδ, Real.rpow_two]
  obtain ⟨hJ2, hJ1⟩ := integral_Ioc_bounds hs hs1 hδ hδε (by nlinarith)
  rw [show ε - δ = δ * ε by linarith] at hJ1 hJ2
  rw [hεD, hpow]
  refine abs_sub_sub_le_mul_sq hs hδ hδ1 hεδ (by positivity) (by linarith) hP2
    (by linarith [(abs_le.1 hP3).1]) (hJ1.trans_eq ?_) (hJ2.trans_eq' ?_)
  · rw [epow δ hδ]; ring
  · rw [← hεD, epow ε hε0]; ring

/-- **The function `t₊^s` solves the equation of order `2s` on the half line**:
`∫₀^∞ ((1 + t)^s + (1 − t)₊^s − 2) t^{−1−2s} dt = 0`. -/
theorem integral_halfLine_eq_zero (hs : 0 < s) (hs1 : s < 1) :
    ∫ t in Ioi (0 : ℝ), halfLineDiff s t * t ^ (-1 - 2 * s) = 0 := by
  have hlim : Tendsto (fun δ : ℝ ↦ δ / (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ ↦ δ / (1 - δ)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hbd : Tendsto (fun δ : ℝ ↦ (2 / s + 6) * δ ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (2 - 2 * s) (.inr (by linarith))).tendsto.const_mul
      (2 / s + 6)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by linarith), mul_zero] at h
  have h1 := (aecover_Ioi_of_Ioi (μ := volume) (A := (0 : ℝ)) hlim)
    |>.integral_tendsto_of_countably_generated (integrableOn_halfLineDiff hs hs1)
  refine tendsto_nhds_unique h1 (squeeze_zero_norm' ?_ hbd)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi
    (div_nonneg hδ.1.le (by linarith [hδ.2])))]
  exact abs_setIntegral_halfLineDiff_le hs hs1 hδ.1 hδ.2

end EllipticRegularity

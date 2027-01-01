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
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [mem_Ioi, lt_div_iff₀ (by linarith)]
      linarith
    · intro ht
      have ht' : a < t := ht
      refine ⟨t / (1 + t), ⟨?_, ?_⟩, ?_⟩
      · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
      · rw [div_lt_one (by linarith)]; linarith
      · have : 1 + t ≠ 0 := by linarith
        field_simp
        ring
  have hder : ∀ w ∈ Ioo (a / (1 + a)) 1,
      HasDerivWithinAt (fun w : ℝ ↦ w / (1 - w)) ((1 - w) ^ 2)⁻¹ (Ioo (a / (1 + a)) 1) w := by
    rintro w ⟨h1, h2⟩
    have h3 := (hasDerivAt_id' w).fun_div ((hasDerivAt_id' w).const_sub 1) (by linarith : 1 - w ≠ 0)
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    have : 1 - w ≠ 0 := by linarith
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
    ← Real.rpow_neg hw1.le]
  calc _ = (1 - w) ^ (-((2 : ℕ) : ℝ)) * (1 - w) ^ (-s) * (1 - w) ^ (-(-1 - 2 * s)) *
        w ^ (-1 - 2 * s) := by ring
    _ = _ := by
        rw [← Real.rpow_add hw1, ← Real.rpow_add hw1]
        congr 2
        push_cast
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

/-- The second difference is integrable against `t^{−1−2s}`. -/
theorem integrableOn_halfLineDiff (hs : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s)) (Ioi 0) := by
  have hm : Measurable fun t ↦ halfLineDiff s t * t ^ (-1 - 2 * s) := by
    unfold halfLineDiff
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (1 - 2 * s)) (Ioc 0 (1 / 2)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul 4
    refine h1.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono ?_)
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < t ^ (-1 - 2 * s))]
    have h2 := abs_halfLineDiff_le hs.le hs1.le (t := t) (by rw [abs_of_pos ht0]; exact ht.2)
    calc _ ≤ 4 * t ^ 2 * t ^ (-1 - 2 * s) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht0]
        congr 2
        push_cast
        ring
  · have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - s) + 4 * t ^ (-1 - 2 * s)) (Ioi (1 / 2)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_half_pos).add
        ((integrableOn_Ioi_rpow_of_lt (by linarith) one_half_pos).const_mul 4)
    refine h1.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono ?_)
    intro t ht
    have ht0 : 0 < t := one_half_pos.trans ht
    have hw : 0 < t ^ (-1 - 2 * s) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
    have h2 : (1 + t) ^ s ≤ 1 + t ^ s := by
      have := Real.rpow_add_le_add_rpow (p := s) zero_le_one ht0.le hs.le hs1.le
      rwa [Real.one_rpow] at this
    have h3 : max (1 - t) 0 ^ s ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) hs.le
    have h4 : 0 ≤ max (1 - t) 0 ^ s := Real.rpow_nonneg (le_max_right _ _) _
    have h5 : 0 ≤ (1 + t) ^ s := by positivity
    have h6 : 0 ≤ t ^ s := by positivity
    have h7 : |halfLineDiff s t| ≤ t ^ s + 4 := by
      rw [halfLineDiff, abs_le]
      constructor <;> linarith
    calc _ ≤ (t ^ s + 4) * t ^ (-1 - 2 * s) := mul_le_mul_of_nonneg_right h7 hw.le
      _ = _ := by
        rw [add_mul, ← Real.rpow_add ht0]
        ring_nf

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
  have iA : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ s * t ^ (-1 - 2 * s)) (Ioi ε) := by
    refine ((iT.sub iB).add (hC.const_mul 2)).congr (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, halfLineDiff]
    ring
  have hsum : ∫ t in Ioi ε, halfLineDiff s t * t ^ (-1 - 2 * s) =
      (∫ t in Ioi ε, (1 + t) ^ s * t ^ (-1 - 2 * s)) +
        (∫ t in Ioi ε, max (1 - t) 0 ^ s * t ^ (-1 - 2 * s)) -
          2 * ∫ t in Ioi ε, t ^ (-1 - 2 * s) := by
    rw [← integral_const_mul, ← integral_add iA iB, ← integral_sub (iA.fun_add iB) (hC.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [halfLineDiff]
    ring
  have hB : ∫ t in Ioi ε, max (1 - t) 0 ^ s * t ^ (-1 - 2 * s) =
      ∫ w in ε..1, (1 - w) ^ s * w ^ (-1 - 2 * s) := by
    rw [intervalIntegral.integral_of_le hε1.le]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht ↦ ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_)
    · have h1 : 1 < t := by
        by_contra! h
        exact ht.2 ⟨ht.1, h⟩
      rw [max_eq_right (by linarith), Real.zero_rpow hs.ne', zero_mul]
    · rw [max_eq_left (by linarith [ht.2])]
  have hA : ∫ t in Ioi ε, (1 + t) ^ s * t ^ (-1 - 2 * s) =
      ∫ w in δ..1, (1 - w) ^ (s - 1) * w ^ (-1 - 2 * s) := by
    rw [integral_one_add_rpow s hε0, hδε, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
  have j1 := intervalIntegrable_aux hs (s - 1) le_rfl hδ (by linarith)
  have j2 := intervalIntegrable_aux hs s (by linarith) hδ (by linarith)
  have hFTC : ∫ w in δ..1, ((1 - w) ^ (s - 1) * w ^ (-1 - 2 * s) +
      (1 - w) ^ s * w ^ (-1 - 2 * s)) = δ ^ (-(2 * s)) * (1 - δ) ^ s / s := by
    have hc : ContinuousOn (fun w : ℝ ↦ -(w ^ (-(2 * s)) * (1 - w) ^ s / s)) (Icc δ 1) := by
      intro w hw
      have h1 : ContinuousAt (fun w : ℝ ↦ w ^ (-(2 * s))) w :=
        Real.continuousAt_rpow_const _ _ (Or.inl (hδ.trans_le hw.1).ne')
      have h2 : ContinuousAt (fun w : ℝ ↦ (1 - w) ^ s) w :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hs.le)
      exact ((h1.mul h2).div_const s).neg.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc
      (fun w hw ↦ hasDerivAt_antideriv hs.ne' (hδ.trans hw.1) hw.2) (j1.add j2)]
    rw [sub_self, Real.zero_rpow hs.ne']
    ring
  rw [intervalIntegral.integral_add j1 j2] at hFTC
  have hδε' : δ ≤ ε := by rw [hε, le_div_iff₀ hδ']; nlinarith
  have j3 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ s * w ^ (-1 - 2 * s)) volume δ ε :=
    j2.mono_set (by
      rw [uIcc_of_le hδε', uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hε1.le)
  have j4 := intervalIntegrable_aux hs s (by linarith) hε0 hε1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals j3 j4
  rw [hsum, hA, hB, integral_Ioi_rpow_of_lt (by linarith) hε0,
    show -1 - 2 * s + 1 = -(2 * s) by ring]
  have h2 : 2 * (-ε ^ (-(2 * s)) / -(2 * s)) = ε ^ (-(2 * s)) / s := by
    field_simp
  rw [h2]
  linarith

/-- The integral over `(δ/(1 − δ), ∞)` is of order `δ^{2−2s}`. -/
private theorem abs_setIntegral_halfLineDiff_le (hs : 0 < s) (hs1 : s < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    |∫ t in Ioi (δ / (1 - δ)), halfLineDiff s t * t ^ (-1 - 2 * s)| ≤
      (2 / s + 6) * δ ^ (2 - 2 * s) := by
  rw [setIntegral_halfLineDiff hs hs1 hδ (by linarith)]
  have hδ' : 0 < 1 - δ := by linarith
  set ε := δ / (1 - δ) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε * (1 - δ) = δ := by rw [hε]; field_simp
  have hε2 : ε ≤ 2 * δ := by rw [hε, div_le_iff₀ hδ']; nlinarith
  have hδε : δ ≤ ε := by rw [hε, le_div_iff₀ hδ']; nlinarith
  set D := δ ^ (-(2 * s)) with hD
  have hD0 : 0 < D := by positivity
  set P := (1 - δ) ^ s with hP
  have hP1 : P ≤ 1 - s * δ := by
    have := rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) hs.le hs1.le
    rw [← sub_eq_add_neg] at this
    linarith
  have hP2 : 1 - δ ≤ P := by
    have := Real.rpow_le_rpow_of_exponent_ge hδ' (by linarith) hs1.le
    rwa [Real.rpow_one] at this
  have hP3 : 1 - s * δ - 2 * δ ^ 2 ≤ P := by
    have h := SecondDifference.abs_rpow_add_sub_sub_le hs.le hs1.le one_pos (x := -δ)
      (by rw [abs_neg, abs_of_pos hδ]; linarith)
    simp only [Real.one_rpow, neg_sq, mul_one, ← sub_eq_add_neg] at h
    linarith [(abs_le.1 h).1]
  have hεD : ε ^ (-(2 * s)) = D * (P * P) := by
    have h : (1 - δ) ^ (2 * s) = P * P := by rw [two_mul, Real.rpow_add hδ']
    rw [hε, Real.div_rpow hδ.le hδ'.le, Real.rpow_neg hδ'.le, div_inv_eq_mul, h]
  -- the last integral
  set J := ∫ w in δ..ε, (1 - w) ^ s * w ^ (-1 - 2 * s) with hJ
  have hint : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ s * w ^ (-1 - 2 * s)) volume δ ε :=
    (intervalIntegrable_aux hs s (by linarith) hδ (by linarith)).mono_set (by
      rw [uIcc_of_le hδε, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith))
  have epow : ∀ a : ℝ, 0 < a → a ^ (-1 - 2 * s) * a = a ^ (-(2 * s)) := fun a ha ↦ by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  have hJ1 : J ≤ D * ε := by
    have h := intervalIntegral.integral_mono_on hδε hint
      (intervalIntegrable_const (c := δ ^ (-1 - 2 * s))) fun w hw ↦ by
        have hw0 : 0 < w := hδ.trans_le hw.1
        have h1 : (1 - w) ^ s ≤ 1 :=
          Real.rpow_le_one (by linarith [hw.2]) (by linarith) hs.le
        have h2 : w ^ (-1 - 2 * s) ≤ δ ^ (-1 - 2 * s) :=
          Real.rpow_le_rpow_of_nonpos hδ hw.1 (by linarith)
        exact (mul_le_of_le_one_left (by positivity) h1).trans h2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans_eq ?_
    rw [hD, ← epow δ hδ, show ε - δ = δ * ε by linarith]
    ring
  have hJ2 : D * (P * P) * ((1 - ε) * δ) ≤ J := by
    have h := intervalIntegral.integral_mono_on hδε
      (intervalIntegrable_const (c := (1 - ε) * ε ^ (-1 - 2 * s))) hint fun w hw ↦ by
        have hw0 : 0 < w := hδ.trans_le hw.1
        have hw1 : 0 < 1 - w := by linarith [hw.2]
        have h1 : 1 - w ≤ (1 - w) ^ s := by
          have := Real.rpow_le_rpow_of_exponent_ge hw1 (by linarith) hs1.le
          rwa [Real.rpow_one] at this
        have h2 : ε ^ (-1 - 2 * s) ≤ w ^ (-1 - 2 * s) :=
          Real.rpow_le_rpow_of_nonpos hw0 hw.2 (by linarith)
        exact mul_le_mul (by linarith [hw.2]) h2 (by positivity) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    rw [← hεD, ← epow ε hε0, show ε - δ = δ * ε by linarith]
    ring
  have hpow : δ ^ (2 - 2 * s) = D * δ ^ 2 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_add hδ]
    congr 1
    push_cast
    ring
  rw [hεD, hpow]
  have hP0 : 0 < P := by linarith
  have hF : D * P / s - D * (P * P) / s = D * (P * (1 - P) / s) := by ring
  have f1 : P * (1 - P) / s ≤ δ + 2 / s * δ ^ 2 := by
    rw [div_le_iff₀ hs]
    have : (δ + 2 / s * δ ^ 2) * s = s * δ + 2 * δ ^ 2 := by field_simp
    rw [this]
    linarith [sq_nonneg (1 - P)]
  have f2 : (1 - δ) * δ ≤ P * (1 - P) / s := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul hP2 (by linarith : s * δ ≤ 1 - P) (by positivity) hP0.le]
  have g1 := mul_le_mul_of_nonneg_left f1 hD0.le
  have g2 := mul_le_mul_of_nonneg_left f2 hD0.le
  have k1 : ε ≤ δ + 2 * δ ^ 2 := by
    rw [hε, div_le_iff₀ hδ']
    nlinarith [mul_pos hδ hδ, mul_pos (mul_pos hδ hδ) hδ]
  have k2 : δ - 4 * δ ^ 2 ≤ P * P * ((1 - ε) * δ) := by
    have h1 : (1 - δ) * (1 - δ) ≤ P * P := mul_le_mul hP2 hP2 hδ'.le hP0.le
    have h2 : (1 - 2 * δ) * δ ≤ (1 - ε) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg (by linarith) hδ.le) (by positivity)
    refine le_trans ?_ h3
    have h4 : 0 ≤ δ ^ 3 * (5 - 2 * δ) := mul_nonneg (by positivity) (by linarith)
    linarith
  have g3 := mul_le_mul_of_nonneg_left k1 hD0.le
  have g4 := mul_le_mul_of_nonneg_left k2 hD0.le
  have hsD : 0 ≤ 2 / s * (D * δ ^ 2) := by positivity
  have hD2 : 0 ≤ D * δ ^ 2 := by positivity
  rw [hF, abs_le]
  constructor <;> nlinarith

/-- **The function `t₊^s` solves the equation of order `2s` on the half line**:
`∫₀^∞ ((1 + t)^s + (1 − t)₊^s − 2) t^{−1−2s} dt = 0`. -/
theorem integral_halfLine_eq_zero (hs : 0 < s) (hs1 : s < 1) :
    ∫ t in Ioi (0 : ℝ), halfLineDiff s t * t ^ (-1 - 2 * s) = 0 := by
  have hlim : Tendsto (fun δ : ℝ ↦ δ / (1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ ↦ δ / (1 - δ)) 0 := by
      have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
      exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) h10
    have h' := h.tendsto
    simp only [zero_div] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h1 := (aecover_Ioi_of_Ioi (μ := volume) (A := (0 : ℝ)) hlim)
    |>.integral_tendsto_of_countably_generated (integrableOn_halfLineDiff hs hs1)
  have hbd : Tendsto (fun δ : ℝ ↦ (2 / s + 6) * δ ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ ↦ (2 / s + 6) * δ ^ (2 - 2 * s)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
    have h' := h.tendsto
    rw [Real.zero_rpow (by linarith), mul_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (δ / (1 - δ)), halfLineDiff s t * t ^ (-1 - 2 * s))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with δ h3 h4
    exact abs_setIntegral_halfLineDiff_le hs hs1 h3 h4
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with δ h3 h4
  have h3' : 0 < δ := h3
  have h4' : δ < 1 / 4 := h4
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi
    (div_nonneg h3'.le (by linarith)))]

end EllipticRegularity

import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.Scaling
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.Operator

/-!
# The profile of the barrier

The function `η(y) = ((1 - |y|²)₊)²`. Near the boundary of its support, jump operators are positive
on it: the convexity of `r ↦ r₊²` gives
`η(y + u) + η(y - u) - 2 η(y) ≥ 2 (y · u)₊² - 4 (1 - |y|²) |u|² - |u|⁴`,
and the first term has a positive integral because jumps in every direction are possible.

## Main results

* `contDiff_profile`, `abs_profile_secondDiff_le`: regularity.
* `IsJumpKernel.exists_le_profileJump`: the lower bounds for the jump operator.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s lam Lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The Taylor expansion of `r ↦ r₊²` has a remainder between `0` and the square. -/
theorem posPart_sq_taylor (a b : ℝ) :
    0 ≤ max b 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (b - a) ∧
      max b 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (b - a) ≤ (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> constructor <;>
    nlinarith [sq_nonneg (b - a)]

/-- The derivative of `r ↦ r₊²`. -/
theorem hasDerivAt_posPart_sq (a : ℝ) : HasDerivAt (fun r ↦ max r 0 ^ 2) (2 * max a 0) a := by
  have h : (fun r ↦ max r 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (r - a)) =O[𝓝 a]
      fun r ↦ ‖r - a‖ ^ 2 :=
    Asymptotics.isBigO_of_le _ fun r ↦ by
      rw [Real.norm_of_nonneg (posPart_sq_taylor a r).1]
      simpa using (posPart_sq_taylor a r).2
  have h1 := (h.hasFDerivAt one_lt_two).hasDerivAt.add
    ((((hasDerivAt_id a).sub_const a).const_mul (2 * max a 0)).add_const (max a 0 ^ 2))
  exact (h1.congr_deriv (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by simp only [Pi.add_apply, id_eq]; ring)

/-- The profile `η(y) = ((1 - |y|²)₊)²`. -/
def profile (y : EuclideanSpace ℝ (Fin d)) : ℝ := max (1 - ‖y‖ ^ 2) 0 ^ 2

/-- The profile has values in `[0, 1]`. -/
theorem profile_mem (y : EuclideanSpace ℝ (Fin d)) : profile y ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [norm_nonneg y]) zero_le_one)⟩

/-- The profile vanishes outside the unit ball. -/
theorem profile_eq_zero {y : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y‖) : profile y = 0 := by
  rw [profile, max_eq_right (by nlinarith), zero_pow two_ne_zero]

/-- The derivative of the profile. -/
theorem hasFDerivAt_profile (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt profile (-(4 * max (1 - ‖y‖ ^ 2) 0) • innerSL ℝ y) y := by
  have h := (hasDerivAt_posPart_sq (1 - ‖y‖ ^ 2)).comp_hasFDerivAt y
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1)
  refine h.congr_fderiv ?_
  ext w
  simp
  ring

/-- The derivative of the profile along a curve. -/
theorem hasDerivAt_profile_comp {γ : ℝ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (h : HasDerivAt γ w t) : HasDerivAt (fun τ ↦ profile (γ τ))
      (-(4 * max (1 - ‖γ t‖ ^ 2) 0 * inner ℝ (γ t) w)) t := by
  exact ((hasFDerivAt_profile (γ t)).comp_hasDerivAt t h).congr_deriv (by simp)

/-- The profile is continuously differentiable. -/
theorem contDiff_profile : ContDiff ℝ 1 (profile : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have h : ContDiff ℝ 1 fun r : ℝ ↦ max r 0 ^ 2 := by
    refine contDiff_one_iff_deriv.2 ⟨fun a ↦ (hasDerivAt_posPart_sq a).differentiableAt, ?_⟩
    rw [funext fun a ↦ (hasDerivAt_posPart_sq a).deriv]
    fun_prop
  exact h.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The lower bound for the second differences of the profile in the unit ball. -/
theorem le_profile_secondDiff {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    2 * max (inner ℝ u y) 0 ^ 2 - 4 * (1 - ‖y‖ ^ 2) * ‖u‖ ^ 2 - ‖u‖ ^ 4 ≤
      profile (y + u) + profile (y - u) - 2 * profile y := by
  have hq : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h1 := (posPart_sq_taylor (1 - ‖y‖ ^ 2) (1 - ‖y + u‖ ^ 2)).1
  simp only [profile]
  rw [max_eq_left hq] at h1 ⊢
  rw [norm_add_sq_real, real_inner_comm] at h1 ⊢
  rw [norm_sub_sq_real, real_inner_comm]
  set p := inner ℝ u y
  set n := ‖u‖ ^ 2 with hn
  have hn0 : 0 ≤ n := sq_nonneg _
  have h2 : ‖u‖ ^ 4 = n ^ 2 := by rw [hn]; ring
  have h3 : (1 - ‖y‖ ^ 2) ^ 2 + 2 * (1 - ‖y‖ ^ 2) * (2 * p - n) + 2 * max p 0 ^ 2 - n ^ 2 ≤
      max (1 - (‖y‖ ^ 2 - 2 * p + n)) 0 ^ 2 := by
    rcases le_total p 0 with hp | hp <;>
      rcases le_total (1 - (‖y‖ ^ 2 - 2 * p + n)) 0 with h | h <;>
      simp only [max_eq_left, max_eq_right, hp, h] <;>
      nlinarith [sq_nonneg (p - n), sq_nonneg (1 - ‖y‖ ^ 2), mul_nonneg hq hn0, mul_nonneg hq hq]
  rw [h2]
  nlinarith

/-- The second differences of the profile are at most `54 min(1, |u|²)`. -/
theorem abs_profile_secondDiff_le (y u : EuclideanSpace ℝ (Fin d)) :
    |profile (y + u) + profile (y - u) - 2 * profile y| ≤ 54 * min 1 (‖u‖ ^ 2) := by
  have ha := profile_mem (y + u)
  have hb := profile_mem (y - u)
  have hc := profile_mem y
  rcases le_total 1 ‖u‖ with hu | hu
  · rw [min_eq_left (one_le_pow₀ hu)]
    exact abs_le.2 ⟨by linarith [ha.1, hb.1, hc.2], by linarith [ha.2, hb.2, hc.1]⟩
  rw [min_eq_right (pow_le_one₀ (norm_nonneg u) hu)]
  rcases le_total 2 ‖y‖ with hy | hy
  · have h1 := norm_sub_norm_le y (-u)
    rw [norm_neg, sub_neg_eq_add] at h1
    rw [profile_eq_zero (by linarith), profile_eq_zero (by linarith [norm_sub_norm_le y u]),
      profile_eq_zero (by linarith)]
    simp
  obtain ⟨h1, h1'⟩ := posPart_sq_taylor (1 - ‖y‖ ^ 2) (1 - ‖y + u‖ ^ 2)
  obtain ⟨h2, h2'⟩ := posPart_sq_taylor (1 - ‖y‖ ^ 2) (1 - ‖y - u‖ ^ 2)
  obtain ⟨hp, hp'⟩ := abs_le.1 (abs_real_inner_le_norm y u)
  have hq : max (1 - ‖y‖ ^ 2) 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (by nlinarith [norm_nonneg y]) zero_le_one⟩
  have hn := norm_nonneg u
  have hn' := sq_nonneg ‖u‖
  have h3 : ‖y‖ * ‖u‖ ≤ 2 * ‖u‖ := by gcongr
  have h4 : ‖u‖ ^ 2 ≤ ‖u‖ := pow_le_of_le_one hn hu two_ne_zero
  simp only [profile]
  rw [norm_add_sq_real] at h1 h1' ⊢
  rw [norm_sub_sq_real] at h2 h2' ⊢
  set p := inner ℝ y u
  have h5 : (1 - (‖y‖ ^ 2 + 2 * p + ‖u‖ ^ 2) - (1 - ‖y‖ ^ 2)) ^ 2 ≤ (5 * ‖u‖) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h6 : (1 - (‖y‖ ^ 2 - 2 * p + ‖u‖ ^ 2) - (1 - ‖y‖ ^ 2)) ^ 2 ≤ (5 * ‖u‖) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h7 := mul_le_mul_of_nonneg_right hq.2 (sq_nonneg ‖u‖)
  have h8 := mul_nonneg hq.1 (sq_nonneg ‖u‖)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The second differences of the profile with rescaled steps. -/
theorem abs_profile_secondDiff_smul_le (c : ℝ) (y w : EuclideanSpace ℝ (Fin d)) :
    |profile (y + c • w) + profile (y - c • w) - 2 * profile y| ≤
      54 * max 1 (c ^ 2) * min 1 (‖w‖ ^ 2) := by
  refine (abs_profile_secondDiff_le _ _).trans ?_
  rw [mul_assoc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  gcongr
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  exact min_le_min (le_max_left _ _) (by gcongr; exact le_max_right _ _)

/-- The profile is at least `1/2` on the ball of radius `1/2`. -/
theorem half_le_profile {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1 / 2) : 1 / 2 ≤ profile y := by
  have h : 3 / 4 ≤ max (1 - ‖y‖ ^ 2) 0 := le_max_of_le_left (by nlinarith [norm_nonneg y])
  exact (by norm_num : (1 : ℝ) / 2 ≤ (3 / 4) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h 2)

/-- The mass of large jumps, as a Bochner integral. -/
theorem IsJumpKernel.integrableOn_tail (hLam : 0 ≤ Lam) (hK : IsJumpKernel s lam Lam R K)
    {z : Phase d} (hz : z ∈ velocityBall d R) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (K z) (ball 0 r)ᶜ ∧ ∫ w in (ball 0 r)ᶜ, K z w ≤ Lam * r ^ (-2 * s) := by
  have h := hK.tail_le z hz r hr
  rw [show {w : EuclideanSpace ℝ (Fin d) | r ≤ ‖w‖} = (ball 0 r)ᶜ by ext; simp] at h
  have hm : AEStronglyMeasurable (K z) (volume.restrict (ball 0 r)ᶜ) :=
    (hK.measurable.comp measurable_prodMk_left).aestronglyMeasurable
  have h0 := Eventually.of_forall (f := ae (volume.restrict (ball 0 r)ᶜ)) (hK.nonneg z)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The second moment of small jumps, as a Bochner integral. -/
theorem IsJumpKernel.exists_integrableOn_sq (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {lam R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ},
      IsJumpKernel s lam Lam R K → ∀ z ∈ velocityBall d R, ∀ r, 0 < r →
      IntegrableOn (fun w ↦ ‖w‖ ^ 2 * K z w) (ball 0 r) ∧
        ∫ w in ball 0 r, ‖w‖ ^ 2 * K z w ≤ C * r ^ (2 - 2 * s) := by
  obtain ⟨C, hC, h⟩ := IsJumpKernel.lintegral_sq_mul_le hs1
  refine ⟨C * Lam + 1, by positivity, fun {d lam R K} hK z hz r hr ↦ ?_⟩
  have h := h hLam hK z hz r hr
  have hm : AEStronglyMeasurable (fun w ↦ ‖w‖ ^ 2 * K z w) (volume.restrict (ball 0 r)) :=
    ((measurable_norm.pow_const 2).mul
      (hK.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (ball 0 r)] fun w ↦ ‖w‖ ^ 2 * K z w :=
    Eventually.of_forall fun w ↦ mul_nonneg (sq_nonneg _) (hK.nonneg z w)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (by gcongr; linarith)

/-- Nondegeneracy in the direction of a vector that need not be normalised. -/
theorem IsJumpKernel.sq_mul_le_integral (hK : IsJumpKernel s lam Lam R K) {z : Phase d}
    (hz : z ∈ velocityBall d R) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ 2 * (lam * r ^ (2 - 2 * s)) ≤ ∫ w in ball 0 r, max (inner ℝ w y) 0 ^ 2 * K z w := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h := hK.nondegenerate z hz (‖y‖⁻¹ • y) (norm_smul_inv_norm hy) r hr hrR
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← integral_const_mul]
  congr 1 with w
  have h1 : inner ℝ w y = ‖y‖ * inner ℝ w (‖y‖⁻¹ • y) := by
    rw [inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hy)]
  rw [h1, ← mul_zero ‖y‖, ← mul_max_of_nonneg _ _ (norm_nonneg y), mul_zero]
  ring

/-- The jump operator of the profile at scale `M`. -/
def profileJump (K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ) (z : Phase d) (M : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * ∫ w, (profile (y + M⁻¹ • w) + profile (y - M⁻¹ • w) - 2 * profile y) * K z w

/-- The integrand of `profileJump` is integrable. -/
theorem IsJumpKernel.integrable_profileJump (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {z : Phase d} (hz : z ∈ velocityBall d R) (M : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Integrable fun w ↦
      (profile (y + M⁻¹ • w) + profile (y - M⁻¹ • w) - 2 * profile y) * K z w := by
  obtain ⟨C, -, hC⟩ := IsJumpKernel.exists_integral_min_mul_le hs hs1 hLam
  have hc := contDiff_profile (d := d) |>.continuous
  have hKm : Measurable (K z) := hK.measurable.comp measurable_prodMk_left
  refine ((hC hK z hz).1.const_mul (54 * max 1 (M⁻¹ ^ 2))).mono'
    (((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ profile (y + M⁻¹ • w) +
      profile (y - M⁻¹ • w) - 2 * profile y).measurable.mul hKm).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hK.nonneg z w), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_profile_secondDiff_smul_le _ y w) (hK.nonneg z w)

/-- The integrand of the nondegeneracy condition is integrable on balls. -/
private theorem IsJumpKernel.integrableOn_inner_sq_mul (hK : IsJumpKernel s lam Lam R K)
    {z : Phase d} {r : ℝ} (hi : IntegrableOn (fun w ↦ ‖w‖ ^ 2 * K z w) (ball 0 r))
    (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun w ↦ max (inner ℝ w y) 0 ^ 2 * K z w) (ball 0 r) := by
  refine (hi.const_mul (‖y‖ ^ 2)).mono' (((by fun_prop : Continuous fun w :
    EuclideanSpace ℝ (Fin d) ↦ max (inner ℝ w y) 0 ^ 2).measurable.mul
    (hK.measurable.comp measurable_prodMk_left)).aestronglyMeasurable) (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hK.nonneg z w)), ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) (hK.nonneg z w)
  exact max_le ((real_inner_le_norm w y).trans_eq (mul_comm _ _)) (by positivity)

/-- The lower bound for the integral of the second differences, by splitting at `|w| = ε M`. -/
private theorem IsJumpKernel.le_integral_profile (hs : 0 < s) (hs1 : s < 1) (hLam : 0 ≤ Lam)
    (hK : IsJumpKernel s lam Lam R K) {z : Phase d} (hz : z ∈ velocityBall d R) {M ε C : ℝ}
    (hM : 0 < M) (hMR : M ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : ∀ r, 0 < r →
      IntegrableOn (fun w ↦ ‖w‖ ^ 2 * K z w) (ball 0 r) ∧
        ∫ w in ball 0 r, ‖w‖ ^ 2 * K z w ≤ C * r ^ (2 - 2 * s))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) :
    2 * M⁻¹ ^ 2 * (‖y‖ ^ 2 * (lam * (ε * M) ^ (2 - 2 * s))) -
        (4 * (1 - ‖y‖ ^ 2) + ε ^ 2) * M⁻¹ ^ 2 * (C * (ε * M) ^ (2 - 2 * s)) -
        2 * (1 - ‖y‖ ^ 2) ^ 2 * (Lam * (ε * M) ^ (-2 * s)) ≤ 2 * profileJump K z M y := by
  have hr : 0 < ε * M := by positivity
  have hq : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hF := hK.integrable_profileJump hs hs1 hLam hz M y
  obtain ⟨hi, hi'⟩ := hC _ hr
  obtain ⟨ht, ht'⟩ := hK.integrableOn_tail hLam hz hr
  have hd := hK.sq_mul_le_integral hz hr ((mul_le_of_le_one_left hM.le hε1).trans hMR) y
  have hI := hK.integrableOn_inner_sq_mul hi y
  have h1 := setIntegral_mono_on (((hI.const_mul (2 * M⁻¹ ^ 2)).sub
    (hi.const_mul ((4 * (1 - ‖y‖ ^ 2) + ε ^ 2) * M⁻¹ ^ 2)))) hF.integrableOn measurableSet_ball
    fun w hw ↦ by
      have h := mul_le_mul_of_nonneg_right (le_profile_secondDiff hy (M⁻¹ • w)) (hK.nonneg z w)
      have hw' : (M⁻¹ * ‖w‖) ^ 2 ≤ ε ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [inv_mul_le_iff₀ hM, mul_comm]
        exact (mem_ball_zero_iff.1 hw).le
      have h4 := mul_le_mul_of_nonneg_right hw' (mul_nonneg (sq_nonneg (M⁻¹ * ‖w‖)) (hK.nonneg z w))
      rw [real_inner_smul_left, ← mul_zero M⁻¹, ← mul_max_of_nonneg _ _ (inv_pos.2 hM).le,
        norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le] at h
      simp only [Pi.sub_apply]
      linarith
  have h2 := setIntegral_mono_on (ht.const_mul (-(2 * (1 - ‖y‖ ^ 2) ^ 2))) hF.integrableOn
    measurableSet_ball.compl fun w _ ↦ by
      have h : profile y = (1 - ‖y‖ ^ 2) ^ 2 := by rw [profile, max_eq_left hq]
      refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg z w)
      linarith [(profile_mem (y + M⁻¹ • w)).1, (profile_mem (y - M⁻¹ • w)).1]
  simp only [Pi.sub_apply] at h1
  rw [integral_sub (hI.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul] at h1
  rw [integral_const_mul] at h2
  have h3 := integral_add_compl (s := ball 0 (ε * M)) measurableSet_ball hF
  have h5 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * M⁻¹ ^ 2)
  have h6 := mul_le_mul_of_nonneg_left hi'
    (by positivity : 0 ≤ (4 * (1 - ‖y‖ ^ 2) + ε ^ 2) * M⁻¹ ^ 2)
  have h7 := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2 * (1 - ‖y‖ ^ 2) ^ 2)
  rw [profileJump]
  linarith

/-- The choice of the constants in the lower bounds for the profile. The number `q` stands for
`1 - |y|²`. -/
private theorem exists_profile_constants {lam C : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hC : 0 < C) : ∃ ε δ C' : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C' ∧ ∀ q ∈ Icc (0 : ℝ) 1,
      -(2 * C') ≤ 2 * (1 - q) * lam - (4 * q + ε ^ 2) * C - 2 * q ^ 2 * (Lam * (ε ^ 2)⁻¹) ∧
      (q ≤ δ → lam / 4 ≤
        2 * (1 - q) * lam - (4 * q + ε ^ 2) * C - 2 * q ^ 2 * (Lam * (ε ^ 2)⁻¹)) := by
  obtain ⟨ε, hε, hε1, hεC⟩ := exists_rpow_mul_le two_pos C (by positivity : 0 < lam / 4)
  rw [Real.rpow_two] at hεC
  set L := Lam * (ε ^ 2)⁻¹
  have hL : 0 ≤ L := by positivity
  obtain ⟨δ, hδ, hδ1, hδC⟩ :=
    exists_rpow_mul_le one_pos (4 * C + 2 * L + 2 * lam) (by positivity : 0 < lam)
  rw [Real.rpow_one] at hδC
  refine ⟨ε, δ, 5 * C + 2 * L + lam, hε, hε1, hδ, hδ1, by positivity, fun q hq ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (pow_le_of_le_one hq.1 hq.2 two_ne_zero) hL
  have h2 := mul_nonneg (sub_nonneg.2 hq.2) (by positivity : 0 ≤ 4 * C + 2 * L + 2 * lam)
  refine ⟨by linarith, fun hqδ ↦ ?_⟩
  have h3 := mul_le_mul_of_nonneg_right hqδ (by positivity : 0 ≤ 4 * C + 2 * L + 2 * lam)
  linarith

/-- **Lower bounds for the jump operator of the profile**, uniformly in the scale `M`: it is at
least `-C M⁻²ˢ` in the unit ball, and at least `θ M⁻²ˢ` near the boundary of the ball. -/
theorem IsJumpKernel.exists_le_profileJump (hs : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) : ∃ C δ θ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < θ ∧
      ∀ {d : ℕ} {R : ℝ} {K : Phase d → EuclideanSpace ℝ (Fin d) → ℝ} {z : Phase d} {M : ℝ}
        {y : EuclideanSpace ℝ (Fin d)}, IsJumpKernel s lam Lam R K → z ∈ velocityBall d R →
      0 < M → M ≤ R → ‖y‖ ≤ 1 → -C ≤ M ^ (2 * s) * profileJump K z M y ∧
        (1 - ‖y‖ ^ 2 ≤ δ → θ ≤ M ^ (2 * s) * profileJump K z M y) := by
  obtain ⟨C, hC, hm⟩ := IsJumpKernel.exists_integrableOn_sq hs hs1 hLam
  obtain ⟨ε, δ, C', hε, hε1, hδ, hδ1, hC', hconst⟩ :=
    exists_profile_constants (Lam := Lam) hlam hLam hC
  have hE : 0 < ε ^ (2 - 2 * s) := by positivity
  refine ⟨ε ^ (2 - 2 * s) * C', δ, ε ^ (2 - 2 * s) * (lam / 8), by positivity, hδ, hδ1,
    by positivity, fun {d R K z M y} hK hz hM hMR hy ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (hK.le_integral_profile hs hs1 hLam hz hM hMR hε hε1 (hm hK z hz) hy)
    (Real.rpow_nonneg hM.le (2 * s))
  have e1 : M ^ (2 * s) * (M⁻¹ ^ 2 * (ε * M) ^ (2 - 2 * s)) = ε ^ (2 - 2 * s) := by
    rw [Real.mul_rpow hε.le hM.le, Real.rpow_sub hM, Real.rpow_two]
    field_simp
  have e2 : M ^ (2 * s) * (ε * M) ^ (-2 * s) = ε ^ (2 - 2 * s) * (ε ^ 2)⁻¹ := by
    rw [Real.mul_rpow hε.le hM.le, neg_mul, Real.rpow_neg hM.le, Real.rpow_neg hε.le,
      Real.rpow_sub hε, Real.rpow_two]
    field_simp
  have h' : ε ^ (2 - 2 * s) * (2 * ‖y‖ ^ 2 * lam - (4 * (1 - ‖y‖ ^ 2) + ε ^ 2) * C -
      2 * (1 - ‖y‖ ^ 2) ^ 2 * (Lam * (ε ^ 2)⁻¹)) ≤ 2 * (M ^ (2 * s) * profileJump K z M y) := by
    refine Eq.trans_le ?_ (h.trans_eq (by ring))
    linear_combination (-(2 * ‖y‖ ^ 2 * lam) + (4 * (1 - ‖y‖ ^ 2) + ε ^ 2) * C) * e1 +
      (2 * (1 - ‖y‖ ^ 2) ^ 2 * Lam) * e2
  obtain ⟨h1, h2⟩ := hconst (1 - ‖y‖ ^ 2)
    ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩
  rw [sub_sub_cancel] at h1 h2
  exact ⟨by linarith [(mul_le_mul_of_nonneg_left h1 hE.le).trans h'],
    fun hq ↦ by linarith [(mul_le_mul_of_nonneg_left (h2 hq) hE.le).trans h']⟩

end EllipticRegularity.Kinetic.Nonlocal

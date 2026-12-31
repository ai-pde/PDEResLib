import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PDEResLib.Toolkit.Calculus.Convex.Alexandrov
import PDEResLib.Toolkit.Calculus.Convex.SupConvolution
import PDEResLib.Toolkit.FunctionSpaces.Holder.SecondDifferences

/-!
# Bounds for second differences

For a function `w` let `secondDifference w h x = w(x+h) + w(x−h) − 2w(x)`. This file relates bounds
for second differences to pointwise bounds for second derivatives.

## Main results

* `HasTaylorTwoAt.tendsto_secondDifference`: the quotients of second differences converge to the
  second derivative at a point of second-order expansion.
* `le_secondDifference_of_ae_tendsto`: if the second differences of a continuous function are
  bounded below by a multiple of `|h|²`, then a lower bound for the pointwise limits of the
  quotients at almost every point is a lower bound for the second differences. The first condition
  excludes a singular part of the second derivative with the wrong sign.
* `secondDifference_supConvolution_le`: an upper bound for second differences is inherited by
  sup-convolutions.
* `norm_sub_le_of_secondDifference`: if the second differences are bounded by `K|h|²`, then the
  derivative is Lipschitz with a constant proportional to `K`.
-/

open MeasureTheory Metric Filter Topology Set

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E]

/-- The symmetric second difference `w(x+h) + w(x−h) − 2w(x)`. -/
def secondDifference (w : E → ℝ) (h x : E) : ℝ := w (x + h) + w (x - h) - 2 * w x

/-- Second differences of the negative of a function. -/
theorem secondDifference_neg (w : E → ℝ) (h x : E) :
    secondDifference (fun y ↦ -w y) h x = -secondDifference w h x := by
  simp only [secondDifference]
  ring

/-- Second differences of a difference of functions. -/
theorem secondDifference_sub (w v : E → ℝ) (h x : E) :
    secondDifference (fun y ↦ w y - v y) h x = secondDifference w h x - secondDifference v h x := by
  simp only [secondDifference]
  ring

variable [NormedSpace ℝ E]

/-- Second differences of a quadratic polynomial. -/
theorem secondDifference_quadratic (c : ℝ) (L : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) (x₀ h x : E) :
    secondDifference (fun y ↦ c + L (y - x₀) + 1 / 2 * Q (y - x₀) (y - x₀)) h x = Q h h := by
  have h1 : x + h - x₀ = (x - x₀) + h := by abel
  have h2 : x - h - x₀ = (x - x₀) - h := by abel
  simp only [secondDifference, h1, h2, map_add, map_sub, add_apply, sub_apply]
  ring

/-- At a point of second-order expansion the quotients of second differences converge to the second
derivative. -/
theorem HasTaylorTwoAt.tendsto_secondDifference {w : E → ℝ} {L : E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] ℝ} {x : E} (h : HasTaylorTwoAt w L Q x) (e : E) :
    Tendsto (fun t : ℝ ↦ secondDifference w (t • e) x / t ^ 2) (𝓝[≠] 0) (𝓝 (Q e e)) := by
  have hlim (σ : ℝ) : Tendsto (fun t : ℝ ↦ x + (σ * t) • e) (𝓝[≠] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ x + (σ * t) • e).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  have hσ (σ : ℝ) : Tendsto (fun t : ℝ ↦ (w (x + (σ * t) • e) - w x - L ((σ * t) • e) -
      1 / 2 * Q ((σ * t) • e) ((σ * t) • e)) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := (h.comp_tendsto (hlim σ)).trans_isBigO (k := fun t : ℝ ↦ t ^ 2) (by
      refine Asymptotics.IsBigO.of_bound ((|σ| * ‖e‖) ^ 2)
        (Eventually.of_forall fun t ↦ le_of_eq ?_)
      simp only [Function.comp_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_abs, abs_norm]
      ring)
    have h2 := h1.tendsto_div_nhds_zero
    simpa only [Function.comp_def, add_sub_cancel_left] using h2
  have h1 := ((hσ 1).add (hσ (-1))).add_const (Q e e)
  rw [add_zero, zero_add] at h1
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ ?_)
  simp only [secondDifference, one_mul, neg_mul, neg_smul, map_neg, map_smul, neg_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-- A continuous function on `[−1, 1]` whose second difference between the end points is less than
`κ` has an interior point at which all second differences are at most `κ t²`. -/
theorem exists_forall_second_difference_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) {κ : ℝ}
    (h : g 1 + g (-1) - 2 * g 0 < κ) :
    ∃ s ∈ Ioo (-1 : ℝ) 1, ∀ t, s + t ∈ Icc (-1 : ℝ) 1 → s - t ∈ Icc (-1 : ℝ) 1 →
      g (s + t) + g (s - t) - 2 * g s ≤ κ * t ^ 2 := by
  set β := (g 1 - g (-1)) / 2 with hβ
  set f : ℝ → ℝ := fun s ↦ g s - κ / 2 * s ^ 2 - β * s with hf
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num))
    (show ContinuousOn f (Icc (-1) 1) from (hg.sub (by fun_prop)).sub (by fun_prop))
  have h0 : f 0 ≤ f s := hmax ⟨by norm_num, by norm_num⟩
  have h1 : f 1 < f 0 := by simp only [hf, hβ]; linarith
  have h2 : f (-1) < f 0 := by simp only [hf, hβ]; linarith
  have hs1 : s ≠ 1 := by rintro rfl; linarith
  have hs2 : s ≠ -1 := by rintro rfl; linarith
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 hs2.symm, lt_of_le_of_ne hs.2 hs1⟩, fun t ht ht' ↦ ?_⟩
  have h3 : f (s + t) ≤ f s := hmax ht
  have h4 : f (s - t) ≤ f s := hmax ht'
  simp only [hf] at h3 h4
  linarith

/-- If the derivative of `f` is differentiable at `x`, then `f` has a second-order expansion at `x`.
-/
theorem hasTaylorTwoAt_of_hasFDerivAt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {Q : E →L[ℝ] E →L[ℝ] ℝ}
    {x : E} (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) (hf' : HasFDerivAt f' Q x) :
    HasTaylorTwoAt f (f' x) Q x := by
  have hsymm (a b : E) : Q a b = Q b a :=
    second_derivative_symmetric_of_eventually_of_real hf hf' a b
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and (Asymptotics.isLittleO_iff.1 hf'.isLittleO hc))
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hsub : segment ℝ x y ⊆ ball x r := (convex_ball x r).segment_subset (mem_ball_self hr) hy
  have hd : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt
      (fun y ↦ f y - f x - f' x (y - x) - 1 / 2 * Q (y - x) (y - x)) (f' z - f' x - Q (z - x))
      (segment ℝ x y) z := by
    intro z hz
    have h1 : HasFDerivAt (fun y ↦ y - x) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).sub_const x
    have h2 := (Q.hasFDerivAt.comp z h1).clm_apply h1
    have h3 := (((h z (hsub hz)).1.sub_const (f x)).sub ((f' x).hasFDerivAt.comp z h1)).sub
      (h2.const_mul (1 / 2))
    refine HasFDerivAt.hasFDerivWithinAt (h3.congr_fderiv ?_)
    ext v
    simp only [ContinuousLinearMap.comp_id, sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.flip_apply, Function.comp_apply, hsymm v (z - x)]
    ring
  have hb : ∀ z ∈ segment ℝ x y, ‖f' z - f' x - Q (z - x)‖ ≤ c * ‖y - x‖ := by
    intro z hz
    refine (h z (hsub hz)).2.trans ?_
    gcongr
    simpa using norm_sub_le_of_mem_segment hz
  have h1 := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simp only [sub_self, map_zero, mul_zero, sub_zero] at h1
  refine h1.trans_eq ?_
  rw [norm_pow, norm_norm]
  ring

/-- If the second differences of `w` in a ball are bounded by `K|h|²`, then the derivative of `w` is
Lipschitz with the constant `12K` in a smaller ball. -/
theorem norm_sub_le_of_secondDifference {w : E → ℝ} {p : E → E →L[ℝ] ℝ} {z : E} {R K : ℝ}
    (hK : 0 ≤ K) (hp : ∀ x ∈ ball z R, HasFDerivAt w (p x) x)
    (hw : ∀ x h, x + h ∈ ball z R → x - h ∈ ball z R → |secondDifference w h x| ≤ K * ‖h‖ ^ 2)
    {x y : E} (hx : x ∈ ball z (R / 8)) (hy : y ∈ ball z (R / 8)) :
    ‖p x - p y‖ ≤ 12 * K * ‖x - y‖ := by
  have hR : 0 < R / 8 := pos_of_mem_ball hx
  have hball {a b : E} (ha : a ∈ ball z (R / 8)) (hb : ‖b‖ < R / 2) : a + b ∈ ball z R := by
    rw [mem_ball, dist_eq_norm] at ha ⊢
    calc ‖a + b - z‖ = ‖(a - z) + b‖ := by congr 1; abel
      _ ≤ ‖a - z‖ + ‖b‖ := norm_add_le _ _
      _ < R := by linarith
  have hexp {a h : E} (ha : a ∈ ball z (R / 8)) (hh : ‖h‖ < R / 2) :
      |w (a + h) - w a - p a h| ≤ 2 * K * ‖h‖ ^ 2 := by
    have h1 := abs_sub_sub_le_of_second_difference (α := 1) (ρ := R / 2) (K := K) one_pos hK
      (hp a (ball_subset_ball (by linarith) ha)) (fun k hk ↦ ?_) hh
    · rw [Real.rpow_one, Real.rpow_neg_one] at h1
      refine h1.trans_eq ?_
      norm_num
      ring
    · have h2 : ‖(2 : ℝ) • k‖ < R / 2 := by
        rw [norm_smul, Real.norm_ofNat]
        linarith
      have h3 := hw (a + k) k (by convert hball ha h2 using 1; module)
        (by simpa using ball_subset_ball (by linarith) ha)
      rw [secondDifference, add_sub_cancel_right, show a + k + k = a + (2 : ℝ) • k by module] at h3
      rw [Real.rpow_one, show w (a + (2 : ℝ) • k) - 2 * w (a + k) + w a =
        w (a + (2 : ℝ) • k) + w a - 2 * w (a + k) by ring]
      exact h3.trans_eq (by ring)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set s := ‖x - y‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hs1 : s < R / 4 := by
    rw [mem_ball, dist_eq_norm] at hx hy
    have h1 := norm_sub_le (x - z) (y - z)
    rw [sub_sub_sub_cancel_right] at h1
    linarith
  -- increments of length `s`
  have hstep : ∀ k : E, ‖k‖ = s → |(p x - p y) k| ≤ 12 * K * s ^ 2 := by
    intro k hk
    have hyx : ‖y - x‖ = s := by rw [hs, norm_sub_rev]
    have hsum : ‖y - x + k‖ ≤ 2 * s := (norm_add_le _ _).trans_eq (by rw [hyx, hk]; ring)
    have h1 := hexp hy (h := k) (by linarith)
    have h2 := hexp hx (h := y - x) (by linarith)
    have h3 := hexp hx (h := y - x + k) (by linarith)
    have h4 : 2 * K * ‖y - x + k‖ ^ 2 ≤ 2 * K * (2 * s) ^ 2 := by gcongr
    rw [show x + (y - x + k) = y + k by abel, map_add] at h3
    rw [add_sub_cancel, hyx] at h2
    rw [hk] at h1
    rw [abs_le] at h1 h2 h3 ⊢
    rw [sub_apply]
    constructor <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := hstep ((s / ‖v‖) • v) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne'])
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hv0] at h1
  rw [Real.norm_eq_abs]
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hs0
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Second differences from almost everywhere second derivatives.** Let `w` be continuous on a
convex open set, with second differences bounded below by `−M|h|²`. If in the direction `e` the
quotients of second differences converge at almost every point to a number at least `c`, then the
second difference for the increment `e` is at least `c`. -/
theorem le_secondDifference_of_ae_tendsto (μ : Measure E) [μ.IsAddHaarMeasure] {w : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) (hw : ContinuousOn w U) {M c : ℝ} {e : E}
    (hM : ∀ x h, x + h ∈ U → x - h ∈ U → -(M * ‖h‖ ^ 2) ≤ secondDifference w h x)
    (hae : ∀ᵐ x ∂μ, x ∈ U → ∃ q, c ≤ q ∧
      Tendsto (fun t : ℝ ↦ secondDifference w (t • e) x / t ^ 2) (𝓝[≠] 0) (𝓝 q))
    {x : E} (h1 : x + e ∈ U) (h2 : x - e ∈ U) : c ≤ secondDifference w e x := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hlt
  have hx : x ∈ U := by
    have h3 := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h4 : (1 / 2 : ℝ) • (x + e) + (1 / 2 : ℝ) • (x - e) = x := by module
    rwa [h4] at h3
  have hseg : ∀ s ∈ Icc (-1 : ℝ) 1, x + s • e ∈ U := by
    rintro s ⟨hs1, hs2⟩
    have h3 := hconv h1 h2 (by linarith : 0 ≤ (1 + s) / 2) (by linarith : 0 ≤ (1 - s) / 2) (by ring)
    convert h3 using 1
    module
  -- translations by small vectors keep the segment inside `U`
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ∀ s ∈ Icc (-1 : ℝ) 1, closedBall (x + s • e) ρ ⊆ U := by
    have hK : IsCompact ((fun s : ℝ ↦ x + s • e) '' Icc (-1) 1) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨ρ, hρ, h3⟩ := hK.exists_cthickening_subset_open hU (by
      rintro _ ⟨s, hs, rfl⟩
      exact hseg s hs)
    exact ⟨ρ, hρ, fun s hs ↦ (closedBall_subset_cthickening (mem_image_of_mem _ hs) ρ).trans h3⟩
  -- by continuity the second difference at the translated points is still less than `κ`
  have hcont : ContinuousAt (fun y ↦ secondDifference w e (x + y)) 0 := by
    have hc {z : E} (hz : z ∈ U) (f : E → E) (hf : Continuous f) (hf0 : f 0 = z) :
        ContinuousAt (fun y ↦ w (f y)) 0 :=
      ContinuousAt.comp (g := w) (by rw [hf0]; exact hw.continuousAt (hU.mem_nhds hz))
        hf.continuousAt
    exact ((hc h1 (fun y ↦ x + y + e) (by fun_prop) (by simp)).add
      (hc h2 (fun y ↦ x + y - e) (by fun_prop) (by simp))).sub
        ((hc hx (fun y ↦ x + y) (by fun_prop) (by simp)).const_mul 2)
  obtain ⟨r', hr'0, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually_lt_const (by simpa using hκ1))
  set r := min r' ρ with hr
  have hr0 : 0 < r := lt_min hr'0 hρ
  set B := ball (0 : E) r with hB
  have hBU : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ B, x + s • e + y ∈ U := fun s hs y hy ↦
    hρU s hs (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.1 hy).le.trans (min_le_right _ _))
  -- averages over small balls
  have hK : IsCompact ((fun p : ℝ × E ↦ x + p.1 • e + p.2) '' (Icc (-1) 1 ×ˢ closedBall 0 r)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hKU : (fun p : ℝ × E ↦ x + p.1 • e + p.2) '' (Icc (-1) 1 ×ˢ closedBall 0 r) ⊆ U := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    refine hρU s hs ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 hy).trans (min_le_right _ _)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
  have hA' : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ B, ‖w (x + s • e + y)‖ ≤ A := fun s hs y hy ↦
    hA _ ⟨(s, y), ⟨hs, ball_subset_closedBall hy⟩, rfl⟩
  have hBfin : μ B ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using measure_ball_lt_top⟩
  have hmeas : ∀ s ∈ Icc (-1 : ℝ) 1,
      AEStronglyMeasurable (fun y ↦ w (x + s • e + y)) (μ.restrict B) := fun s hs ↦
    (hw.comp (by fun_prop : Continuous fun y ↦ x + s • e + y).continuousOn
      (hBU s hs)).aestronglyMeasurable measurableSet_ball
  have hint : ∀ s ∈ Icc (-1 : ℝ) 1, IntegrableOn (fun y ↦ w (x + s • e + y)) B μ := fun s hs ↦
    Integrable.of_bound (hmeas s hs) A
      (ae_restrict_of_forall_mem measurableSet_ball (hA' s hs))
  set g : ℝ → ℝ := fun s ↦ ∫ y in B, w (x + s • e + y) ∂μ with hg
  have hgc : ContinuousOn g (Icc (-1) 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ A) hmeas
      (fun s hs ↦ ae_restrict_of_forall_mem measurableSet_ball (hA' s hs)) (integrable_const A)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_)
    exact hw.comp (by fun_prop : Continuous fun s : ℝ ↦ x + s • e + y).continuousOn
      fun s hs ↦ hBU s hs y hy
  set V := μ.real B with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ hr0).ne' hBfin
  have hdiff : ∀ s t, s ∈ Icc (-1 : ℝ) 1 → s + t ∈ Icc (-1 : ℝ) 1 → s - t ∈ Icc (-1 : ℝ) 1 →
      IntegrableOn (fun y ↦ secondDifference w (t • e) (x + s • e + y)) B μ ∧
      ∫ y in B, secondDifference w (t • e) (x + s • e + y) ∂μ =
        g (s + t) + g (s - t) - 2 * g s := by
    intro s t hs hst hst'
    have h3 : (fun y ↦ secondDifference w (t • e) (x + s • e + y)) = fun y ↦
        w (x + (s + t) • e + y) + w (x + (s - t) • e + y) - 2 * w (x + s • e + y) := by
      funext y
      rw [secondDifference, show x + s • e + y + t • e = x + (s + t) • e + y by module,
        show x + s • e + y - t • e = x + (s - t) • e + y by module]
    have h4 : IntegrableOn (fun y ↦ w (x + (s + t) • e + y) + w (x + (s - t) • e + y)) B μ :=
      (hint _ hst).add (hint _ hst')
    rw [h3]
    refine ⟨h4.sub ((hint _ hs).const_mul 2), ?_⟩
    rw [integral_sub h4 ((hint _ hs).const_mul 2),
      integral_add (hint _ hst) (hint _ hst'), integral_const_mul]
  have hg1 : g 1 + g (-1) - 2 * g 0 < κ * V := by
    obtain ⟨h3, h4⟩ := hdiff 0 1 (by norm_num) (by norm_num) (by norm_num)
    rw [zero_add, zero_sub] at h4
    rw [← h4]
    have h5 : ∫ _ in B, κ ∂μ = κ * V := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h5, ← sub_pos, ← integral_sub (integrable_const κ) h3]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine (measure_ball_pos μ (0 : E) hr0).trans_le (measure_mono fun y hy ↦ ⟨?_, hy⟩)
      have h6 := hr' y (ball_subset_ball (min_le_left _ _) hy)
      simp only [Function.mem_support, one_smul, zero_smul, add_zero]
      linarith
    · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_
      have h6 := hr' y (ball_subset_ball (min_le_left _ _) hy)
      simp only [Pi.zero_apply, one_smul, zero_smul, add_zero]
      linarith
    · exact (integrable_const κ).sub h3
  obtain ⟨s, hs, hsmall⟩ := exists_forall_second_difference_le hgc hg1
  have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
  -- pass to the limit in the negative parts, which are bounded
  set G : ℝ → E → ℝ := fun t y ↦
    min (secondDifference w (t • e) (x + s • e + y) / t ^ 2 - c) 0 with hG
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ s + t ∈ Icc (-1 : ℝ) 1 ∧ s - t ∈ Icc (-1 : ℝ) 1 := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), s + t ∈ Icc (-1 : ℝ) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ s + t).continuousAt.eventually_mem
        (by simpa using Icc_mem_nhds hs.1 hs.2)
    have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), s - t ∈ Icc (-1 : ℝ) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ s - t).continuousAt.eventually_mem
        (by simpa using Icc_mem_nhds hs.1 hs.2)
    exact eventually_mem_nhdsWithin.and ((h3.and h4).filter_mono nhdsWithin_le_nhds)
  have hlim : Tendsto (fun t ↦ ∫ y in B, G t y ∂μ) (𝓝[≠] 0) (𝓝 (∫ _ in B, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |M * ‖e‖ ^ 2 + c|)
      (hnear.mono fun t ht ↦ ?_) (hnear.mono fun t ht ↦ ?_) (integrable_const _) ?_
    · have h3 := (hdiff s t hs' ht.2.1 ht.2.2).1.div_const (t ^ 2)
      exact (h3.sub (integrable_const c)).aestronglyMeasurable.inf aestronglyMeasurable_const
    · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ ?_
      have h3 := hM (x + s • e + y) (t • e)
        (by convert hBU _ ht.2.1 y hy using 1; module)
        (by convert hBU _ ht.2.2 y hy using 1; module)
      have ht2 : 0 < t ^ 2 := by have := ht.1; positivity
      have h4 : -(M * ‖e‖ ^ 2) ≤ secondDifference w (t • e) (x + s • e + y) / t ^ 2 := by
        rw [le_div_iff₀ ht2]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _), hG, neg_le]
      refine le_min ?_ (neg_nonpos.2 (abs_nonneg _))
      linarith [le_abs_self (M * ‖e‖ ^ 2 + c)]
    · have h3 : ∀ᵐ y ∂μ, x + s • e + y ∈ U → ∃ q, c ≤ q ∧ Tendsto
          (fun t : ℝ ↦ secondDifference w (t • e) (x + s • e + y) / t ^ 2) (𝓝[≠] 0) (𝓝 q) :=
        (measurePreserving_add_left μ (x + s • e)).quasiMeasurePreserving.ae hae
      filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem measurableSet_ball] with y hy hyB
      obtain ⟨q, hq, hlim⟩ := hy (hBU s hs' y hyB)
      have h4 := (hlim.sub_const c).min (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [min_eq_right (sub_nonneg.2 hq)] at h4
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∫ y in B, G t y ∂μ ≤ (κ - c) * V := by
    refine hnear.mono fun t ht ↦ ?_
    have ht2 : 0 < t ^ 2 := by have := ht.1; positivity
    obtain ⟨h3, h4⟩ := hdiff s t hs' ht.2.1 ht.2.2
    have h5 : IntegrableOn
        (fun y ↦ secondDifference w (t • e) (x + s • e + y) / t ^ 2 - c) B μ :=
      (h3.div_const _).sub (integrable_const c)
    calc ∫ y in B, G t y ∂μ
        ≤ ∫ y in B, (secondDifference w (t • e) (x + s • e + y) / t ^ 2 - c) ∂μ :=
          integral_mono (h5.inf (integrable_const 0)) h5 fun y ↦ min_le_left _ _
      _ = (g (s + t) + g (s - t) - 2 * g s) / t ^ 2 - c * V := by
          rw [integral_sub (h3.div_const _) (integrable_const c), integral_div, h4,
            setIntegral_const, smul_eq_mul, mul_comm V]
      _ ≤ κ * V - c * V := by
          gcongr
          rw [div_le_iff₀ ht2]
          exact hsmall t ht.2.1 ht.2.2
      _ = _ := by ring
  have h3 := le_of_tendsto hlim hbound
  rw [integral_zero] at h3
  nlinarith

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `w` such that `w + M|·|²/2` is convex has second differences at least `−M|h|²`. -/
theorem neg_le_secondDifference_of_semiconvex {w : H → ℝ} {M : ℝ}
    (hw : ConvexOn ℝ univ fun x ↦ w x + M / 2 * ‖x‖ ^ 2) (x h : H) :
    -(M * ‖h‖ ^ 2) ≤ secondDifference w h x := by
  have h1 := hw.2 (mem_univ (x + h)) (mem_univ (x - h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x - h) = x by module] at h1
  simp only [smul_eq_mul] at h1
  have h2 := parallelogram_law_with_norm ℝ x h
  have h3 : M * (‖x + h‖ ^ 2 + ‖x - h‖ ^ 2) = M * (2 * (‖x‖ ^ 2 + ‖h‖ ^ 2)) := by rw [h2]
  rw [secondDifference]
  linarith

/-- An upper bound for the second differences of a function on a compact convex set gives an upper
bound for the second differences of its sup-convolutions. -/
theorem secondDifference_supConvolution_le {K : Set H} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {u : H → ℝ} (hu : ContinuousOn u K) {C ε : ℝ} (hC : 0 ≤ C)
    (hCε : 2 * C ≤ ε⁻¹)
    (h : ∀ y k, y + k ∈ K → y - k ∈ K → secondDifference u k y ≤ C * ‖k‖ ^ 2) (x a : H) :
    secondDifference (supConvolution K ε u) a x ≤ 2 * C * ‖a‖ ^ 2 := by
  obtain ⟨y₁, hy₁, h1⟩ := exists_supConvolution_eq hK hne hu ε (x + a)
  obtain ⟨y₂, hy₂, h2⟩ := exists_supConvolution_eq hK hne hu ε (x - a)
  obtain ⟨y, k, rfl, rfl⟩ : ∃ y k, y₁ = y + k ∧ y₂ = y - k :=
    ⟨(1 / 2 : ℝ) • (y₁ + y₂), (1 / 2 : ℝ) • (y₁ - y₂), by module, by module⟩
  have hy : y ∈ K := by
    have h3 := hconv hy₁ hy₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rwa [show (1 / 2 : ℝ) • (y + k) + (1 / 2 : ℝ) • (y - k) = y by module] at h3
  have h3 := le_supConvolution hK hu ε x hy
  have h4 := h y k hy₁ hy₂
  have h5 := parallelogram_law_with_norm ℝ (x - y) (a - k)
  rw [show x - y + (a - k) = x + a - (y + k) by abel,
    show x - y - (a - k) = x - a - (y - k) by abel] at h5
  have h6 : ‖k‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖a - k‖ ^ 2 := by
    have h7 : ‖k‖ ≤ ‖a‖ + ‖a - k‖ := by
      have := norm_sub_le a (a - k)
      rwa [sub_sub_cancel] at this
    nlinarith [norm_nonneg k, norm_nonneg a, norm_nonneg (a - k), sq_nonneg (‖a‖ - ‖a - k‖)]
  have h7 : C * ‖k‖ ^ 2 ≤ C * (2 * ‖a‖ ^ 2 + 2 * ‖a - k‖ ^ 2) := by gcongr
  have h8 : 2 * C * ‖a - k‖ ^ 2 ≤ ε⁻¹ * ‖a - k‖ ^ 2 := by gcongr
  have h9 (b : ℝ) : b / (2 * ε) = ε⁻¹ / 2 * b := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  have h10 : ε⁻¹ / 2 * (‖x + a - (y + k)‖ ^ 2 + ‖x - a - (y - k)‖ ^ 2) =
      ε⁻¹ / 2 * (2 * (‖x - y‖ ^ 2 + ‖a - k‖ ^ 2)) := by rw [h5]
  rw [h9] at h1 h2 h3
  rw [secondDifference] at h4 ⊢
  rw [h1, h2]
  linarith

end InnerProduct

end PDEResLib

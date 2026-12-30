import PDEResLib.KineticTheory.Boltzmann.Operator.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Weighted.DyadicProfile

/-! # Fractional Hardy bound for the singular relative-velocity factor -/

open Filter LineDeriv MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3

/-- The volume of a velocity ball scales with the cube of its radius. -/
private theorem volume_ball_vel (r : ℝ) (hr : 0 < r) :
    volume (ball (0 : V) r) = ENNReal.ofReal (r ^ (3 : ℝ)) * volume (ball (0 : V) 1) := by
  have hdim : Module.finrank ℝ V = 3 := by simp [Vel, finrank_euclideanSpace]
  have h := lintegral_ball_norm_rpow (volume : Measure V) (b := 0)
    (by rw [hdim]; norm_num) hr
  simpa only [hdim, Nat.cast_ofNat, add_zero, ENNReal.rpow_zero, lintegral_const,
    Measure.restrict_apply_univ, one_mul, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    using h

/-- A single velocity point is negligible for Lebesgue measure. -/
private theorem eventually_vel_ne (x : V) : ∀ᵐ y ∂volume, y ≠ x := by
  exact ae_iff.mpr (by simpa only [ne_eq, not_not, ofPred_eq_eq_singleton] using
    (measure_singleton x : (volume : Measure V) {x} = 0))

/-- The kernel used in the proof of the local Hardy inequality. -/
private def hardyBallKernel (q R : ℝ) (f : V → ℝ) (x y : V) : ℝ≥0∞ :=
  (ball (0 : V) (R * ‖x‖)).indicator (fun y ↦ ‖x‖ₑ ^ (-3 - q) * ‖f y‖ₑ ^ 2) y

/-- The kernel of the local Hardy inequality is measurable. -/
private theorem measurable_hardyBallKernel (q R : ℝ) {f : V → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (hardyBallKernel q R f)) := by
  let k (x : V) := ‖x‖ₑ ^ (-3 - q)
  let T := hardyBallKernel q R f
  change Measurable (Function.uncurry T)
  have he : Function.uncurry T = {p : V × V | ‖p.2‖ < R * ‖p.1‖}.indicator
      (fun p : V × V ↦ k p.1 * ‖f p.2‖ₑ ^ 2) := by
    funext p
    have hp : p.2 ∈ ball (0 : V) (R * ‖p.1‖) ↔ ‖p.2‖ < R * ‖p.1‖ := by simp
    dsimp only [Function.uncurry, T, hardyBallKernel]
    change _ = _
    by_cases h : ‖p.2‖ < R * ‖p.1‖
    · have h' : p ∈ {p : V × V | ‖p.2‖ < R * ‖p.1‖} := h
      rw [indicator_of_mem (hp.mpr h), indicator_of_mem h']
    · have h' : p ∉ {p : V × V | ‖p.2‖ < R * ‖p.1‖} := h
      rw [indicator_of_notMem (fun h'' ↦ h (hp.mp h'')), indicator_of_notMem h']
  rw [he]
  change Measurable ({p : V × V | ‖p.2‖ < R * ‖p.1‖}.indicator
    (fun p : V × V ↦ k p.1 * ‖f p.2‖ₑ ^ 2))
  exact (by unfold k; fun_prop : Measurable (fun p : V × V ↦ k p.1 * ‖f p.2‖ₑ ^ 2)).indicator
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- A constant is its average over a ball of radius `R ‖x‖`. -/
private theorem hardyBall_average (q R : ℝ) (hR : 0 < R) (f : V → ℝ) {x : V} (hx : x ≠ 0) :
    let ω := volume (ball (0 : V) 1)
    let c := (ENNReal.ofReal (R ^ (3 : ℝ)) * ω)⁻¹
    let k := ‖x‖ₑ ^ (-3 - q)
    ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2 =
      c * (∫⁻ _ in ball (0 : V) (R * ‖x‖), k * ‖f x‖ₑ ^ 2) := by
  intro ω c kx
  let k (x : V) := ‖x‖ₑ ^ (-3 - q)
  have hω₀ : ω ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  change _ = c * (∫⁻ _ in ball (0 : V) (R * ‖x‖), k x * ‖f x‖ₑ ^ 2)
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxt : ‖x‖ₑ ≠ ⊤ := eNorm_ne_top
  have hxE : ‖x‖ₑ ≠ 0 := by simpa using hx
  rw [lintegral_const, Measure.restrict_apply_univ, volume_ball_vel _ (mul_pos hR hx₀),
    Real.mul_rpow hR.le hx₀.le, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← ENNReal.ofReal_rpow_of_pos hx₀, ofReal_norm]
  have he : k x * ‖x‖ₑ ^ (3 : ℝ) = ‖x‖ₑ ^ (-q) := by
    dsimp only [k]
    rw [← ENNReal.rpow_add _ _ hxE hxt]
    congr 1
    ring
  have hcan : c * (ENNReal.ofReal (R ^ (3 : ℝ)) * ω) = 1 :=
    ENNReal.inv_mul_cancel
      (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne' hω₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωt)
  rw [show c * (k x * ‖f x‖ₑ ^ 2 *
      (ENNReal.ofReal (R ^ (3 : ℝ)) * ‖x‖ₑ ^ (3 : ℝ) * ω)) =
      (c * (ENNReal.ofReal (R ^ (3 : ℝ)) * ω)) *
        ((k x * ‖x‖ₑ ^ (3 : ℝ)) * ‖f x‖ₑ ^ 2) by unfold ω; ac_rfl, hcan, he, one_mul]

/-- On the ball of radius `R ‖x‖`, the weight at `x` is bounded by the singular kernel. -/
private theorem hardyBall_scale {q R : ℝ} (hq₀ : 0 < q) (hR : 0 < R) {x y : V}
    (hy : y ∈ ball (0 : V) (R * ‖x‖)) (hne : y ≠ x) :
    ‖x‖ₑ ^ (-3 - q) ≤ ENNReal.ofReal ((R + 1) ^ (3 + q)) * ‖x - y‖ₑ ^ (-3 - q) := by
  let k (x : V) := ‖x‖ₑ ^ (-3 - q)
  let A := ENNReal.ofReal ((R + 1) ^ (3 + q))
  change k x ≤ A * _
  have hy₀ : ‖y‖ < R * ‖x‖ := by simpa using hy
  have hx₀ : 0 < ‖x‖ := by nlinarith [norm_nonneg y, norm_nonneg x]
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hle : ‖x - y‖ ≤ (R + 1) * ‖x‖ := by linarith [norm_sub_le x y]
  have h := Real.rpow_le_rpow_of_nonpos hxy hle (show -3 - q ≤ 0 by linarith)
  rw [Real.mul_rpow (by positivity) hx₀.le] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity : 0 ≤ R + 1) (3 + q))
  rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < R + 1),
    show 3 + q + (-3 - q) = 0 by ring, Real.rpow_zero, one_mul] at h'
  unfold k A
  rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx₀,
    ← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hxy,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal h'

/-- Integrating the Hardy kernel in the other order gives the weighted norm with a small constant.
-/
private theorem hardyBall_exchange {q R : ℝ} (hq₀ : 0 < q) (hR : 0 < R)
    {f : V → ℝ} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, hardyBallKernel q R f x y) ≤
      (ENNReal.ofReal (3 / q * R ^ q) * volume (ball (0 : V) 1)) *
        ∫⁻ y, ‖y‖ₑ ^ (-q) * ‖f y‖ₑ ^ 2 := by
  let ω := volume (ball (0 : V) 1)
  let D := ENNReal.ofReal (3 / q * R ^ q) * ω
  let H (x : V) := ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2
  let k (x : V) := ‖x‖ₑ ^ (-3 - q)
  let T := hardyBallKernel q R f
  have hT := measurable_hardyBallKernel q R hf
  change (∫⁻ x, ∫⁻ y, T x y) ≤ D * ∫⁻ y, H y
  rw [lintegral_lintegral_swap hT.aemeasurable, ← lintegral_const_mul _ (by unfold H; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [eventually_vel_ne (0 : V)] with y hy
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have houter : {x : V | y ∈ ball (0 : V) (R * ‖x‖)} ⊆ (ball 0 (‖y‖ / R))ᶜ := by
    intro x hx
    have hx' : ‖y‖ < R * ‖x‖ := by simpa using hx
    have hx'' : ‖y‖ / R ≤ ‖x‖ := (div_le_iff₀ hR).2 (by linarith)
    simpa using hx''
  change (∫⁻ x, (ball (0 : V) (R * ‖x‖)).indicator (fun _ ↦ k x * ‖f y‖ₑ ^ 2) y) ≤ _
  simp_rw [show ∀ x, (ball (0 : V) (R * ‖x‖)).indicator
      (fun _ ↦ k x * ‖f y‖ₑ ^ 2) y =
      {x : V | y ∈ ball (0 : V) (R * ‖x‖)}.indicator (fun x ↦ k x * ‖f y‖ₑ ^ 2) x by
    intro x
    have he : x ∈ {x : V | y ∈ ball (0 : V) (R * ‖x‖)} ↔
        y ∈ ball (0 : V) (R * ‖x‖) := Iff.rfl
    by_cases h : y ∈ ball (0 : V) (R * ‖x‖)
    · rw [indicator_of_mem h, indicator_of_mem (he.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (he.mp h'))]]
  refine (lintegral_mono fun x ↦ indicator_le_indicator_of_subset houter
    (fun _ ↦ bot_le) x).trans_eq ?_
  rw [lintegral_indicator measurableSet_ball.compl, lintegral_mul_const _ (by unfold k; fun_prop)]
  have hdim : Module.finrank ℝ V = 3 := by simp [Vel, finrank_euclideanSpace]
  unfold k
  rw [lintegral_compl_ball_norm_rpow (volume : Measure V) (b := -3 - q)
    (by rw [hdim]; push_cast; linarith) (div_pos hy₀ hR), hdim]
  simp only [Nat.cast_ofNat]
  rw [show (3 : ℝ) + (-3 - q) = -q by ring, neg_neg,
    Real.div_rpow hy₀.le hR.le, Real.rpow_neg hR.le, div_inv_eq_mul,
    show (3 : ℝ) * (‖y‖ ^ (-q) * R ^ q) / q = (3 / q * R ^ q) * ‖y‖ ^ (-q) by ring,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hy₀, ofReal_norm]
  unfold D H ω
  ac_rfl


/-- For a small constant, the returning term is at most half of the left side. -/
private theorem hardyBall_small_return {q R : ℝ} (hR : 0 < R)
    (hsmall : (6 / q) * R ^ (q - 3) ≤ 1 / 2) :
    let ω := volume (ball (0 : V) 1)
    let c := (ENNReal.ofReal (R ^ (3 : ℝ)) * ω)⁻¹
    let D := ENNReal.ofReal (3 / q * R ^ q) * ω
    2 * c * D ≤ ENNReal.ofReal (1 / 2) := by
  intro ω c D
  have hω₀ : ω ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hR' : 0 < R ^ (3 : ℝ) := Real.rpow_pos_of_pos hR _
  unfold c D
  rw [ENNReal.mul_inv (Or.inr hωt) (Or.inl ENNReal.ofReal_ne_top)]
  rw [show 2 * ((ENNReal.ofReal (R ^ (3 : ℝ)))⁻¹ * ω⁻¹) *
      (ENNReal.ofReal (3 / q * R ^ q) * ω) =
      (ω⁻¹ * ω) * (2 * (ENNReal.ofReal (3 / q * R ^ q) *
        (ENNReal.ofReal (R ^ (3 : ℝ)))⁻¹)) by ac_rfl,
    ENNReal.inv_mul_cancel hω₀ hωt, one_mul, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos hR', ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2 * (3 / q * R ^ q / R ^ (3 : ℝ)) =
      (6 / q) * (R ^ q / R ^ (3 : ℝ)) by ring, ← Real.rpow_sub hR]
  exact hsmall

/-- Pointwise form of the local Hardy inequality, before the integration in `x`. -/
private theorem hardyBall_one_point {q R : ℝ} (hq₀ : 0 < q) (hR : 0 < R) {f : V → ℝ}
    (hf : Measurable f) (x : V) (hx : x ≠ 0) :
    let c := (ENNReal.ofReal (R ^ (3 : ℝ)) * volume (ball (0 : V) 1))⁻¹
    let A := ENNReal.ofReal ((R + 1) ^ (3 + q))
    let F (x y : V) := ‖x - y‖ₑ ^ (-3 - q) * ‖f x - f y‖ₑ ^ 2
    ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2 ≤ 2 * c *
      (A * (∫⁻ y, F x y) + ∫⁻ y, hardyBallKernel q R f x y) := by
  intro c A F
  let k (x : V) := ‖x‖ₑ ^ (-3 - q)
  let T := hardyBallKernel q R f
  have hF : Measurable (Function.uncurry F) := by unfold F; fun_prop
  have hT : Measurable (Function.uncurry T) := measurable_hardyBallKernel q R hf
  have hAvg := hardyBall_average q R hR f hx
  have hDiff (x y : V) : ‖f x‖ₑ ^ 2 ≤ 2 *
      (‖f x - f y‖ₑ ^ 2 + ‖f y‖ₑ ^ 2) := by
    have hr : (f x) ^ 2 ≤ 2 * ((f x - f y) ^ 2 + (f y) ^ 2) := by
      nlinarith [sq_nonneg (f x - 2 * f y)]
    have hr' : ‖f x‖ ^ 2 ≤ 2 * (‖f x - f y‖ ^ 2 + ‖f y‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hr
    have he := ENNReal.ofReal_le_ofReal hr'
    simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using he
  have hScale {x y : V} (hy : y ∈ ball (0 : V) (R * ‖x‖)) (hne : y ≠ x) :
      k x ≤ A * ‖x - y‖ₑ ^ (-3 - q) := hardyBall_scale hq₀ hR hy hne
  rw [hAvg, ← lintegral_indicator measurableSet_ball]
  rw [mul_comm 2 c, mul_assoc]
  apply mul_le_mul_right
  have hFx : Measurable (F x) := hF.of_uncurry_left
  have hTx : Measurable (T x) := hT.of_uncurry_left
  have hm : Measurable (fun y ↦ A * F x y + T x y) :=
    (hFx.const_mul A).add hTx
  rw [← lintegral_const_mul _ hFx, ← lintegral_add_left (hFx.const_mul A),
    ← lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [eventually_vel_ne x] with y hne
  by_cases hy : y ∈ ball (0 : V) (R * ‖x‖)
  · dsimp only [T, hardyBallKernel]
    rw [indicator_of_mem hy, indicator_of_mem hy]
    refine (mul_le_mul_right (hDiff x y) (k x)).trans ?_
    dsimp only [F]
    rw [mul_left_comm (k x), mul_add]
    have h := mul_le_mul_left (hScale hy hne) (‖f x - f y‖ₑ ^ 2)
    rw [mul_assoc] at h
    exact mul_le_mul_right (add_le_add_left h _) _
  · rw [indicator_of_notMem hy]
    exact bot_le

/-- The fractional Hardy estimate for the collision weight
`|v - v_*|^{-q}`. The center-zero version suffices by translation. The
proof averages squared differences over a ball of radius proportional to
`|v|` and absorbs the integral with the two variables exchanged. -/
theorem exists_lintegral_norm_rpow_sq_le_fractional_difference {q : ℝ}
    (hq₀ : 0 < q) (hq₃ : q < 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : V → ℝ}, Measurable f →
      (∫⁻ x, ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2) ≠ ⊤ →
      (∫⁻ x, ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2) ≤ C *
        ∫⁻ x : V, ∫⁻ y : V, ‖x - y‖ₑ ^ (-3 - q) * ‖f x - f y‖ₑ ^ 2 := by
  have hLim : Tendsto (fun R : ℝ ↦ (6 / q) * R ^ (q - 3)) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (show 0 < 3 - q by linarith)
    simpa only [neg_sub, mul_zero] using ht.const_mul (6 / q)
  obtain ⟨R, hR, hsmall⟩ : ∃ R : ℝ, 0 < R ∧ (6 / q) * R ^ (q - 3) < 1 / 2 := by
    exact ((eventually_gt_atTop (0 : ℝ)).and
      (hLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let ω := volume (ball (0 : V) 1)
  have hω₀ : ω ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  let c := (ENNReal.ofReal (R ^ (3 : ℝ)) * ω)⁻¹
  have hc : c ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne' hω₀
  let A := ENNReal.ofReal ((R + 1) ^ (3 + q))
  let D := ENNReal.ofReal (3 / q * R ^ q) * ω
  refine ⟨4 * c * A, by finiteness, fun {f} hf hFin ↦ ?_⟩
  let H (x : V) := ‖x‖ₑ ^ (-q) * ‖f x‖ₑ ^ 2
  let F (x y : V) := ‖x - y‖ₑ ^ (-3 - q) * ‖f x - f y‖ₑ ^ 2
  let T := hardyBallKernel q R f
  have hF : Measurable (Function.uncurry F) := by unfold F; fun_prop
  have hT : Measurable (Function.uncurry T) := measurable_hardyBallKernel q R hf
  have hOne (x : V) (hx : x ≠ 0) : H x ≤
      2 * c * (A * (∫⁻ y, F x y) + ∫⁻ y, T x y) :=
    hardyBall_one_point hq₀ hR hf x hx
  have hSwap : (∫⁻ x, ∫⁻ y, T x y) ≤ D * ∫⁻ y, H y :=
    hardyBall_exchange hq₀ hR hf
  have hcoef : 2 * c * D ≤ ENNReal.ofReal (1 / 2) := hardyBall_small_return hR hsmall.le
  have hMain : (∫⁻ x, H x) ≤
      2 * c * (A * (∫⁻ x, ∫⁻ y, F x y) + D * ∫⁻ x, H x) := by
    have h := lintegral_mono_ae ((eventually_vel_ne (0 : V)).mono hOne)
    have hF' : Measurable (fun x ↦ ∫⁻ y, F x y) := hF.lintegral_prod_right'
    have hT' : Measurable (fun x ↦ ∫⁻ y, T x y) := hT.lintegral_prod_right'
    have hm : Measurable (fun x ↦ A * (∫⁻ y, F x y) + ∫⁻ y, T x y) :=
      (hF'.const_mul A).add hT'
    rw [lintegral_const_mul _ hm,
      lintegral_add_left (hF'.const_mul A), lintegral_const_mul _ hF'] at h
    exact h.trans (mul_le_mul_right (add_le_add_right hSwap _) _)
  rw [mul_add, ← mul_assoc (2 * c) A, ← mul_assoc (2 * c) D] at hMain
  have hb := hMain.trans (add_le_add_right (mul_le_mul_left hcoef _) _)
  change (∫⁻ x, H x) ≤ (4 * c * A) * ∫⁻ x, ∫⁻ y, F x y
  by_cases hTop : (4 * c * A) * (∫⁻ x, ∫⁻ y, F x y) = ⊤
  · rw [hTop]
    exact le_top
  have hA : (2 * c * A) * (∫⁻ x, ∫⁻ y, F x y) ≠ ⊤ :=
    ne_top_of_le_ne_top hTop (by gcongr; norm_num)
  have hHalf : ENNReal.ofReal (1 / 2) * (∫⁻ x, H x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have hb' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hHalf⟩) hb
  rw [ENNReal.toReal_add hA hHalf] at hb'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hb'
  apply (ENNReal.toReal_le_toReal hFin hTop).1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-- The translated Hardy weight is locally integrable against the square of a Schwartz field. -/
private theorem lintegral_norm_rpow_mul_schwartz_ne_top {q : ℝ}
    (hq₀ : 0 < q) (hq₃ : q < 3) (f : 𝓢(V, ℝ)) (u : V) :
    (∫⁻ x, ‖x‖ₑ ^ (-q) * ‖f (x + u)‖ₑ ^ 2) ≠ ⊤ := by
  have hdim : Module.finrank ℝ V = 3 := by simp [Vel, finrank_euclideanSpace]
  have hlocal : -(Module.finrank ℝ V : ℝ) < -q := by rw [hdim]; exact neg_lt_neg hq₃
  let B := ball (0 : V) 1
  let F (x : V) := ‖x‖ₑ ^ (-q) * ‖f (x + u)‖ₑ ^ 2
  let D := ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) ^ (2 : ℕ)
  have hB : MeasurableSet B := measurableSet_ball
  have hnear : (∫⁻ x in B, F x) ≤ (∫⁻ x in B, ‖x‖ₑ ^ (-q)) * D := by
    rw [← lintegral_mul_const _ (measurable_eNorm.pow_const _)]
    apply lintegral_mono
    intro x
    exact mul_le_mul_right
      (pow_le_pow_left (by simpa only [← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ f (x + u))) 2) _
  have hfar : (∫⁻ x in Bᶜ, F x) ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [← lintegral_add_right_eq_self (fun x : V ↦ ‖f x‖ₑ ^ 2) u]
    refine (setLIntegral_mono' hB.compl fun x hx ↦ ?_).trans
      (lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl))
    have hx₁ : 1 ≤ ‖x‖ := by simpa [B] using hx
    have h₁ : 1 ≤ ‖x‖ₑ := by
      simpa only [ENNReal.ofReal_one, ofReal_norm] using ENNReal.ofReal_le_ofReal hx₁
    exact mul_le_of_le_one_left'
      (ENNReal.rpow_le_one_of_one_le_of_neg h₁ (neg_neg_of_pos hq₀))
  have hf₂ : (∫⁻ x, ‖f x‖ₑ ^ 2) ≠ ⊤ := by
    rw [← eLpNorm_two_sq (by fun_prop)]
    exact ENNReal.pow_ne_top (f.memLp 2 two_ne_zero volume).eLpNorm_ne_top
  change (∫⁻ x, F x) ≠ ⊤
  rw [← lintegral_add_compl _ hB]
  exact ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (lintegral_ball_norm_rpow_lt_top volume hlocal).ne (by finiteness)) hnear,
      ne_top_of_le_ne_top hf₂ hfar⟩

/-- The center of the fractional Hardy estimate is arbitrary, with a
uniform constant and the unshifted inhomogeneous Sobolev norm. -/
theorem exists_lintegral_relative_rpow_schwartz_le_bessel {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hσ₃ : 2 * σ < 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (u : V),
      (∫⁻ x, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ 2) ≤ C *
        ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          PDEResLib.BesselPotentialSpace V ℂ σ 2)‖ₑ ^ 2 := by
  obtain ⟨A, hA, hH⟩ := exists_lintegral_norm_rpow_sq_le_fractional_difference
    (q := 2 * σ) (by positivity) hσ₃
  let n := Module.finrank ℝ V
  have hn : n = 3 := by simp [n, finrank_euclideanSpace]
  refine ⟨A * fracFourierConst n σ,
    ENNReal.mul_ne_top hA (fracFourierConst_ne_top n hσ₀ hσ₁), fun f u ↦ ?_⟩
  let F := f.postcompCLM Complex.ofRealCLM
  let K (x y : V) := ‖x - y‖ₑ ^ (-3 - 2 * σ) * ‖f x - f y‖ₑ ^ 2
  have hShift (x y : V) : ‖x - y‖ₑ ^ (-3 - 2 * σ) * ‖f (x + u) - f (y + u)‖ₑ ^ 2 =
      K (x + u) (y + u) := by simp only [K, add_sub_add_right_eq_sub]
  have h := hH (f := fun x ↦ f (x + u))
    (f.continuous.measurable.comp (measurable_id.add_const u))
    (lintegral_norm_rpow_mul_schwartz_ne_top (by positivity) hσ₃ f u)
  rw [← lintegral_add_right_eq_self (fun x : V ↦ ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ 2) u]
  simp only [add_sub_cancel_right]
  have hSame : (∫⁻ x : V, ∫⁻ y : V, K (x + u) (y + u)) = ∫⁻ x : V, ∫⁻ y : V, K x y := by
    calc
      _ = ∫⁻ x : V, (fun z ↦ ∫⁻ y : V, K z y) (x + u) :=
        lintegral_congr fun x ↦ lintegral_add_right_eq_self (K (x + u)) u
      _ = _ := lintegral_add_right_eq_self (fun z ↦ ∫⁻ y : V, K z y) u
  simp only [hShift, hSame] at h
  refine h.trans ?_
  have hsc : (∫⁻ x, ∫⁻ y, K x y) = fracDiffENorm volume univ 2 σ F ^ 2 := by
    have h := fracDiffENorm_rpow_eq_lintegral (μ := (volume : Measure V)) (Ω := univ)
      (p := 2) (s := σ) two_ne_zero ENNReal.ofNat_ne_top
      F.continuous.measurable.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Measure.restrict_univ] at h
    rw [h]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    have hdiff : ‖F x - F y‖ₑ = ‖f x - f y‖ₑ := by
      simp only [F, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_sub,
        ← ofReal_norm, Complex.norm_real]
    rw [hdiff, div_eq_mul_inv, ← ENNReal.rpow_neg]
    simp only [K, show Module.finrank ℝ V = 3 from hn, Nat.cast_ofNat]
    rw [show -((3 : ℝ) + σ * 2) = -3 - 2 * σ by ring, mul_comm, ENNReal.rpow_ofNat]
  rw [hsc, fracDiffENorm_two_sq_eq (F.memLp 2 two_ne_zero volume), mul_assoc]
  apply mul_le_mul_right
  rw [← SchwartzMap.toLp_of_ne_zero F two_ne_zero]
  change fracFourierConst n σ *
    homogeneousSobolevENorm σ ((F.toLp 2 volume : Lp ℂ 2 (volume : Measure V)) :
      𝓢'(V, ℂ)) ^ 2 ≤ _
  rw [Lp.toTemperedDistribution_toLp_eq, ← BesselPotentialSpace.toDistribution_ofSchwartz
    (s := σ) (p := 2)]
  apply mul_le_mul_right
  exact pow_le_pow_left
    (BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hσ₀.le le_rfl _) 2

/-- A coordinate derivative increases the Bessel order by at most one. -/
private theorem enorm_ofSchwartz_lineDeriv_le (σ : ℝ) (e : V) (f : 𝓢(V, ℝ)) :
    ‖(BesselPotentialSpace.ofSchwartz ((∂_{e} f : 𝓢(V, ℝ)).postcompCLM Complex.ofRealCLM) :
      PDEResLib.BesselPotentialSpace V ℂ σ 2)‖ₑ ≤ ENNReal.ofReal (2 * Real.pi * ‖e‖) *
      ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        PDEResLib.BesselPotentialSpace V ℂ (σ + 1) 2)‖ₑ := by
  let F := f.postcompCLM Complex.ofRealCLM
  have he : (∂_{e} f : 𝓢(V, ℝ)).postcompCLM Complex.ofRealCLM = ∂_{e} F := by
    ext x
    simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact congrFun (congrArg DFunLike.coe
      (Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv).symm e
  let u : PDEResLib.BesselPotentialSpace V ℂ (σ + 1) 2 := BesselPotentialSpace.ofSchwartz F
  have h := BesselPotentialSpace.norm_lineDerivCLM_le e u
  let D := BesselPotentialSpace.lineDerivCLM ℂ e u
  have hD : D = (BesselPotentialSpace.ofSchwartz (∂_{e} F) :
      PDEResLib.BesselPotentialSpace V ℂ ((σ + 1) - 1) 2) := by
    apply BesselPotentialSpace.toDistribution_injective
    simp only [D, u, BesselPotentialSpace.toDistribution_lineDerivCLM,
      BesselPotentialSpace.toDistribution_ofSchwartz]
    exact (TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq
      (μ := (volume : Measure V)) F e)
  have hr := ENNReal.ofReal_le_ofReal h
  change ENNReal.ofReal ‖D‖ ≤ _ at hr
  rw [hD, ofReal_norm, ENNReal.ofReal_mul (by positivity), ofReal_norm] at hr
  have heq := congrArg (fun t : ℝ ↦
    ‖(BesselPotentialSpace.ofSchwartz (∂_{e} F) : PDEResLib.BesselPotentialSpace V ℂ t 2)‖ₑ)
    (show (σ + 1) - 1 = σ by ring)
  rw [heq] at hr
  rw [he]
  exact hr

/-- The Hardy estimate for the gradient at the endpoint Sobolev order in
the singular part of Proposition 3.3. The case `σ = 0` is the ordinary
gradient bound. -/
theorem exists_lintegral_relative_rpow_fderiv_le_bessel {σ : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (u : V),
      (∫⁻ x, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖fderiv ℝ f x‖ₑ ^ (2 : ℕ)) ≤ C *
        ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          PDEResLib.BesselPotentialSpace V ℂ (σ + 1) 2)‖ₑ ^ 2 := by
  have hHardy : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : 𝓢(V, ℝ)) (u : V),
      (∫⁻ x, ‖x - u‖ₑ ^ (-(2 * σ)) * ‖f x‖ₑ ^ (2 : ℕ)) ≤ C *
        ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
          PDEResLib.BesselPotentialSpace V ℂ σ 2)‖ₑ ^ 2 := by
    rcases eq_or_lt_of_le hσ₀ with h | h
    · subst σ
      refine ⟨1, by norm_num, fun f u ↦ ?_⟩
      rw [BesselPotentialSpace.enorm_ofSchwartz_zero, eLpNorm_two_sq (by fun_prop)]
      simp only [mul_zero, neg_zero, ENNReal.rpow_zero, one_mul,
        SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, ← ofReal_norm, Complex.norm_real]
      rfl
    · exact exists_lintegral_relative_rpow_schwartz_le_bessel h hσ₁ (by linarith)
  obtain ⟨A, hA, hH⟩ := hHardy
  let b := stdOrthonormalBasis ℝ V
  let D := ENNReal.ofReal (2 * Real.pi)
  refine ⟨3 * (A * D ^ 2), by dsimp only [D]; finiteness, fun f u ↦ ?_⟩
  let F (i : Fin (Module.finrank ℝ V)) : 𝓢(V, ℝ) := ∂_{b i} f
  have hsq (x : V) : ‖fderiv ℝ f x‖ₑ ^ (2 : ℕ) = ∑ i, ‖F i x‖ₑ ^ (2 : ℕ) := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), b.norm_dual]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp only [F, SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs, sq_abs]
  simp only [hsq, Finset.mul_sum]
  have hm (i : Fin (Module.finrank ℝ V)) :
      Measurable (fun x ↦ ‖x - u‖ₑ ^ (-(2 * σ)) * ‖(F i) x‖ₑ ^ (2 : ℕ)) :=
    ((measurable_eNorm.comp (measurable_id.sub_const u)).pow_const _).mul
      ((F i).continuous.measurable.eNorm.pow_const _)
  rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
  refine (Finset.sum_le_sum fun i _ ↦ (hH (F i) u).trans (mul_le_mul_right
    (pow_le_pow_left (enorm_ofSchwartz_lineDeriv_le σ (b i) f) 2) A)).trans_eq ?_
  simp only [b.norm_eq_one, mul_one, ← show ENNReal.ofReal (2 * Real.pi) = D from rfl,
    mul_pow, ← mul_assoc A, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    show Module.finrank ℝ V = 3 by simp [finrank_euclideanSpace]]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm]

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tail bounds for nonnegative supersolutions

Caffarelli–Silvestre (CPAM 2009), proof of Theorem 10.1: a nonnegative supersolution of
`𝓜⁻ u ≤ C₀ ≤ 1` in `B_1` with `u(0) ≤ 1` is touched from below by a paraboloid `c − 16|x|²` at
some `x₁ ∈ B̄_{1/4}`, and the viscosity inequality there bounds the tail:
`(2 − σ) ∫ (u(x₁ + y) − 2)⁺ |y|^{−d−σ} dy ≤ C`, uniformly in `σ ∈ [σ₀, 2)` (`exists_tail_point`).
`lintegral_shift_le` moves such a tail integral from `x₁` to nearby points.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), §10.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `δ(c − 16|·|², x, y) = −32|y|²`. -/
theorem secondDiff_paraboloid (c : ℝ) (x y : E) :
    secondDiff (fun z ↦ c - 16 * ‖z‖ ^ 2) x y = -32 * ‖y‖ ^ 2 := by
  simp only [secondDiff]
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

/-- The bound `b(y) = 32 |y|²` on `B_1`, `2` outside, has
`(2 − σ) ∫ b |y|^{−d−σ} ≤ d |B_1| (32 + 4/σ₀)`. -/
theorem integral_tailBound_le (hd : 0 < d) {σ₀ σ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hσ2 : σ < 2) :
    Integrable (fun y : E ↦ (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y +
      (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y) ∧
    (2 - σ) * ∫ y : E, ((ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y +
      (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y) ≤
      d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀) := by
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  simp only [← indicator_mul_left, mul_assoc (32 : ℝ)]
  have h1 := MeasureTheory.IntegrableOn.integrable_indicator
    ((integrableOn_ball_kernel_sq hd hσ2 one_pos).const_mul 32) measurableSet_ball
  have h2 := MeasureTheory.IntegrableOn.integrable_indicator
    ((integrableOn_compl_ball_kernel hd hσ0 one_pos).const_mul 2) measurableSet_ball.compl
  refine ⟨h1.add h2, ?_⟩
  have k1 := integral_ball_kernel_sq hd hσ2 one_pos
  rw [Real.one_rpow, mul_one] at k1
  rw [integral_add h1 h2, integral_indicator measurableSet_ball,
    integral_indicator measurableSet_ball.compl, integral_const_mul, integral_const_mul,
    integral_compl_ball_kernel hd hσ0 one_pos, Real.one_rpow, mul_one]
  have hA : 0 ≤ (d : ℝ) * volume.real (ball (0 : E) 1) := by positivity
  have h3 : (2 - σ) * 2 * (d * volume.real (ball (0 : E) 1)) / σ ≤
      4 * (d * volume.real (ball (0 : E) 1)) / σ₀ :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hA) hσ₀ hσ
  calc _ = 32 * ((2 - σ) * ∫ y in ball (0 : E) 1, ‖y‖ ^ 2 * nlKernel d σ y) +
        (2 - σ) * 2 * (d * volume.real (ball (0 : E) 1)) / σ := by ring
    _ ≤ _ := add_le_add_right h3 _
    _ = _ := by rw [k1]; ring

/-- A nonnegative `u` with `u(0) ≤ 1`, continuous on `B̄_{1/4}`, is touched from below on `ℝᵈ` by a
paraboloid `c − 16|·|²` with `0 ≤ c ≤ 1` at some `x₁ ∈ B̄_{1/4}`. -/
theorem exists_paraboloid_touching {u : E → ℝ} (hc : ContinuousOn u (closedBall 0 (1 / 4)))
    (hu0 : ∀ x, 0 ≤ u x) (hu00 : u 0 ≤ 1) :
    ∃ (x₁ : E) (c : ℝ), ‖x₁‖ ≤ 1 / 4 ∧ 0 ≤ c ∧ c ≤ 1 ∧ c - 16 * ‖x₁‖ ^ 2 = u x₁ ∧
      ∀ z, c - 16 * ‖z‖ ^ 2 ≤ u z := by
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 4)).exists_isMinOn
    (nonempty_closedBall.2 (by norm_num)) (hc.add (by fun_prop : Continuous fun x : E ↦
      16 * ‖x‖ ^ 2).continuousOn)
  have hc1 : u x₁ + 16 * ‖x₁‖ ^ 2 ≤ 1 :=
    (hmin (mem_closedBall_self (by norm_num))).trans (by simpa using hu00)
  refine ⟨x₁, _, mem_closedBall_zero_iff.1 hx₁, add_nonneg (hu0 x₁) (by positivity), hc1,
    by ring, fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall (0 : E) (1 / 4)
  · linarith [show u x₁ + 16 * ‖x₁‖ ^ 2 ≤ u z + 16 * ‖z‖ ^ 2 from hmin hz]
  · rw [mem_closedBall_zero_iff, not_le] at hz
    nlinarith [hu0 z]

variable (d) in
/-- **Tail bound at a touching point** (CS, proof of Theorem 10.1). -/
theorem exists_tail_point (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ (C₀ : ℝ) (u : E → ℝ), C₀ ≤ 1 →
      (∀ x, 0 ≤ u x) → IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 1) u → u 0 ≤ 1 →
      ∃ x₁ : E, ‖x₁‖ ≤ 1 / 4 ∧ ENNReal.ofReal (2 - σ) *
        ∫⁻ y, ENNReal.ofReal (max (u (x₁ + y) - 2) 0 * nlKernel d σ y) ≤ ENNReal.ofReal C₁ := by
  classical
  set A : ℝ := d * volume.real (ball (0 : E) 1) * (32 + 4 / σ₀)
  have hL : 0 < Lam := hl.trans_le hlL
  refine ⟨(1 + Lam * A) / lam, by positivity, fun σ hσ hσ2 C₀ u hC₀ hu0 hu hu00 ↦ ?_⟩
  have h2σ : 0 < 2 - σ := by linarith
  obtain ⟨x₁, c, hx₁, hc0, hc1, hPx, hPu⟩ := exists_paraboloid_touching
    (hu.2.1.mono (closedBall_subset_ball (by norm_num))) hu0 hu00
  have hx₁1 : x₁ ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff]; linarith
  have hux₁ : u x₁ ≤ 1 := by linarith [sq_nonneg ‖x₁‖]
  -- `u(x₁ + y) < 2` for small `y`
  obtain ⟨η₀, hη₀, hηu⟩ := Metric.continuousAt_iff.1
    (hu.2.1.continuousAt (isOpen_ball.mem_nhds hx₁1)) 1 one_pos
  obtain ⟨η, hη, hη₀', hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ 1 / 2 :=
    ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hsmall (y : E) (hy : ‖y‖ < η) : u (x₁ + y) < 2 := by
    have := hηu (x := x₁ + y) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
    rw [Real.dist_eq, abs_lt] at this; linarith
  -- the viscosity inequality for the paraboloid on `B_η(x₁)`
  set P : E → ℝ := fun z ↦ c - 16 * ‖z‖ ^ 2
  have hPcd : ContDiff ℝ 2 P := contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hx₁N := mem_ball_self (x := x₁) hη
  have htest := (hu.2.2 x₁ hx₁1 (ball x₁ η) isOpen_ball hx₁N
    (ball_subset_ball' (by rw [dist_zero_right]; linarith)) P hPcd.contDiffOn
    (hPcd.continuous.exists_abs_le_ball x₁ η) hPx fun y _ ↦ hPu y).trans hC₀
  set V := (ball x₁ η).piecewise P u
  have hVx : V x₁ = u x₁ := (piecewise_eq_of_mem _ _ _ hx₁N).trans hPx
  have hPV (z : E) : P z ≤ V z := by
    by_cases hz : z ∈ ball x₁ η <;> simp [V, hz, hPu z, P]
  have hδ (y : E) : -32 * ‖y‖ ^ 2 ≤ secondDiff V x₁ y := by
    rw [← secondDiff_paraboloid c x₁ y, secondDiff, secondDiff, hVx, hPx]
    linarith [hPV (x₁ + y), hPV (x₁ - y)]
  have hfar (y : E) (hy : η ≤ ‖y‖) :
      secondDiff V x₁ y = u (x₁ + y) + u (x₁ - y) - 2 * u x₁ := by
    have h1 : x₁ + y ∉ ball x₁ η := by rwa [mem_ball_iff_norm, add_sub_cancel_left, not_lt]
    have h2 : x₁ - y ∉ ball x₁ η := by
      rwa [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, not_lt]
    simp only [secondDiff, hVx, V, piecewise_eq_of_notMem _ _ _ h1,
      piecewise_eq_of_notMem _ _ _ h2]
  -- the pointwise lower bound for the integrand
  set b : E → ℝ := fun y ↦ (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y +
      (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y with hb
  set F : E → ℝ := fun y ↦ pucciMinusFn lam Lam (secondDiff V x₁ y) * nlKernel d σ y
  have hlow (y : E) : max (u (x₁ + y) - 2) 0 * nlKernel d σ y ≤ lam⁻¹ * (F y + Lam * b y) := by
    have hk := nlKernel_nonneg σ y
    have hg : max (u (x₁ + y) - 2) 0 ≤ max (secondDiff V x₁ y) 0 := by
      rcases lt_or_ge ‖y‖ η with hy | hy
      · exact max_le ((by linarith [hsmall y hy] : _ ≤ (0 : ℝ)).trans (le_max_right _ _))
          (le_max_right _ _)
      · rw [hfar y hy]; exact max_le_max (by linarith [hu0 (x₁ - y)]) le_rfl
    have hβ : max (-secondDiff V x₁ y) 0 * nlKernel d σ y ≤ b y := by
      simp only [hb, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hk
      by_cases hy : y ∈ ball (0 : E) 1
      · simpa [hy] using (by linarith [hδ y] : -secondDiff V x₁ y ≤ 32 * ‖y‖ ^ 2)
      · rw [hfar y (by rw [mem_ball_zero_iff, not_lt] at hy; linarith)]
        simp only [hy, not_false_eq_true, indicator_of_notMem, mem_compl_iff, indicator_of_mem,
          zero_add]
        exact max_le (by linarith [hu0 (x₁ + y), hu0 (x₁ - y)]) zero_le_two
    rw [le_inv_mul_iff₀ hl]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hk) hl.le
    have h2 := mul_le_mul_of_nonneg_left hβ hL.le
    simp only [F, pucciMinusFn]
    linarith
  -- integration
  have hF : Integrable F := by
    refine integrable_testFn hd (hσ₀.trans_le hσ) hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
      pucciMinusFn_continuous hu.1 hη hPcd.contDiffOn (M := 17) fun y hy ↦ ?_
    have : ‖y‖ ≤ 1 := by
      rw [mem_ball_iff_norm] at hy
      linarith [norm_sub_norm_le y x₁]
    exact abs_le.2 ⟨by nlinarith [norm_nonneg y], by nlinarith [norm_nonneg y]⟩
  obtain ⟨hbi, hbA⟩ := integral_tailBound_le hd hσ₀ hσ hσ2 (d := d)
  refine ⟨x₁, hx₁, ?_⟩
  calc _ ≤ ENNReal.ofReal (2 - σ) * ∫⁻ y, ENNReal.ofReal (lam⁻¹ * (F y + Lam * b y)) := by
        exact mul_le_mul' le_rfl (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hlow y))
    _ = ENNReal.ofReal ((2 - σ) * ∫ y, lam⁻¹ * (F y + Lam * b y)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ lam⁻¹ * (F y + Lam * b y))
          ((hF.add (hbi.const_mul Lam)).const_mul lam⁻¹)
          (.of_forall fun y ↦ (mul_nonneg (le_max_right _ _) (nlKernel_nonneg σ y)).trans
            (hlow y)), ← ENNReal.ofReal_mul h2σ.le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add hF (hbi.const_mul Lam), integral_const_mul,
          div_eq_inv_mul, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [show (2 - σ) * ∫ y, F y ≤ 1 from htest, mul_le_mul_of_nonneg_left hbA hL.le]

/-- **Moving a tail integral.** If `g ≤ g₂`, `g(x + y) ≤ 0` for `|y| < ρ ≤ 1` and `|x − x₁| ≤ 1`,
then `∫ g(x + y)⁺ |y|^{−d−σ} ≤ (2/ρ)^{d+2} ∫ g₂(x₁ + y)⁺ |y|^{−d−σ}` (`0 ≤ σ ≤ 2`). -/
theorem lintegral_shift_le (hd : 0 < d) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) {g g₂ : E → ℝ}
    (hg : ∀ z, g z ≤ g₂ z) {x x₁ : E} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hxx : ‖x - x₁‖ ≤ 1)
    (hvan : ∀ y : E, ‖y‖ < ρ → g (x + y) ≤ 0) :
    ∫⁻ y, ENNReal.ofReal (g (x + y) * nlKernel d σ y) ≤
      ENNReal.ofReal ((2 / ρ) ^ (d + 2)) * ∫⁻ y, ENNReal.ofReal (g₂ (x₁ + y) * nlKernel d σ y) := by
  have hshift : ∫⁻ y, ENNReal.ofReal (g₂ (x₁ + y) * nlKernel d σ y) =
      ∫⁻ y, ENNReal.ofReal (g₂ (x + y) * nlKernel d σ (x - x₁ + y)) := by
    rw [← lintegral_add_left_eq_self _ (x - x₁)]
    congr 1; funext y; congr 3; abel
  rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hne := (measurePreserving_add_left (volume : Measure E) (x - x₁)).quasiMeasurePreserving.ae
    (ae_ne_zero hd)
  refine lintegral_mono_ae (hne.mono fun y hy ↦ ?_)
  rcases le_or_gt (g (x + y)) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (nlKernel_nonneg σ y))]
    exact bot_le
  have hyρ : ρ ≤ ‖y‖ := not_lt.1 fun h' ↦ (hvan y h').not_gt h
  have hnorm : ‖x - x₁ + y‖ ≤ 2 / ρ * ‖y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [norm_add_le (x - x₁) y, norm_nonneg (x - x₁ + y)]
  have hk : nlKernel d σ y ≤ (2 / ρ) ^ (d + 2) * nlKernel d σ (x - x₁ + y) := by
    refine (rpow_neg_le_of_le_mul (norm_pos_iff.2 hy) (hρ.trans_le hyρ) (by positivity)
      (by positivity) hnorm).trans (mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hρ]; linarith)
      (by push_cast; linarith)
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul (hg _) hk (nlKernel_nonneg σ y) (h.le.trans (hg _)))

end EllipticRegularity

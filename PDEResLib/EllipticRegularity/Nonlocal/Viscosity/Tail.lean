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
  have h1 : Integrable (fun y : E ↦ (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y *
      nlKernel d σ y) := by
    have := MeasureTheory.IntegrableOn.integrable_indicator
      ((integrableOn_ball_kernel_sq hd hσ2 one_pos).const_mul 32) measurableSet_ball
    refine this.congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E) 1 <;> simp [hy, mul_assoc]
  have h2 : Integrable (fun y : E ↦ (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y *
      nlKernel d σ y) := by
    have := MeasureTheory.IntegrableOn.integrable_indicator
      ((integrableOn_compl_ball_kernel hd hσ0 one_pos).const_mul 2) measurableSet_ball.compl
    refine this.congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (ball (0 : E) 1)ᶜ <;> simp [hy]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2]
  have e1 : ∫ y : E, (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y =
      32 * ∫ y in ball (0 : E) 1, ‖y‖ ^ 2 * nlKernel d σ y := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    congr 1; funext y; by_cases hy : y ∈ ball (0 : E) 1 <;> simp [hy, mul_assoc]
  have e2 : ∫ y : E, (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y =
      2 * ∫ y in (ball (0 : E) 1)ᶜ, nlKernel d σ y := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball.compl]
    congr 1; funext y; by_cases hy : y ∈ (ball (0 : E) 1)ᶜ <;> simp [hy]
  have k1 := integral_ball_kernel_sq hd hσ2 one_pos (d := d)
  rw [integral_compl_ball_kernel hd hσ0 one_pos] at e2
  rw [Real.one_rpow, mul_one] at k1
  rw [Real.one_rpow, mul_one] at e2
  rw [e1, e2]
  set I := ∫ y in ball (0 : E) 1, ‖y‖ ^ 2 * nlKernel d σ y
  set A := (d : ℝ) * volume.real (ball (0 : E) 1)
  have hA : 0 ≤ A := by have := volume_real_ball_pos d; positivity
  have h3 : (2 - σ) * (2 * (A / σ)) ≤ A * (4 / σ₀) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h4 : σ⁻¹ ≤ σ₀⁻¹ := inv_anti₀ hσ₀ hσ
    have h5 : (2 - σ) * 2 ≤ 4 := by linarith
    calc (2 - σ) * (2 * (A * σ⁻¹)) = ((2 - σ) * 2) * A * σ⁻¹ := by ring
      _ ≤ 4 * A * σ₀⁻¹ := by gcongr
      _ = _ := by ring
  calc (2 - σ) * (32 * I + 2 * (A / σ)) = 32 * ((2 - σ) * I) + (2 - σ) * (2 * (A / σ)) := by
        ring
    _ ≤ 32 * A + A * (4 / σ₀) := by rw [k1]; linarith
    _ = A * (32 + 4 / σ₀) := by ring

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
  have hA : 0 ≤ A := by have := volume_real_ball_pos d; positivity
  have hL : 0 < Lam := hl.trans_le hlL
  refine ⟨(1 + Lam * A) / lam, by positivity, fun σ hσ hσ2 C₀ u hC₀ hu0 hu hu00 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have h2σ : 0 < 2 - σ := by linarith
  -- minimize `u + 16|x|²` on `B̄_{1/4}`
  have hcont : ContinuousOn (fun x : E ↦ u x + 16 * ‖x‖ ^ 2) (closedBall 0 (1 / 4)) :=
    (hu.2.1.mono (closedBall_subset_ball (by norm_num))).add (by fun_prop)
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 4)).exists_isMinOn
    (nonempty_closedBall.2 (by norm_num)) hcont
  set c := u x₁ + 16 * ‖x₁‖ ^ 2 with hc_def
  have hc1 : c ≤ 1 := by
    have := hmin (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
    simp only [mem_ofPred_eq, norm_zero] at this
    linarith
  have hx₁' : ‖x₁‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 hx₁
  set P : E → ℝ := fun z ↦ c - 16 * ‖z‖ ^ 2
  have hPu : ∀ z, P z ≤ u z := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E) (1 / 4)
    · have := hmin hz; simp only [mem_ofPred_eq] at this; simp only [P]; linarith
    · rw [mem_closedBall_zero_iff, not_le] at hz
      have : 1 < 16 * ‖z‖ ^ 2 := by nlinarith
      simp only [P]; linarith [hu0 z, hu0 x₁, sq_nonneg ‖x₁‖]
  have hx₁1 : x₁ ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff]; linarith
  have hux₁ : u x₁ ≤ 1 := by linarith [sq_nonneg ‖x₁‖]
  -- `u(x₁ + y) < 2` for small `y`
  obtain ⟨η, hη, hηu⟩ := Metric.continuousAt_iff.1
    (hu.2.1.continuousAt (isOpen_ball.mem_nhds hx₁1)) 1 one_pos
  set η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hsmall : ∀ y : E, ‖y‖ < η' → u (x₁ + y) < 2 := fun y hy ↦ by
    have := hηu (x := x₁ + y) (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact hy.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at this; linarith
  set N := ball x₁ η'
  have hNsub : N ⊆ ball 0 1 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith [min_le_right η (1 / 2)])
  have hPcd : ContDiff ℝ 2 P := contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have htest := hu.2.2 x₁ hx₁1 N isOpen_ball (mem_ball_self hη') hNsub P hPcd.contDiffOn
    (hPcd.continuous.exists_abs_le_ball x₁ η') (by simp only [P, hc_def]; ring) (fun y _ ↦ hPu y)
  set V := N.piecewise P u
  have hVP : ∀ z, P z ≤ V z := fun z ↦ by
    by_cases hz : z ∈ N
    · simp only [V, piecewise_eq_of_mem _ _ _ hz]; rfl
    · simp only [V, piecewise_eq_of_notMem _ _ _ hz]; exact hPu z
  have hVx : V x₁ = P x₁ := piecewise_eq_of_mem _ _ _ (mem_ball_self hη')
  have hδ1 : ∀ y, -32 * ‖y‖ ^ 2 ≤ secondDiff V x₁ y := fun y ↦ by
    rw [← secondDiff_paraboloid c x₁ y]
    simp only [secondDiff]
    rw [hVx]; linarith [hVP (x₁ + y), hVP (x₁ - y)]
  have hfar : ∀ y : E, η' ≤ ‖y‖ → V (x₁ + y) = u (x₁ + y) ∧ V (x₁ - y) = u (x₁ - y) :=
    fun y hy ↦ by
      have h1 : x₁ + y ∉ N := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, not_lt]; exact hy
      have h2 : x₁ - y ∉ N := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, not_lt]; exact hy
      simp only [V, piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h2, and_self]
  have hVx' : V x₁ = u x₁ := by rw [hVx]; simp only [P, hc_def]; ring
  -- the pointwise lower bound for the integrand
  set g : E → ℝ := fun y ↦ max (u (x₁ + y) - 2) 0
  set b : E → ℝ := fun y ↦ (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y * nlKernel d σ y +
      (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y * nlKernel d σ y
  set F : E → ℝ := fun y ↦ pucciMinusFn lam Lam (secondDiff V x₁ y) * nlKernel d σ y
  have hlow : ∀ y, lam * (g y * nlKernel d σ y) - Lam * b y ≤ F y := fun y ↦ by
    have hk := nlKernel_nonneg σ y
    -- `δV ≥ −β` with `β = 32|y|²` on `B_1`, `2` outside
    set β : ℝ := (ball (0 : E) 1).indicator (fun y ↦ 32 * ‖y‖ ^ 2) y +
      (ball (0 : E) 1)ᶜ.indicator (fun _ ↦ (2 : ℝ)) y
    have hβ : 0 ≤ β := by
      simp only [β]; by_cases hy : y ∈ ball (0 : E) 1 <;> simp [hy]
    have hbβ : b y = β * nlKernel d σ y := by simp only [b, β]; ring
    have hδβ : -β ≤ secondDiff V x₁ y := by
      by_cases hy : y ∈ ball (0 : E) 1
      · simp only [β, indicator_of_mem hy,
          indicator_of_notMem (show y ∉ (ball (0 : E) 1)ᶜ from not_not.2 hy), add_zero]
        linarith [hδ1 y]
      · simp only [β, indicator_of_notMem hy, indicator_of_mem (show y ∈ (ball (0 : E) 1)ᶜ from hy),
          zero_add]
        have hy' : η' ≤ ‖y‖ := by
          rw [mem_ball_zero_iff, not_lt] at hy; linarith [min_le_right η (1 / 2)]
        obtain ⟨h1, h2⟩ := hfar y hy'
        simp only [secondDiff, h1, h2, hVx']
        linarith [hu0 (x₁ + y), hu0 (x₁ - y)]
    have hgδ : g y ≤ max (secondDiff V x₁ y) 0 := by
      by_cases hy : ‖y‖ < η'
      · simp only [g]; rw [max_eq_right (by linarith [hsmall y hy])]; exact le_max_right _ _
      · obtain ⟨h1, h2⟩ := hfar y (not_lt.1 hy)
        refine max_le_max ?_ le_rfl
        simp only [secondDiff, h1, h2, hVx']
        linarith [hu0 (x₁ - y)]
    have hm : lam * g y - Lam * β ≤ pucciMinusFn lam Lam (secondDiff V x₁ y) := by
      rcases le_total 0 (secondDiff V x₁ y) with h | h
      · rw [pucciMinusFn_of_nonneg h, max_eq_left h] at *
        nlinarith
      · rw [max_eq_right h] at hgδ
        have := pucciMinusFn_mono hl.le hL.le hδβ
        have e : pucciMinusFn lam Lam (-β) = -(Lam * β) := by
          simp [pucciMinusFn, max_eq_right (neg_nonpos.2 hβ), max_eq_left hβ]
        rw [e] at this
        nlinarith [le_max_right (u (x₁ + y) - 2) 0]
    calc lam * (g y * nlKernel d σ y) - Lam * b y = (lam * g y - Lam * β) * nlKernel d σ y := by
          rw [hbβ]; ring
      _ ≤ F y := mul_le_mul_of_nonneg_right hm hk
  -- integrability
  have hFint : Integrable F := by
    have hPM : ∀ y ∈ N, |P y| ≤ 17 := fun y hy ↦ by
      have : ‖y‖ ≤ 1 := by
        rw [mem_ball, dist_eq_norm] at hy
        linarith [norm_sub_norm_le y x₁, min_le_right η (1 / 2)]
      have hc0 : 0 ≤ c := add_nonneg (hu0 x₁) (by positivity)
      simp only [P]; rw [abs_le]; constructor <;> nlinarith [norm_nonneg y]
    exact integrable_testFn hd hσ0 hσ2 hL.le (abs_pucciMinusFn_le hl.le hlL)
      pucciMinusFn_continuous hu.1 hη' hPcd.contDiffOn hPM
  obtain ⟨hbint, hbA⟩ := integral_tailBound_le hd hσ₀ hσ hσ2 (d := d)
  have hgm : AEStronglyMeasurable g volume :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hu.1.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_add_left volume x₁)).sub aestronglyMeasurable_const)
  have hgk0 : ∀ y, 0 ≤ g y * nlKernel d σ y := fun y ↦
    mul_nonneg (le_max_right _ _) (nlKernel_nonneg σ y)
  have hgint : Integrable (fun y ↦ g y * nlKernel d σ y) := by
    refine ((hFint.add (hbint.const_mul Lam)).const_mul lam⁻¹).mono'
      (hgm.mul (measurable_nlKernel σ).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hgk0 y)]
    have := hlow y
    simp only [Pi.add_apply]
    rw [le_inv_mul_iff₀ hl]
    change lam * (g y * nlKernel d σ y) ≤ F y + Lam * b y
    linarith
  have hineq : (2 - σ) * ∫ y, g y * nlKernel d σ y ≤ (1 + Lam * A) / lam := by
    have h1 : lam * (∫ y, g y * nlKernel d σ y) ≤ (∫ y, F y) + Lam * ∫ y, b y := by
      have := integral_mono (hgint.const_mul lam) (hFint.add (hbint.const_mul Lam))
        fun y ↦ by have := hlow y; simp only [Pi.add_apply]; linarith
      rw [integral_const_mul, integral_add' hFint (hbint.const_mul Lam)] at this
      have e : ∫ y, (fun y ↦ Lam * b y) y = Lam * ∫ y, b y := integral_const_mul _ _
      linarith
    have h2 : (2 - σ) * ∫ y, F y ≤ 1 := htest.trans hC₀
    rw [le_div_iff₀ hl]
    have h3 : (2 - σ) * (Lam * ∫ y, b y) ≤ Lam * A := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hbA hL.le
    have h4 := mul_le_mul_of_nonneg_left h1 h2σ.le
    calc (2 - σ) * (∫ y, g y * nlKernel d σ y) * lam
        = (2 - σ) * (lam * ∫ y, g y * nlKernel d σ y) := by ring
      _ ≤ (2 - σ) * ((∫ y, F y) + Lam * ∫ y, b y) := h4
      _ = (2 - σ) * (∫ y, F y) + (2 - σ) * (Lam * ∫ y, b y) := by ring
      _ ≤ 1 + Lam * A := add_le_add h2 h3
  refine ⟨x₁, hx₁', ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgint (.of_forall hgk0),
    ← ENNReal.ofReal_mul h2σ.le]
  exact ENNReal.ofReal_le_ofReal hineq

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
  have hne : ∀ᵐ y ∂(volume : Measure E), x - x₁ + y ≠ 0 := by
    have := ae_ne_zero hd (d := d)
    have h2 := (measurePreserving_add_left (volume : Measure E) (x - x₁)).quasiMeasurePreserving
      |>.ae this
    exact h2
  refine lintegral_mono_ae (hne.mono fun y hy ↦ ?_)
  by_cases hyρ : ‖y‖ < ρ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hvan y hyρ)
      (nlKernel_nonneg σ y))]
    exact bot_le
  rw [not_lt] at hyρ
  have hy0 : 0 < ‖y‖ := hρ.trans_le hyρ
  have hy'0 : 0 < ‖x - x₁ + y‖ := norm_pos_iff.2 hy
  set c : ℝ := 2 / ρ
  have hc1 : 1 ≤ c := by rw [le_div_iff₀ hρ]; linarith
  have hnorm : ‖x - x₁ + y‖ ≤ c * ‖y‖ := by
    have h1 : ‖x - x₁ + y‖ ≤ 1 + ‖y‖ := (norm_add_le _ _).trans (by linarith)
    have h2 : 1 ≤ ‖y‖ / ρ := by rw [le_div_iff₀ hρ]; linarith
    have h3 : ‖y‖ ≤ ‖y‖ / ρ := by rw [le_div_iff₀ hρ]; nlinarith
    calc ‖x - x₁ + y‖ ≤ 1 + ‖y‖ := h1
      _ ≤ ‖y‖ / ρ + ‖y‖ / ρ := by linarith
      _ = c * ‖y‖ := by simp only [c]; ring
  have hk : nlKernel d σ y ≤ c ^ (d + 2) * nlKernel d σ (x - x₁ + y) := by
    set q : ℝ := (d : ℝ) + σ
    have hq : 0 ≤ q := by positivity
    have h1 : (c * ‖y‖) ^ (-q) ≤ ‖x - x₁ + y‖ ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hy'0 hnorm (by linarith)
    rw [Real.mul_rpow (by linarith) hy0.le] at h1
    have h2 : c ^ q ≤ c ^ (d + 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by push_cast; simp only [q]; linarith)
    have h3 : c ^ q * c ^ (-q) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    calc nlKernel d σ y = c ^ q * (c ^ (-q) * ‖y‖ ^ (-q)) := by
          rw [← mul_assoc, h3, one_mul]; rfl
      _ ≤ c ^ q * ‖x - x₁ + y‖ ^ (-q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ c ^ (d + 2) * ‖x - x₁ + y‖ ^ (-q) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := rfl
  rcases le_total (g (x + y)) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (nlKernel_nonneg σ y))]
    exact bot_le
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc g (x + y) * nlKernel d σ y ≤ g₂ (x + y) * (c ^ (d + 2) * nlKernel d σ (x - x₁ + y)) :=
        mul_le_mul (hg _) hk (nlKernel_nonneg σ y) (h.trans (hg _))
    _ = _ := by ring

end EllipticRegularity

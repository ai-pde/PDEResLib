import PDEResLib.EllipticRegularity.Nonlocal.Boundary.BallConditions
import PDEResLib.EllipticRegularity.Nonlocal.Boundary.QuotientStep

/-!
# Decay of the oscillation of `u/δ^s` at the boundary
 Let `δ = dist(·, Ωᶜ)` for an open set `Ω` with interior and exterior balls of radius `r`, and let
`L u = f` in `Ω`, `|u| ≤ A δ^s`. At every boundary point the quotient `u/δ^s` has oscillation at
most `C 4^{−γ n}` in the balls of radius `R₀ 4^{−n}`. The proof iterates
`exists_quotient_improvement` on dilated domains; the effect of the values far away is controlled by
the bounds of the previous steps.

## Main results

* `exists_quotient_one_sided`: one step of the iteration, on one side.
* `eventually_tail_le`: the far part is small for small exponents `γ`.
* `isBoundaryChart_infDist`: the dilated distance functions are in normalized position.
* `exists_quotient_decay`: the decay of the oscillation.
-/

open MeasureTheory Metric Set Filter Topology PDEResLib

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ s β ε lam Lam : ℝ} {k f u : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-! ### Multiples of solutions -/

/-- Positive multiples of subsolutions of linear equations. -/
theorem IsNonlocalUpperSub.const_mul_linear
    (h : IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k) f Ω u) {a : ℝ} (ha : 0 < a) :
    IsNonlocalUpperSub σ (linearNonlocal fun _ ↦ k) (fun x ↦ a * f x) Ω fun x ↦ a * u x := by
  classical
  refine ⟨h.1.const_mul a, fun x hx c hc ↦ ?_, fun x hx N hN hxN hNΩ φ hφ ⟨M, hM⟩ hφx hle ↦ ?_⟩
  · have h1 : u x < a⁻¹ * c := by rwa [lt_inv_mul_iff₀ ha]
    exact (h.2.1 x hx _ h1).mono fun y hy ↦ (lt_inv_mul_iff₀ ha).1 hy
  · have h1 := h.2.2 x hx N hN hxN hNΩ (fun y ↦ a⁻¹ * φ y) (contDiffOn_const.mul hφ)
      ⟨a⁻¹ * M, fun y hy ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 ha)]
        exact mul_le_mul_of_nonneg_left (hM y hy) (inv_pos.2 ha).le⟩
      (by rw [hφx, inv_mul_cancel_left₀ ha.ne']) fun y hy ↦ by
        rw [le_inv_mul_iff₀ ha]
        exact hle y hy
    have e : N.piecewise φ (fun x ↦ a * u x) =
        fun y ↦ a * N.piecewise (fun y ↦ a⁻¹ * φ y) u y := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy, mul_inv_cancel_left₀ ha.ne']
    have e2 : linearNonlocal (fun _ ↦ k) (N.piecewise φ fun x ↦ a * u x) x =
        a * linearNonlocal (fun _ ↦ k) (N.piecewise (fun y ↦ a⁻¹ * φ y) u) x := by
      rw [e]
      simp only [linearNonlocal, secondDiff_const_mul, mul_assoc, integral_const_mul]
    rw [e2]
    exact mul_le_mul_of_nonneg_left h1 ha.le

/-- The negative of a solution of a linear equation. -/
theorem IsNonlocalViscSol.neg_linear (h : IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) f Ω u) :
    IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) (fun x ↦ -f x) Ω fun x ↦ -u x := by
  obtain ⟨h1, h2⟩ := isNonlocalViscSol_iff.1 h
  have h3 := h1.neg
  have h4 := h2.neg
  rw [linearNonlocal_reflect] at h3 h4
  exact isNonlocalViscSol_iff.2 ⟨h4, h3⟩

/-- Positive multiples of solutions of linear equations. -/
theorem IsNonlocalViscSol.const_mul_linear
    (h : IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) f Ω u) {a : ℝ} (ha : 0 < a) :
    IsNonlocalViscSol σ (linearNonlocal fun _ ↦ k) (fun x ↦ a * f x) Ω fun x ↦ a * u x := by
  have h1 := (isNonlocalViscSol_iff.1 h).1.const_mul_linear ha
  have h2 := (isNonlocalViscSol_iff.1 h.neg_linear).1.const_mul_linear ha
  have h3 := h2.neg
  rw [linearNonlocal_reflect] at h3
  simp only [mul_neg, neg_neg] at h3
  exact isNonlocalViscSol_iff.2 ⟨h1, h3⟩

/-! ### The far part -/

/-- The bound of the far part: `2 ((16 |y|)^γ − 1) (4 |y|)^s` for `|y| ≥ 1/4`. -/
def quotientTail (s γ : ℝ) (y : E) : ℝ :=
  (ball (0 : E) (1 / 4))ᶜ.indicator (fun y ↦ 2 * ((16 * ‖y‖) ^ γ - 1) * (4 * ‖y‖) ^ s) y

/-- The bound of the far part is measurable. -/
theorem measurable_quotientTail (s γ : ℝ) : Measurable (quotientTail (d := d) s γ) :=
  Measurable.indicator (by fun_prop) measurableSet_ball.compl

/-- The bound of the far part, uniformly for `0 ≤ γ ≤ s/2`. -/
theorem quotientTail_bounds (hs : 0 < s) (hs1 : s < 1) {γ : ℝ} (hγ : 0 ≤ γ) (hγs : γ ≤ s / 2)
    (y : E) : 0 ≤ quotientTail s γ y ∧
      quotientTail s γ y ≤ 2048 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (3 / 2 * s)) := by
  rw [quotientTail]
  by_cases hy : y ∈ ball (0 : E) (1 / 4)
  · rw [indicator_of_notMem (by simpa using hy)]
    exact ⟨le_rfl, by positivity⟩
  rw [indicator_of_mem (by exact hy)]
  rw [mem_ball_zero_iff, not_lt] at hy
  have hy0 : 0 < ‖y‖ := by linarith
  have h1 : 1 ≤ (16 * ‖y‖) ^ γ := Real.one_le_rpow (by linarith) hγ
  have h4 : 0 ≤ (4 * ‖y‖) ^ s := by positivity
  refine ⟨mul_nonneg (by linarith) h4, ?_⟩
  have h2 : (16 * ‖y‖) ^ γ ≤ 16 * ‖y‖ ^ (s / 2) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hγs).trans ?_
    rw [Real.mul_rpow (by norm_num) hy0.le]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
      (by linarith : s / 2 ≤ 1)
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : (4 * ‖y‖) ^ s ≤ 4 * ‖y‖ ^ s := by
    rw [Real.mul_rpow (by norm_num) hy0.le]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs1.le
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h5 : 2 * ((16 * ‖y‖) ^ γ - 1) * (4 * ‖y‖) ^ s ≤ 128 * ‖y‖ ^ (3 / 2 * s) := by
    calc _ ≤ 2 * (16 * ‖y‖ ^ (s / 2)) * (4 * ‖y‖ ^ s) :=
          mul_le_mul (by linarith) h3 h4 (by positivity)
      _ = 128 * (‖y‖ ^ (s / 2) * ‖y‖ ^ s) := by ring
      _ = _ := by rw [← Real.rpow_add hy0]; ring_nf
  have h6 : ‖y‖ ^ (3 / 2 * s) ≤ 16 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (3 / 2 * s)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ (by linarith [(by positivity : 0 ≤ ‖y‖ ^ (3 / 2 * s))])
    rcases le_total ‖y‖ 1 with h | h
    · rw [Real.rpow_two]
      exact (Real.rpow_le_one hy0.le h (by positivity)).trans (by nlinarith)
    · have a1 := Real.rpow_le_rpow_of_exponent_le h (by linarith : 3 / 2 * s ≤ 2)
      linarith [(by positivity : 0 ≤ ‖y‖ ^ (2 : ℝ))]
  linarith

/-- **The far part is small for small exponents**: if `w ≥ 0` vanishes in `B_1` and `w(z) ≤ 2 ((4
|z|)^γ − 1) |z|^s` for `|z| ≥ 1`, then `L w ≤ η` in `B_{3/4}`, for all small `γ > 0`. -/
theorem eventually_tail_le (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam) (hlL : lam ≤ Lam)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ (k w : E → ℝ), IsStableKernel (2 * s) lam Lam k → Continuous w →
      (∀ z, 0 ≤ w z) → (∀ z, ‖z‖ < 1 → w z = 0) →
      (∀ z, 1 ≤ ‖z‖ → w z ≤ 2 * ((4 * ‖z‖) ^ γ - 1) * ‖z‖ ^ s) →
      ∀ x, ‖x‖ < 3 / 4 → (Integrable fun y ↦ secondDiff w x y * k y) ∧
        linearNonlocal (fun _ ↦ k) w x ≤ η := by
  have hL0 : 0 < Lam := hl.trans_le hlL
  have h2s : 0 < 2 - 2 * s := by linarith
  have iM := (integrable_min_rpow_mul_nlKernel (d := d) (σ := 2 * s) (p := 2) (q := 3 / 2 * s) hd
    (by linarith) (by linarith)).const_mul 2048
  have hsmall : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < s / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  have hbd : ∀ γ : ℝ, 0 ≤ γ → γ ≤ s / 2 → ∀ y : E, ‖quotientTail s γ y * nlKernel d (2 * s) y‖ ≤
      2048 * (min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (3 / 2 * s)) * nlKernel d (2 * s) y) := fun γ h0 h1 y ↦ by
    obtain ⟨a1, a2⟩ := quotientTail_bounds hs hs1 h0 h1 y
    rw [Real.norm_of_nonneg (mul_nonneg a1 (nlKernel_nonneg _ y)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right a2 (nlKernel_nonneg _ y)
  have hlim : Tendsto (fun γ : ℝ ↦ ∫ y : E, quotientTail s γ y * nlKernel d (2 * s) y) (𝓝[>] 0)
      (𝓝 (∫ _ : E, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun γ ↦
      ((measurable_quotientTail s γ).mul (measurable_nlKernel _)).aestronglyMeasurable) ?_ iM
      (ae_of_all _ fun y ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin, hsmall] with γ h0 h1
      exact ae_of_all _ (hbd γ (le_of_lt h0) h1.le)
    · by_cases hy : y ∈ ball (0 : E) (1 / 4)
      · have : ∀ γ : ℝ, quotientTail s γ y * nlKernel d (2 * s) y = 0 := fun γ ↦ by
          rw [quotientTail, indicator_of_notMem (by simpa using hy), zero_mul]
        simp only [this]
        exact tendsto_const_nhds
      · have hy' : 1 / 4 ≤ ‖y‖ := by rwa [mem_ball_zero_iff, not_lt] at hy
        have e : ∀ γ : ℝ, quotientTail s γ y * nlKernel d (2 * s) y =
            2 * ((16 * ‖y‖) ^ γ - 1) * (4 * ‖y‖) ^ s * nlKernel d (2 * s) y := fun γ ↦ by
          rw [quotientTail, indicator_of_mem (by exact hy)]
        simp only [e]
        have hc : Continuous fun γ : ℝ ↦
            2 * ((16 * ‖y‖) ^ γ - 1) * (4 * ‖y‖) ^ s * nlKernel d (2 * s) y := by
          have : Continuous fun γ : ℝ ↦ (16 * ‖y‖) ^ γ :=
            Real.continuous_const_rpow (by positivity)
          fun_prop
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h0
  rw [integral_zero] at hlim
  have hη' : 0 < η / (2 * ((2 - 2 * s) * Lam)) := by positivity
  filter_upwards [self_mem_nhdsWithin, hsmall, hlim.eventually (gt_mem_nhds hη')]
    with γ h0 h1 h2 k w hk hwc hw0 hw1 hwγ x hx
  have hγ0 : 0 < γ := h0
  have hpt : ∀ z y : E, ‖z‖ ≤ 3 / 4 + ‖y‖ → w z ≤ quotientTail s γ y := fun z y hz ↦ by
    rcases lt_or_ge ‖z‖ 1 with h | h
    · rw [hw1 z h]
      exact (quotientTail_bounds hs hs1 hγ0.le h1.le y).1
    · have hy : 1 / 4 ≤ ‖y‖ := by linarith
      rw [quotientTail, indicator_of_mem (by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        exact hy)]
      have a1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ0.le
      have a2 : (4 * ‖z‖) ^ γ ≤ (16 * ‖y‖) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hγ0.le
      have a3 : ‖z‖ ^ s ≤ (4 * ‖y‖) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
      exact (hwγ z h).trans (mul_le_mul (by linarith) a3 (by positivity) (by linarith))
  have hsd : ∀ y, 0 ≤ secondDiff w x y ∧ secondDiff w x y ≤ 2 * quotientTail s γ y := fun y ↦ by
    rw [secondDiff, hw1 x (by linarith), mul_zero, sub_zero]
    have b1 := hpt (x + y) y ((norm_add_le x y).trans (by linarith))
    have b2 := hpt (x - y) y ((norm_sub_le x y).trans (by linarith))
    exact ⟨add_nonneg (hw0 _) (hw0 _), by linarith⟩
  have iT : Integrable fun y : E ↦ quotientTail s γ y * nlKernel d (2 * s) y :=
    iM.mono' ((measurable_quotientTail s γ).mul (measurable_nlKernel _)).aestronglyMeasurable
      (ae_of_all _ (hbd γ hγ0.le h1.le))
  have iT' := iT.const_mul (2 * ((2 - 2 * s) * Lam))
  have hle : ∀ y, 0 ≤ secondDiff w x y * k y ∧ secondDiff w x y * k y ≤
      2 * ((2 - 2 * s) * Lam) * (quotientTail s γ y * nlKernel d (2 * s) y) := fun y ↦ by
    have hk0 := hk.nonneg (by linarith) hl.le y
    refine ⟨mul_nonneg (hsd y).1 hk0, ?_⟩
    have := mul_le_mul (hsd y).2 (hk.upper y) hk0 (by linarith [(hsd y).1, (hsd y).2])
    linarith
  have iw : Integrable fun y ↦ secondDiff w x y * k y :=
    iT'.mono' ((aestronglyMeasurable_secondDiff hwc.aestronglyMeasurable x).mul
      hk.measurable.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hle y).1]
        exact (hle y).2)
  refine ⟨iw, (integral_mono iw iT' fun y ↦ (hle y).2).trans ?_⟩
  rw [integral_const_mul]
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

/-! ### Dilated distance functions -/

/-- **The dilated distance functions are in normalized position** at every boundary point, for all
radii `R ≤ r/2`. -/
theorem isBoundaryChart_infDist {r : ℝ} (hr : 0 < r) (hΩ : IsOpen Ω)
    (hint : HasUniformInteriorBalls r Ω) (hext : HasUniformExteriorBalls r Ω) {b : E}
    (hb : b ∈ frontier Ω) :
    ∃ x₁ : E, ∀ R : ℝ, 0 < R → R ≤ r / 2 →
      IsBoundaryChart (fun z ↦ R⁻¹ * infDist (b + R • z) Ωᶜ) x₁ := by
  obtain ⟨e, he, h⟩ := exists_le_infDist_smul hr hint hΩ hb
  have hbΩ : b ∈ Ωᶜ := by
    rw [hΩ.frontier_eq] at hb
    exact hb.2
  refine ⟨(1 / 2 : ℝ) • e, fun R hR hRr ↦ ?_⟩
  have hLip : LipschitzWith 1 fun z ↦ R⁻¹ * infDist (b + R • z) Ωᶜ := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_iff₀ hR, ← Real.dist_eq]
    refine ((lipschitz_infDist_pt Ωᶜ).dist_le_mul _ _).trans_eq ?_
    rw [NNReal.coe_one, one_mul, dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le]
  refine ⟨fun z ↦ mul_nonneg (inv_pos.2 hR).le infDist_nonneg, hLip, ?_, fun x hx hx1 ↦ ?_, ?_, ?_⟩
  · rw [smul_zero, add_zero, infDist_zero_of_mem hbΩ, mul_zero]
  · have h1 : 0 < infDist (b + R • x) Ωᶜ := (pos_iff_pos_of_mul_pos hx).1 (inv_pos.2 hR)
    have h2 : infDist (b + R • x) Ωᶜ ≤ R := by
      refine (infDist_le_dist_of_mem hbΩ).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hx1.le
    obtain ⟨a, ha, h3⟩ := isHalfSpaceLike_infDist hr hΩ hint hext h1 (h2.trans hRr)
    refine ⟨a, ha, fun y ↦ ?_⟩
    have h4 := h3 (R • y)
    simp only at h4 ⊢
    have e1 : R⁻¹ * infDist (b + R • (x + y)) Ωᶜ -
        max (R⁻¹ * infDist (b + R • x) Ωᶜ + inner ℝ a y) 0 =
          R⁻¹ * (infDist (b + R • x + R • y) Ωᶜ -
            max (infDist (b + R • x) Ωᶜ + inner ℝ a (R • y)) 0) := by
      rw [mul_sub, mul_max_of_nonneg _ _ (inv_pos.2 hR).le, mul_zero, mul_add, inner_smul_right,
        inv_mul_cancel_left₀ hR.ne', smul_add, add_assoc]
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
    refine h4.trans ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow, one_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [one_div, inv_mul_le_iff₀ hr]
    nlinarith
  · rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
  · have h1 := h (R * (1 / 2)) (by positivity) (by linarith)
    rw [smul_smul, le_inv_mul_iff₀ hR]
    exact h1

/-! ### The iteration -/

/-- The powers in the iteration are comparable: `R₀ 4^{−n}` to the power `s − ε`, divided by
`4^{−γ n}`, is at most `R₀^{s−ε}`, for `γ ≤ s − ε`. -/
private theorem scale_rpow_le {R₀ τ γ : ℝ} (hR₀ : 0 < R₀) (hγτ : γ ≤ τ) (n : ℕ) :
    (R₀ * (1 / 4) ^ n) ^ τ ≤ R₀ ^ τ * ((1 / 4 : ℝ) ^ n) ^ γ := by
  rw [Real.mul_rpow hR₀.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hγτ) (by positivity)

/-- **The growth of the negative part** from the history of the iteration, with
`p = 4^{−n}`: outside the ball of radius `R = R₀ 4^{−n}`, lower bounds `m i δ^s ≤ u` on the balls of
radius `R₀ 4^{−i}` with `m n − m i ≤ 2 D (4^{−γ i} − 4^{−γ n})` give a slowly growing bound. -/
private theorem quotient_growth {D γ R₀ : ℝ} {δ v : E → ℝ} {b : E} {m : ℕ → ℝ} {n : ℕ}
    (hD : 0 < D) (hγ : 0 < γ) (hR₀ : 0 < R₀) (hs : 0 < s) (hδ : ∀ z, 0 ≤ δ z)
    (hδb : ∀ z, δ (b + z) ≤ ‖z‖) (h0 : ∀ z, m 0 * δ z ^ s ≤ v z)
    (hm : ∀ i ≤ n, ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * δ z ^ s ≤ v z)
    (hmn : ∀ i ≤ n, m n - m i ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - ((1 / 4 : ℝ) ^ n) ^ γ)) (z : E)
    (hz : 1 ≤ ‖z‖) :
    m n * δ (b + (R₀ * (1 / 4) ^ n) • z) ^ s - v (b + (R₀ * (1 / 4) ^ n) • z) ≤
      D * ((1 / 4 : ℝ) ^ n) ^ γ * (R₀ * (1 / 4) ^ n) ^ s *
        (2 * ((4 * ‖z‖) ^ γ - 1) * ‖z‖ ^ s) := by
  set R := R₀ * (1 / 4) ^ n with hR
  have hR0 : 0 < R := by positivity
  have hz0 : 0 < ‖z‖ := by linarith
  -- a level at which the point is controlled
  obtain ⟨i, hin, hi, hiz⟩ : ∃ i ≤ n, m i * δ (b + R • z) ^ s ≤ v (b + R • z) ∧
      (4 : ℝ) ^ (n - i) ≤ 4 * ‖z‖ := by
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 4)
    rcases le_or_gt (j + 1) n with h | h
    · refine ⟨n - (j + 1), Nat.sub_le _ _, hm _ (Nat.sub_le _ _) _ ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR0.le, hR]
        have e : ((1 : ℝ) / 4) ^ (n - (j + 1)) = (1 / 4) ^ n * 4 ^ (j + 1) := by
          have h1 : ((1 : ℝ) / 4) ^ n = (1 / 4) ^ (n - (j + 1)) * (1 / 4) ^ (j + 1) := by
            rw [← pow_add, Nat.sub_add_cancel h]
          rw [h1, mul_assoc, ← mul_pow]
          norm_num
        rw [e, mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hj2 (by positivity)) hR₀
      · rw [Nat.sub_sub_self h, pow_succ]
        linarith
    · refine ⟨0, Nat.zero_le _, h0 _, ?_⟩
      rw [Nat.sub_zero]
      exact (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 h)).trans (by linarith)
  set P := ((1 / 4 : ℝ) ^ n) ^ γ with hP
  have hP0 : 0 < P := by positivity
  have hpi : ((1 / 4 : ℝ) ^ i) ^ γ ≤ P * (4 * ‖z‖) ^ γ := by
    have e : ((1 : ℝ) / 4) ^ i = (1 / 4) ^ n * 4 ^ (n - i) := by
      have h1 : ((1 : ℝ) / 4) ^ n = (1 / 4) ^ i * (1 / 4) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hin]
      rw [h1, mul_assoc, ← mul_pow]
      norm_num
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hiz hγ.le) hP0.le
  have hδz : δ (b + R • z) ^ s ≤ R ^ s * ‖z‖ ^ s := by
    rw [← Real.mul_rpow hR0.le (norm_nonneg z)]
    refine Real.rpow_le_rpow (hδ _) ((hδb _).trans_eq ?_) hs.le
    rw [norm_smul, Real.norm_of_nonneg hR0.le]
  have hδ0 : 0 ≤ δ (b + R • z) ^ s := Real.rpow_nonneg (hδ _) s
  have h1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ.le
  have h2 : m n - m i ≤ 2 * D * (P * ((4 * ‖z‖) ^ γ - 1)) :=
    (hmn i hin).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc _ ≤ (m n - m i) * δ (b + R • z) ^ s := by linarith
    _ ≤ 2 * D * (P * ((4 * ‖z‖) ^ γ - 1)) * δ (b + R • z) ^ s :=
        mul_le_mul_of_nonneg_right h2 hδ0
    _ ≤ 2 * D * (P * ((4 * ‖z‖) ^ γ - 1)) * (R ^ s * ‖z‖ ^ s) :=
        mul_le_mul_of_nonneg_left hδz (mul_nonneg (by positivity)
          (mul_nonneg hP0.le (by linarith)))
    _ = _ := by ring

/-- A radius `R ≤ min(r/2, 1)` with `C R^τ ≤ η`. -/
private theorem exists_radius_mul_rpow_le (C : ℝ) {τ r η : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ R ≤ r / 2 ∧ R ≤ 1 ∧ C * R ^ τ ≤ η := by
  have h1 : Tendsto (fun R : ℝ ↦ C * R ^ τ) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun R : ℝ ↦ C * R ^ τ) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hτ.le))
    have h3 := h2.tendsto
    rw [Real.zero_rpow hτ.ne', mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨R, ⟨h2, h3⟩, h4⟩ := (((h1.eventually (gt_mem_nhds hη)).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (lt_min (by positivity : 0 < r / 2) one_pos)))).and self_mem_nhdsWithin).exists
  have h3' : R < min (r / 2) 1 := h3
  exact ⟨R, h4, h3'.le.trans (min_le_left _ _), h3'.le.trans (min_le_right _ _), h2.le⟩

/-- A bound `|L δ^s| ≤ C δ^{−ε}` at `b + R x` gives the bound `C R^{s−ε} δ_R^{−ε}` at `x` for the
rescaled function `δ_R(x) = R⁻¹ δ(b + R x)`. -/
private theorem abs_linearNonlocal_rescaled_le {k δ : E → ℝ} {b x : E} {R C : ℝ}
    (hk : IsStableKernel (2 * s) lam Lam k) (hδ : ∀ z, 0 ≤ δ z) (hR : 0 < R)
    (hx : 0 < δ (b + R • x))
    (h : |linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ s) (b + R • x)| ≤
      C * δ (b + R • x) ^ (-ε)) :
    |linearNonlocal (fun _ ↦ k) (fun z ↦ (R⁻¹ * δ (b + R • z)) ^ s) x| ≤
      R ^ (s - ε) * (C * (R⁻¹ * δ (b + R • x)) ^ (-ε)) := by
  have hRs : 0 < R ^ s := by positivity
  have h1 : ∀ z, (R⁻¹ * δ (b + R • z)) ^ s = (R ^ s)⁻¹ * δ (b + R • z) ^ s := fun z ↦ by
    rw [Real.mul_rpow (inv_pos.2 hR).le (hδ _), Real.inv_rpow hR.le]
  have h2 : linearNonlocal (fun _ ↦ k) (fun z ↦ (R⁻¹ * δ (b + R • z)) ^ s) x =
      (R ^ s)⁻¹ * (R ^ (2 * s) * linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ s) (b + R • x)) := by
    rw [← hk.linearNonlocal_comp_affine (fun z ↦ δ z ^ s) b hR x]
    simp only [h1, linearNonlocal, secondDiff_const_mul, mul_assoc, integral_const_mul]
  have h3 : δ (b + R • x) ^ (-ε) = R ^ (-ε) * (R⁻¹ * δ (b + R • x)) ^ (-ε) := by
    rw [← Real.mul_rpow hR.le (by positivity), mul_inv_cancel_left₀ hR.ne']
  have h4 : (R ^ s)⁻¹ * R ^ (2 * s) = R ^ s := by
    rw [two_mul, Real.rpow_add hR]
    field_simp
  rw [h2, ← mul_assoc, h4, abs_mul, abs_of_pos hRs]
  refine (mul_le_mul_of_nonneg_left h hRs.le).trans_eq ?_
  rw [h3, sub_eq_add_neg, Real.rpow_add hR]
  ring

/-- **One step of the iteration, on one side.** -/
private theorem exists_quotient_one_sided (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hsβ : s < β)
    (hβ1 : β ≤ 1) (hβs : β < 2 * s) (hε : 0 < ε) (hεs : ε ≤ 1 - s) (hεβ : ε < 2 * s - β)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ ≤ s ∧ 1 - c / 2 ≤ (1 / 4 : ℝ) ^ γ ∧ ∀ r : ℝ, 0 < r →
      ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ r / 2 ∧ ∀ (k : E → ℝ) (Ω : Set E) (f v : E → ℝ) (b x₁ : E) (D : ℝ)
        (m : ℕ → ℝ) (n : ℕ), IsStableKernel (2 * s) lam Lam k → IsOpen Ω →
        HasUniformInteriorBalls r Ω → HasUniformExteriorBalls r Ω → b ∈ frontier Ω →
        (∀ R : ℝ, 0 < R → R ≤ r / 2 →
          IsBoundaryChart (fun z ↦ R⁻¹ * infDist (b + R • z) Ωᶜ) x₁) →
        0 < D → Continuous v → ContinuousOn f Ω →
        IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω v → (∀ x ∈ Ω, |f x| ≤ D) →
        (∀ z, |v z| ≤ D * infDist z Ωᶜ ^ s) → |m n| ≤ D →
        (∀ z, m 0 * infDist z Ωᶜ ^ s ≤ v z) →
        (∀ i ≤ n, ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * infDist z Ωᶜ ^ s ≤ v z) →
        (∀ i ≤ n, m n - m i ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - ((1 / 4 : ℝ) ^ n) ^ γ)) →
        1 / 4 * (D * ((1 / 4 : ℝ) ^ n) ^ γ * (R₀ * (1 / 4) ^ n) ^ s) ≤
          v (b + (R₀ * (1 / 4) ^ n) • x₁) -
            m n * infDist (b + (R₀ * (1 / 4) ^ n) • x₁) Ωᶜ ^ s →
        ∀ z ∈ ball b (R₀ * (1 / 4) ^ (n + 1)),
          (m n + c * (D * ((1 / 4 : ℝ) ^ n) ^ γ)) * infDist z Ωᶜ ^ s ≤ v z := by
  obtain ⟨c, η, hc, hη, hstep⟩ := exists_quotient_improvement (d := d) hd hs hs1 hsβ hβ1 hβs hε hεs
    hεβ hl hlL
  have hτ : 0 < s - ε := by linarith
  -- the exponent
  have ev1 := eventually_tail_le (d := d) hd hs hs1 hl hlL hη
  have ev2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, 1 - c / 2 < (1 / 4 : ℝ) ^ γ := by
    have h1 : Continuous fun γ : ℝ ↦ (1 / 4 : ℝ) ^ γ := Real.continuous_const_rpow (by norm_num)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.rpow_zero] at h2
    exact h2.eventually (lt_mem_nhds (by linarith))
  have ev3 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < s - ε := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)
  obtain ⟨γ, ⟨⟨htail, hγc⟩, hγτ⟩, hγ0⟩ :=
    (((ev1.and ev2).and ev3).and self_mem_nhdsWithin).exists
  have hγ : 0 < γ := hγ0
  refine ⟨c, γ, hc, hγ, by linarith, hγc.le, fun r hr ↦ ?_⟩
  obtain ⟨c₁, C₁, -, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1 hβs
    hε hεs (by positivity : 0 ≤ 1 / r) hl hlL
  -- the initial radius
  obtain ⟨R₀, hR₀, hR₀r, hR₀1, hR₀η⟩ := exists_radius_mul_rpow_le (C₁ + 1) hτ hr hη
  refine ⟨R₀, hR₀, hR₀r, fun k Ω f v b x₁ D m n hk hΩ hint hext hb hx₁ hD hv hfc hsol hfD hvD hmD h0
    hm hmn hlow ↦ ?_⟩
  set p := (1 / 4 : ℝ) ^ n with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set P := p ^ γ with hP
  have hP0 : 0 < P := by positivity
  set R := R₀ * p with hRdef
  have hR : 0 < R := by positivity
  have hRR₀ : R ≤ R₀ := mul_le_of_le_one_right hR₀.le hp1
  set δ : E → ℝ := fun z ↦ infDist z Ωᶜ with hδdef
  have hδ0 : ∀ z, 0 ≤ δ z := fun z ↦ infDist_nonneg
  have hbΩ : b ∈ Ωᶜ := by
    rw [hΩ.frontier_eq] at hb
    exact hb.2
  have hδb : ∀ z, δ (b + z) ≤ ‖z‖ := fun z ↦ (infDist_le_dist_of_mem hbΩ).trans_eq (by
    rw [dist_eq_norm, add_sub_cancel_left])
  have hchart := hx₁ R hR (hRR₀.trans hR₀r)
  set δR : E → ℝ := fun z ↦ R⁻¹ * δ (b + R • z) with hδR
  have hRs : 0 < R ^ s := by positivity
  set A := D * P * R ^ s with hA
  have hA0 : 0 < A := by positivity
  have hδRs : ∀ z, δR z ^ s = (R ^ s)⁻¹ * δ (b + R • z) ^ s := fun z ↦ by
    rw [hδR]
    simp only
    rw [Real.mul_rpow (inv_pos.2 hR).le (hδ0 _), Real.inv_rpow hR.le]
  have hmem : ∀ z, 0 < δR z → b + R • z ∈ Ω := fun z hz ↦ by
    by_contra h
    have : δ (b + R • z) = 0 := infDist_zero_of_mem (mem_compl h)
    simp only [hδR, this, mul_zero, lt_self_iff_false] at hz
  set V : E → ℝ := fun z ↦ A⁻¹ * v (b + R • z) with hV
  set μ := (D * P)⁻¹ * m n with hμ
  have hμδ : ∀ z, μ * δR z ^ s = A⁻¹ * (m n * δ (b + R • z) ^ s) := fun z ↦ by
    rw [hδRs, hμ, hA]
    field_simp
  have hμV : ∀ z, μ * δR z ^ s - V z = A⁻¹ * (m n * δ (b + R • z) ^ s - v (b + R • z)) := fun z ↦ by
    rw [hμδ, hV]; ring
  -- the two smallness conditions
  have hτP : R ^ (s - ε) ≤ R₀ ^ (s - ε) * P := scale_rpow_le hR₀ hγτ.le n
  have hsol' : IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k)
      (fun z ↦ A⁻¹ * (R ^ (2 * s) * f (b + R • z))) ({x | 0 < δR x} ∩ ball 0 1) V :=
    (hk.isNonlocalViscSol_comp_affine (by linarith) hsol b hR (Ω' := {x | 0 < δR x} ∩ ball 0 1)
      fun z hz ↦ hmem z hz.1).const_mul_linear (inv_pos.2 hA0)
  have e2s : R ^ (2 * s) = R ^ s * R ^ s := by rw [two_mul, Real.rpow_add hR]
  have hsε : R ^ s = R ^ (s - ε) * R ^ ε := by rw [← Real.rpow_add hR, sub_add_cancel]
  have hRε : R ^ ε ≤ 1 := Real.rpow_le_one hR.le (hRR₀.trans hR₀1) hε.le
  have hηC : C₁ * R₀ ^ (s - ε) + R₀ ^ (s - ε) ≤ η := by linarith
  have hR₀τ : 0 < R₀ ^ (s - ε) := by positivity
  have hX1 : ∀ x, 0 < δR x → ‖x‖ < 1 → 1 ≤ δR x ^ (-ε) := fun x hx hx1 ↦
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx ((hchart.le_norm x).trans hx1.le) (by linarith)
  have hdiv : A⁻¹ * R ^ (2 * s) = (D * P)⁻¹ * R ^ s := by
    rw [hA, e2s]; field_simp
  have hf' : ∀ x, 0 < δR x → ‖x‖ < 1 →
      |A⁻¹ * (R ^ (2 * s) * f (b + R • x))| ≤ η * δR x ^ (-ε) := fun x hx hx1 ↦ by
    rw [← mul_assoc, hdiv, abs_mul, abs_of_pos (by positivity)]
    have h1 := hfD _ (hmem x hx)
    have h2 : (D * P)⁻¹ * R ^ s * |f (b + R • x)| ≤ (D * P)⁻¹ * R ^ s * D :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (D * P)⁻¹ * R ^ s * D = R ^ s / P := by field_simp
    have h4 : R ^ s / P ≤ η := by
      rw [div_le_iff₀ hP0, hsε]
      calc R ^ (s - ε) * R ^ ε ≤ R ^ (s - ε) := mul_le_of_le_one_right (by positivity) hRε
        _ ≤ R₀ ^ (s - ε) * P := hτP
        _ ≤ η * P := mul_le_mul_of_nonneg_right (by
            linarith [mul_pos hC₁ hR₀τ]) hP0.le
    have h5 := le_mul_of_one_le_right hη.le (hX1 x hx hx1)
    linarith
  have hφ' : ∀ x, 0 < δR x → ‖x‖ < 1 →
      |μ * linearNonlocal (fun _ ↦ k) (fun z ↦ δR z ^ s) x| ≤ η * δR x ^ (-ε) := fun x hx hx1 ↦ by
    have hy : 0 < δ (b + R • x) := (pos_iff_pos_of_mul_pos hx).1 (inv_pos.2 hR)
    have hyR : δ (b + R • x) ≤ R := by
      refine (hδb _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hx1.le
    have h1 := abs_linearNonlocal_rescaled_le hk hδ0 hR hy (hpow k δ (b + R • x) hk hδ0
      (lipschitz_infDist_pt Ωᶜ) hy (hyR.trans (hRR₀.trans hR₀1))
      (isHalfSpaceLike_infDist hr hΩ hint hext hy (hyR.trans (hRR₀.trans hR₀r)))).2.2.1
    have h5 : |μ| ≤ P⁻¹ := by
      rw [hμ, abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left hmD (by positivity)).trans_eq ?_
      field_simp
    have hY : 0 ≤ δR x ^ (-ε) := by linarith [hX1 x hx hx1]
    rw [abs_mul]
    calc _ ≤ P⁻¹ * (R ^ (s - ε) * (C₁ * δR x ^ (-ε))) := by gcongr
      _ ≤ P⁻¹ * (R₀ ^ (s - ε) * P * (C₁ * δR x ^ (-ε))) := by gcongr
      _ = C₁ * R₀ ^ (s - ε) * δR x ^ (-ε) := by field_simp
      _ ≤ η * δR x ^ (-ε) := mul_le_mul_of_nonneg_right (by linarith) hY
  -- the lower bound in the unit ball and the far part
  have hball : ∀ z, ‖z‖ < 1 → b + R • z ∈ ball b (R₀ * (1 / 4) ^ n) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hz
  have hle' : ∀ z, ‖z‖ < 1 → μ * δR z ^ s ≤ V z := fun z hz ↦ by
    rw [hμδ]
    exact mul_le_mul_of_nonneg_left (hm n le_rfl _ (hball z hz)) (inv_pos.2 hA0).le
  have hδRc : Continuous δR := hchart.lipschitz.continuous
  have hVc : Continuous V := continuous_const.mul (hv.comp (by fun_prop))
  set w : E → ℝ := fun z ↦ max (μ * δR z ^ s - V z) 0 with hw
  have hwc : Continuous w :=
    ((continuous_const.mul (hδRc.rpow_const fun _ ↦ Or.inr hs.le)).sub hVc).max continuous_const
  have hw1 : ∀ z, ‖z‖ < 1 → w z = 0 := fun z hz ↦ max_eq_right (by linarith [hle' z hz])
  have hwγ : ∀ z, 1 ≤ ‖z‖ → w z ≤ 2 * ((4 * ‖z‖) ^ γ - 1) * ‖z‖ ^ s := fun z hz ↦ by
    have h1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ.le
    refine max_le ?_ (mul_nonneg (by linarith) (by positivity))
    rw [hμV, inv_mul_le_iff₀ hA0]
    exact quotient_growth hD hγ hR₀ hs hδ0 hδb h0 hm hmn z hz
  have hVb : ∀ z, |V z| ≤ P⁻¹ * (1 + ‖z‖) ^ s := fun z ↦ by
    rw [hV]
    simp only
    rw [abs_mul, abs_of_pos (inv_pos.2 hA0), inv_mul_le_iff₀ hA0]
    refine (hvD _).trans ?_
    have h1 : δ (b + R • z) ^ s ≤ R ^ s * (1 + ‖z‖) ^ s := by
      rw [← Real.mul_rpow hR.le (by positivity)]
      refine Real.rpow_le_rpow (hδ0 _) ((hδb _).trans ?_) hs.le
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left (by linarith) hR.le
    refine (mul_le_mul_of_nonneg_left h1 hD.le).trans_eq ?_
    rw [hA]
    field_simp
  have hww : IntegrableWeighted (2 * s) w := by
    refine integrableWeighted_of_growth hs hwc (M := |μ| + P⁻¹) fun z ↦ ?_
    have hz0 : 0 ≤ (1 + ‖z‖) ^ s := by positivity
    have h1 : δR z ^ s ≤ (1 + ‖z‖) ^ s :=
      Real.rpow_le_rpow (hchart.nonneg z) (by linarith [hchart.le_norm z]) hs.le
    have h2 : |μ * δR z ^ s| ≤ |μ| * (1 + ‖z‖) ^ s := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hchart.nonneg z) s)]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg μ)
    rw [abs_of_nonneg (le_max_right _ _), add_mul]
    refine max_le ?_ (by positivity)
    linarith [(abs_le.1 h2).2, (abs_le.1 (hVb z)).1]
  have hres := hstep k δR (fun z ↦ A⁻¹ * (R ^ (2 * s) * f (b + R • z))) V x₁ μ hk hchart hVc
    (continuousOn_const.mul (continuousOn_const.mul (hfc.comp (by fun_prop)
      fun z hz ↦ hmem z hz.1))) hsol' hf' hφ' (fun z hz ↦ by
        have h1 := hVb z
        have h2 := hvD (b + R • z)
        have h3 : δ (b + R • z) = 0 := (mul_eq_zero.1 hz).resolve_left (inv_pos.2 hR).ne'
        have h4 : infDist (b + R • z) Ωᶜ = 0 := h3
        rw [h4, Real.zero_rpow hs.ne', mul_zero] at h2
        simp only [hV, abs_nonpos_iff.1 h2, mul_zero]) hle' hww
    (htail k w hk hwc (fun z ↦ le_max_right _ _) hw1 hwγ) (by
      have h1 : V x₁ - μ * δR x₁ ^ s =
          A⁻¹ * (v (b + R • x₁) - m n * δ (b + R • x₁) ^ s) := by
        rw [hμδ, hV]
        ring
      rw [h1, le_inv_mul_iff₀ hA0]
      linarith [hlow])
  intro z hz
  have hzR : ‖R⁻¹ • (z - b)‖ < 1 / 4 := by
    rw [mem_ball, dist_eq_norm, pow_succ, ← mul_assoc] at hz
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]
    exact hz
  have h1 := hres _ hzR
  have h2 : b + R • R⁻¹ • (z - b) = z := by rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  rw [hδRs] at h1
  simp only [hV] at h1
  rw [h2, le_inv_mul_iff₀ hA0] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [hA, hμ]
  field_simp
  rfl

/-- **Decay of the oscillation of `u/δ^s` at the boundary.** Let `Ω` have interior and exterior
balls of radius `r`, let `L u = f` in `Ω` with `|f| ≤ D`, and `|u| ≤ D δ^s` on `ℝᵈ`, where
`δ = dist(·, Ωᶜ)`. At every boundary point `b` and for every `n` there is a number `a` with
`|u − a δ^s| ≤ 2 D 4^{−γ n} δ^s` in the ball of radius `R₀ 4^{−n}` around `b`. -/
theorem exists_quotient_decay (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) (hl : 0 < lam)
    (hlL : lam ≤ Lam) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ s ∧ ∀ r : ℝ, 0 < r → ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (k : E → ℝ) (Ω : Set E) (f u : E → ℝ) (b : E) (D : ℝ), IsStableKernel (2 * s) lam Lam k →
        IsOpen Ω → HasUniformInteriorBalls r Ω → HasUniformExteriorBalls r Ω → b ∈ frontier Ω →
        0 < D → Continuous u → ContinuousOn f Ω →
        IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k) f Ω u → (∀ x ∈ Ω, |f x| ≤ D) →
        (∀ z, |u z| ≤ D * infDist z Ωᶜ ^ s) →
        ∀ n : ℕ, ∃ a : ℝ, ∀ z ∈ ball b (R₀ * (1 / 4) ^ n),
          |u z - a * infDist z Ωᶜ ^ s| ≤ 2 * D * ((1 / 4 : ℝ) ^ n) ^ γ * infDist z Ωᶜ ^ s := by
  obtain ⟨β, ε, hsβ, hβ1, hβs, hε, hεs, hεβ⟩ := exists_boundary_exponents hs hs1
  obtain ⟨c, γ, hc, hγ, hγs, hγc, hstep⟩ := exists_quotient_one_sided (d := d) hd hs hs1 hsβ hβ1 hβs
    hε hεs hεβ hl hlL
  refine ⟨γ, hγ, hγs, fun r hr ↦ ?_⟩
  obtain ⟨R₀, hR₀, hR₀r, hside⟩ := hstep r hr
  refine ⟨R₀, hR₀, fun k Ω f u b D hk hΩ hint hext hb hD hu hfc hsol hfD huD n ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := isBoundaryChart_infDist hr hΩ hint hext hb
  set δ : E → ℝ := fun z ↦ infDist z Ωᶜ with hδdef
  have hδs : ∀ z, 0 ≤ δ z ^ s := fun z ↦ Real.rpow_nonneg infDist_nonneg s
  set Q := (1 / 4 : ℝ) ^ γ with hQ
  have hQ1 : Q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ.le
  -- the sequences of lower and upper bounds
  have key : ∀ n : ℕ, ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ m 0 = -D ∧ M 0 = D ∧ ∀ i ≤ n,
      M i - m i = 2 * D * ((1 / 4 : ℝ) ^ i) ^ γ ∧
        ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * δ z ^ s ≤ u z ∧ u z ≤ M i * δ z ^ s := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ -D, fun _ ↦ D, monotone_const, antitone_const, rfl, rfl, fun i hi ↦ ?_⟩
      rw [Nat.le_zero.1 hi, pow_zero, Real.one_rpow]
      refine ⟨by ring, fun z _ ↦ ?_⟩
      have := abs_le.1 (huD z)
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨m, M, hm, hM, hm0, hM0, h⟩ := ih
      set P := ((1 / 4 : ℝ) ^ n) ^ γ with hP
      have hP0 : 0 < P := by positivity
      have hPs : ((1 / 4 : ℝ) ^ (n + 1)) ^ γ = Q * P := by
        rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      have hosc := (h n le_rfl).1
      have hmD : -D ≤ m n := hm0 ▸ hm (Nat.zero_le n)
      have hMD : M n ≤ D := hM0 ▸ hM (Nat.zero_le n)
      have hDP : 0 < D * P := by positivity
      set R := R₀ * (1 / 4) ^ n with hR
      have hR0 : 0 < R := by positivity
      have hRr : R ≤ r / 2 :=
        (mul_le_of_le_one_right hR₀.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hR₀r
      -- the size of the distance at the interior point
      have hy : R ^ s / 2 ≤ δ (b + R • x₁) ^ s := by
        have h1 := (hx₁ R hR0 hRr).half_le
        rw [le_inv_mul_iff₀ hR0] at h1
        have h2 : (1 / 2 : ℝ) ≤ (1 / 2) ^ s := by
          have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
            hs1.le
          rwa [Real.rpow_one] at this
        calc R ^ s / 2 = R ^ s * (1 / 2) := by ring
          _ ≤ R ^ s * (1 / 2) ^ s := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (R * (1 / 2)) ^ s := (Real.mul_rpow hR0.le (by norm_num)).symm
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hs.le
      have hsub : ball b (R₀ * (1 / 4) ^ (n + 1)) ⊆ ball b R := ball_subset_ball
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_succ n)) hR₀.le)
      have hgain : (2 - 2 * Q) * (D * P) ≤ c * (D * P) :=
        mul_le_mul_of_nonneg_right (by linarith) hDP.le
      have hgain0 : 0 ≤ (2 - 2 * Q) * (D * P) := mul_nonneg (by linarith) hDP.le
      have hdiff : ∀ i ≤ n, m n - m i ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - P) ∧
          M i - M n ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - P) := fun i hi ↦ by
        have h1 := (h i hi).1
        constructor <;> linarith [hm hi, hM hi]
      -- extension of the sequences
      have hext' : ∀ a a' : ℝ, m n ≤ a → a' ≤ M n → a' - a = 2 * D * (Q * P) →
          (∀ z ∈ ball b (R₀ * (1 / 4) ^ (n + 1)), a * δ z ^ s ≤ u z ∧ u z ≤ a' * δ z ^ s) →
          ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ m 0 = -D ∧ M 0 = D ∧ ∀ i ≤ n + 1,
            M i - m i = 2 * D * ((1 / 4 : ℝ) ^ i) ^ γ ∧
              ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * δ z ^ s ≤ u z ∧ u z ≤ M i * δ z ^ s := by
        intro a a' ha ha' haa hz
        obtain ⟨h1, h2⟩ := extend_seq hm hM ha ha'
        refine ⟨_, _, h1, h2, by simp [hm0], by simp [hM0], fun i hi ↦ ?_⟩
        by_cases hin : i ≤ n
        · simp only [hin, ite_true]
          exact h i hin
        · have hi' : i = n + 1 := by omega
          subst hi'
          simp only [hin, ite_false]
          exact ⟨by rw [hPs]; exact haa, hz⟩
      have hmid : D * P * R ^ s ≤ (M n - m n) * δ (b + R • x₁) ^ s := by
        rw [hosc]
        have := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * D * P)
        linarith
      have hDPR : 0 < D * P * R ^ s := by positivity
      rcases le_total (1 / 2 * (D * P * R ^ s)) (u (b + R • x₁) - m n * δ (b + R • x₁) ^ s)
        with hcase | hcase
      · -- the lower bound improves
        have h1 := hside k Ω f u b x₁ D m n hk hΩ hint hext hb hx₁ hD hu hfc hsol hfD huD
          (abs_le.2 ⟨hmD, by linarith⟩) (fun z ↦ by
            rw [hm0]
            linarith [(abs_le.1 (huD z)).1]) (fun i hi z hz ↦ ((h i hi).2 z hz).1)
          (fun i hi ↦ (hdiff i hi).1) (by linarith)
        refine hext' (m n + (2 - 2 * Q) * (D * P)) (M n) (by linarith) le_rfl (by linarith)
          fun z hz ↦ ⟨?_, ((h n le_rfl).2 z (hsub hz)).2⟩
        exact (mul_le_mul_of_nonneg_right (by linarith) (hδs z)).trans (h1 z hz)
      · -- the upper bound improves
        have h1 := hside k Ω (fun x ↦ -f x) (fun x ↦ -u x) b x₁ D (fun i ↦ -M i) n hk hΩ hint hext
          hb hx₁ hD hu.neg hfc.neg hsol.neg_linear (fun x hx ↦ by rw [abs_neg]; exact hfD x hx)
          (fun z ↦ by rw [abs_neg]; exact huD z) (by
            rw [abs_neg, abs_le]
            constructor <;> linarith) (fun z ↦ by
            rw [hM0]
            linarith [(abs_le.1 (huD z)).2]) (fun i hi z hz ↦ by linarith [((h i hi).2 z hz).2])
          (fun i hi ↦ by linarith [(hdiff i hi).2]) (by linarith)
        refine hext' (m n) (M n - (2 - 2 * Q) * (D * P)) le_rfl (by linarith) (by linarith)
          fun z hz ↦ ⟨((h n le_rfl).2 z (hsub hz)).1, ?_⟩
        have h2 := mul_le_mul_of_nonneg_right hgain (hδs z)
        have h3 := h1 z hz
        linarith
  obtain ⟨m, M, -, -, -, -, h⟩ := key n
  obtain ⟨h1, h2⟩ := h n le_rfl
  refine ⟨m n, fun z hz ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 z hz
  rw [← h1, abs_le]
  have h5 : 0 ≤ (M n - m n) * δ z ^ s := by linarith
  constructor <;> linarith

end EllipticRegularity

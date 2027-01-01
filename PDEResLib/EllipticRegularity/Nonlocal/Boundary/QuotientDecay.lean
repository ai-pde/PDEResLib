import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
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
      (by rw [hφx, inv_mul_cancel_left₀ ha.ne']) fun y hy ↦ (le_inv_mul_iff₀ ha).2 (hle y hy)
    have e : N.piecewise φ (fun x ↦ a * u x) =
        fun y ↦ a * N.piecewise (fun y ↦ a⁻¹ * φ y) u y := by
      funext y
      by_cases hy : y ∈ N <;> simp [hy, mul_inv_cancel_left₀ ha.ne']
    refine (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq ?_
    rw [e]
    simp only [linearNonlocal, secondDiff_const_mul, mul_assoc, integral_const_mul]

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
  refine ⟨mul_nonneg (by linarith) (by positivity), ?_⟩
  have h2 : (16 * ‖y‖) ^ γ ≤ 16 * ‖y‖ ^ (s / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hγs).trans
      (mul_rpow_le_mul_rpow (by norm_num) hy0.le (by linarith))
  calc _ ≤ 2 * (16 * ‖y‖ ^ (s / 2)) * (4 * ‖y‖ ^ s) := mul_le_mul (by linarith)
        (mul_rpow_le_mul_rpow (by norm_num) hy0.le hs1.le) (by positivity) (by positivity)
    _ = 128 * (‖y‖ ^ (s / 2) * ‖y‖ ^ s) := by ring
    _ = 128 * ‖y‖ ^ (3 / 2 * s) := by rw [← Real.rpow_add hy0]; ring_nf
    _ ≤ 128 * (4 ^ 2 * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (3 / 2 * s))) := by
        gcongr
        exact rpow_le_sq_mul_min (by norm_num) hy0.le (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

/-- **The mass of the far part tends to zero** with the exponent `γ`. -/
private theorem tendsto_integral_quotientTail (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1) :
    Tendsto (fun γ : ℝ ↦ ∫ y : E, quotientTail s γ y * nlKernel d (2 * s) y) (𝓝[>] 0) (𝓝 0) := by
  suffices key : Tendsto (fun γ : ℝ ↦ ∫ y : E, quotientTail s γ y * nlKernel d (2 * s) y) (𝓝[>] 0)
      (𝓝 (∫ _ : E, (0 : ℝ))) by
    rwa [integral_zero] at key
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun γ ↦
    ((measurable_quotientTail s γ).mul (measurable_nlKernel _)).aestronglyMeasurable) ?_
    ((integrable_min_rpow_mul_nlKernel (d := d) (σ := 2 * s) (p := 2) (q := 3 / 2 * s) hd
      (by linarith) (by linarith)).const_mul 2048) (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < s / 2)] with γ hγ
    refine ae_of_all _ fun y ↦ ?_
    obtain ⟨a1, a2⟩ := quotientTail_bounds hs hs1 hγ.1.le hγ.2 y
    rw [Real.norm_of_nonneg (mul_nonneg a1 (nlKernel_nonneg _ y)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right a2 (nlKernel_nonneg _ y)
  · have hc : Continuous fun γ : ℝ ↦ quotientTail s γ y * nlKernel d (2 * s) y := by
      by_cases hy : y ∈ ball (0 : E) (1 / 4)
      · simp only [quotientTail, indicator_of_notMem (notMem_compl_iff.2 hy), zero_mul]
        exact continuous_const
      · simp only [quotientTail, indicator_of_mem (mem_compl hy)]
        have : Continuous fun γ : ℝ ↦ (16 * ‖y‖) ^ γ := by
          rw [mem_ball_zero_iff, not_lt] at hy
          exact Real.continuous_const_rpow (by positivity)
        fun_prop
    simpa [quotientTail] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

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
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < s / 2),
    (tendsto_integral_quotientTail hd hs hs1).eventually (gt_mem_nhds
      (by positivity : 0 < η / (2 * ((2 - 2 * s) * Lam))))] with γ hγ h2 k w hk hwc hw0 hw1 hwγ x hx
  have hQ (y : E) := quotientTail_bounds hs hs1 hγ.1.le hγ.2 y
  have hpt (z y : E) (hz : ‖z‖ ≤ 3 / 4 + ‖y‖) : w z ≤ quotientTail s γ y := by
    rcases lt_or_ge ‖z‖ 1 with h | h
    · rw [hw1 z h]
      exact (hQ y).1
    · rw [quotientTail, indicator_of_mem (by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        linarith)]
      have a1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ.1.le
      have a2 : (4 * ‖z‖) ^ γ ≤ (16 * ‖y‖) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hγ.1.le
      have a3 : ‖z‖ ^ s ≤ (4 * ‖y‖) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
      exact (hwγ z h).trans (mul_le_mul (by linarith) a3 (by positivity) (by linarith))
  have hsd (y : E) : 0 ≤ secondDiff w x y ∧ secondDiff w x y ≤ 2 * quotientTail s γ y := by
    rw [secondDiff, hw1 x (by linarith), mul_zero, sub_zero]
    exact ⟨add_nonneg (hw0 _) (hw0 _),
      by linarith [hpt (x + y) y ((norm_add_le x y).trans (by linarith)),
        hpt (x - y) y ((norm_sub_le x y).trans (by linarith))]⟩
  have iw := (hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) (q := 3 / 2 * s)
    (C := 4096) (by linarith) (by linarith)
    (aestronglyMeasurable_secondDiff hwc.aestronglyMeasurable x) fun y ↦ by
      rw [abs_of_nonneg (hsd y).1]
      linarith [(hsd y).2, (hQ y).2]).1
  have iT := (hk.integrable_mul_of_le hd (by linarith) hl.le (p := 2) (q := 3 / 2 * s)
    (C := 2048) (by linarith) (by linarith) (measurable_quotientTail s γ).aestronglyMeasurable
    fun y ↦ (abs_of_nonneg (hQ y).1).trans_le (hQ y).2).2
  refine ⟨iw, (integral_mono iw (iT.const_mul (2 * ((2 - 2 * s) * Lam))) fun y ↦ ?_).trans ?_⟩
  · have := mul_le_mul (hsd y).2 (hk.upper y) (hk.nonneg (by linarith) hl.le y)
      (by linarith [(hQ y).1])
    linarith
  · rw [integral_const_mul]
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
  have hbΩ : b ∈ Ωᶜ := (hΩ.frontier_eq ▸ hb).2
  refine ⟨(1 / 2 : ℝ) • e, fun R hR hRr ↦ ⟨fun z ↦ mul_nonneg (inv_pos.2 hR).le infDist_nonneg,
    LipschitzWith.of_dist_le_mul fun y z ↦ ?_, ?_, fun x hx hx1 ↦ ?_, ?_, ?_⟩⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hR),
      inv_mul_le_iff₀ hR, ← Real.dist_eq]
    refine ((lipschitz_infDist_pt Ωᶜ).dist_le_mul _ _).trans_eq ?_
    rw [NNReal.coe_one, one_mul, dist_add_left, dist_smul₀, Real.norm_of_nonneg hR.le]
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
  · rw [smul_smul, le_inv_mul_iff₀ hR]
    exact h (R * (1 / 2)) (by positivity) (by linarith)

/-! ### The iteration -/

/-- The powers in the iteration are comparable: `R₀ 4^{−n}` to the power `s − ε`, divided by
`4^{−γ n}`, is at most `R₀^{s−ε}`, for `γ ≤ s − ε`. -/
private theorem scale_rpow_le {R₀ τ γ : ℝ} (hR₀ : 0 < R₀) (hγτ : γ ≤ τ) (n : ℕ) :
    (R₀ * (1 / 4) ^ n) ^ τ ≤ R₀ ^ τ * ((1 / 4 : ℝ) ^ n) ^ γ := by
  rw [Real.mul_rpow hR₀.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hγτ) (by positivity)

/-- Passage from one scale to a larger one. -/
private theorem one_div_four_pow_eq {i n : ℕ} (hin : i ≤ n) :
    (1 / 4 : ℝ) ^ i = (1 / 4) ^ n * 4 ^ (n - i) := by
  calc (1 / 4 : ℝ) ^ i = (1 / 4) ^ i * ((1 / 4) ^ (n - i) * 4 ^ (n - i)) := by
        rw [← mul_pow]
        norm_num
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hin]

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
  have hRz : ‖R • z‖ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR0.le]
  -- a level at which the point is controlled
  obtain ⟨i, hin, hi, hiz⟩ : ∃ i ≤ n, m i * δ (b + R • z) ^ s ≤ v (b + R • z) ∧
      (4 : ℝ) ^ (n - i) ≤ 4 * ‖z‖ := by
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 4)
    rcases le_or_gt (j + 1) n with h | h
    · refine ⟨n - (j + 1), Nat.sub_le _ _, hm _ (Nat.sub_le _ _) _ ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hRz, one_div_four_pow_eq (Nat.sub_le _ _),
          Nat.sub_sub_self h, ← mul_assoc]
        exact mul_lt_mul_of_pos_left hj2 hR0
      · rw [Nat.sub_sub_self h, pow_succ]
        linarith
    · refine ⟨0, Nat.zero_le _, h0 _, ?_⟩
      rw [Nat.sub_zero]
      exact (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 h)).trans (by linarith)
  set P := ((1 / 4 : ℝ) ^ n) ^ γ
  have hpi : ((1 / 4 : ℝ) ^ i) ^ γ ≤ P * (4 * ‖z‖) ^ γ := by
    rw [one_div_four_pow_eq hin, Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  have hδz : δ (b + R • z) ^ s ≤ R ^ s * ‖z‖ ^ s := by
    rw [← Real.mul_rpow hR0.le (norm_nonneg z), ← hRz]
    exact Real.rpow_le_rpow (hδ _) (hδb _) hs.le
  have h1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ.le
  have h2 : m n - m i ≤ 2 * D * (P * ((4 * ‖z‖) ^ γ - 1)) :=
    (hmn i hin).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc _ ≤ (m n - m i) * δ (b + R • z) ^ s := by linarith
    _ ≤ 2 * D * (P * ((4 * ‖z‖) ^ γ - 1)) * (R ^ s * ‖z‖ ^ s) :=
        mul_le_mul h2 hδz (Real.rpow_nonneg (hδ _) s) (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (by linarith)))
    _ = _ := by ring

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
  have h1 (z : E) : (R⁻¹ * δ (b + R • z)) ^ s = (R ^ s)⁻¹ * δ (b + R • z) ^ s := by
    rw [Real.mul_rpow (inv_pos.2 hR).le (hδ _), Real.inv_rpow hR.le]
  have h2 : linearNonlocal (fun _ ↦ k) (fun z ↦ (R⁻¹ * δ (b + R • z)) ^ s) x =
      R ^ s * linearNonlocal (fun _ ↦ k) (fun z ↦ δ z ^ s) (b + R • x) := by
    have h3 := hk.linearNonlocal_comp_affine (fun z ↦ δ z ^ s) b hR x
    rw [two_mul, Real.rpow_add hR, mul_assoc, ← inv_mul_eq_iff_eq_mul₀ hRs.ne'] at h3
    rw [← h3]
    simp only [h1, linearNonlocal, secondDiff_const_mul, mul_assoc, integral_const_mul]
  rw [h2, abs_mul, abs_of_pos hRs]
  refine (mul_le_mul_of_nonneg_left h hRs.le).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hR, Real.mul_rpow (inv_pos.2 hR).le hx.le, Real.inv_rpow hR.le]
  field_simp

/-- The rescaled right-hand side is small, if the initial radius is small. -/
private theorem abs_rescaled_rhs_le {D P R R₀ η a X : ℝ} (hD : 0 < D) (hP : 0 < P) (hR : 0 < R)
    (hR1 : R ≤ 1) (hε : 0 ≤ ε) (hRP : R ^ (s - ε) ≤ R₀ ^ (s - ε) * P) (hη : R₀ ^ (s - ε) ≤ η)
    (hη0 : 0 ≤ η) (ha : |a| ≤ D) (hX : 1 ≤ X) :
    |(D * P * R ^ s)⁻¹ * (R ^ (2 * s) * a)| ≤ η * X := by
  have h1 : R ^ s ≤ η * P := by
    calc R ^ s = R ^ (s - ε) * R ^ ε := by rw [← Real.rpow_add hR, sub_add_cancel]
      _ ≤ R ^ (s - ε) :=
          mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hR.le hR1 hε)
      _ ≤ η * P := hRP.trans (mul_le_mul_of_nonneg_right hη hP.le)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity), two_mul,
    Real.rpow_add hR]
  calc _ ≤ (D * P * R ^ s)⁻¹ * (R ^ s * R ^ s * D) := by gcongr
    _ = R ^ s / P := by field_simp
    _ ≤ η := (div_le_iff₀ hP).2 h1
    _ ≤ _ := le_mul_of_one_le_right hη0 hX

/-- The multiple of the rescaled power of the distance is almost a solution, if the initial radius
is small. -/
private theorem abs_rescaled_mul_le {C D P τ R R₀ η a L X : ℝ} (hD : 0 < D) (hP : 0 < P)
    (hC : 0 ≤ C) (hRP : R ^ τ ≤ R₀ ^ τ * P) (hη : C * R₀ ^ τ ≤ η) (ha : |a| ≤ D)
    (hL : |L| ≤ R ^ τ * (C * X)) (hX : 0 ≤ X) : |(D * P)⁻¹ * a * L| ≤ η * X := by
  rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (D * P)⁻¹ * D * (R₀ ^ τ * P * (C * X)) :=
        mul_le_mul (by gcongr) (hL.trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = C * R₀ ^ τ * X := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hη hX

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
  have hc1 : 1 - c / 2 < 1 := by linarith
  obtain ⟨γ, htail, hγc, hγ, hγτ⟩ := ((eventually_tail_le (d := d) hd hs hs1 hl hlL hη).and
    (((tendsto_const_rpow_nhdsGT_zero (a := 1 / 4) (by norm_num)).eventually
      (lt_mem_nhds hc1)).and (Ioc_mem_nhdsGT hτ))).exists
  refine ⟨c, γ, hc, hγ, by linarith, hγc.le, fun r hr ↦ ?_⟩
  obtain ⟨c₁, C₁, -, hC₁, hpow⟩ := exists_linearNonlocal_rpow_bounds (d := d) hd hs hs1 hsβ hβ1 hβs
    hε hεs (by positivity : 0 ≤ 1 / r) hl hlL
  -- the initial radius
  obtain ⟨R₀, hR₀, hR₀r', hR₀η⟩ := exists_mul_rpow_le_of_pos hτ (C₁ + 1) hη
    (lt_min (by positivity : 0 < r / 2) one_pos)
  have hR₀r : R₀ ≤ r / 2 := hR₀r'.le.trans (min_le_left _ _)
  have hR₀τ : 0 < R₀ ^ (s - ε) := by positivity
  refine ⟨R₀, hR₀, hR₀r, fun k Ω f v b x₁ D m n hk hΩ hint hext hb hx₁ hD hv hfc hsol hfD hvD hmD h0
    hm hmn hlow ↦ ?_⟩
  set P := ((1 / 4 : ℝ) ^ n) ^ γ
  have hP0 : 0 < P := by positivity
  have hτP : (R₀ * (1 / 4) ^ n) ^ (s - ε) ≤ R₀ ^ (s - ε) * P := scale_rpow_le hR₀ hγτ n
  have hRR₀ : R₀ * (1 / 4) ^ n ≤ R₀ :=
    mul_le_of_le_one_right hR₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hR : 0 < R₀ * (1 / 4) ^ n := by positivity
  set R := R₀ * (1 / 4) ^ n with hRdef
  have hR1 : R ≤ 1 := hRR₀.trans (hR₀r'.le.trans (min_le_right _ _))
  set δ : E → ℝ := fun z ↦ infDist z Ωᶜ
  have hδ0 (z : E) : 0 ≤ δ z := infDist_nonneg
  have hδb (z : E) : δ (b + z) ≤ ‖z‖ :=
    (infDist_le_dist_of_mem (hΩ.frontier_eq ▸ hb).2).trans_eq (by
      rw [dist_eq_norm, add_sub_cancel_left])
  have hchart := hx₁ R hR (hRR₀.trans hR₀r)
  set δR : E → ℝ := fun z ↦ R⁻¹ * δ (b + R • z) with hδR
  set A := D * P * R ^ s with hA
  have hA0 : 0 < A := by positivity
  have hmem (z : E) (hz : 0 < δR z) : b + R • z ∈ Ω := by
    by_contra h
    simp only [hδR, δ, infDist_zero_of_mem (mem_compl h), mul_zero, lt_self_iff_false] at hz
  set V : E → ℝ := fun z ↦ A⁻¹ * v (b + R • z)
  set μ := (D * P)⁻¹ * m n with hμ
  have hμδ (z : E) : μ * δR z ^ s = A⁻¹ * (m n * δ (b + R • z) ^ s) := by
    rw [hδR, hμ, hA, Real.mul_rpow (inv_pos.2 hR).le (hδ0 _), Real.inv_rpow hR.le]
    field_simp
  have hμV (z : E) : μ * δR z ^ s - V z = A⁻¹ * (m n * δ (b + R • z) ^ s - v (b + R • z)) := by
    rw [hμδ, mul_sub]
  have hsol' : IsNonlocalViscSol (2 * s) (linearNonlocal fun _ ↦ k)
      (fun z ↦ A⁻¹ * (R ^ (2 * s) * f (b + R • z))) ({x | 0 < δR x} ∩ ball 0 1) V :=
    (hk.isNonlocalViscSol_comp_affine (by linarith) hsol b hR (Ω' := {x | 0 < δR x} ∩ ball 0 1)
      fun z hz ↦ hmem z hz.1).const_mul_linear (inv_pos.2 hA0)
  have hX1 (x : E) (hx : 0 < δR x) (hx1 : ‖x‖ < 1) : 1 ≤ δR x ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx ((hchart.le_norm x).trans hx1.le) (by linarith)
  have hnR (z : E) : ‖R • z‖ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hφ' (x : E) (hx : 0 < δR x) (hx1 : ‖x‖ < 1) :
      |μ * linearNonlocal (fun _ ↦ k) (fun z ↦ δR z ^ s) x| ≤ η * δR x ^ (-ε) := by
    have hy : 0 < δ (b + R • x) := (pos_iff_pos_of_mul_pos hx).1 (inv_pos.2 hR)
    have hyR : δ (b + R • x) ≤ R :=
      (hδb _).trans ((hnR x).trans_le (mul_le_of_le_one_right hR.le hx1.le))
    exact abs_rescaled_mul_le hD hP0 hC₁.le hτP (by linarith) hmD
      (abs_linearNonlocal_rescaled_le hk hδ0 hR hy (hpow k δ (b + R • x) hk hδ0
        (lipschitz_infDist_pt Ωᶜ) hy (hyR.trans hR1)
        (isHalfSpaceLike_infDist hr hΩ hint hext hy (hyR.trans (hRR₀.trans hR₀r)))).2.2.1)
      (by linarith [hX1 x hx hx1])
  -- the lower bound in the unit ball and the far part
  have hle' (z : E) (hz : ‖z‖ < 1) : μ * δR z ^ s ≤ V z := by
    rw [hμδ]
    refine mul_le_mul_of_nonneg_left (hm n le_rfl _ ?_) (inv_pos.2 hA0).le
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnR]
    exact mul_lt_of_lt_one_right hR hz
  have hVc : Continuous V := continuous_const.mul (hv.comp (by fun_prop))
  have hwc : Continuous fun z ↦ max (μ * δR z ^ s - V z) 0 := ((continuous_const.mul
    (hchart.lipschitz.continuous.rpow_const fun _ ↦ .inr hs.le)).sub hVc).max continuous_const
  have hwγ (z : E) (hz : 1 ≤ ‖z‖) :
      max (μ * δR z ^ s - V z) 0 ≤ 2 * ((4 * ‖z‖) ^ γ - 1) * ‖z‖ ^ s := by
    have h1 : 1 ≤ (4 * ‖z‖) ^ γ := Real.one_le_rpow (by linarith) hγ.le
    refine max_le ?_ (mul_nonneg (by linarith) (by positivity))
    rw [hμV, inv_mul_le_iff₀ hA0]
    exact quotient_growth hD hγ hR₀ hs hδ0 hδb h0 hm hmn z hz
  have hres := hstep k δR (fun z ↦ A⁻¹ * (R ^ (2 * s) * f (b + R • z))) V x₁ μ hk hchart hVc
    (continuousOn_const.mul (continuousOn_const.mul (hfc.comp (by fun_prop)
      fun z hz ↦ hmem z hz.1))) hsol' (fun x hx hx1 ↦ abs_rescaled_rhs_le hD hP0 hR hR1 hε.le hτP
        (by linarith [mul_pos hC₁ hR₀τ]) hη.le (hfD _ (hmem x hx)) (hX1 x hx hx1)) hφ'
    (fun z hz ↦ by
      have h2 := hvD (b + R • z)
      have h4 : infDist (b + R • z) Ωᶜ = 0 := (mul_eq_zero.1 hz).resolve_left (inv_pos.2 hR).ne'
      rw [h4, Real.zero_rpow hs.ne', mul_zero] at h2
      simp only [V, abs_nonpos_iff.1 h2, mul_zero]) hle'
    ((((hchart.integrableWeighted_rpow hs).const_mul μ).sub (isNonlocalViscSol_iff.1 hsol').1.1).max
      (integrableWeighted_const (by linarith) 0))
    (htail k _ hk hwc (fun z ↦ le_max_right _ _)
      (fun z hz ↦ max_eq_right (by linarith [hle' z hz])) hwγ) (by
      rw [← neg_sub, hμV, ← mul_neg, neg_sub, le_inv_mul_iff₀ hA0]
      linarith [hlow])
  intro z hz
  rw [pow_succ, ← mul_assoc] at hz
  have h1 := hres (R⁻¹ • (z - b)) (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball hR hz))
  have h2 : b + R • R⁻¹ • (z - b) = z := by rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  rw [add_mul, hμδ, h2, hδR] at h1
  simp only [V, h2, Real.mul_rpow (inv_pos.2 hR).le (hδ0 _), Real.inv_rpow hR.le] at h1
  rw [le_inv_mul_iff₀ hA0] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [hA]
  field_simp
  rfl

/-- **The iteration** for the quotient `v/φ`: if a lower bound can be improved for `v = ± u`
whenever `v − m φ` is large at the point `y_n` of scale `n`, then there are monotone sequences of
lower and upper bounds with geometrically decreasing differences. -/
private theorem exists_quotient_sequences {u φ : E → ℝ} {b : E} {y : ℕ → E} {ρ : ℕ → ℝ}
    {c γ D R₀ : ℝ} (hγ : 0 ≤ γ) (hγc : 1 - c / 2 ≤ (1 / 4 : ℝ) ^ γ) (hD : 0 < D) (hR₀ : 0 ≤ R₀)
    (hφ : ∀ z, 0 ≤ φ z) (hρ0 : ∀ n, 0 ≤ ρ n) (hρ : ∀ n, ρ n / 2 ≤ φ (y n))
    (hu : ∀ z, |u z| ≤ D * φ z)
    (hstep : ∀ v : E → ℝ, (v = u ∨ v = fun z ↦ -u z) → ∀ (m : ℕ → ℝ) (n : ℕ), |m n| ≤ D →
      (∀ z, m 0 * φ z ≤ v z) → (∀ i ≤ n, ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * φ z ≤ v z) →
      (∀ i ≤ n, m n - m i ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - ((1 / 4 : ℝ) ^ n) ^ γ)) →
      1 / 4 * (D * ((1 / 4 : ℝ) ^ n) ^ γ * ρ n) ≤ v (y n) - m n * φ (y n) →
      ∀ z ∈ ball b (R₀ * (1 / 4) ^ (n + 1)),
        (m n + c * (D * ((1 / 4 : ℝ) ^ n) ^ γ)) * φ z ≤ v z) (n : ℕ) :
    ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ m 0 = -D ∧ M 0 = D ∧ ∀ i ≤ n,
      M i - m i = 2 * D * ((1 / 4 : ℝ) ^ i) ^ γ ∧
        ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), m i * φ z ≤ u z ∧ u z ≤ M i * φ z := by
  have hu' (z : E) := abs_le.1 (hu z)
  refine exists_nested_bounds (P := fun i a a' ↦ a' - a = 2 * D * ((1 / 4 : ℝ) ^ i) ^ γ ∧
    ∀ z ∈ ball b (R₀ * (1 / 4) ^ i), a * φ z ≤ u z ∧ u z ≤ a' * φ z)
    ⟨by rw [pow_zero, Real.one_rpow]; ring, fun z _ ↦ ⟨by linarith [(hu' z).1], (hu' z).2⟩⟩
    (fun n m M hm hM hm0 hM0 h ↦ ?_) n
  set Q := (1 / 4 : ℝ) ^ γ
  have hQ1 : Q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hγ
  have hPs : ((1 / 4 : ℝ) ^ (n + 1)) ^ γ = Q * ((1 / 4 : ℝ) ^ n) ^ γ := by
    rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
  set P := ((1 / 4 : ℝ) ^ n) ^ γ
  have hDP : 0 < D * P := by positivity
  have hosc := (h n le_rfl).1
  have hmD : -D ≤ m n := hm0 ▸ hm (Nat.zero_le n)
  have hMD : M n ≤ D := hM0 ▸ hM (Nat.zero_le n)
  have hsub : ball b (R₀ * (1 / 4) ^ (n + 1)) ⊆ ball b (R₀ * (1 / 4) ^ n) := ball_subset_ball
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ n)) hR₀)
  have hgain : (2 - 2 * Q) * (D * P) ≤ c * (D * P) :=
    mul_le_mul_of_nonneg_right (by linarith) hDP.le
  have hgain0 : 0 ≤ (2 - 2 * Q) * (D * P) := mul_nonneg (by linarith) hDP.le
  have hdiff (i : ℕ) (hi : i ≤ n) : m n - m i ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - P) ∧
      M i - M n ≤ 2 * D * (((1 / 4 : ℝ) ^ i) ^ γ - P) := by
    have h1 := (h i hi).1
    constructor <;> linarith [hm hi, hM hi]
  have hmid : D * P * ρ n ≤ (M n - m n) * φ (y n) := by
    rw [hosc]
    linarith [mul_le_mul_of_nonneg_left (hρ n) (by positivity : 0 ≤ 2 * D * P)]
  rcases le_total (1 / 4 * (D * P * ρ n)) (u (y n) - m n * φ (y n)) with hcase | hcase
  · -- the lower bound improves
    have h1 := hstep u (.inl rfl) m n (abs_le.2 ⟨hmD, by linarith⟩)
      (fun z ↦ by rw [hm0]; linarith [(hu' z).1]) (fun i hi z hz ↦ ((h i hi).2 z hz).1)
      (fun i hi ↦ (hdiff i hi).1) hcase
    refine ⟨m n + (2 - 2 * Q) * (D * P), M n, by linarith, le_rfl, by rw [hPs]; linarith,
      fun z hz ↦ ⟨(mul_le_mul_of_nonneg_right (by linarith) (hφ z)).trans (h1 z hz),
        ((h n le_rfl).2 z (hsub hz)).2⟩⟩
  · -- the upper bound improves
    have h1 := hstep (fun z ↦ -u z) (.inr rfl) (fun i ↦ -M i) n
      (abs_le.2 ⟨by linarith, by linarith⟩) (fun z ↦ by rw [hM0]; linarith [(hu' z).2])
      (fun i hi z hz ↦ by linarith [((h i hi).2 z hz).2])
      (fun i hi ↦ by linarith [(hdiff i hi).2])
      (by linarith [mul_nonneg hDP.le (hρ0 n)])
    refine ⟨m n, M n - (2 - 2 * Q) * (D * P), le_rfl, by linarith, by rw [hPs]; linarith,
      fun z hz ↦ ⟨((h n le_rfl).2 z (hsub hz)).1,
        by linarith [mul_le_mul_of_nonneg_right hgain (hφ z), h1 z hz]⟩⟩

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
  -- the size of the distance at the interior point
  have hy (n : ℕ) : (R₀ * (1 / 4) ^ n) ^ s / 2 ≤
      infDist (b + (R₀ * (1 / 4) ^ n) • x₁) Ωᶜ ^ s := by
    have hR : 0 < R₀ * (1 / 4) ^ n := by positivity
    have h1 := (hx₁ _ hR ((mul_le_of_le_one_right hR₀.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hR₀r)).half_le
    rw [le_inv_mul_iff₀ hR] at h1
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2) ^ s :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hs1.le
    calc _ = (R₀ * (1 / 4) ^ n) ^ s * (1 / 2) := by ring
      _ ≤ (R₀ * (1 / 4) ^ n) ^ s * (1 / 2) ^ s := by gcongr
      _ = (R₀ * (1 / 4) ^ n * (1 / 2)) ^ s := (Real.mul_rpow hR.le (by norm_num)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 hs.le
  obtain ⟨m, M, -, -, -, -, h⟩ := exists_quotient_sequences (b := b)
    (φ := fun z ↦ infDist z Ωᶜ ^ s) (y := fun n ↦ b + (R₀ * (1 / 4) ^ n) • x₁)
    (ρ := fun n ↦ (R₀ * (1 / 4) ^ n) ^ s) hγ.le hγc hD hR₀.le
    (fun z ↦ Real.rpow_nonneg infDist_nonneg s) (fun n ↦ by positivity) hy huD (by
      rintro v (rfl | rfl) m n
      · exact hside k Ω f _ b x₁ D m n hk hΩ hint hext hb hx₁ hD hu hfc hsol hfD huD
      · exact hside k Ω (fun x ↦ -f x) (fun z ↦ -u z) b x₁ D m n hk hΩ hint hext hb hx₁ hD hu.neg
          hfc.neg hsol.neg_linear (fun x hx ↦ by rw [abs_neg]; exact hfD x hx)
          fun z ↦ by rw [abs_neg]; exact huD z) n
  obtain ⟨h1, h2⟩ := h n le_rfl
  refine ⟨m n, fun z hz ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 z hz
  rw [← h1, abs_le]
  constructor <;> linarith

end EllipticRegularity

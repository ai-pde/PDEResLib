import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.Semicontinuous

/-!
# Barriers at boundary points with an exterior ball

For small `α > 0` the function `((|x|² − 1)₊)^α`, truncated at the level `(1/4)^α`, satisfies
`𝓜⁺_σ ζ ≤ −c` outside the closed unit ball, on bounded sets, in the viscosity sense. It vanishes on
the ball and is continuous, so it is a barrier at the boundary points of a domain which can be
touched by a ball from outside.

The second difference of `|x|² − 1` is constant and `t ↦ t^α` is concave, so the second differences
of the barrier at distance `t` from the ball are at most `C α t^{α−2} |y|²` for `|y| < t / 8`. For
larger displacements the increase is small with `α`, while on a ball of displacements of size `t`
which lead into the unit ball the barrier drops by `t^α`.

## Main definitions

* `exteriorBarrier α`: the truncated power `(min ((|x|² − 1)₊) (1/4))^α`.

## Main results

* `secondDiff_exteriorBarrier_le`: the bound for the second differences.
* `exists_exteriorBarrier`: the barrier for the unit ball.
* `exists_exteriorBarrier_ball`: the barrier for a ball of any radius.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam α : ℝ}

/-- The barrier `(min ((|x|² − 1)₊) (1/4))^α`. -/
def exteriorBarrier (α : ℝ) (x : E) : ℝ := min (max (‖x‖ ^ 2 - 1) 0) (1 / 4) ^ α

/-- The barrier is nonnegative. -/
theorem exteriorBarrier_nonneg (α : ℝ) (x : E) : 0 ≤ exteriorBarrier α x :=
  Real.rpow_nonneg (le_min (le_max_right _ _) (by norm_num)) α

/-- The barrier is at most `(1/4)^α`. -/
theorem exteriorBarrier_le (hα : 0 ≤ α) (x : E) : exteriorBarrier α x ≤ (1 / 4) ^ α :=
  Real.rpow_le_rpow (le_min (le_max_right _ _) (by norm_num)) (min_le_right _ _) hα

/-- The barrier vanishes on the closed unit ball. -/
theorem exteriorBarrier_eq_zero (hα : 0 < α) {x : E} (hx : ‖x‖ ≤ 1) : exteriorBarrier α x = 0 := by
  have h : ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [exteriorBarrier, max_eq_right h, min_eq_left (by norm_num), Real.zero_rpow hα.ne']

/-- The barrier equals `(1/4)^α` where `|x|² ≥ 5/4`. -/
theorem exteriorBarrier_eq_of_le {x : E} (hx : 1 / 4 ≤ ‖x‖ ^ 2 - 1) :
    exteriorBarrier α x = (1 / 4) ^ α := by
  rw [exteriorBarrier, min_eq_right (hx.trans (le_max_left _ _))]

/-- The barrier is `(|x|² − 1)^α` near the unit ball. -/
theorem exteriorBarrier_eq {x : E} (hx : 0 ≤ ‖x‖ ^ 2 - 1) (hx' : ‖x‖ ^ 2 - 1 ≤ 1 / 4) :
    exteriorBarrier α x = (‖x‖ ^ 2 - 1) ^ α := by
  rw [exteriorBarrier, max_eq_left hx, min_eq_left hx']

/-- The barrier is at most `b^α` where `|x|² − 1 ≤ b`, `b ≥ 0`. -/
theorem exteriorBarrier_le_rpow (hα : 0 ≤ α) {x : E} {b : ℝ} (hb : 0 ≤ b) (hx : ‖x‖ ^ 2 - 1 ≤ b) :
    exteriorBarrier α x ≤ b ^ α :=
  Real.rpow_le_rpow (le_min (le_max_right _ _) (by norm_num))
    ((min_le_left _ _).trans (max_le hx hb)) hα

/-- The barrier is continuous. -/
theorem continuous_exteriorBarrier (hα : 0 ≤ α) : Continuous (exteriorBarrier (d := d) α) := by
  have h : Continuous fun x : E ↦ min (max (‖x‖ ^ 2 - 1) 0) (1 / 4) := by fun_prop
  exact h.rpow_const fun _ ↦ .inr hα

/-! ### The bound for the second differences -/

/-- The increase of the barrier at the unit scale: `α |y|²` for `|y| < 1/8`, and
`(1 + 4 |y| + |y|²)^α − 1` for `|y| ≥ 1/8`. -/
def barrierIncrease (α : ℝ) (y : E) : ℝ :=
  open Classical in
  if ‖y‖ < 1 / 8 then α * ‖y‖ ^ 2 else (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α - 1

/-- The increase is nonnegative. -/
theorem barrierIncrease_nonneg (hα : 0 ≤ α) (y : E) : 0 ≤ barrierIncrease α y := by
  rw [barrierIncrease]
  split_ifs
  · positivity
  · exact sub_nonneg.2 (Real.one_le_rpow (by nlinarith [norm_nonneg y]) hα)

/-- The increase is measurable. -/
theorem measurable_barrierIncrease (α : ℝ) : Measurable (barrierIncrease (d := d) α) := by
  unfold barrierIncrease
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop) ?_
  exact ((by fun_prop : Measurable fun y : E ↦ 1 + 4 * ‖y‖ + ‖y‖ ^ 2).pow_const α).sub_const 1

/-- **The second differences of the barrier.** Let `t = |x|² − 1 ∈ (0, 1/4]` and let `V` be a
function below the barrier which touches it at `x`. Then `δ(V, x, t y) ≤ t^α (2 h(y) − 1_A(y))`,
where `h` is `barrierIncrease α` and `A` is the ball of radius `1/8` around `2 x / |x|`. -/
theorem secondDiff_exteriorBarrier_le (hα : 0 < α) (hα1 : α ≤ 1) {x : E} {V : E → ℝ}
    (hx : 0 < ‖x‖ ^ 2 - 1) (hx' : ‖x‖ ^ 2 - 1 ≤ 1 / 4) (hV : ∀ y, V y ≤ exteriorBarrier α y)
    (hVx : V x = exteriorBarrier α x) (y : E) :
    secondDiff V x ((‖x‖ ^ 2 - 1) • y) ≤ (‖x‖ ^ 2 - 1) ^ α * (2 * barrierIncrease α y -
      (ball ((2 / ‖x‖) • x) (1 / 8)).indicator (fun _ ↦ 1) y) := by
  set t := ‖x‖ ^ 2 - 1 with ht
  have hxn : ‖x‖ ≤ 9 / 8 := by nlinarith [norm_nonneg x]
  have hx1 : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
  have ht0 : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
  have hin : |inner ℝ x y| ≤ 9 / 8 * ‖y‖ := (abs_real_inner_le_norm x y).trans (by gcongr)
  have hy0 := norm_nonneg y
  have ep : ‖x + t • y‖ ^ 2 - 1 = t * (1 + 2 * inner ℝ x y + t * ‖y‖ ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hx.le, ht]
    ring
  have em : ‖x - t • y‖ ^ 2 - 1 = t * (1 - 2 * inner ℝ x y + t * ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hx.le, ht]
    ring
  have hc : V x = t ^ α := by rw [hVx, exteriorBarrier_eq hx.le hx']
  have hty : t * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hty0 : 0 ≤ t * ‖y‖ ^ 2 := by positivity
  have hab := abs_le.1 hin
  rw [secondDiff, hc]
  by_cases hy : ‖y‖ < 1 / 8
  · -- small displacements: concavity
    have hA : y ∉ ball ((2 / ‖x‖) • x) (1 / 8) := fun h ↦ by
      have h1 : ‖(2 / ‖x‖) • x‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      have h2 := norm_sub_norm_le ((2 / ‖x‖) • x) y
      rw [mem_ball, dist_comm, dist_eq_norm] at h
      linarith
    rw [indicator_of_notMem hA, barrierIncrease, ite_eq_left hy]
    set p := 1 + 2 * inner ℝ x y + t * ‖y‖ ^ 2 with hp
    set q := 1 - 2 * inner ℝ x y + t * ‖y‖ ^ 2 with hq
    have hp0 : 0 ≤ p := by linarith
    have hq0 : 0 ≤ q := by linarith
    have b1 : V (x + t • y) ≤ t ^ α * p ^ α := by
      rw [← Real.mul_rpow hx.le hp0]
      exact (hV _).trans (exteriorBarrier_le_rpow hα.le (by positivity) ep.le)
    have b2 : V (x - t • y) ≤ t ^ α * q ^ α := by
      rw [← Real.mul_rpow hx.le hq0]
      exact (hV _).trans (exteriorBarrier_le_rpow hα.le (by positivity) em.le)
    have b3 : p ^ α + q ^ α ≤ 2 * (1 + α * ‖y‖ ^ 2) := by
      have c1 := rpow_one_add_le_one_add_mul_self (s := p - 1) (p := α) (by linarith) hα.le hα1
      have c2 := rpow_one_add_le_one_add_mul_self (s := q - 1) (p := α) (by linarith) hα.le hα1
      rw [add_sub_cancel] at c1 c2
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b3 ht0]
  · -- large displacements
    rw [barrierIncrease, ite_eq_right hy]
    set X := 1 + 4 * ‖y‖ + ‖y‖ ^ 2 with hX
    have hX1 : 1 ≤ X ^ α := Real.one_le_rpow (by nlinarith) hα.le
    have hX0 : 0 ≤ X := by positivity
    have b1 : V (x + t • y) ≤ t ^ α * X ^ α := by
      rw [← Real.mul_rpow hx.le hX0]
      refine (hV _).trans (exteriorBarrier_le_rpow hα.le (by positivity) (ep.le.trans ?_))
      exact mul_le_mul_of_nonneg_left (by linarith) hx.le
    by_cases hA : y ∈ ball ((2 / ‖x‖) • x) (1 / 8)
    · -- displacements into the unit ball
      rw [indicator_of_mem hA]
      have b2 : V (x - t • y) ≤ 0 := by
        refine (hV _).trans (exteriorBarrier_eq_zero hα ?_).le
        have h1 : ‖(2 / ‖x‖) • x‖ = 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
        rw [mem_ball, dist_eq_norm] at hA
        have h2 : ‖y‖ ≤ 17 / 8 := by
          linarith [norm_sub_norm_le y ((2 / ‖x‖) • x)]
        have h3 : 15 / 8 * ‖x‖ ≤ inner ℝ x y := by
          have e : inner ℝ x y = 2 * ‖x‖ + inner ℝ x (y - (2 / ‖x‖) • x) := by
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp
            ring
          have h4 := (abs_le.1 ((abs_real_inner_le_norm x (y - (2 / ‖x‖) • x)).trans
            (mul_le_mul_of_nonneg_left hA.le (norm_nonneg x)))).1
          rw [e]
          linarith
        have h5 : ‖x - t • y‖ ^ 2 - 1 ≤ 0 := by
          rw [em]
          refine mul_nonpos_of_nonneg_of_nonpos hx.le ?_
          have h6 : t * ‖y‖ ^ 2 ≤ 1 / 4 * (17 / 8) ^ 2 := by gcongr
          nlinarith
        nlinarith [norm_nonneg (x - t • y)]
      nlinarith
    · rw [indicator_of_notMem hA]
      have b2 : V (x - t • y) ≤ t ^ α * X ^ α := by
        rw [← Real.mul_rpow hx.le hX0]
        refine (hV _).trans (exteriorBarrier_le_rpow hα.le (by positivity) (em.le.trans ?_))
        exact mul_le_mul_of_nonneg_left (by linarith) hx.le
      nlinarith

/-! ### The integral of the increase -/

/-- A bound of the increase times the kernel, uniform for small exponents. -/
def barrierIncreaseBound (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun y ↦ ‖y‖ ^ 2) y * nlKernel d σ y +
    100 ^ (σ / 4) *
      (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))ᶜ.indicator (nlKernel d (σ / 2)) y

/-- The uniform bound of the increase is integrable. -/
theorem integrable_barrierIncreaseBound (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) :
    Integrable (barrierIncreaseBound d σ) := by
  have h1 := integrable_indicator_ball_kernel_sq (d := d) hd hσ one_pos
  have h2 : Integrable ((ball (0 : E) (1 / 8))ᶜ.indicator (nlKernel d (σ / 2))) :=
    (integrable_indicator_iff measurableSet_ball.compl).2
      (integrableOn_compl_ball_kernel hd (by positivity) (by norm_num))
  exact h1.add (h2.const_mul _)

/-- The uniform bound of the increase, for exponents `α ≤ min 1 (σ / 4)`. -/
theorem barrierIncrease_mul_le (hσ0 : 0 < σ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hα2 : α ≤ σ / 4) (y : E) :
    ‖barrierIncrease α y * nlKernel d σ y‖ ≤ barrierIncreaseBound d σ y := by
  have hy0 := norm_nonneg y
  have hk := nlKernel_nonneg σ y
  rw [Real.norm_of_nonneg (mul_nonneg (barrierIncrease_nonneg hα y) hk), barrierIncrease,
    barrierIncreaseBound]
  by_cases hy : ‖y‖ < 1 / 8
  · have h1 : y ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff]
      linarith
    have h2 : y ∉ (ball (0 : E) (1 / 8))ᶜ := by simpa using hy
    rw [ite_eq_left hy, indicator_of_mem h1, indicator_of_notMem h2, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_right ?_ hk
    nlinarith [sq_nonneg ‖y‖]
  · have h2 : y ∈ (ball (0 : E) (1 / 8))ᶜ := by simpa using hy
    have hy' : 1 / 8 ≤ ‖y‖ := not_lt.1 hy
    have hyp : 0 < ‖y‖ := by linarith
    rw [ite_eq_right hy, indicator_of_mem h2]
    have h3 : (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α ≤ 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) := by
      calc (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α ≤ (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ (σ / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) hα2
        _ ≤ (100 * ‖y‖ ^ 2) ^ (σ / 4) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ‖y‖ 2,
              ← Real.rpow_mul hy0]
            congr 2
            push_cast
            ring
    have h4 : ‖y‖ ^ (σ / 2) * nlKernel d σ y = nlKernel d (σ / 2) y := by
      rw [nlKernel, nlKernel, ← Real.rpow_add hyp]
      congr 1
      ring
    have h5 : 0 ≤ (ball (0 : E) 1).indicator (fun y ↦ ‖y‖ ^ 2) y * nlKernel d σ y :=
      mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) y) hk
    calc _ ≤ 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) * nlKernel d σ y :=
          mul_le_mul_of_nonneg_right (by linarith) hk
      _ = 100 ^ (σ / 4) * nlKernel d (σ / 2) y := by rw [mul_assoc, h4]
      _ ≤ _ := le_add_of_nonneg_left h5

/-- The increase is integrable against the kernel, for small exponents. -/
theorem integrable_barrierIncrease (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hα2 : α ≤ σ / 4) :
    Integrable fun y : E ↦ barrierIncrease α y * nlKernel d σ y :=
  (integrable_barrierIncreaseBound hd hσ0 hσ).mono'
    ((measurable_barrierIncrease α).mul (measurable_nlKernel σ)).aestronglyMeasurable
    (.of_forall (barrierIncrease_mul_le hσ0 hα hα1 hα2))

/-- **The integral of the increase tends to zero** with the exponent. -/
theorem tendsto_integral_barrierIncrease (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) :
    Tendsto (fun α ↦ ∫ y : E, barrierIncrease α y * nlKernel d σ y) (𝓝[>] 0) (𝓝 0) := by
  have hα₀ : 0 < min 1 (σ / 4) := lt_min one_pos (by positivity)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure E))
    (l := 𝓝[>] (0 : ℝ)) (F := fun α y ↦ barrierIncrease α y * nlKernel d σ y) (f := fun _ ↦ 0)
    (barrierIncreaseBound d σ) (.of_forall fun α ↦
      ((measurable_barrierIncrease α).mul (measurable_nlKernel σ)).aestronglyMeasurable)
    (eventually_of_mem (Ioo_mem_nhdsGT hα₀) fun α hα ↦ .of_forall
      (barrierIncrease_mul_le hσ0 hα.1.le (hα.2.le.trans (min_le_left _ _))
        (hα.2.le.trans (min_le_right _ _)))) (integrable_barrierIncreaseBound hd hσ0 hσ)
    (.of_forall fun y ↦ ?_)
  · simpa using h
  · have hc₀ : ContinuousAt (fun α ↦ barrierIncrease α y) 0 := by
      unfold barrierIncrease
      by_cases hy : ‖y‖ < 1 / 8
      · simp only [ite_eq_left hy]
        fun_prop
      · simp only [ite_eq_right hy]
        exact (Real.continuousAt_const_rpow (by positivity)).sub continuousAt_const
    have hc : ContinuousAt (fun α ↦ barrierIncrease α y * nlKernel d σ y) 0 :=
      hc₀.mul continuousAt_const
    have h0 : barrierIncrease 0 y * nlKernel d σ y = 0 := by
      rw [barrierIncrease]
      split_ifs <;> simp
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds

/-! ### The barrier -/

/-- **The barrier near the ball**: for a small exponent `α`, `𝓜⁺ V(x) ≤ −c` for the functions `V`
below the barrier which touch it at a point `x` with `0 < |x|² − 1 ≤ 1/4`. -/
theorem exists_nonlocalPucciPlus_exteriorBarrier_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∀ (x : E) (V : E → ℝ), 0 < ‖x‖ ^ 2 - 1 → ‖x‖ ^ 2 - 1 ≤ 1 / 4 →
      IsNonlocalAdmissible σ V x → (∀ y, V y ≤ exteriorBarrier α y) →
      V x = exteriorBarrier α x → nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  set c₁ : ℝ := 3 ^ (-((d : ℝ) + σ)) * volume.real (ball (0 : E) (1 / 8)) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)
  have hL : 0 < Lam := hl.trans_le hlL
  have h2 : 0 < 2 - σ := by linarith
  have hlim := (tendsto_integral_barrierIncrease (d := d) hd hσ0 hσ).const_mul (2 * Lam)
  rw [mul_zero] at hlim
  have hα₀ : 0 < min 1 (σ / 4) := lt_min one_pos (by positivity)
  obtain ⟨α, hαI, hα⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < lam * c₁ / 2))).and
    (Ioo_mem_nhdsGT hα₀)).exists
  have hα1 : α ≤ 1 := hα.2.le.trans (min_le_left _ _)
  have hα2 : α ≤ σ / 4 := hα.2.le.trans (min_le_right _ _)
  refine ⟨α, (2 - σ) * (lam * c₁ / 2), hα.1, by positivity, fun x V hx hx' hV hle hVx ↦ ?_⟩
  set t := ‖x‖ ^ 2 - 1 with ht
  have hx1 : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
  set A := ball ((2 / ‖x‖) • x) (1 / 8) with hA
  have hAn : ∀ y ∈ A, 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 := fun y hy ↦ by
    have h1 : ‖(2 / ‖x‖) • x‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
    have h3 := norm_sub_norm_le y ((2 / ‖x‖) • x)
    have h4 := norm_sub_norm_le ((2 / ‖x‖) • x) y
    rw [norm_sub_rev] at h4
    rw [hA, mem_ball, dist_eq_norm] at hy
    exact ⟨by linarith, by linarith⟩
  have hAi : IntegrableOn (nlKernel d σ) A :=
    integrableOn_nlKernel_of_subset hd hσ0 one_pos fun y hy ↦ (hAn y hy).1
  have hAc : c₁ ≤ ∫ y in A, nlKernel d σ y :=
    le_setIntegral_ball_nlKernel hd hσ0 one_pos (fun y hy ↦ (hAn y hy).1) fun y hy ↦ (hAn y hy).2
  -- rescaling to the unit scale
  have hsc := nonlocalPucciPlus_comp_affine σ lam Lam V x hx 0
  rw [smul_zero, add_zero] at hsc
  have hadm : IsNonlocalAdmissible σ (fun z ↦ V (x + t • z)) 0 := by
    obtain ⟨N, hN, hxN, hVN⟩ := hV.contDiff
    refine ⟨hV.weighted.comp_affine hσ0.le x hx, (fun z ↦ x + t • z) ⁻¹' N,
      hN.preimage (by fun_prop), by simpa using hxN, hVN.comp ?_ fun _ hz ↦ hz⟩
    exact (by fun_prop : ContDiff ℝ 2 fun z : E ↦ x + t • z).contDiffOn
  have hi1 := (integrable_barrierIncrease (d := d) hd hσ0 hσ hα.1.le hα1 hα2).const_mul (2 * Lam)
  have hi2 := ((integrable_indicator_iff measurableSet_ball).2 hAi).const_mul lam
  have hg : (fun y ↦ t ^ α * (2 * Lam * barrierIncrease α y - lam * A.indicator (fun _ ↦ 1) y) *
      nlKernel d σ y) = fun y ↦ t ^ α * (2 * Lam * (barrierIncrease α y * nlKernel d σ y) -
        lam * A.indicator (nlKernel d σ) y) := by
    funext y
    by_cases hy : y ∈ A
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy]
      ring
  have hta : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
  have h1 := nonlocalPucciPlus_le_integral hd hσ0 hσ hl.le hlL hadm (g := fun y ↦
    t ^ α * (2 * Lam * barrierIncrease α y - lam * A.indicator (fun _ ↦ 1) y))
    (by rw [hg]; exact (hi1.sub hi2).const_mul _) fun y ↦ by
      have e : secondDiff (fun z ↦ V (x + t • z)) 0 y = secondDiff V x (t • y) := by
        rw [secondDiff_comp_affine, smul_zero, add_zero]
      have b0 : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) y := indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have b1 := secondDiff_exteriorBarrier_le hα.1 hα1 hx hx' hle hVx y
      rw [e]
      refine (pucciPlusFn_mono hl.le hL.le b1).trans ?_
      rw [pucciPlusFn_mul hta]
      refine mul_le_mul_of_nonneg_left ?_ hta
      refine (pucciPlusFn_sub_le_mul hlL (mul_nonneg zero_le_two
        (barrierIncrease_nonneg hα.1.le y)) b0).trans_eq ?_
      ring
  rw [hg, integral_const_mul, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_ball, hsc] at h1
  -- conclusion
  have h3 : (2 * Lam * ∫ y, barrierIncrease α y * nlKernel d σ y) -
      lam * ∫ y in A, nlKernel d σ y ≤ -(lam * c₁ / 2) := by
    have := mul_le_mul_of_nonneg_left hAc hl.le
    linarith
  have hts : 0 < t ^ σ := Real.rpow_pos_of_pos hx σ
  have h4 : t ^ σ ≤ t ^ α :=
    Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by linarith)
  have h5 : t ^ σ * nonlocalPucciPlus σ lam Lam V x ≤ t ^ σ * -((2 - σ) * (lam * c₁ / 2)) := by
    refine h1.trans ?_
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hta) h2.le
    have h7 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (2 - σ) * (lam * c₁ / 2))
    linarith
  exact le_of_mul_le_mul_left h5 hts

/-- **The barrier for the unit ball.** For every `D` there is a continuous function `0 ≤ ζ ≤ 1`
which vanishes on the closed unit ball, is at least `m > 0` outside the ball of radius `2`, and
satisfies `𝓜⁺ ζ ≤ −c` in `{1 < |x| ≤ D}`, in the sense of functions touching from below. -/
theorem exists_exteriorBarrier (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (D : ℝ) :
    ∃ (ζ : E → ℝ) (m c : ℝ), 0 < m ∧ 0 < c ∧ Continuous ζ ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 1 → ζ x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → m ≤ ζ x) ∧
      ∀ (x : E) (V : E → ℝ), 1 < ‖x‖ → ‖x‖ ≤ D → IsNonlocalAdmissible σ V x → (∀ y, V y ≤ ζ y) →
        V x = ζ x → nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  obtain ⟨α, c, hα, hc, h⟩ :=
    exists_nonlocalPucciPlus_exteriorBarrier_le (d := d) hd hσ0 hσ hl hlL
  set m : ℝ := (1 / 4) ^ α with hm
  have hm0 : 0 < m := by positivity
  have h2 : 0 < 2 - σ := by linarith
  set c₁ : ℝ := (|D| + 1) ^ (-((d : ℝ) + σ)) * volume.real (ball (0 : E) 1) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
  refine ⟨exteriorBarrier α, m, min c ((2 - σ) * lam * m * c₁), hm0,
    lt_min hc (by positivity), continuous_exteriorBarrier hα.le, exteriorBarrier_nonneg α,
    fun x ↦ (exteriorBarrier_le hα.le x).trans (Real.rpow_le_one (by norm_num) (by norm_num) hα.le),
    fun x hx ↦ exteriorBarrier_eq_zero hα hx,
    fun x hx ↦ (exteriorBarrier_eq_of_le (by nlinarith)).ge, fun x V hx hxD hV hle hVx ↦ ?_⟩
  rcases le_or_gt (‖x‖ ^ 2 - 1) (1 / 4) with h4 | h4
  · exact (h x V (by nlinarith) h4 hV hle hVx).trans (neg_le_neg (min_le_left _ _))
  -- the maximum of the barrier
  have hVm : V x = m := by rw [hVx, exteriorBarrier_eq_of_le h4.le]
  have hmax : ∀ y, V y ≤ m := fun y ↦ (hle y).trans (exteriorBarrier_le hα.le y)
  have hx11 : 11 / 10 ≤ ‖x‖ := by nlinarith
  have hS : ∀ y ∈ ball x 1, 1 / 10 ≤ ‖y‖ ∧ ‖y‖ ≤ |D| + 1 := fun y hy ↦ by
    have b1 := norm_sub_norm_le y x
    have b2 := norm_sub_norm_le x y
    rw [norm_sub_rev] at b2
    rw [mem_ball, dist_eq_norm] at hy
    exact ⟨by linarith, by linarith [le_abs_self D]⟩
  have h5 := nonlocalPucciPlus_le_of_secondDiff_le hd hσ0 hσ hl.le hlL hV measurableSet_ball
    (integrableOn_nlKernel_of_subset hd hσ0 (by norm_num) fun y hy ↦ (hS y hy).1) (m := m)
    (fun y ↦ by rw [secondDiff, hVm]; linarith [hmax (x + y), hmax (x - y)]) fun y hy ↦ by
      have b1 : V (x - y) ≤ 0 := by
        refine (hle _).trans (exteriorBarrier_eq_zero hα ?_).le
        rw [mem_ball, dist_comm, dist_eq_norm] at hy
        exact hy.le
      rw [secondDiff, hVm]
      linarith [hmax (x + y)]
  have h6 : c₁ ≤ ∫ y in ball x 1, nlKernel d σ y :=
    le_setIntegral_ball_nlKernel hd hσ0 (by norm_num) (fun y hy ↦ (hS y hy).1)
      fun y hy ↦ (hS y hy).2
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (2 - σ) * lam * m)
  linarith [min_le_right c ((2 - σ) * lam * m * c₁)]

/-- **The barrier for a ball** `B_r(a)`: a continuous function `0 ≤ ζ ≤ 1` which vanishes on the
closed ball, is at least `m > 0` outside `B_{2r}(a)`, and satisfies `𝓜⁺ ζ ≤ −c` in
`{r < |x − a| ≤ D}`, in the sense of functions touching from below. The constants do not depend
on `a`. -/
theorem exists_exteriorBarrier_ball (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) {r : ℝ} (hr : 0 < r) (D : ℝ) :
    ∃ m c : ℝ, 0 < m ∧ 0 < c ∧ ∀ a : E, ∃ ζ : E → ℝ, Continuous ζ ∧ (∀ x, 0 ≤ ζ x) ∧
      (∀ x, ζ x ≤ 1) ∧ (∀ x, dist x a ≤ r → ζ x = 0) ∧ (∀ x, 2 * r ≤ dist x a → m ≤ ζ x) ∧
      ∀ (x : E) (V : E → ℝ), r < dist x a → dist x a ≤ D → IsNonlocalAdmissible σ V x →
        (∀ y, V y ≤ ζ y) → V x = ζ x → nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  obtain ⟨ζ, m, c, hm, hc, hζc, h0, h1, hin, hout, hζ⟩ :=
    exists_exteriorBarrier (d := d) hd hσ0 hσ hl hlL (D / r)
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr σ
  refine ⟨m, c / r ^ σ, hm, by positivity, fun a ↦ ?_⟩
  have hn : ∀ x, ‖r⁻¹ • (x - a)‖ = dist x a / r := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, inv_mul_eq_div]
  refine ⟨fun x ↦ ζ (r⁻¹ • (x - a)), by fun_prop,
    fun x ↦ h0 _, fun x ↦ h1 _, fun x hx ↦ hin _ ?_, fun x hx ↦ hout _ ?_,
    fun x V hx hxD hV hle hVx ↦ ?_⟩
  · rwa [hn, div_le_one hr]
  · rwa [hn, le_div_iff₀ hr]
  · set x' := r⁻¹ • (x - a) with hx'
    have hxx : a + r • x' = x := by
      rw [hx', smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hy : ∀ y, r⁻¹ • (a + r • y - a) = y := fun y ↦ by
      rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    have hadm : IsNonlocalAdmissible σ (fun z ↦ V (a + r • z)) x' := by
      obtain ⟨N, hN, hxN, hVN⟩ := hV.contDiff
      refine ⟨hV.weighted.comp_affine hσ0.le a hr, (fun z ↦ a + r • z) ⁻¹' N,
        hN.preimage (by fun_prop), by rwa [mem_preimage, hxx], hVN.comp ?_ fun _ hz ↦ hz⟩
      exact (by fun_prop : ContDiff ℝ 2 fun z : E ↦ a + r • z).contDiffOn
    have h2 := hζ x' _ (by rwa [hn, one_lt_div hr]) (by rw [hn]; gcongr) hadm
      (fun y ↦ (hle _).trans_eq (congrArg ζ (hy y))) (by rw [hxx, hVx])
    rw [nonlocalPucciPlus_comp_affine σ lam Lam V a hr, hxx] at h2
    rw [← neg_div, le_div_iff₀ hrσ, mul_comm]
    exact h2

end EllipticRegularity

import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.Barrier
import PDEResLib.EllipticRegularity.Nonlocal.ViscosityDirichlet.PucciMajorant

/-!
# Barriers at boundary points with an exterior ball

For small `α > 0` and `ℓ > 0` the function `((|x|² − 1)₊)^α`, truncated at the level `ℓ^α`,
satisfies `𝓜⁺_σ ζ ≤ −c` outside the closed unit ball, on bounded sets, in the viscosity sense. It
vanishes on the ball and is continuous, so it is a barrier at the boundary points of a domain which
can be touched by a ball from outside. The numbers `α` and `ℓ` are the same for all orders
`σ ∈ [σ₀, 2)`.

The second difference of `|x|² − 1` is constant and `t ↦ t^α` is concave. At the points where
`t = |x|² − 1` is small, the second differences of the barrier for small displacements `t y` are
therefore at most `α t^α (2 t |y|² − ⟪x, y⟫²)`, and the integral of this bound is negative. For
larger displacements the increase is small with `α`, while on a ball of displacements of size `t`
which lead into the unit ball the barrier drops by `t^α`.

## Main definitions

* `exteriorBarrier ℓ α`: the truncated power `(min ((|x|² − 1)₊) ℓ)^α`.

## Main results

* `secondDiff_exteriorBarrier_le`, `secondDiff_exteriorBarrier_le_inner`: the bounds for the second
  differences.
* `exists_isPucciMajorized_exteriorBarrier`: the inequality `𝓜⁺ ζ ≤ −c` in the integral sense, with
  an exponent which is uniform in the order `σ`.
* `exists_exteriorBarrier`: the barrier for the unit ball.
* `exists_exteriorBarrier_ball`: the barrier for a ball of any radius.
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam ℓ α : ℝ}

/-- The barrier `(min ((|x|² − 1)₊) ℓ)^α`. -/
def exteriorBarrier (ℓ α : ℝ) (x : E) : ℝ := min (max (‖x‖ ^ 2 - 1) 0) ℓ ^ α

/-- The barrier is nonnegative. -/
theorem exteriorBarrier_nonneg (hℓ : 0 ≤ ℓ) (α : ℝ) (x : E) : 0 ≤ exteriorBarrier ℓ α x :=
  Real.rpow_nonneg (le_min (le_max_right _ _) hℓ) α

/-- The barrier is at most `ℓ^α`. -/
theorem exteriorBarrier_le (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (x : E) : exteriorBarrier ℓ α x ≤ ℓ ^ α :=
  Real.rpow_le_rpow (le_min (le_max_right _ _) hℓ) (min_le_right _ _) hα

/-- The barrier vanishes on the closed unit ball. -/
theorem exteriorBarrier_eq_zero (hℓ : 0 ≤ ℓ) (hα : 0 < α) {x : E} (hx : ‖x‖ ≤ 1) :
    exteriorBarrier ℓ α x = 0 := by
  have h : ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [exteriorBarrier, max_eq_right h, min_eq_left hℓ, Real.zero_rpow hα.ne']

/-- The barrier is constant where `|x|² − 1 ≥ ℓ`. -/
theorem exteriorBarrier_eq_of_le {x : E} (hx : ℓ ≤ ‖x‖ ^ 2 - 1) :
    exteriorBarrier ℓ α x = ℓ ^ α := by
  rw [exteriorBarrier, min_eq_right (hx.trans (le_max_left _ _))]

/-- The barrier is `(|x|² − 1)^α` near the unit ball. -/
theorem exteriorBarrier_eq {x : E} (hx : 0 ≤ ‖x‖ ^ 2 - 1) (hx' : ‖x‖ ^ 2 - 1 ≤ ℓ) :
    exteriorBarrier ℓ α x = (‖x‖ ^ 2 - 1) ^ α := by
  rw [exteriorBarrier, max_eq_left hx, min_eq_left hx']

/-- The barrier is at most `b^α` where `|x|² − 1 ≤ b`, `b ≥ 0`. -/
theorem exteriorBarrier_le_rpow (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) {x : E} {b : ℝ} (hb : 0 ≤ b)
    (hx : ‖x‖ ^ 2 - 1 ≤ b) : exteriorBarrier ℓ α x ≤ b ^ α :=
  Real.rpow_le_rpow (le_min (le_max_right _ _) hℓ) ((min_le_left _ _).trans (max_le hx hb)) hα

/-- The barrier is continuous. -/
theorem continuous_exteriorBarrier (hα : 0 ≤ α) : Continuous (exteriorBarrier (d := d) ℓ α) := by
  have h : Continuous fun x : E ↦ min (max (‖x‖ ^ 2 - 1) 0) ℓ := by fun_prop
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

/-- **The second differences of the barrier.** Let `t = |x|² − 1 ∈ (0, ℓ]`, `ℓ ≤ 1/4`, and let
`V` be a function below the barrier which touches it at `x`. Then
`δ(V, x, t y) ≤ t^α (2 h(y) − 1_A(y))`, where `h` is `barrierIncrease α` and `A` is the ball of
radius `1/8` around `2 x / |x|`. -/
theorem secondDiff_exteriorBarrier_le (hℓ : ℓ ≤ 1 / 4) (hα : 0 < α) (hα1 : α ≤ 1) {x : E}
    {V : E → ℝ} (hx : 0 < ‖x‖ ^ 2 - 1) (hxℓ : ‖x‖ ^ 2 - 1 ≤ ℓ)
    (hV : ∀ y, V y ≤ exteriorBarrier ℓ α y) (hVx : V x = exteriorBarrier ℓ α x) (y : E) :
    secondDiff V x ((‖x‖ ^ 2 - 1) • y) ≤ (‖x‖ ^ 2 - 1) ^ α * (2 * barrierIncrease α y -
      (ball ((2 / ‖x‖) • x) (1 / 8)).indicator (fun _ ↦ 1) y) := by
  have hx' : ‖x‖ ^ 2 - 1 ≤ 1 / 4 := hxℓ.trans hℓ
  have hℓ0 : 0 ≤ ℓ := hx.le.trans hxℓ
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
  have hc : V x = t ^ α := by rw [hVx, exteriorBarrier_eq hx.le hxℓ]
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
      exact (hV _).trans (exteriorBarrier_le_rpow hℓ0 hα.le (by positivity) ep.le)
    have b2 : V (x - t • y) ≤ t ^ α * q ^ α := by
      rw [← Real.mul_rpow hx.le hq0]
      exact (hV _).trans (exteriorBarrier_le_rpow hℓ0 hα.le (by positivity) em.le)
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
      refine (hV _).trans (exteriorBarrier_le_rpow hℓ0 hα.le (by positivity) (ep.le.trans ?_))
      exact mul_le_mul_of_nonneg_left (by linarith) hx.le
    by_cases hA : y ∈ ball ((2 / ‖x‖) • x) (1 / 8)
    · -- displacements into the unit ball
      rw [indicator_of_mem hA]
      have b2 : V (x - t • y) ≤ 0 := by
        refine (hV _).trans (exteriorBarrier_eq_zero hℓ0 hα ?_).le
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
        refine (hV _).trans (exteriorBarrier_le_rpow hℓ0 hα.le (by positivity) (em.le.trans ?_))
        exact mul_le_mul_of_nonneg_left (by linarith) hx.le
      nlinarith

/-- Strict concavity of small powers: `(1 + z)^α ≤ 1 + α z − α z² / 8` for `|z| ≤ 1/2`,
`α ≤ 1/2`. -/
theorem one_add_rpow_le_sub_sq (hα : 0 ≤ α) (hα1 : α ≤ 1 / 2) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    (1 + z) ^ α ≤ 1 + α * z - α * z ^ 2 / 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h0 : 0 ≤ 1 + z := by linarith
  have h3 : √(1 + z) ≤ 1 + z / 2 - z ^ 2 / 16 := by
    refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
    nlinarith [mul_nonneg (sq_nonneg z) (by linarith : (0 : ℝ) ≤ 1 / 8 - z / 16),
      sq_nonneg (z ^ 2)]
  have h4 := rpow_one_add_le_one_add_mul_self (s := √(1 + z) - 1) (p := 2 * α)
    (by linarith [Real.sqrt_nonneg (1 + z)]) (by linarith) (by linarith)
  rw [add_sub_cancel, Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt h0] at h4
  nlinarith

/-- **The second differences of the barrier for small displacements**, with the gain from the strict
concavity of the power: `δ(V, x, t y) ≤ α t^α (2 t |y|² − ⟪x, y⟫²)` for `|y| < 1/8`. -/
theorem secondDiff_exteriorBarrier_le_inner (hℓ : ℓ ≤ 1 / 4) (hα : 0 ≤ α) (hα1 : α ≤ 1 / 2) {x : E}
    {V : E → ℝ} (hx : 0 < ‖x‖ ^ 2 - 1) (hxℓ : ‖x‖ ^ 2 - 1 ≤ ℓ)
    (hV : ∀ y, V y ≤ exteriorBarrier ℓ α y) (hVx : V x = exteriorBarrier ℓ α x) {y : E}
    (hy : ‖y‖ < 1 / 8) :
    secondDiff V x ((‖x‖ ^ 2 - 1) • y) ≤ (‖x‖ ^ 2 - 1) ^ α *
      (2 * α * ((‖x‖ ^ 2 - 1) * ‖y‖ ^ 2) - α * inner ℝ x y ^ 2) := by
  have hℓ0 : 0 ≤ ℓ := hx.le.trans hxℓ
  set t := ‖x‖ ^ 2 - 1 with ht
  have ht4 : t ≤ 1 / 4 := hxℓ.trans hℓ
  have hxn : ‖x‖ ≤ 9 / 8 := by nlinarith [norm_nonneg x]
  have ht0 : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
  have hy0 := norm_nonneg y
  have hin : |inner ℝ x y| ≤ 9 / 8 * (1 / 8) := (abs_real_inner_le_norm x y).trans (by gcongr)
  have hab := abs_le.1 hin
  have hs0 : 0 ≤ t * ‖y‖ ^ 2 := by positivity
  have hs1 : t * ‖y‖ ^ 2 ≤ 1 / 4 * (1 / 8) ^ 2 := by gcongr
  set s : ℝ := inner ℝ x y
  set τ : ℝ := t * ‖y‖ ^ 2
  have ep : ‖x + t • y‖ ^ 2 - 1 = t * (1 + (2 * s + τ)) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hx.le, ht]
    ring
  have em : ‖x - t • y‖ ^ 2 - 1 = t * (1 + (-(2 * s) + τ)) := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hx.le, ht]
    ring
  have hz1 : |2 * s + τ| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hz2 : |-(2 * s) + τ| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have key : ∀ (w : E) (z : ℝ), |z| ≤ 1 / 2 → ‖w‖ ^ 2 - 1 = t * (1 + z) →
      V w ≤ t ^ α * (1 + α * z - α * z ^ 2 / 8) := fun w z hz hw ↦ by
    have h0 : 0 ≤ 1 + z := by linarith [(abs_le.1 hz).1]
    refine (hV w).trans ((exteriorBarrier_le_rpow hℓ0 hα (by positivity) hw.le).trans ?_)
    rw [Real.mul_rpow hx.le h0]
    exact mul_le_mul_of_nonneg_left (one_add_rpow_le_sub_sq hα hα1 hz) ht0
  have b1 := key _ _ hz1 ep
  have b2 := key _ _ hz2 em
  rw [secondDiff, show V x = t ^ α by rw [hVx, exteriorBarrier_eq hx.le hxℓ]]
  have b3 : 0 ≤ t ^ α * (α * τ ^ 2) := by positivity
  linarith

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

/-- For displacements `|y| ≥ 1/8` the kernels of the orders `σ ∈ [σ₀, 2]` are at most a multiple of
the kernel of the order `σ₀`. -/
theorem nlKernel_le_mul_of_le_norm {σ₀ : ℝ} (h₀ : σ₀ ≤ σ) (h₂ : σ ≤ 2) (hσ₀ : 0 ≤ σ₀) {y : E}
    (hy : 1 / 8 ≤ ‖y‖) : nlKernel d σ y ≤ 64 * nlKernel d σ₀ y := by
  have hy0 : 0 < ‖y‖ := by linarith
  have h1 : nlKernel d σ y = ‖y‖ ^ (-(σ - σ₀)) * nlKernel d σ₀ y := by
    rw [nlKernel, nlKernel, ← Real.rpow_add hy0]
    congr 1
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ₀ y)
  calc ‖y‖ ^ (-(σ - σ₀)) ≤ (1 / 8) ^ (-(σ - σ₀)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)
    _ ≤ (1 / 8) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = 64 := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num

/-! ### The barrier -/

/-- The integral of the bound for small displacements is nonpositive if the level `ℓ` is small. -/
private theorem integral_inner_gain_nonpos (hd : 0 < d) (hσ : σ < 2) (hl : 0 < lam) (hL : 0 < Lam)
    (hℓ : ℓ ≤ lam / (2 * d * Lam)) {x : E} (hx : 1 ≤ ‖x‖) :
    2 * Lam * ℓ * (∫ y in ball (0 : E) (1 / 8), ‖y‖ ^ 2 * nlKernel d σ y) -
      lam * ∫ y in ball (0 : E) (1 / 8), inner ℝ x y ^ 2 * nlKernel d σ y ≤ 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < ‖x‖ := by linarith
  set M := ∫ y in ball (0 : E) (1 / 8), ‖y‖ ^ 2 * nlKernel d σ y
  have hM : 0 ≤ M := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (nlKernel_nonneg σ y)
  have h1 := integral_inner_sq_kernel (d := d) hd hσ (by norm_num : (0 : ℝ) < 1 / 8)
    (e := ‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])
  have h2 : ∀ y : E, inner ℝ (‖x‖⁻¹ • x) y ^ 2 * nlKernel d σ y =
      (‖x‖⁻¹) ^ 2 * (inner ℝ x y ^ 2 * nlKernel d σ y) := fun y ↦ by
    rw [real_inner_smul_left]
    ring
  simp only [h2] at h1
  rw [integral_const_mul, inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h1
  rw [h1]
  have h3 : 2 * Lam * ℓ ≤ lam * (1 / d) := by
    rw [le_div_iff₀ (by positivity)] at hℓ
    rw [mul_one_div, le_div_iff₀ hd']
    linarith
  have h4 : lam * (1 / d) * M ≤ lam * (‖x‖ ^ 2 * (1 / d * M)) := by
    have h5 : 0 ≤ 1 / d * M := by positivity
    have h6 : 1 / d * M ≤ ‖x‖ ^ 2 * (1 / d * M) := le_mul_of_one_le_left h5 (one_le_pow₀ hx)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 hl.le
  linarith [mul_le_mul_of_nonneg_right h3 hM]

/-- **The barrier near the ball**, uniformly in the order: for small `α` and `ℓ`,
`𝓜⁺ ζ(x) ≤ −(2 − σ) c` in the integral sense at the points `x` with `0 < |x|² − 1 ≤ ℓ`, for all
orders `σ ∈ [σ₀, 2)`. -/
theorem exists_isPucciMajorized_exteriorBarrier_near (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ℓ α c : ℝ, 0 < ℓ ∧ ℓ ≤ 1 / 4 ∧ 0 < α ∧ 0 < c ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ x : E,
      0 < ‖x‖ ^ 2 - 1 → ‖x‖ ^ 2 - 1 ≤ ℓ →
      IsPucciMajorized σ lam Lam (exteriorBarrier ℓ α) x ((2 - σ) * c) := by
  set c₁ : ℝ := 3 ^ (-((d : ℝ) + 2)) * volume.real (ball (0 : E) (1 / 8)) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)
  have hL : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set s₀ : ℝ := min σ₀ 1
  have hs₀ : 0 < s₀ := lt_min hσ₀ one_pos
  have hs₀2 : s₀ < 2 := (min_le_right _ _).trans_lt one_lt_two
  have hlim := (tendsto_integral_barrierIncrease (d := d) hd hs₀ hs₀2).const_mul (128 * Lam)
  rw [mul_zero] at hlim
  have hα₀ : 0 < min (1 / 2) (s₀ / 4) := lt_min (by norm_num) (by positivity)
  obtain ⟨α, hαI, hα⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : 0 < lam * c₁ / 2))).and
    (Ioo_mem_nhdsGT hα₀)).exists
  have hα1 : α ≤ 1 / 2 := hα.2.le.trans (min_le_left _ _)
  have hα₂ : α ≤ s₀ / 4 := hα.2.le.trans (min_le_right _ _)
  set ℓ : ℝ := min (1 / 4) (lam / (2 * d * Lam))
  have hℓ4 : ℓ ≤ 1 / 4 := min_le_left _ _
  refine ⟨ℓ, α, lam * c₁ / 2, lt_min (by norm_num) (by positivity), hℓ4, hα.1, by positivity,
    fun σ hσσ₀ hσ x hx hx' ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have h2 : 0 < 2 - σ := by linarith
  set B := ball (0 : E) (1 / 8)
  -- the integral of the increase over large displacements, uniformly in the order
  have hle : ∀ y ∈ Bᶜ, barrierIncrease α y * nlKernel d σ y ≤
      64 * (barrierIncrease α y * nlKernel d s₀ y) := fun y hy ↦ by
    have h1 := mul_le_mul_of_nonneg_left (nlKernel_le_mul_of_le_norm (d := d)
      ((min_le_left σ₀ 1).trans hσσ₀) hσ.le hs₀.le (y := y) (by simpa [B] using hy))
      (barrierIncrease_nonneg hα.1.le y)
    linarith
  have j₀ := (integrable_barrierIncrease (d := d) hd hs₀ hs₀2 hα.1.le (by linarith)
    hα₂).const_mul 64
  have hfar : IntegrableOn (fun y ↦ barrierIncrease α y * nlKernel d σ y) Bᶜ := by
    refine j₀.integrableOn.mono' ((measurable_barrierIncrease α).mul
      (measurable_nlKernel σ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (barrierIncrease_nonneg hα.1.le y) (nlKernel_nonneg σ y))]
    exact hle y hy
  have hαI' : 2 * Lam * ∫ y in Bᶜ, barrierIncrease α y * nlKernel d σ y ≤ lam * c₁ / 2 := by
    have h1 := (setIntegral_mono_on hfar j₀.integrableOn measurableSet_ball.compl hle).trans
      (setIntegral_le_integral j₀ (.of_forall fun y ↦ mul_nonneg (by norm_num)
        (mul_nonneg (barrierIncrease_nonneg hα.1.le y) (nlKernel_nonneg s₀ y))))
    rw [integral_const_mul] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Lam)]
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
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith)) measureReal_nonneg) (le_setIntegral_ball_nlKernel hd hσ0 one_pos
        (fun y hy ↦ (hAn y hy).1) fun y hy ↦ (hAn y hy).2)
  have hsq := integrableOn_ball_kernel_sq (d := d) hd hσ (by norm_num : (0 : ℝ) < 1 / 8)
  have hin : IntegrableOn (fun y : E ↦ inner ℝ x y ^ 2 * nlKernel d σ y) B := by
    refine (hsq.const_mul (‖x‖ ^ 2)).mono' (((by fun_prop : Continuous fun y : E ↦
      inner ℝ x y ^ 2).measurable.mul (measurable_nlKernel σ)).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nlKernel_nonneg σ y)), ← mul_assoc,
      ← mul_pow, ← sq_abs (inner ℝ x y)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm x y) 2) (nlKernel_nonneg σ y)
  -- the majorant
  set g : E → ℝ := fun y ↦ 2 * Lam * Bᶜ.indicator (barrierIncrease α) y -
    lam * A.indicator (fun _ ↦ 1) y + α * (2 * Lam * ℓ * B.indicator (fun y ↦ ‖y‖ ^ 2) y -
      lam * B.indicator (fun y ↦ inner ℝ x y ^ 2) y) with hgdef
  have i1 := ((integrable_indicator_iff measurableSet_ball.compl).2 hfar).const_mul (2 * Lam)
  have i2 := ((integrable_indicator_iff measurableSet_ball).2 hAi).const_mul lam
  have i3 := ((integrable_indicator_iff measurableSet_ball).2 hsq).const_mul (2 * Lam * ℓ)
  have i4 := ((integrable_indicator_iff measurableSet_ball).2 hin).const_mul lam
  have hmul : ∀ (s : Set E) (f : E → ℝ) (y : E),
      s.indicator f y * nlKernel d σ y = s.indicator (fun y ↦ f y * nlKernel d σ y) y :=
    fun s f y ↦ by by_cases hy : y ∈ s <;> simp [hy]
  have hg : (fun y ↦ t ^ α * g y * nlKernel d σ y) = fun y ↦ t ^ α *
      (2 * Lam * Bᶜ.indicator (fun y ↦ barrierIncrease α y * nlKernel d σ y) y -
        lam * A.indicator (nlKernel d σ) y +
        α * (2 * Lam * ℓ * B.indicator (fun y ↦ ‖y‖ ^ 2 * nlKernel d σ y) y -
          lam * B.indicator (fun y ↦ inner ℝ x y ^ 2 * nlKernel d σ y) y)) := by
    funext y
    have e := hmul A (fun _ ↦ 1) y
    simp only [one_mul] at e
    rw [← hmul, ← hmul, ← hmul, ← e, hgdef]
    ring
  have hta : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
  -- the inequality at the unit scale
  have h1 : IsPucciMajorized σ lam Lam (fun z ↦ exteriorBarrier ℓ α (x + t • z)) 0
      (t ^ α * ((2 - σ) * (lam * c₁ / 2))) := by
    refine ⟨fun y ↦ t ^ α * g y, by rw [hg]; exact
      ((i1.sub i2).add ((i3.sub i4).const_mul α)).const_mul _, fun y ↦ ?_, ?_⟩
    · have e : secondDiff (fun z ↦ exteriorBarrier ℓ α (x + t • z)) 0 y =
          secondDiff (exteriorBarrier ℓ α) x (t • y) := by
        rw [secondDiff_comp_affine, smul_zero, add_zero]
      rw [e]
      by_cases hy : y ∈ B
      · have hyA : y ∉ A := fun h ↦ by
          have := (hAn y h).1
          have := mem_ball_zero_iff.1 hy
          linarith
        have b1 := secondDiff_exteriorBarrier_le_inner hℓ4 hα.1.le hα1 hx hx' (fun _ ↦ le_rfl) rfl
          (mem_ball_zero_iff.1 hy)
        refine (pucciPlusFn_mono hl.le hL.le b1).trans ?_
        rw [pucciPlusFn_mul hta]
        refine mul_le_mul_of_nonneg_left ?_ hta
        have hα0 := hα.1.le
        refine (pucciPlusFn_sub_le_mul hlL (by positivity) (by positivity)).trans ?_
        have b2 : t * ‖y‖ ^ 2 ≤ ℓ * ‖y‖ ^ 2 := by gcongr
        have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ Lam * (2 * α))
        simp only [hgdef, indicator_of_notMem hyA, indicator_of_mem hy,
          indicator_of_notMem (notMem_compl_iff.2 hy)]
        linarith
      · have b0 : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) y := indicator_nonneg (fun _ _ ↦ zero_le_one) y
        have b1 := secondDiff_exteriorBarrier_le hℓ4 hα.1 (by linarith) hx hx'
          (fun _ ↦ le_rfl) rfl y
        refine (pucciPlusFn_mono hl.le hL.le b1).trans ?_
        rw [pucciPlusFn_mul hta]
        refine mul_le_mul_of_nonneg_left ?_ hta
        refine (pucciPlusFn_sub_le_mul hlL (mul_nonneg zero_le_two
          (barrierIncrease_nonneg hα.1.le y)) b0).trans_eq ?_
        simp only [hgdef, indicator_of_notMem hy, indicator_of_mem (mem_compl hy)]
        ring
    · have e1 := integral_add (i1.sub i2) ((i3.sub i4).const_mul α)
      have e2 := integral_sub i1 i2
      have e3 := integral_sub i3 i4
      simp only [Pi.sub_apply] at e1 e2 e3
      rw [hg, integral_const_mul, e1, e2, integral_const_mul α, e3, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator measurableSet_ball.compl, integral_indicator measurableSet_ball,
        integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
      have g1 := integral_inner_gain_nonpos hd hσ hl hL (min_le_right _ _ : ℓ ≤ _) hx1.le
      have g2 := mul_nonpos_of_nonneg_of_nonpos hα.1.le g1
      have g3 := mul_le_mul_of_nonneg_left hAc hl.le
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
        2 * Lam * (∫ y in Bᶜ, barrierIncrease α y * nlKernel d σ y) -
          lam * (∫ y in A, nlKernel d σ y) + α * (2 * Lam * ℓ *
            (∫ y in B, ‖y‖ ^ 2 * nlKernel d σ y) - lam * ∫ y in B, inner ℝ x y ^ 2 *
              nlKernel d σ y) ≤ -(lam * c₁ / 2)) hta) h2.le
      linarith
  -- rescaling
  have hs₀σ : s₀ ≤ σ := (min_le_left _ _).trans hσσ₀
  have h4 : t ^ σ ≤ t ^ α := Real.rpow_le_rpow_of_exponent_ge hx (by linarith) (by linarith)
  have h5 := h1.of_comp_affine hx
  rw [smul_zero, add_zero] at h5
  refine h5.mono ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hx σ), mul_comm]
  gcongr

/-- **The barrier near the ball**: for small `α` and `ℓ`, `𝓜⁺ V(x) ≤ −c` for the functions `V`
below the barrier which touch it at a point `x` with `0 < |x|² − 1 ≤ ℓ`. -/
theorem exists_nonlocalPucciPlus_exteriorBarrier_le (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ℓ α c : ℝ, 0 < ℓ ∧ 0 < α ∧ 0 < c ∧ ∀ (x : E) (V : E → ℝ), 0 < ‖x‖ ^ 2 - 1 →
      ‖x‖ ^ 2 - 1 ≤ ℓ → IsNonlocalAdmissible σ V x → (∀ y, V y ≤ exteriorBarrier ℓ α y) →
      V x = exteriorBarrier ℓ α x → nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  obtain ⟨ℓ, α, c, hℓ, -, hα, hc, h⟩ :=
    exists_isPucciMajorized_exteriorBarrier_near (d := d) hd hσ0 hl hlL
  exact ⟨ℓ, α, (2 - σ) * c, hℓ, hα, mul_pos (by linarith) hc, fun x V hx hx' hV hle hVx ↦
    (h σ le_rfl hσ x hx hx').nonlocalPucciPlus_le hd hσ0 hσ hl.le hlL hV hle hVx⟩

/-- **The barrier for the unit ball**, uniformly in the order: with small numbers `ℓ` and `α`
which are the same for all `σ ∈ [σ₀, 2)`, the function `exteriorBarrier ℓ α` satisfies `𝓜⁺ ζ ≤ −c`
in `{1 < |x| ≤ D}` in the integral sense. -/
theorem exists_isPucciMajorized_exteriorBarrier (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ℓ α : ℝ, 0 < ℓ ∧ ℓ ≤ 1 / 4 ∧ 0 < α ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ D : ℝ, ∃ c : ℝ, 0 < c ∧
      ∀ x : E, 1 < ‖x‖ → ‖x‖ ≤ D → IsPucciMajorized σ lam Lam (exteriorBarrier ℓ α) x c := by
  obtain ⟨ℓ, α, c, hℓ, hℓ4, hα, hc, h⟩ :=
    exists_isPucciMajorized_exteriorBarrier_near (d := d) hd hσ₀ hl hlL
  refine ⟨ℓ, α, hℓ, hℓ4, hα, fun σ hσσ₀ hσ D ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  replace h := h σ hσσ₀ hσ
  set m : ℝ := ℓ ^ α with hm
  have hm0 : 0 < m := by positivity
  have h2 : 0 < 2 - σ := by linarith
  set c₁ : ℝ := (|D| + 1) ^ (-((d : ℝ) + σ)) * volume.real (ball (0 : E) 1) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
  refine ⟨min ((2 - σ) * c) ((2 - σ) * lam * m * c₁), lt_min (by positivity) (by positivity),
    fun x hx hxD ↦ ?_⟩
  rcases le_or_gt (‖x‖ ^ 2 - 1) ℓ with h4 | h4
  · exact (h x (by nlinarith) h4).mono (min_le_left _ _)
  -- the maximum of the barrier
  set V := exteriorBarrier (d := d) ℓ α
  have hVm : V x = m := exteriorBarrier_eq_of_le h4.le
  have hmax : ∀ y, V y ≤ m := fun y ↦ exteriorBarrier_le hℓ.le hα.le y
  have hx11 : 1 + ℓ / 3 ≤ ‖x‖ := by nlinarith
  have hS : ∀ y ∈ ball x 1, ℓ / 3 ≤ ‖y‖ ∧ ‖y‖ ≤ |D| + 1 := fun y hy ↦ by
    have b1 := norm_sub_norm_le y x
    have b2 := norm_sub_norm_le x y
    rw [norm_sub_rev] at b2
    rw [mem_ball, dist_eq_norm] at hy
    exact ⟨by linarith, by linarith [le_abs_self D]⟩
  have h5 := isPucciMajorized_of_secondDiff_le (ζ := V) (x := x) (Lam := Lam) hl.le
    measurableSet_ball
    (integrableOn_nlKernel_of_subset hd hσ0 (by positivity) fun y hy ↦ (hS y hy).1) (m := m)
    (fun y ↦ by rw [secondDiff, hVm]; linarith [hmax (x + y), hmax (x - y)]) fun y hy ↦ by
      have b1 : V (x - y) ≤ 0 := by
        refine (exteriorBarrier_eq_zero hℓ.le hα ?_).le
        rw [mem_ball, dist_comm, dist_eq_norm] at hy
        exact hy.le
      rw [secondDiff, hVm]
      linarith [hmax (x + y)]
  have h6 : c₁ ≤ ∫ y in ball x 1, nlKernel d σ y :=
    le_setIntegral_ball_nlKernel hd hσ0 (by positivity) (fun y hy ↦ (hS y hy).1)
      fun y hy ↦ (hS y hy).2
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (2 - σ) * lam * m)
  exact h5.mono ((min_le_right _ _).trans h7)

/-- **The barrier for the unit ball.** For every `D` there is a continuous function `0 ≤ ζ ≤ 1`
which vanishes on the closed unit ball, is at least `m > 0` outside the ball of radius `2`, and
satisfies `𝓜⁺ ζ ≤ −c` in `{1 < |x| ≤ D}`, in the sense of functions touching from below. -/
theorem exists_exteriorBarrier (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) (hl : 0 < lam)
    (hlL : lam ≤ Lam) (D : ℝ) :
    ∃ (ζ : E → ℝ) (m c : ℝ), 0 < m ∧ 0 < c ∧ Continuous ζ ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 1 → ζ x = 0) ∧ (∀ x, 2 ≤ ‖x‖ → m ≤ ζ x) ∧
      ∀ (x : E) (V : E → ℝ), 1 < ‖x‖ → ‖x‖ ≤ D → IsNonlocalAdmissible σ V x → (∀ y, V y ≤ ζ y) →
        V x = ζ x → nonlocalPucciPlus σ lam Lam V x ≤ -c := by
  obtain ⟨ℓ, α, hℓ, hℓ4, hα, h⟩ :=
    exists_isPucciMajorized_exteriorBarrier (d := d) hd hσ0 hl hlL
  obtain ⟨c, hc, h⟩ := h σ le_rfl hσ D
  exact ⟨exteriorBarrier ℓ α, ℓ ^ α, c, by positivity, hc, continuous_exteriorBarrier hα.le,
    exteriorBarrier_nonneg hℓ.le α,
    fun x ↦ (exteriorBarrier_le hℓ.le hα.le x).trans (Real.rpow_le_one hℓ.le (by linarith) hα.le),
    fun x hx ↦ exteriorBarrier_eq_zero hℓ.le hα hx,
    fun x hx ↦ (exteriorBarrier_eq_of_le (by nlinarith)).ge, fun x V hx hxD hV hle hVx ↦
      (h x hx hxD).nonlocalPucciPlus_le hd hσ0 hσ hl.le hlL hV hle hVx⟩

/-- **Scaling of the extremal inequality for functions touching from below**: from `ζ` to the
function `ζ((x − a)/r)`. -/
theorem nonlocalPucciPlus_le_of_touch_comp_affine (hσ0 : 0 ≤ σ) {ζ : E → ℝ} {a x : E} {r c : ℝ}
    (hr : 0 < r) (hζ : ∀ V : E → ℝ, IsNonlocalAdmissible σ V (r⁻¹ • (x - a)) → (∀ y, V y ≤ ζ y) →
      V (r⁻¹ • (x - a)) = ζ (r⁻¹ • (x - a)) →
        nonlocalPucciPlus σ lam Lam V (r⁻¹ • (x - a)) ≤ -c)
    {V : E → ℝ} (hV : IsNonlocalAdmissible σ V x) (hle : ∀ y, V y ≤ ζ (r⁻¹ • (y - a)))
    (hVx : V x = ζ (r⁻¹ • (x - a))) : nonlocalPucciPlus σ lam Lam V x ≤ -(c / r ^ σ) := by
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr σ
  set x' := r⁻¹ • (x - a) with hx'
  have hxx : a + r • x' = x := by
    rw [hx', smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hy : ∀ y, r⁻¹ • (a + r • y - a) = y := fun y ↦ by
    rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hadm : IsNonlocalAdmissible σ (fun z ↦ V (a + r • z)) x' := by
    obtain ⟨N, hN, hxN, hVN⟩ := hV.contDiff
    refine ⟨hV.weighted.comp_affine hσ0 a hr, (fun z ↦ a + r • z) ⁻¹' N,
      hN.preimage (by fun_prop), by rwa [mem_preimage, hxx], hVN.comp ?_ fun _ hz ↦ hz⟩
    exact (by fun_prop : ContDiff ℝ 2 fun z : E ↦ a + r • z).contDiffOn
  have h2 := hζ _ hadm
    (fun y ↦ (hle _).trans_eq (congrArg ζ (hy y))) (by rw [hxx, hVx])
  rw [nonlocalPucciPlus_comp_affine σ lam Lam V a hr, hxx] at h2
  rw [← neg_div, le_div_iff₀ hrσ, mul_comm]
  exact h2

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
  · exact nonlocalPucciPlus_le_of_touch_comp_affine hσ0.le hr (fun V' hV' hle' hVx' ↦
      hζ _ V' (by rwa [hn, one_lt_div hr]) (by rw [hn]; gcongr) hV' hle' hVx') hV hle hVx

end EllipticRegularity

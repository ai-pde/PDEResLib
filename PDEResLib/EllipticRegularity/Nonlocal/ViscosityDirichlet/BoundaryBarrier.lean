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

/-- **The second differences of the barrier in terms of its argument.** Let `t = |x|² − 1 ∈ (0, ℓ]`,
and let `V` be a function below the barrier which touches it at `x`. Since
`|x ± t y|² − 1 = t (1 ± 2 ⟪x, y⟫ + t |y|²)`, upper bounds `P`, `Q` of the two factors give
`δ(V, x, t y) ≤ t^α (P^α + Q^α − 2)`. -/
theorem secondDiff_exteriorBarrier_le_rpow (hα : 0 ≤ α) {x : E} {V : E → ℝ}
    (hx : 0 < ‖x‖ ^ 2 - 1) (hxℓ : ‖x‖ ^ 2 - 1 ≤ ℓ) (hV : ∀ y, V y ≤ exteriorBarrier ℓ α y)
    (hVx : V x = exteriorBarrier ℓ α x) {y : E} {P Q : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hP : 1 + 2 * inner ℝ x y + (‖x‖ ^ 2 - 1) * ‖y‖ ^ 2 ≤ P)
    (hQ : 1 - 2 * inner ℝ x y + (‖x‖ ^ 2 - 1) * ‖y‖ ^ 2 ≤ Q) :
    secondDiff V x ((‖x‖ ^ 2 - 1) • y) ≤ (‖x‖ ^ 2 - 1) ^ α * (P ^ α + Q ^ α - 2) := by
  have key {z : E} {X : ℝ} (hX0 : 0 ≤ X)
      (hX : 1 + 2 * inner ℝ x z + (‖x‖ ^ 2 - 1) * ‖z‖ ^ 2 ≤ X) :
      V (x + (‖x‖ ^ 2 - 1) • z) ≤ (‖x‖ ^ 2 - 1) ^ α * X ^ α := by
    rw [← Real.mul_rpow hx.le hX0]
    refine (hV _).trans (exteriorBarrier_le_rpow (hx.le.trans hxℓ) hα (by positivity)
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hX hx.le)))
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hx.le]
    ring
  have h2 := key (z := -y) hQ0 (by rw [inner_neg_right, norm_neg]; linarith)
  rw [smul_neg, ← sub_eq_add_neg] at h2
  rw [secondDiff, hVx, exteriorBarrier_eq hx.le hxℓ]
  linarith [key hP0 hP]

/-- The point `2 x / |x|` has norm `2`. -/
private theorem norm_two_div_smul {x : E} (hx : 0 < ‖x‖) : ‖(2 / ‖x‖) • x‖ = 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']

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
  have key {P Q : ℝ} := secondDiff_exteriorBarrier_le_rpow hα.le hx hxℓ hV hVx (y := y) (P := P)
    (Q := Q)
  have hx1 : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
  have h2 := norm_two_div_smul (zero_lt_one.trans hx1)
  have hin : |inner ℝ x y| ≤ 9 / 8 * ‖y‖ := (abs_real_inner_le_norm x y).trans
    (by gcongr; nlinarith [norm_nonneg x])
  have hab := abs_le.1 hin
  have hy0 := norm_nonneg y
  set t := ‖x‖ ^ 2 - 1
  have hty : t * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hty0 : 0 ≤ t * ‖y‖ ^ 2 := by positivity
  have ht0 : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
  by_cases hy : ‖y‖ < 1 / 8
  · -- small displacements: concavity
    have hA : y ∉ ball ((2 / ‖x‖) • x) (1 / 8) := fun h ↦ by
      linarith [norm_sub_norm_le ((2 / ‖x‖) • x) y, mem_ball_iff_norm'.1 h]
    rw [indicator_of_notMem hA, barrierIncrease, ite_eq_left hy]
    refine (key (by linarith) (by linarith) le_rfl le_rfl).trans
      (mul_le_mul_of_nonneg_left ?_ ht0)
    have c1 := rpow_one_add_le_one_add_mul_self (s := 2 * inner ℝ x y + t * ‖y‖ ^ 2) (p := α)
      (by linarith) hα.le hα1
    have c2 := rpow_one_add_le_one_add_mul_self (s := -(2 * inner ℝ x y) + t * ‖y‖ ^ 2) (p := α)
      (by linarith) hα.le hα1
    rw [← add_assoc] at c1 c2
    rw [← sub_eq_add_neg] at c2
    nlinarith
  · -- large displacements
    rw [barrierIncrease, ite_eq_right hy]
    have hX0 : 0 ≤ 1 + 4 * ‖y‖ + ‖y‖ ^ 2 := by positivity
    by_cases hA : y ∈ ball ((2 / ‖x‖) • x) (1 / 8)
    · -- displacements into the unit ball
      rw [indicator_of_mem hA]
      have hA' := mem_ball_iff_norm.1 hA
      have h3 : 15 / 8 * ‖x‖ ≤ inner ℝ x y := by
        have e : inner ℝ x y = 2 * ‖x‖ + inner ℝ x (y - (2 / ‖x‖) • x) := by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
          ring
        rw [e]
        linarith [(abs_le.1 ((abs_real_inner_le_norm x (y - (2 / ‖x‖) • x)).trans
          (mul_le_mul_of_nonneg_left hA'.le (norm_nonneg x)))).1]
      have h6 : t * ‖y‖ ^ 2 ≤ 1 / 4 * (17 / 8) ^ 2 := by
        gcongr
        linarith [norm_sub_norm_le y ((2 / ‖x‖) • x)]
      have h7 := key hX0 le_rfl (by linarith) (by linarith)
      rw [Real.zero_rpow hα.ne'] at h7
      have h8 : 1 ≤ (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α := Real.one_le_rpow (by nlinarith) hα.le
      exact h7.trans (mul_le_mul_of_nonneg_left (by linarith) ht0)
    · rw [indicator_of_notMem hA]
      exact (key hX0 hX0 (by linarith) (by linarith)).trans_eq (by ring)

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
  have ht4 : ‖x‖ ^ 2 - 1 ≤ 1 / 4 := hxℓ.trans hℓ
  have key {P Q : ℝ} := secondDiff_exteriorBarrier_le_rpow hα hx hxℓ hV hVx (y := y) (P := P)
    (Q := Q)
  have hin : |inner ℝ x y| ≤ 9 / 8 * (1 / 8) := (abs_real_inner_le_norm x y).trans
    (by gcongr; nlinarith [norm_nonneg x])
  have hab := abs_le.1 hin
  set t := ‖x‖ ^ 2 - 1
  have hs0 : 0 ≤ t * ‖y‖ ^ 2 := by positivity
  have hs1 : t * ‖y‖ ^ 2 ≤ 1 / 4 * (1 / 8) ^ 2 := by gcongr
  set s : ℝ := inner ℝ x y
  set τ : ℝ := t * ‖y‖ ^ 2
  refine (key (P := 1 + (2 * s + τ)) (Q := 1 + (-(2 * s) + τ)) (by linarith) (by linarith)
    (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le α))
  have b1 := one_add_rpow_le_sub_sq hα hα1 (z := 2 * s + τ) (abs_le.2 ⟨by linarith, by linarith⟩)
  have b2 := one_add_rpow_le_sub_sq hα hα1 (z := -(2 * s) + τ)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith [(by positivity : 0 ≤ α * τ ^ 2)]

/-! ### The integral of the increase -/

/-- A bound of the increase times the kernel, uniform for small exponents. -/
def barrierIncreaseBound (d : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun y ↦ ‖y‖ ^ 2) y * nlKernel d σ y +
    100 ^ (σ / 4) *
      (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))ᶜ.indicator (nlKernel d (σ / 2)) y

/-- The uniform bound of the increase is integrable. -/
theorem integrable_barrierIncreaseBound (hd : 0 < d) (hσ0 : 0 < σ) (hσ : σ < 2) :
    Integrable (barrierIncreaseBound d σ) :=
  (integrable_indicator_ball_kernel_sq hd hσ one_pos).add
    (((integrable_indicator_iff measurableSet_ball.compl).2
      (integrableOn_compl_ball_kernel hd (by positivity) (by norm_num))).const_mul _)

/-- The uniform bound of the increase, for exponents `α ≤ min 1 (σ / 4)`. -/
theorem barrierIncrease_mul_le (hσ0 : 0 < σ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hα2 : α ≤ σ / 4) (y : E) :
    ‖barrierIncrease α y * nlKernel d σ y‖ ≤ barrierIncreaseBound d σ y := by
  have hk := nlKernel_nonneg σ y
  rw [Real.norm_of_nonneg (mul_nonneg (barrierIncrease_nonneg hα y) hk), barrierIncrease,
    barrierIncreaseBound]
  by_cases hy : ‖y‖ < 1 / 8
  · rw [ite_eq_left hy, indicator_of_mem (mem_ball_zero_iff.2 (by linarith)),
      indicator_of_notMem (by simpa using hy), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hα1) hk
  · have hyp : 0 < ‖y‖ := by linarith
    rw [ite_eq_right hy, indicator_of_mem (s := (ball (0 : E) (1 / 8))ᶜ) (by simpa using hy)]
    have h3 : (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α ≤ 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) := by
      calc (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ α ≤ (1 + 4 * ‖y‖ + ‖y‖ ^ 2) ^ (σ / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) hα2
        _ ≤ (100 * ‖y‖ ^ 2) ^ (σ / 4) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_two,
              ← Real.rpow_mul hyp.le]
            ring_nf
    calc _ ≤ 100 ^ (σ / 4) * ‖y‖ ^ (σ / 2) * nlKernel d σ y :=
          mul_le_mul_of_nonneg_right (by linarith) hk
      _ = 100 ^ (σ / 4) * nlKernel d (σ / 2) y := by
          rw [mul_assoc, nlKernel, nlKernel, ← Real.rpow_add hyp]; ring_nf
      _ ≤ _ := le_add_of_nonneg_left
          (mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) y) hk)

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
  · have hc : ContinuousAt (fun α ↦ barrierIncrease α y) 0 := by
      unfold barrierIncrease
      by_cases hy : ‖y‖ < 1 / 8
      · simp only [ite_eq_left hy]
        fun_prop
      · simp only [ite_eq_right hy]
        exact (Real.continuousAt_const_rpow (by positivity)).sub continuousAt_const
    have h0 : barrierIncrease 0 y = 0 := by
      rw [barrierIncrease]
      split_ifs <;> simp
    simpa [h0] using (hc.tendsto.mul_const (nlKernel d σ y)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

/-- For displacements `|y| ≥ 1/8` the kernels of the orders `σ ∈ [σ₀, 2]` are at most a multiple of
the kernel of the order `σ₀`. -/
theorem nlKernel_le_mul_of_le_norm {σ₀ : ℝ} (h₀ : σ₀ ≤ σ) (h₂ : σ ≤ 2) (hσ₀ : 0 ≤ σ₀) {y : E}
    (hy : 1 / 8 ≤ ‖y‖) : nlKernel d σ y ≤ 64 * nlKernel d σ₀ y := by
  have h1 : nlKernel d σ y = ‖y‖ ^ (-(σ - σ₀)) * nlKernel d σ₀ y := by
    rw [nlKernel, nlKernel, ← Real.rpow_add (by linarith)]
    ring_nf
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (nlKernel_nonneg σ₀ y)
  calc ‖y‖ ^ (-(σ - σ₀)) ≤ (1 / 8) ^ (-(σ - σ₀)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by linarith)
    _ ≤ (1 / 8) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = 64 := by rw [Real.rpow_neg (by norm_num)]; norm_num

/-! ### The barrier -/

/-- The integral of the bound for small displacements is nonpositive if the level `ℓ` is small. -/
private theorem integral_inner_gain_nonpos (hd : 0 < d) (hσ : σ < 2) (hl : 0 < lam) (hL : 0 < Lam)
    (hℓ : ℓ ≤ lam / (2 * d * Lam)) {x : E} (hx : 1 ≤ ‖x‖) :
    2 * Lam * ℓ * (∫ y in ball (0 : E) (1 / 8), ‖y‖ ^ 2 * nlKernel d σ y) -
      lam * ∫ y in ball (0 : E) (1 / 8), inner ℝ x y ^ 2 * nlKernel d σ y ≤ 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < ‖x‖ := by linarith
  have h1 := integral_inner_sq_kernel (d := d) hd hσ (by norm_num : (0 : ℝ) < 1 / 8)
    (e := ‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])
  simp only [real_inner_smul_left, mul_pow, mul_assoc] at h1
  rw [integral_const_mul, inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h1
  have hM : 0 ≤ ∫ y in ball (0 : E) (1 / 8), ‖y‖ ^ 2 * nlKernel d σ y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (nlKernel_nonneg σ y)
  rw [h1, sub_nonpos]
  have h3 : 2 * Lam * ℓ ≤ lam * (1 / d) := by
    rw [le_div_iff₀ (by positivity)] at hℓ
    rw [mul_one_div, le_div_iff₀ hd']
    linarith
  refine (mul_le_mul_of_nonneg_right h3 hM).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx)) hl.le

/-- **Small exponents, uniformly in the order**: for a suitable exponent `α` the integral of the
increase over the displacements `|y| ≥ 1/8` is at most `ε` for all orders `σ ∈ [σ₀, 2)`. -/
theorem exists_integral_barrierIncrease_le (hd : 0 < d) {σ₀ ε : ℝ} (hσ₀ : 0 < σ₀) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ α ≤ σ₀ ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 →
      IntegrableOn (fun y : E ↦ barrierIncrease α y * nlKernel d σ y) (ball 0 (1 / 8))ᶜ ∧
        ∫ y in (ball (0 : E) (1 / 8))ᶜ, barrierIncrease α y * nlKernel d σ y ≤ ε := by
  set s₀ : ℝ := min σ₀ 1
  have hs₀ : 0 < s₀ := lt_min hσ₀ one_pos
  have hs₀σ : s₀ ≤ σ₀ := min_le_left _ _
  have hs₀2 : s₀ < 2 := (min_le_right _ _).trans_lt one_lt_two
  have hlim := (tendsto_integral_barrierIncrease (d := d) hd hs₀ hs₀2).const_mul 64
  rw [mul_zero] at hlim
  obtain ⟨α, hαI, hα0, hα⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT
    (show 0 < min (1 / 2) (s₀ / 4) from lt_min (by norm_num) (by positivity)))).exists
  obtain ⟨hα1, hα2⟩ := lt_min_iff.1 hα
  refine ⟨α, hα0, hα1.le, by linarith, fun σ hσσ₀ hσ ↦ ?_⟩
  have h0 (y : E) := barrierIncrease_nonneg (d := d) hα0.le y
  have hle (y : E) (hy : y ∈ (ball (0 : E) (1 / 8))ᶜ) : barrierIncrease α y * nlKernel d σ y ≤
      64 * (barrierIncrease α y * nlKernel d s₀ y) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (nlKernel_le_mul_of_le_norm (hs₀σ.trans hσσ₀) hσ.le hs₀.le
      (by simpa using hy)) (h0 y)
  have j₀ := (integrable_barrierIncrease (d := d) hd hs₀ hs₀2 hα0.le (by linarith)
    hα2.le).const_mul 64
  have hfar : IntegrableOn (fun y : E ↦ barrierIncrease α y * nlKernel d σ y)
      (ball 0 (1 / 8))ᶜ := by
    refine j₀.integrableOn.mono' ((measurable_barrierIncrease α).mul
      (measurable_nlKernel σ)).aestronglyMeasurable (ae_restrict_of_forall_mem
        measurableSet_ball.compl fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 y) (nlKernel_nonneg σ y))]
    exact hle y hy
  refine ⟨hfar, ((setIntegral_mono_on hfar j₀.integrableOn measurableSet_ball.compl hle).trans
    (setIntegral_le_integral j₀ (.of_forall fun y ↦ mul_nonneg (by norm_num)
      (mul_nonneg (h0 y) (nlKernel_nonneg s₀ y))))).trans ?_⟩
  rw [integral_const_mul]
  exact hαI.le

/-- The points of the ball of radius `1/8` around `2 x / |x|` have norm between `1` and `3`. -/
private theorem norm_mem_Icc_of_mem_ball {x y : E} (hx : 0 < ‖x‖)
    (hy : y ∈ ball ((2 / ‖x‖) • x) (1 / 8)) : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 := by
  have h1 := norm_two_div_smul hx
  constructor <;> linarith [norm_sub_norm_le y ((2 / ‖x‖) • x), mem_ball_iff_norm.1 hy,
    norm_sub_norm_le ((2 / ‖x‖) • x) y, mem_ball_iff_norm'.1 hy]

/-- The majorant of `m⁺(δ(ζ, x, t y))` for the barrier `ζ` and `t = |x|² − 1 ∈ (0, ℓ]`. -/
private theorem pucciPlusFn_secondDiff_exteriorBarrier_le (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hℓ : ℓ ≤ 1 / 4) (hα : 0 < α) (hα1 : α ≤ 1 / 2) {x : E} (hx : 0 < ‖x‖ ^ 2 - 1)
    (hxℓ : ‖x‖ ^ 2 - 1 ≤ ℓ) (y : E) :
    pucciPlusFn lam Lam (secondDiff (exteriorBarrier ℓ α) x ((‖x‖ ^ 2 - 1) • y)) ≤
      (‖x‖ ^ 2 - 1) ^ α * (2 * Lam * (ball (0 : E) (1 / 8))ᶜ.indicator (barrierIncrease α) y -
        lam * (ball ((2 / ‖x‖) • x) (1 / 8)).indicator (fun _ ↦ 1) y +
        α * (2 * Lam * ℓ * (ball (0 : E) (1 / 8)).indicator (fun y ↦ ‖y‖ ^ 2) y -
          lam * (ball (0 : E) (1 / 8)).indicator (fun y ↦ inner ℝ x y ^ 2) y)) := by
  have hL : 0 < Lam := hl.trans_le hlL
  have hta : 0 ≤ (‖x‖ ^ 2 - 1) ^ α := Real.rpow_nonneg hx.le α
  have red {X Y : ℝ} (h : secondDiff (exteriorBarrier ℓ α) x ((‖x‖ ^ 2 - 1) • y) ≤
      (‖x‖ ^ 2 - 1) ^ α * X) (h' : pucciPlusFn lam Lam X ≤ Y) :
      pucciPlusFn lam Lam (secondDiff (exteriorBarrier ℓ α) x ((‖x‖ ^ 2 - 1) • y)) ≤
        (‖x‖ ^ 2 - 1) ^ α * Y := by
    refine (pucciPlusFn_mono hl.le hL.le h).trans ?_
    rw [pucciPlusFn_mul hta]
    exact mul_le_mul_of_nonneg_left h' hta
  by_cases hy : y ∈ ball (0 : E) (1 / 8)
  · have hy' := mem_ball_zero_iff.1 hy
    have hyA : y ∉ ball ((2 / ‖x‖) • x) (1 / 8) := fun h ↦ by
      linarith [(norm_mem_Icc_of_mem_ball (by nlinarith [norm_nonneg x]) h).1]
    refine red (secondDiff_exteriorBarrier_le_inner hℓ hα.le hα1 hx hxℓ (fun _ ↦ le_rfl) rfl hy')
      ((pucciPlusFn_sub_le_mul hlL (by positivity) (by positivity)).trans ?_)
    have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxℓ (sq_nonneg ‖y‖))
      (by positivity : 0 ≤ Lam * (2 * α))
    simp only [indicator_of_notMem hyA, indicator_of_mem hy,
      indicator_of_notMem (notMem_compl_iff.2 hy)]
    linarith
  · refine red (secondDiff_exteriorBarrier_le hℓ hα (by linarith) hx hxℓ (fun _ ↦ le_rfl) rfl y)
      ((pucciPlusFn_sub_le_mul hlL (mul_nonneg zero_le_two (barrierIncrease_nonneg hα.le y))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) y)).trans_eq ?_)
    simp only [indicator_of_notMem hy, indicator_of_mem (mem_compl hy)]
    ring

/-- **The barrier near the ball**, uniformly in the order: for small `α` and `ℓ`,
`𝓜⁺ ζ(x) ≤ −(2 − σ) c` in the integral sense at the points `x` with `0 < |x|² − 1 ≤ ℓ`, for all
orders `σ ∈ [σ₀, 2)`. -/
theorem exists_isPucciMajorized_exteriorBarrier_near (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 < lam) (hlL : lam ≤ Lam) :
    ∃ ℓ α c : ℝ, 0 < ℓ ∧ ℓ ≤ 1 / 4 ∧ 0 < α ∧ 0 < c ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ < 2 → ∀ x : E,
      0 < ‖x‖ ^ 2 - 1 → ‖x‖ ^ 2 - 1 ≤ ℓ →
      IsPucciMajorized σ lam Lam (exteriorBarrier ℓ α) x ((2 - σ) * c) := by
  set c₁ : ℝ := 3 ^ (-((d : ℝ) + 2)) * volume.real (ball (0 : E) (1 / 8))
  have hc₁0 : 0 < c₁ := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)
  have hL : 0 < Lam := hl.trans_le hlL
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨α, hα, hα1, hασ₀, hαI⟩ := exists_integral_barrierIncrease_le (d := d) hd hσ₀
    (by positivity : 0 < lam * c₁ / (4 * Lam))
  set ℓ : ℝ := min (1 / 4) (lam / (2 * d * Lam))
  have hℓ4 : ℓ ≤ 1 / 4 := min_le_left _ _
  refine ⟨ℓ, α, lam * c₁ / 2, lt_min (by norm_num) (by positivity), hℓ4, hα, by positivity,
    fun σ hσσ₀ hσ x hx hx' ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have h2 : 0 < 2 - σ := by linarith
  have hx1 : 1 < ‖x‖ := by nlinarith [norm_nonneg x]
  set B := ball (0 : E) (1 / 8)
  obtain ⟨hfar, hαI'⟩ := hαI σ hσσ₀ hσ
  rw [le_div_iff₀ (by positivity)] at hαI'
  have hmaj := pucciPlusFn_secondDiff_exteriorBarrier_le hl hlL hℓ4 hα hα1 hx hx'
  set t := ‖x‖ ^ 2 - 1
  set A := ball ((2 / ‖x‖) • x) (1 / 8)
  have hAn (y : E) (hy : y ∈ A) := norm_mem_Icc_of_mem_ball (zero_lt_one.trans hx1) hy
  have hAc : c₁ ≤ ∫ y in A, nlKernel d σ y :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith)) measureReal_nonneg) (le_setIntegral_ball_nlKernel hd hσ0 one_pos
        (fun y hy ↦ (hAn y hy).1) fun y hy ↦ (hAn y hy).2)
  -- the integral of the majorant
  have i1 := ((integrable_indicator_iff measurableSet_ball.compl).2 hfar).const_mul (2 * Lam)
  have i2 := ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_nlKernel_of_subset hd
    hσ0 one_pos fun y hy ↦ (hAn y hy).1)).const_mul lam
  have i3 := ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_ball_kernel_sq hd hσ
    (by norm_num : (0 : ℝ) < 1 / 8))).const_mul (2 * Lam * ℓ)
  have i4 := ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_inner_sq_kernel hd hσ
    (by norm_num : (0 : ℝ) < 1 / 8) x)).const_mul lam
  have hg : (fun y ↦ t ^ α * (2 * Lam * Bᶜ.indicator (barrierIncrease α) y -
      lam * A.indicator (fun _ ↦ 1) y + α * (2 * Lam * ℓ * B.indicator (fun y ↦ ‖y‖ ^ 2) y -
        lam * B.indicator (fun y ↦ inner ℝ x y ^ 2) y)) * nlKernel d σ y) = fun y ↦ t ^ α *
      (2 * Lam * Bᶜ.indicator (fun y ↦ barrierIncrease α y * nlKernel d σ y) y -
        lam * A.indicator (nlKernel d σ) y +
        α * (2 * Lam * ℓ * B.indicator (fun y ↦ ‖y‖ ^ 2 * nlKernel d σ y) y -
          lam * B.indicator (fun y ↦ inner ℝ x y ^ 2 * nlKernel d σ y) y)) := by
    funext y
    have e : A.indicator (nlKernel d σ) y = A.indicator (fun _ ↦ 1) y * nlKernel d σ y := by
      simp only [← indicator_mul_left, one_mul]
    rw [indicator_mul_left, indicator_mul_left, indicator_mul_left, e]
    ring
  have h1 : IsPucciMajorized σ lam Lam (fun z ↦ exteriorBarrier ℓ α (x + t • z)) 0
      (t ^ α * ((2 - σ) * (lam * c₁ / 2))) := by
    refine ⟨_, by rw [hg]; exact ((i1.sub i2).add ((i3.sub i4).const_mul α)).const_mul _,
      fun y ↦ by simpa only [secondDiff_comp_affine, smul_zero, add_zero] using hmaj y, ?_⟩
    have e1 := integral_add (i1.sub i2) ((i3.sub i4).const_mul α)
    have e2 := integral_sub i1 i2
    have e3 := integral_sub i3 i4
    simp only [Pi.sub_apply] at e1 e2 e3
    rw [hg, integral_const_mul, e1, e2, integral_const_mul α, e3, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_ball.compl, integral_indicator measurableSet_ball,
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
    have g2 := mul_nonpos_of_nonneg_of_nonpos hα.le
      (integral_inner_gain_nonpos hd hσ hl hL (min_le_right _ _ : ℓ ≤ _) hx1.le)
    rw [mul_left_comm, ← mul_neg, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h2.le)
      (Real.rpow_nonneg hx.le α)
    linarith [mul_le_mul_of_nonneg_left hAc hl.le]
  -- rescaling
  have h5 := h1.of_comp_affine hx
  rw [smul_zero, add_zero] at h5
  refine h5.mono ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hx σ), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx (by linarith)
    (hασ₀.trans hσσ₀)) (by positivity)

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
  have h2 : 0 < 2 - σ := by linarith
  set c₁ : ℝ := (|D| + 1) ^ (-((d : ℝ) + σ)) * volume.real (ball (0 : E) 1)
  have hc₁0 : 0 < c₁ := mul_pos (by positivity) (volume_real_ball_pos d)
  refine ⟨min ((2 - σ) * c) ((2 - σ) * lam * ℓ ^ α * c₁), lt_min (by positivity) (by positivity),
    fun x hx hxD ↦ ?_⟩
  rcases le_or_gt (‖x‖ ^ 2 - 1) ℓ with h4 | h4
  · exact (h σ hσσ₀ hσ x (by nlinarith) h4).mono (min_le_left _ _)
  -- the maximum of the barrier
  have hVm : exteriorBarrier ℓ α x = ℓ ^ α := exteriorBarrier_eq_of_le h4.le
  have hmax (y : E) := exteriorBarrier_le (d := d) hℓ.le hα.le y
  have hx11 : 1 + ℓ / 3 ≤ ‖x‖ := by nlinarith
  have hS (y : E) (hy : y ∈ ball x 1) : ℓ / 3 ≤ ‖y‖ ∧ ‖y‖ ≤ |D| + 1 := by
    constructor <;> linarith [norm_sub_norm_le y x, norm_sub_norm_le x y, mem_ball_iff_norm.1 hy,
      mem_ball_iff_norm'.1 hy, le_abs_self D]
  have h5 := isPucciMajorized_of_secondDiff_le (ζ := exteriorBarrier ℓ α) (x := x) (Lam := Lam)
    hl.le measurableSet_ball (integrableOn_nlKernel_of_subset hd hσ0 (by positivity) fun y hy ↦
      (hS y hy).1) (m := ℓ ^ α)
    (fun y ↦ by rw [secondDiff, hVm]; linarith [hmax (x + y), hmax (x - y)]) fun y hy ↦ by
      rw [secondDiff, hVm, exteriorBarrier_eq_zero hℓ.le hα (mem_ball_iff_norm'.1 hy).le]
      linarith [hmax (x + y)]
  exact h5.mono ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_setIntegral_ball_nlKernel
    hd hσ0 (by positivity) (fun y hy ↦ (hS y hy).1) fun y hy ↦ (hS y hy).2) (by positivity)))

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
  set x' := r⁻¹ • (x - a) with hx'
  have hxx : a + r • x' = x := by
    rw [hx', smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hadm : IsNonlocalAdmissible σ (fun z ↦ V (a + r • z)) x' := by
    obtain ⟨N, hN, hxN, hVN⟩ := hV.contDiff
    exact ⟨hV.weighted.comp_affine hσ0 a hr, (fun z ↦ a + r • z) ⁻¹' N,
      hN.preimage (by fun_prop), by rwa [mem_preimage, hxx],
      hVN.comp (by fun_prop : ContDiff ℝ 2 fun z : E ↦ a + r • z).contDiffOn fun _ hz ↦ hz⟩
  have h2 := hζ _ hadm (fun y ↦ (hle _).trans_eq (by rw [add_sub_cancel_left,
    inv_smul_smul₀ hr.ne'])) (by rw [hxx, hVx])
  rw [nonlocalPucciPlus_comp_affine σ lam Lam V a hr, hxx] at h2
  rwa [← neg_div, le_div_iff₀ (Real.rpow_pos_of_pos hr σ), mul_comm]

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
  have hn (a x : E) : ‖r⁻¹ • (x - a)‖ = dist x a / r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, inv_mul_eq_div]
  exact ⟨m, c / r ^ σ, hm, by positivity, fun a ↦ ⟨fun x ↦ ζ (r⁻¹ • (x - a)), by fun_prop,
    fun x ↦ h0 _, fun x ↦ h1 _, fun x hx ↦ hin _ (by rwa [hn, div_le_one hr]),
    fun x hx ↦ hout _ (by rwa [hn, le_div_iff₀ hr]), fun x V hx hxD hV hle hVx ↦
      nonlocalPucciPlus_le_of_touch_comp_affine hσ0.le hr (fun V' hV' hle' hVx' ↦
        hζ _ V' (by rwa [hn, one_lt_div hr]) (by rw [hn]; gcongr) hV' hle' hVx') hV hle hVx⟩⟩

end EllipticRegularity

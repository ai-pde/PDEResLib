import Mathlib.Analysis.Calculus.Rademacher

/-!
# Regularity from second differences

Bounds for `D (2h) - 2 D h` by `‖h‖^γ` give Hölder bounds for `D` if `γ < 1` and Lipschitz bounds if
`γ > 1`. More generally, bounds for `D (2h) - q D h` give bounds for `D` if `2^γ < q`. Bounds for
the mixed differences `u (y + h + k) - u (y + h) - u (y + k) + u y` by
`‖h‖ ‖k‖^α` show that a Lipschitz function `u` has a Hölder continuous derivative.

## Main results

* `abs_le_rpow_of_forall_abs_sub_mul_le`: bounds for `D` by `‖h‖^γ` from bounds for
  `D (2h) - q D h`, `2^γ < q`.
* `abs_le_rpow_of_second_difference`: the case `q = 2`, `γ < 1`.
* `abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le`: bounds for `D` by `‖h‖^p` from bounds for
  `D (2h) - 2^p D h` by `‖h‖^γ`, `p < γ`.
* `abs_le_mul_of_second_difference`: the case `p = 1`.
* `exists_hasFDerivAt_of_mixed_difference`: the `C^{1,α}` regularity.
-/

open Metric Filter Topology MeasureTheory Set
open scoped NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An induction over dyadic scales: a property of the vectors of norm less than `ρ` holds if it
holds for norms at least `ρ / 2`, and passes from `2 h` to `h`. -/
theorem dyadic_induction {P : E → Prop} {ρ : ℝ}
    (h1 : ∀ h : E, ρ / 2 ≤ ‖h‖ → ‖h‖ < ρ → P h) (h2 : ∀ h : E, ‖h‖ < ρ / 2 → P ((2 : ℝ) • h) → P h)
    {h : E} (h0 : h ≠ 0) (hh : ‖h‖ < ρ) : P h := by
  have key : ∀ n : ℕ, ∀ h : E, ρ / 2 ≤ 2 ^ n * ‖h‖ → ‖h‖ < ρ → P h := by
    intro n
    induction n with
    | zero => exact fun h hn hh ↦ h1 h (by simpa using hn) hh
    | succ n ih =>
      intro h hn hh
      rcases le_or_gt (ρ / 2) ‖h‖ with h3 | h3
      · exact h1 h h3 hh
      · have h4 : ‖(2 : ℝ) • h‖ = 2 * ‖h‖ := by rw [norm_smul, Real.norm_ofNat]
        refine h2 h h3 (ih _ ?_ (by rw [h4]; linarith))
        rw [h4]
        rwa [pow_succ, mul_assoc] at hn
  have hn0 : 0 < ‖h‖ := norm_pos_iff.2 h0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ / 2 / ‖h‖) one_lt_two
  exact key n h ((div_lt_iff₀ hn0).1 hn).le hh

/-- **Bounds from the comparison of the steps `h` and `2 h`**: `|D(2h) − q D(h)| ≤ B ‖h‖^γ` with
`2^γ < q` gives `|D(h)| ≤ (A (ρ/2)^{−γ} + B / (q − 2^γ)) ‖h‖^γ`, where `A` bounds `D`. -/
theorem abs_le_rpow_of_forall_abs_sub_mul_le {γ ρ q A B : ℝ} (hγ0 : 0 ≤ γ) (hγ : (2 : ℝ) ^ γ < q)
    (hρ : 0 < ρ) {D : E → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hDA : ∀ h, ‖h‖ < ρ → |D h| ≤ A)
    (hDB : ∀ h, ‖h‖ < ρ / 2 → |D ((2 : ℝ) • h) - q * D h| ≤ B * ‖h‖ ^ γ) {h : E} (h0 : h ≠ 0)
    (hh : ‖h‖ < ρ) : |D h| ≤ (A * ((ρ / 2) ^ γ)⁻¹ + B / (q - 2 ^ γ)) * ‖h‖ ^ γ := by
  have hq : 0 < q - 2 ^ γ := by linarith
  have hq0 : 0 < q := (by positivity : (0 : ℝ) < 2 ^ γ).trans hγ
  set C := A * ((ρ / 2) ^ γ)⁻¹ + B / (q - 2 ^ γ) with hC
  have hC1 : A ≤ C * (ρ / 2) ^ γ := by
    have h1 : (0 : ℝ) < (ρ / 2) ^ γ := by positivity
    rw [hC, add_mul, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
    have : 0 ≤ B / (q - 2 ^ γ) * (ρ / 2) ^ γ := by positivity
    linarith
  have hC2 : B ≤ C * (q - 2 ^ γ) := by
    rw [hC, add_mul, div_mul_cancel₀ _ hq.ne']
    have : 0 ≤ A * ((ρ / 2) ^ γ)⁻¹ * (q - 2 ^ γ) := by positivity
    linarith
  have hC0 : 0 ≤ C := by positivity
  refine dyadic_induction (P := fun h ↦ |D h| ≤ C * ‖h‖ ^ γ) (fun h hl hu ↦ ?_)
    (fun h hl ih ↦ ?_) h0 hh
  · calc |D h| ≤ A := hDA h hu
      _ ≤ C * (ρ / 2) ^ γ := hC1
      _ ≤ C * ‖h‖ ^ γ := by gcongr
  · rw [norm_smul, Real.norm_ofNat, Real.mul_rpow zero_le_two (norm_nonneg _)] at ih
    have h2 : q * |D h| ≤ |D ((2 : ℝ) • h)| + |D ((2 : ℝ) • h) - q * D h| := by
      calc q * |D h| = |D ((2 : ℝ) • h) - (D ((2 : ℝ) • h) - q * D h)| := by
            rw [sub_sub_cancel, abs_mul, abs_of_pos hq0]
        _ ≤ _ := abs_sub _ _
    have h3 : B * ‖h‖ ^ γ ≤ C * (q - 2 ^ γ) * ‖h‖ ^ γ := by gcongr
    have h4 := hDB h hl
    refine le_of_mul_le_mul_left ?_ hq0
    linarith

/-- **Hölder bounds from second differences**, `γ < 1`. -/
theorem abs_le_rpow_of_second_difference {γ ρ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : E → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B → (∀ h, ‖h‖ < ρ → |D h| ≤ A) →
      (∀ h, ‖h‖ < ρ / 2 → |D ((2 : ℝ) • h) - 2 * D h| ≤ B * ‖h‖ ^ γ) →
      ∀ h, h ≠ 0 → ‖h‖ < ρ → |D h| ≤ C * (A + B) * ‖h‖ ^ γ := by
  have hθ : (2 : ℝ) ^ γ < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ
  have hθ0 : 0 < 2 - (2 : ℝ) ^ γ := by linarith
  refine ⟨((ρ / 2) ^ γ)⁻¹ + (2 - (2 : ℝ) ^ γ)⁻¹, by positivity,
    fun D A B hA hB hDA hDB h h0 hh ↦ ?_⟩
  refine (abs_le_rpow_of_forall_abs_sub_mul_le hγ0 hθ hρ hA hB hDA hDB h0 hh).trans ?_
  gcongr
  have h1 : 0 ≤ ((ρ / 2) ^ γ)⁻¹ * B := by positivity
  have h2 : 0 ≤ (2 - (2 : ℝ) ^ γ)⁻¹ * A := by positivity
  calc _ = ((ρ / 2) ^ γ)⁻¹ * A + (2 - (2 : ℝ) ^ γ)⁻¹ * B := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by linarith

/-- **Bounds of the critical order from the comparison of the steps `h` and `2 h`**:
`|D(2h) − 2^p D(h)| ≤ B ‖h‖^γ` with `p < γ` gives a bound for `D(h)` by `‖h‖^p`, with a constant
which is small in `B` for small `ρ`. -/
theorem abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le {p γ ρ A B : ℝ} (hp : 0 ≤ p) (hγ : p < γ)
    (hρ : 0 < ρ) {D : E → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hDA : ∀ h, ‖h‖ < ρ → |D h| ≤ A)
    (hDB : ∀ h, ‖h‖ < ρ / 2 → |D ((2 : ℝ) • h) - 2 ^ p * D h| ≤ B * ‖h‖ ^ γ) {h : E} (h0 : h ≠ 0)
    (hh : ‖h‖ < ρ) :
    |D h| ≤ (A * ((ρ / 2) ^ p)⁻¹ + B * ρ ^ (γ - p) / (2 ^ γ - 2 ^ p)) * ‖h‖ ^ p := by
  have hθ : (0 : ℝ) < 2 ^ γ - 2 ^ p := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ)
  set c : ℝ := (2 ^ γ - 2 ^ p)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcθ : c * (2 ^ γ - 2 ^ p) = 1 := inv_mul_cancel₀ hθ.ne'
  set C := A * ((ρ / 2) ^ p)⁻¹ + B * ρ ^ (γ - p) / (2 ^ γ - 2 ^ p) with hC
  have hCe : C = A * ((ρ / 2) ^ p)⁻¹ + c * B * ρ ^ (γ - p) := by rw [hC, hc, div_eq_mul_inv]; ring
  have key : |D h| ≤ C * ‖h‖ ^ p - c * B * ‖h‖ ^ γ := by
    refine dyadic_induction (P := fun h ↦ |D h| ≤ C * ‖h‖ ^ p - c * B * ‖h‖ ^ γ)
      (fun h hl hu ↦ ?_) (fun h hl ih ↦ ?_) h0 hh
    · have hn : 0 < ‖h‖ := (half_pos hρ).trans_le hl
      have h1 : ‖h‖ ^ γ ≤ ρ ^ (γ - p) * ‖h‖ ^ p := by
        calc ‖h‖ ^ γ = ‖h‖ ^ (γ - p) * ‖h‖ ^ p := by rw [← Real.rpow_add hn, sub_add_cancel]
          _ ≤ _ := by gcongr
      have h2 : A ≤ A * ((ρ / 2) ^ p)⁻¹ * ‖h‖ ^ p := by
        have h3 : (0 : ℝ) < (ρ / 2) ^ p := by positivity
        calc A = A * ((ρ / 2) ^ p)⁻¹ * (ρ / 2) ^ p := by
              rw [mul_assoc, inv_mul_cancel₀ h3.ne', mul_one]
          _ ≤ _ := by gcongr
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * B)
      rw [hCe]
      linarith [hDA h hu]
    · rw [norm_smul, Real.norm_ofNat, Real.mul_rpow zero_le_two (norm_nonneg _),
        Real.mul_rpow zero_le_two (norm_nonneg _)] at ih
      have h2p : (0 : ℝ) < 2 ^ p := by positivity
      have h2 : 2 ^ p * |D h| ≤ |D ((2 : ℝ) • h)| + |D ((2 : ℝ) • h) - 2 ^ p * D h| := by
        calc 2 ^ p * |D h| = |D ((2 : ℝ) • h) - (D ((2 : ℝ) • h) - 2 ^ p * D h)| := by
              rw [sub_sub_cancel, abs_mul, abs_of_pos h2p]
          _ ≤ _ := abs_sub _ _
      have h4 := hDB h hl
      have h5 : B * ‖h‖ ^ γ = c * (2 ^ γ - 2 ^ p) * (B * ‖h‖ ^ γ) := by rw [hcθ, one_mul]
      refine le_of_mul_le_mul_left ?_ h2p
      linarith
  have h1 : 0 ≤ c * B * ‖h‖ ^ γ := by positivity
  linarith

/-- **Lipschitz bounds from second differences**, `γ > 1`. -/
theorem abs_le_mul_of_second_difference {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : E → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B → (∀ h, ‖h‖ < ρ → |D h| ≤ A) →
      (∀ h, ‖h‖ < ρ / 2 → |D ((2 : ℝ) • h) - 2 * D h| ≤ B * ‖h‖ ^ γ) →
      ∀ h, h ≠ 0 → ‖h‖ < ρ → |D h| ≤ C * (A + B) * ‖h‖ := by
  have hθ : (0 : ℝ) < 2 ^ γ - 2 ^ (1 : ℝ) :=
    sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hγ)
  refine ⟨((ρ / 2) ^ (1 : ℝ))⁻¹ + ρ ^ (γ - 1) / (2 ^ γ - 2 ^ (1 : ℝ)), by positivity,
    fun D A B hA hB hDA hDB h h0 hh ↦ ?_⟩
  have h1 := abs_le_rpow_of_forall_abs_sub_two_rpow_mul_le zero_le_one hγ hρ hA hB hDA
    (by simpa using hDB) h0 hh
  rw [Real.rpow_one ‖h‖] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
  have h2 : 0 ≤ ((ρ / 2) ^ (1 : ℝ))⁻¹ * B := by positivity
  have h3 : 0 ≤ ρ ^ (γ - 1) / (2 ^ γ - 2 ^ (1 : ℝ)) * A := by positivity
  calc _ = ((ρ / 2) ^ (1 : ℝ))⁻¹ * A + ρ ^ (γ - 1) / (2 ^ γ - 2 ^ (1 : ℝ)) * B := by ring
    _ ≤ _ := by linarith

/-- A bound for `u (y + 2h) - 2 u (y + h) + u y` by `‖h‖^{1+α}` gives the convergence of the dyadic
difference quotients `2ⁿ (u (y + 2⁻ⁿ h) - u y)`, and a bound for the distance of their limit to
`u (y + h) - u y`. -/
private theorem exists_tendsto_of_second_difference {α ρ K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    {u : E → ℝ} {y : E}
    (h2 : ∀ h, ‖h‖ < ρ / 2 → |u (y + (2 : ℝ) • h) - 2 * u (y + h) + u y| ≤ K * ‖h‖ * ‖h‖ ^ α)
    {h : E} (hh : ‖h‖ < ρ) :
    ∃ a, Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) - u y)) atTop (𝓝 a) ∧
      |u (y + h) - u y - a| ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * K * ‖h‖ * ‖h‖ ^ α := by
  set q : ℝ := (2 : ℝ) ^ (-α) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set D : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) - u y) with hD
  have hstep (n : ℕ) : dist (D n) (D (n + 1)) ≤ K * ‖h‖ * ‖h‖ ^ α * q ^ n := by
    have hn : ‖((2 : ℝ) ^ (n + 1))⁻¹ • h‖ = ((2 : ℝ) ^ (n + 1))⁻¹ * ‖h‖ := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat]
    have hle : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / 2 := by
      rw [pow_succ, mul_inv, one_div]
      exact mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    have h3 := h2 (((2 : ℝ) ^ (n + 1))⁻¹ • h) (by
      rw [hn]
      calc ((2 : ℝ) ^ (n + 1))⁻¹ * ‖h‖ ≤ 1 / 2 * ‖h‖ := by gcongr
        _ < ρ / 2 := by linarith)
    have h4 : (2 : ℝ) • ((2 : ℝ) ^ (n + 1))⁻¹ • h = ((2 : ℝ) ^ n)⁻¹ • h := by
      rw [smul_smul, pow_succ', mul_inv, mul_inv_cancel_left₀ two_ne_zero]
    rw [h4, hn, Real.mul_rpow (by positivity) (norm_nonneg _)] at h3
    have h5 : D n - D (n + 1) = 2 ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) -
        2 * u (y + ((2 : ℝ) ^ (n + 1))⁻¹ • h) + u y) := by
      simp only [hD, pow_succ (2 : ℝ) n]
      ring
    have h6 : (((2 : ℝ) ^ (n + 1))⁻¹) ^ α = q ^ (n + 1) := by
      rw [hq, Real.rpow_neg zero_le_two, Real.inv_rpow (by positivity), inv_pow,
        Real.rpow_pow_comm zero_le_two]
    rw [Real.dist_eq, h5, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    calc _ ≤ 2 ^ n * (K * (((2 : ℝ) ^ (n + 1))⁻¹ * ‖h‖) *
          ((((2 : ℝ) ^ (n + 1))⁻¹) ^ α * ‖h‖ ^ α)) := by gcongr
      _ = K * ‖h‖ * ‖h‖ ^ α * q ^ n * (q / 2) := by
          rw [h6, pow_succ q, pow_succ (2 : ℝ)]
          field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq1 hstep)
  refine ⟨a, ha, ?_⟩
  have h3 := dist_le_of_le_geometric_of_tendsto₀ q _ hq1 hstep ha
  rw [Real.dist_eq, show D 0 = u (y + h) - u y by simp [hD]] at h3
  exact h3.trans_eq (by rw [div_eq_mul_inv]; ring)

/-- At a point of differentiability, a bound for `u (y + 2h) - 2 u (y + h) + u y` by `‖h‖^{1+α}`
gives a bound for the remainder of the first-order expansion. -/
theorem abs_sub_sub_le_of_second_difference {α ρ K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    {u : E → ℝ} {y : E}
    {p : E →L[ℝ] ℝ} (hp : HasFDerivAt u p y)
    (h2 : ∀ h, ‖h‖ < ρ / 2 → |u (y + (2 : ℝ) • h) - 2 * u (y + h) + u y| ≤ K * ‖h‖ * ‖h‖ ^ α)
    {h : E}
    (hh : ‖h‖ < ρ) :
    |u (y + h) - u y - p h| ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * K * ‖h‖ * ‖h‖ ^ α := by
  obtain ⟨a, ha, hle⟩ := exists_tendsto_of_second_difference hα hK h2 hh
  rwa [tendsto_nhds_unique ha
    ((hp.lim_real h).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))] at hle

/-- The vectors `2⁻ⁿ h` tend to `0`. -/
private theorem tendsto_inv_two_pow_smul (h : E) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • h) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).smul_const h

/-- A bound which is linear in `‖2⁻ⁿ h‖` is scaled by the factor `2ⁿ`. -/
private theorem abs_two_pow_mul_le (n : ℕ) (h : E) {X M c : ℝ}
    (hX : |X| ≤ M * ‖((2 : ℝ) ^ n)⁻¹ • h‖ * c) : |2 ^ n * X| ≤ M * ‖h‖ * c := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  refine (mul_le_mul_of_nonneg_left hX (by positivity)).trans_eq ?_
  rw [norm_smul, norm_inv, norm_pow, Real.norm_ofNat]
  field_simp

/-- If `u` is Lipschitz near `y`, and its mixed differences at `y` are bounded by `K ‖h‖ ‖k‖^α`,
then the dyadic difference quotients `2ⁿ (u (y + 2⁻ⁿ h) - u y)` converge to a continuous linear
function of `h`, and the remainder `u (y + h) - u y - p h` is at most `C K ‖h‖^{1+α}`. -/
private theorem exists_clm_tendsto_of_mixed_difference {α ρ K : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hK : 0 ≤ K) {L : ℝ≥0} {u : E → ℝ} {U : Set E} {y : E}
    (hU : U ∈ 𝓝 y) (hL : LipschitzOnWith L u U) (h2 : ∀ h k, ‖h‖ < ρ → ‖k‖ < ρ →
      |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤ K * ‖h‖ * ‖k‖ ^ α) :
    ∃ p : E →L[ℝ] ℝ,
      (∀ h, Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) - u y)) atTop
        (𝓝 (p h))) ∧
      ∀ h, ‖h‖ < ρ → |u (y + h) - u y - p h| ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * K * ‖h‖ * ‖h‖ ^ α := by
  have hsmall (h : E) : ∀ᶠ n : ℕ in atTop, ‖((2 : ℝ) ^ n)⁻¹ • h‖ < ρ :=
    (tendsto_inv_two_pow_smul h).norm.eventually_lt_const (by simpa using hρ)
  have hexp {h : E} (hh : ‖h‖ < ρ) :=
    exists_tendsto_of_second_difference (ρ := ρ) hα hK (u := u) (y := y) (fun h hh ↦ by
      have h3 := h2 h h (by linarith [norm_nonneg h]) (by linarith [norm_nonneg h])
      rwa [add_assoc, ← two_smul ℝ h, sub_sub, ← two_mul] at h3) hh
  have hlim (h : E) : ∃ a, Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) - u y)) atTop (𝓝 a) := by
    obtain ⟨m, hm⟩ := (hsmall h).exists
    obtain ⟨a, ha, -⟩ := hexp hm
    refine ⟨2 ^ m * a, (tendsto_add_atTop_iff_nat m).1 ((ha.const_mul (2 ^ m)).congr fun n ↦ ?_)⟩
    rw [smul_smul, ← mul_inv, ← pow_add, pow_add, mul_left_comm, mul_assoc]
  choose q hq using hlim
  have hadd (h k : E) : q (h + k) = q h + q k := by
    have h3 : Tendsto (fun n : ℕ ↦ K * ‖h‖ * ‖((2 : ℝ) ^ n)⁻¹ • k‖ ^ α) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        ((tendsto_inv_two_pow_smul k).norm.rpow_const (Or.inr hα.le)).const_mul (K * ‖h‖)
    refine eq_of_sub_eq_zero (tendsto_nhds_unique ((hq (h + k)).sub ((hq h).add (hq k)))
      (squeeze_zero_norm' ?_ h3))
    filter_upwards [hsmall h, hsmall k] with n hn hk
    refine le_trans (le_of_eq ?_) (abs_two_pow_mul_le n h (h2 _ _ hn hk))
    rw [Real.norm_eq_abs, smul_add, add_assoc y]
    ring_nf
  have hbd (h : E) : ‖q h‖ ≤ L * ‖h‖ := by
    refine le_of_tendsto (hq h).norm ?_
    have h3 : Tendsto (fun n : ℕ ↦ y + ((2 : ℝ) ^ n)⁻¹ • h) atTop (𝓝 y) := by
      simpa using (tendsto_inv_two_pow_smul h).const_add y
    filter_upwards [h3.eventually_mem hU] with n hn
    simpa using abs_two_pow_mul_le n h (M := L) (c := 1) (by
      simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul _ hn _ (mem_of_mem_nhds hU))
  refine ⟨(AddMonoidHom.mk' q hadd).toRealLinearMap
    (AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' q hadd) L hbd), hq, fun h hh ↦ ?_⟩
  obtain ⟨a, ha, hle⟩ := hexp hh
  rwa [← tendsto_nhds_unique (hq h) ha] at hle

/-- **`C^{1,α}` regularity from mixed differences.** Let `u` be Lipschitz on an open set `U`, and
let `|u (y + h + k) - u (y + h) - u (y + k) + u y| ≤ K ‖h‖ ‖k‖^α` for `y ∈ U` and `h`, `k` of norm
less than `ρ`. Then `u` is differentiable in `U`, and `‖Du y - Du y'‖ ≤ K ‖y - y'‖^α` for `‖y - y'‖
< ρ`. -/
theorem exists_hasFDerivAt_of_mixed_difference [FiniteDimensional ℝ E] {α ρ K : ℝ} (hα : 0 < α)
    (hρ : 0 < ρ) (hK : 0 ≤ K) {L : ℝ≥0} {u : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hL : LipschitzOnWith L u U)
    (h2 : ∀ y ∈ U, ∀ h k, ‖h‖ < ρ → ‖k‖ < ρ →
      |u (y + h + k) - u (y + h) - u (y + k) + u y| ≤ K * ‖h‖ * ‖k‖ ^ α) :
    ∃ p : E → E →L[ℝ] ℝ, (∀ y ∈ U, HasFDerivAt u (p y) y ∧ ‖p y‖ ≤ L) ∧
      ∀ y ∈ U, ∀ y' ∈ U, ‖y - y'‖ < ρ → ‖p y - p y'‖ ≤ K * ‖y - y'‖ ^ α := by
  choose! p hq hexp using fun y (hy : y ∈ U) ↦
    exists_clm_tendsto_of_mixed_difference hα hρ hK (hU.mem_nhds hy) hL (h2 y hy)
  have hd {y : E} (hy : y ∈ U) : HasFDerivAt u (p y) y := by
    set C := (1 - (2 : ℝ) ^ (-α))⁻¹ * K
    refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
    have h3 : Tendsto (fun h : E ↦ C * ‖h‖ ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        ((tendsto_norm_zero (E := E)).rpow_const (Or.inr hα.le)).const_mul C
    filter_upwards [ball_mem_nhds 0 hρ, h3.eventually_lt_const hc] with h hh hhc
    calc _ ≤ C * ‖h‖ * ‖h‖ ^ α := hexp y hy h (mem_ball_zero_iff.1 hh)
      _ = C * ‖h‖ ^ α * ‖h‖ := by ring
      _ ≤ _ := by gcongr
  refine ⟨p, fun y hy ↦ ⟨hd hy, (hd hy).fderiv ▸
    norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hy) hL⟩, fun y hy y' hy' hyy ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine le_of_tendsto ((hq y hy v).sub (hq y' hy' v)).norm ?_
  filter_upwards [(tendsto_inv_two_pow_smul v).norm.eventually_lt_const
    (by simpa using hρ : ‖(0 : E)‖ < ρ)] with n hn
  refine (le_of_eq ?_).trans
    ((abs_two_pow_mul_le n v (h2 y' hy' _ (y - y') hn hyy)).trans_eq (by ring))
  rw [Real.norm_eq_abs, add_right_comm, add_sub_cancel]
  ring_nf

end PDEResLib

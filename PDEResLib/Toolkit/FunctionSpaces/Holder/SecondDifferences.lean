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

/-- At a point of differentiability, a bound for `u (y + 2h) - 2 u (y + h) + u y` by `‖h‖^{1+α}`
gives a bound for the remainder of the first-order expansion. -/
theorem abs_sub_sub_le_of_second_difference {α ρ K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    {u : E → ℝ} {y : E}
    {p : E →L[ℝ] ℝ} (hp : HasFDerivAt u p y)
    (h2 : ∀ h, ‖h‖ < ρ / 2 → |u (y + (2 : ℝ) • h) - 2 * u (y + h) + u y| ≤ K * ‖h‖ * ‖h‖ ^ α)
    {h : E}
    (hh : ‖h‖ < ρ) :
    |u (y + h) - u y - p h| ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * K * ‖h‖ * ‖h‖ ^ α := by
  set q : ℝ := (2 : ℝ) ^ (-α) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set D : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) - u y) with hD
  have hstep : ∀ n, |D n - D (n + 1)| ≤ K * ‖h‖ * ‖h‖ ^ α * q ^ n := by
    intro n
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
      rw [smul_smul]
      congr 1
      field_simp
      ring
    rw [h4, hn, Real.mul_rpow (by positivity) (norm_nonneg _)] at h3
    have h5 : D n - D (n + 1) = 2 ^ n * (u (y + ((2 : ℝ) ^ n)⁻¹ • h) -
        2 * u (y + ((2 : ℝ) ^ (n + 1))⁻¹ • h) + u y) := by
      simp only [hD, pow_succ (2 : ℝ) n]
      ring
    have h6 : (((2 : ℝ) ^ (n + 1))⁻¹) ^ α = q ^ (n + 1) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [h5, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    calc _ ≤ 2 ^ n * (K * (((2 : ℝ) ^ (n + 1))⁻¹ * ‖h‖) *
          ((((2 : ℝ) ^ (n + 1))⁻¹) ^ α * ‖h‖ ^ α)) := by gcongr
      _ = K * ‖h‖ * ‖h‖ ^ α * q ^ n * (q / 2) := by
          rw [h6, pow_succ q, pow_succ (2 : ℝ)]
          field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  have hsum : ∀ n, |D 0 - D n| ≤ (1 - q)⁻¹ * K * ‖h‖ * ‖h‖ ^ α := by
    intro n
    have h3 := dist_le_range_sum_dist D n
    refine h3.trans ((Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_)
    rw [← Finset.mul_sum]
    have h4 : ∑ i ∈ Finset.range n, q ^ i ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun i _ ↦ by positivity
    calc _ ≤ K * ‖h‖ * ‖h‖ ^ α * (1 - q)⁻¹ := by gcongr
      _ = _ := by ring
  have hlim : Tendsto D atTop (𝓝 (p h)) := by
    have h3 := hp.lim_real h
    have h4 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    exact h3.comp h4
  have h3 := le_of_tendsto (((tendsto_const_nhds (x := D 0)).sub hlim).abs) (.of_forall hsum)
  simpa [hD] using h3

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
  borelize E
  set S : Set E := {y | y ∈ U ∧ DifferentiableAt ℝ u y} with hS
  have hdense : U ⊆ closure S := by
    have h3 : ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ U → DifferentiableAt ℝ u y := by
      filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := Measure.addHaar)] with y hy hyU
      exact (hy hyU).differentiableAt (hU.mem_nhds hyU)
    intro y hy
    have h4 := (Measure.dense_of_ae h3).open_subset_closure_inter hU hy
    refine closure_mono (fun z hz ↦ ?_) h4
    exact ⟨hz.1, hz.2 hz.1⟩
  -- the derivatives at two points of differentiability
  have hpp : ∀ y ∈ S, ∀ y' ∈ S, ‖y - y'‖ < ρ →
      ‖fderiv ℝ u y - fderiv ℝ u y'‖ ≤ K * ‖y - y'‖ ^ α := by
    intro y hy y' hy' hyy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have a1 := hy.2.hasFDerivAt.lim_real v
    have a2 := hy'.2.hasFDerivAt.lim_real v
    refine le_of_tendsto ((a1.sub a2).norm) ?_
    filter_upwards [eventually_gt_atTop (‖v‖ / ρ), eventually_gt_atTop 0] with t ht ht0
    have h3 : ‖t⁻¹ • v‖ < ρ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
      exact (div_lt_iff₀ hρ).1 ht
    have h4 := h2 y' hy'.1 (t⁻¹ • v) (y - y') h3 hyy
    have h5 : t • (u (y + t⁻¹ • v) - u y) - t • (u (y' + t⁻¹ • v) - u y') =
        t * (u (y' + t⁻¹ • v + (y - y')) - u (y' + t⁻¹ • v) - u (y' + (y - y')) + u y') := by
      rw [show y' + t⁻¹ • v + (y - y') = y + t⁻¹ • v by abel, add_sub_cancel, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [h5, norm_mul, Real.norm_of_nonneg ht0.le, Real.norm_eq_abs]
    calc _ ≤ t * (K * ‖t⁻¹ • v‖ * ‖y - y'‖ ^ α) := by gcongr
      _ = K * ‖y - y'‖ ^ α * ‖v‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
          field_simp
  -- approximation by points of differentiability
  have hex : ∀ y ∈ U, ∃ p : E →L[ℝ] ℝ, ∃ a : ℕ → E, (∀ n, a n ∈ S) ∧ Tendsto a atTop (𝓝 y) ∧
      Tendsto (fun n ↦ fderiv ℝ u (a n)) atTop (𝓝 p) := by
    intro y hy
    obtain ⟨a, haS, ha⟩ := mem_closure_iff_seq_limit.1 (hdense hy)
    have hc : CauchySeq fun n ↦ fderiv ℝ u (a n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have h3 : Tendsto (fun t : ℝ ↦ K * t ^ α) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).const_mul K
        simpa [ContinuousAt, Real.zero_rpow hα.ne'] using this
      obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h3.eventually_lt_const hε)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (min δ ρ) (lt_min hδ hρ)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h5 := hN m hm n hn
      rw [dist_eq_norm] at h5 ⊢
      refine (hpp _ (haS m) _ (haS n) (h5.trans_le (min_le_right _ _))).trans_lt (h4 ?_)
      rw [dist_zero_right, norm_norm]
      exact h5.trans_le (min_le_left _ _)
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨p, a, haS, ha, hp⟩
  choose! p a haS ha hap using hex
  have huc : ContinuousOn u U := hL.continuousOn
  refine ⟨p, fun y hy ↦ ⟨?_, ?_⟩, fun y hy y' hy' hyy ↦ ?_⟩
  · -- the first-order expansion passes to the limit
    set C := (1 - (2 : ℝ) ^ (-α))⁻¹ * K with hC
    have hrem : ∀ᶠ z in 𝓝 y, |u z - u y - p y (z - y)| ≤ C * ‖z - y‖ * ‖z - y‖ ^ α := by
      filter_upwards [hU.mem_nhds hy, ball_mem_nhds y hρ] with z hzU hz
      rw [mem_ball, dist_eq_norm] at hz
      have h3 : ∀ᶠ n in atTop, |u z - u (a y n) - fderiv ℝ u (a y n) (z - a y n)| ≤
          C * ‖z - a y n‖ * ‖z - a y n‖ ^ α := by
        have h4 : Tendsto (fun n ↦ ‖z - a y n‖) atTop (𝓝 ‖z - y‖) :=
          (tendsto_const_nhds.sub (ha y hy)).norm
        filter_upwards [h4.eventually_lt_const hz] with n hn
        have h5 := abs_sub_sub_le_of_second_difference hα hK (haS y hy n).2.hasFDerivAt
          (fun h hh ↦ by
            have h6 := h2 _ (haS y hy n).1 h h (by linarith) (by linarith)
            rwa [show a y n + h + h = a y n + (2 : ℝ) • h by rw [two_smul]; abel,
              sub_sub, ← two_mul] at h6) hn
        rwa [add_sub_cancel] at h5
      have h4 : Tendsto (fun n ↦ u (a y n)) atTop (𝓝 (u y)) :=
        (huc.continuousAt (hU.mem_nhds hy)).tendsto.comp (ha y hy)
      have h5 : Tendsto (fun n ↦ z - a y n) atTop (𝓝 (z - y)) := tendsto_const_nhds.sub (ha y hy)
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h4).sub
        (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.tendsto _).comp
          ((hap y hy).prodMk_nhds h5))).abs ?_ h3
      exact (h5.norm.const_mul C).mul (h5.norm.rpow_const (Or.inr hα.le))
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
    have h3 : Tendsto (fun z ↦ C * ‖z - y‖ ^ α) (𝓝 y) (𝓝 0) := by
      have h4 : Tendsto (fun z ↦ ‖z - y‖) (𝓝 y) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      simpa [Real.zero_rpow hα.ne'] using (h4.rpow_const (Or.inr hα.le)).const_mul C
    filter_upwards [hrem, h3.eventually_lt_const hc] with z hz hzc
    rw [Real.norm_eq_abs]
    calc _ ≤ C * ‖z - y‖ * ‖z - y‖ ^ α := hz
      _ = C * ‖z - y‖ ^ α * ‖z - y‖ := by ring
      _ ≤ _ := by gcongr
  · exact le_of_tendsto (hap y hy).norm (.of_forall fun n ↦
      norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds (haS y hy n).1) hL)
  · have h3 : Tendsto (fun n ↦ ‖a y n - a y' n‖) atTop (𝓝 ‖y - y'‖) :=
      ((ha y hy).sub (ha y' hy')).norm
    refine le_of_tendsto_of_tendsto ((hap y hy).sub (hap y' hy')).norm
      ((h3.rpow_const (Or.inr hα.le)).const_mul K) ?_
    filter_upwards [h3.eventually_lt_const hyy] with n hn
    exact hpp _ (haS y hy n) _ (haS y' hy' n) hn

end PDEResLib

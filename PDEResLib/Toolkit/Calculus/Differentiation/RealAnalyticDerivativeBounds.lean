import Mathlib.Analysis.Calculus.Taylor

/-!
# Real analyticity from factorial bounds on the derivatives

Reference: `pde_latex/PDE/Background/Calculus/RealAnalyticFunctions.tex` (characterisation of
real-analytic functions by Cauchy-type derivative estimates).

A `C^∞` function `f : E → F` on a ball `B(x₀, R)` whose derivatives satisfy the **factorial
estimate** `‖D^k f(x)‖ ≤ C K^k k!` for all `k` and all `x ∈ B(x₀, R)` is real analytic at `x₀`:
its Taylor series `Σ_k D^k f(x₀)[h, …, h] / k!` converges to `f(x₀ + h)` for
`‖h‖ < min(R, 1/K)`. The proof is the classical one via **Taylor's theorem with remainder**
(Mathlib's `taylor_mean_remainder_bound`) applied to the one-variable function
`φ(t) = f(x₀ + t h)`, `t ∈ [0, 1]`, whose derivatives are the directional derivatives
`φ^{(k)}(t) = D^k f(x₀ + t h)[h, …, h]`.

Main declarations:

* `RealAnalytic.lineDerivIter f x₀ h k t = D^k f(x₀ + t h)[h, …, h]`, with
  `RealAnalytic.hasDerivAt_lineDerivIter` (`φ_k' = φ_{k+1}`) and
  `RealAnalytic.iteratedDerivWithin_comp_line_eq` (`φ^{(k)} = φ_k` on `[0, 1]`);
* `RealAnalytic.taylorFormalSeries f x₀ : FormalMultilinearSeries ℝ E F`, `p_k = D^k f(x₀)/k!`;
* `RealAnalytic.norm_sub_sum_taylorFormalSeries_le` — Taylor's theorem along a segment;
* `RealAnalytic.hasFPowerSeriesOnBall_of_iteratedFDeriv_le` — the Taylor series converges to
  `f` on the ball of radius `min R K⁻¹`;
* `RealAnalytic.analyticAt_of_iteratedFDeriv_le` — `f` is real analytic at `x₀`.
-/

open Filter Topology Set
open scoped ContDiff Nat

namespace RealAnalytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The `k`-th derivative of `f` along the line `t ↦ x₀ + t • h`: `D^k f(x₀ + t h)[h, …, h]`. -/
noncomputable def lineDerivIter (f : E → F) (x₀ h : E) (k : ℕ) (t : ℝ) : F :=
  iteratedFDeriv ℝ k f (x₀ + t • h) (fun _ ↦ h)

/-- `lineDerivIter f x₀ h 0 t` equals `f (x₀ + t • h)`. -/
@[simp] theorem lineDerivIter_zero (f : E → F) (x₀ h : E) (t : ℝ) :
    lineDerivIter f x₀ h 0 t = f (x₀ + t • h) := rfl

/-- `d/dt D^k f(x₀ + t h)[h, …, h] = D^{k+1} f(x₀ + t h)[h, …, h]` for `f` of class `C^n`,
`k + 1 ≤ n`, near `x₀ + t h`. -/
theorem hasDerivAt_lineDerivIter_of_le {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f Ω) {x₀ h : E} {t : ℝ} (ht : x₀ + t • h ∈ Ω) (k : ℕ)
    (hk : (k : WithTop ℕ∞) + 1 ≤ n) :
    HasDerivAt (lineDerivIter f x₀ h k) (lineDerivIter f x₀ h (k + 1) t) t := by
  have hA : HasDerivAt (fun s : ℝ ↦ x₀ + s • h) h t := by
    have := ((hasDerivAt_id t).smul_const h).const_add x₀
    simpa using this
  have hc : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) := by
    have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) (x₀ + t • h) :=
      (hf.contDiffAt (hΩ.mem_nhds ht)).iteratedFDeriv_right (by rwa [add_comm])
    exact h1.differentiableAt one_ne_zero
  have hg : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x₀ + s • h))
      (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) h) t :=
    hc.hasFDerivAt.comp_hasDerivAt t hA
  have key := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F
    (fun _ ↦ h)).hasFDerivAt.comp_hasDerivAt t hg
  have heq : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) F (fun _ ↦ h))
      (fderiv ℝ (iteratedFDeriv ℝ k f) (x₀ + t • h) h) = lineDerivIter f x₀ h (k + 1) t := by
    simp only [ContinuousMultilinearMap.apply_apply, lineDerivIter]
    exact (iteratedFDeriv_succ_apply_left (fun _ : Fin (k + 1) ↦ h)).symm
  rw [heq] at key
  exact key

/-- `d/dt D^k f(x₀ + t h)[h, …, h] = D^{k+1} f(x₀ + t h)[h, …, h]` for `f` smooth near
`x₀ + t h`. -/
theorem hasDerivAt_lineDerivIter {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x₀ h : E} {t : ℝ} (ht : x₀ + t • h ∈ Ω) (k : ℕ) :
    HasDerivAt (lineDerivIter f x₀ h k) (lineDerivIter f x₀ h (k + 1) t) t :=
  hasDerivAt_lineDerivIter_of_le hΩ hf ht k (by exact_mod_cast le_top)

/-- On `[0, 1]`, the `k`-th derivative of `φ(t) = f(x₀ + t h)` is `D^k f(x₀ + t h)[h, …, h]`. -/
theorem iteratedDerivWithin_comp_line_eq {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x₀ h : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • h ∈ Ω) (k : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun s ↦ f (x₀ + s • h)) (Icc 0 1) t = lineDerivIter f x₀ h k t := by
  induction k with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
    exact ((hasDerivAt_lineDerivIter hΩ hf (hseg t ht) k).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)

/-- The Taylor series of `f` at `x₀`: `p_k = D^k f(x₀) / k!`. -/
noncomputable def taylorFormalSeries (f : E → F) (x₀ : E) : FormalMultilinearSeries ℝ E F :=
  fun k ↦ (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀

/-- The `k`-th term of the formal Taylor series is `D^k f(x₀) / k!`. -/
theorem taylorFormalSeries_apply (f : E → F) (x₀ : E) (k : ℕ) (y : Fin k → E) :
    taylorFormalSeries f x₀ k y = (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ y := rfl

/-- **Taylor's theorem along a segment**: if `f` is smooth near the segment from `x₀` to `x₀ + y`
and `‖D^{n+1} f‖ ≤ B` there, then the Taylor polynomial of degree `n` at `x₀` approximates `f (x₀ +
y)` up to `B ‖y‖^{n+1} / n!`. -/
theorem norm_sub_sum_taylorFormalSeries_le {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x₀ y : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ Ω) {n : ℕ}
    {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x₀ + t • y)‖ ≤ B) :
    ‖f (x₀ + y) - ∑ i ∈ Finset.range (n + 1), taylorFormalSeries f x₀ i (fun _ ↦ y)‖ ≤
      B * ‖y‖ ^ (n + 1) / n ! := by
  have hC : ContDiffOn ℝ (n + 1) (fun s : ℝ ↦ f (x₀ + s • y)) (Icc 0 1) :=
    (hf.of_le (by exact_mod_cast le_top)).comp
      (by fun_prop : ContDiff ℝ (n + 1) fun s : ℝ ↦ x₀ + s • y).contDiffOn hseg
  have h := taylor_mean_remainder_bound (C := B * ‖y‖ ^ (n + 1)) hC
    (right_mem_Icc.2 zero_le_one) fun t ht ↦ by
      rw [iteratedDerivWithin_comp_line_eq hΩ hf hseg (n + 1) t ht]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact hB t ht
  rw [taylor_within_apply, one_smul, sub_zero, one_pow, mul_one] at h
  convert h using 4 with i
  rw [iteratedDerivWithin_comp_line_eq hΩ hf hseg i 0 (left_mem_Icc.2 zero_le_one)]
  simp [taylorFormalSeries, lineDerivIter]

/-- **Analyticity from factorial derivative bounds** (power-series form). If `f` is `C^∞` on
`B(x₀, R)` and `‖D^k f(x)‖ ≤ C K^k k!` there for every `k`, then the Taylor series of `f` at `x₀`
converges to `f` on the ball of radius `min R K⁻¹`. -/
theorem hasFPowerSeriesOnBall_of_iteratedFDeriv_le {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) {C K : ℝ} (hK : 0 < K)
    (hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k f x‖ ≤ C * K ^ k * k !) :
    HasFPowerSeriesOnBall f (taylorFormalSeries f x₀) x₀ (ENNReal.ofReal (min R K⁻¹)) := by
  have hr : 0 < min R K⁻¹ := lt_min hR (inv_pos.mpr hK)
  have hrad : ENNReal.ofReal (min R K⁻¹) ≤ (taylorFormalSeries f x₀).radius := by
    refine (taylorFormalSeries f x₀).le_radius_of_bound C (r := (min R K⁻¹).toNNReal) fun k ↦ ?_
    have hb := hbound k x₀ (Metric.mem_ball_self hR)
    have hb0 := (norm_nonneg _).trans hb
    rw [Real.coe_toNNReal _ hr.le, taylorFormalSeries, norm_smul, norm_inv, Real.norm_natCast]
    calc _ ≤ (k ! : ℝ)⁻¹ * (C * K ^ k * k !) * K⁻¹ ^ k := by
          gcongr
          exact min_le_right _ _
      _ = C := by
          rw [inv_pow]
          field_simp
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {y} hy ↦ ?_⟩
  rw [hasSum_iff_tendsto_nat_of_summable_norm ((taylorFormalSeries f x₀).summable_norm_apply
    (Metric.eball_subset_eball hrad hy)), ← tendsto_add_atTop_iff_nat 1,
    tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
  have hKy : K * ‖y‖ < 1 := by
    rw [← lt_inv_mul_iff₀ hK, mul_one]
    exact hy.trans_le (min_le_right _ _)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ Metric.ball x₀ R := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hy.trans_le (min_le_left _ _))
  have hlim := (tendsto_add_atTop_iff_nat 1).2
    ((tendsto_self_mul_const_pow_of_lt_one (by positivity) hKy).const_mul C)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [norm_sub_rev]
  refine (norm_sub_sum_taylorFormalSeries_le Metric.isOpen_ball hf hseg
    fun t ht ↦ hbound (n + 1) _ (hseg t ht)).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Analyticity from factorial derivative bounds.** If `f` is `C^∞` on `B(x₀, R)` and
`‖D^k f(x)‖ ≤ C K^k k!` there for every `k`, then `f` is real analytic at `x₀`. -/
theorem analyticAt_of_iteratedFDeriv_le {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ R)) {C K : ℝ} (hK : 0 < K)
    (hbound : ∀ k : ℕ, ∀ x ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ k f x‖ ≤ C * K ^ k * k !) :
    AnalyticAt ℝ f x₀ :=
  (hasFPowerSeriesOnBall_of_iteratedFDeriv_le hR hf hK hbound).analyticAt

end RealAnalytic

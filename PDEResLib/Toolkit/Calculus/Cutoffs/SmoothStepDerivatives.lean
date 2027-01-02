import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Derivative bounds for the smooth step `Real.smoothTransition`

`H = Real.smoothTransition` is a `C^∞` nondecreasing step with `H = 0` on `(−∞, 0]` and `H = 1`
on `[1, ∞)`. For regularisation arguments (smoothing a `C¹` interface, mollifying a cutoff at
scale `a`) one needs that its first and second derivatives vanish outside `[0, 1]` and are
globally bounded, together with the chain rule for the rescaled step `t ↦ H((t − R)/a)`.

Main declarations:
* `SmoothStep.deriv_eq_zero_of_neg`, `SmoothStep.deriv_eq_zero_of_one_lt`,
  `SmoothStep.deriv2_eq_zero_of_neg`, `SmoothStep.deriv2_eq_zero_of_one_lt`;
* `SmoothStep.exists_bound_deriv_deriv2` — a common bound `M` for `|H'|` and `|H''|`;
* `SmoothStep.norm_fderiv_comp_sub_mul_norm_sq_le` — the gradient bound for the radial step
  `x ↦ H(a - b ‖x - x₀‖²)`;
* `SmoothStep.hasDerivAt_scaled`, `SmoothStep.hasDerivAt_deriv_scaled` — derivatives of the
  rescaled step `t ↦ H((t − R)/a)`;
* `SmoothStep.contDiff_scaled` — smoothness of the rescaled step.
-/

open Filter Set Topology
open scoped ContDiff

namespace SmoothStep

/-- The smooth step `H = Real.smoothTransition`. -/
local notation "H" => Real.smoothTransition

/-- The smooth step `H` is differentiable. -/
theorem hasDerivAt (t : ℝ) : HasDerivAt H (deriv H t) t :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) t).hasDerivAt

/-- The derivative of the smooth step `H` is smooth. -/
theorem contDiff_deriv {k : ℕ∞} : ContDiff ℝ k (deriv H) := by fun_prop

/-- The derivative of the smooth step `H` is continuous. -/
theorem continuous_deriv : Continuous (deriv H) := (contDiff_deriv (k := 0)).continuous

/-- The derivative of the smooth step `H` is differentiable. -/
theorem hasDerivAt_deriv (t : ℝ) : HasDerivAt (deriv H) (deriv (deriv H) t) t :=
  (((contDiff_deriv (k := 1)).differentiable (by simp)) t).hasDerivAt

/-- The second derivative of the smooth step `H` is continuous. -/
theorem continuous_deriv2 : Continuous (deriv (deriv H)) :=
  (contDiff_deriv (k := 1)).continuous_deriv le_rfl

/-- The derivative of the smooth step `H` vanishes on `(-∞, 0)`. -/
theorem deriv_eq_zero_of_neg {t : ℝ} (ht : t < 0) : deriv H t = 0 := by
  have h : H =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the smooth step `H` vanishes on `(1, ∞)`. -/
theorem deriv_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) : deriv H t = 0 := by
  have h : H =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- The second derivative of the smooth step `H` vanishes on `(-∞, 0)`. -/
theorem deriv2_eq_zero_of_neg {t : ℝ} (ht : t < 0) : deriv (deriv H) t = 0 := by
  have h : deriv H =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact deriv_eq_zero_of_neg hs
  rw [h.deriv_eq, deriv_const]

/-- The second derivative of the smooth step `H` vanishes on `(1, ∞)`. -/
theorem deriv2_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) : deriv (deriv H) t = 0 := by
  have h : deriv H =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_eq_zero_of_one_lt hs
  rw [h.deriv_eq, deriv_const]

/-- A function vanishing on `(−∞,0)` and `(1,∞)` and continuous is globally bounded. -/
theorem exists_bound_of_vanish {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ t, t < 0 → g t = 0) (h1 : ∀ t, 1 < t → g t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |g t| ≤ M := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support
    (.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦
      (not_and_or.1 ht).elim (fun h ↦ h0 t (not_le.1 h)) fun h ↦ h1 t (not_le.1 h))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The derivative of the smooth step `H` is bounded. -/
theorem exists_bound_deriv : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv H t| ≤ M :=
  exists_bound_of_vanish continuous_deriv (fun _ ↦ deriv_eq_zero_of_neg)
    (fun _ ↦ deriv_eq_zero_of_one_lt)

/-- The second derivative of the smooth step `H` is bounded. -/
theorem exists_bound_deriv2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv (deriv H) t| ≤ M :=
  exists_bound_of_vanish continuous_deriv2 (fun _ ↦ deriv2_eq_zero_of_neg)
    (fun _ ↦ deriv2_eq_zero_of_one_lt)

/-- A common bound for `|H'|` and `|H''|`. -/
theorem exists_bound_deriv_deriv2 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv H t| ≤ M ∧ |deriv (deriv H) t| ≤ M := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_bound_deriv
  obtain ⟨M₂, hM₂, h₂⟩ := exists_bound_deriv2
  exact ⟨max M₁ M₂, le_max_of_le_left hM₁, fun t ↦
    ⟨(h₁ t).trans (le_max_left _ _), (h₂ t).trans (le_max_right _ _)⟩⟩

/-- **Gradient of a radial step**: if `|H'| ≤ M`, `0 ≤ b`, `0 ≤ r` and `a ≤ b r²`, then the function
`x ↦ H(a - b ‖x - x₀‖²)`, which vanishes outside the ball `B(x₀, r)`, has a derivative of norm at
most `2 M b r` at every point. -/
theorem norm_fderiv_comp_sub_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M a b r : ℝ} (hM : ∀ t, |deriv H t| ≤ M) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hab : a ≤ b * r ^ 2) (x₀ x : E) :
    ‖fderiv ℝ (fun y ↦ H (a - b * ‖y - x₀‖ ^ 2)) x‖ ≤ 2 * M * b * r := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_total ‖x - x₀‖ r with hx | hx
  · have h := (hasDerivAt (a - b * ‖x - x₀‖ ^ 2)).comp_hasFDerivAt x
      ((((hasFDerivAt_id x).sub_const x₀).norm_sq.const_mul b).const_sub a)
    rw [show fderiv ℝ (fun y ↦ H (a - b * ‖y - x₀‖ ^ 2)) x = _ from h.fderiv]
    calc _ ≤ M * (b * (2 * ‖x - x₀‖)) := by
          simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hb]
          gcongr
          · exact hM _
          · simpa [-map_sub] using norm_nsmul_le (n := 2) (a := innerSL ℝ (x - x₀))
      _ ≤ M * (b * (2 * r)) := by gcongr
      _ = 2 * M * b * r := by ring
  · have h0 : H (a - b * ‖x - x₀‖ ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (hab.trans (by gcongr)))
    have h : IsLocalMin (fun y ↦ H (a - b * ‖y - x₀‖ ^ 2)) x :=
      .of_forall fun _ ↦ h0.trans_le (Real.smoothTransition.nonneg _)
    rw [h.fderiv_eq_zero, norm_zero]
    positivity

/-! ### The rescaled step `t ↦ H((t − R)/a)` -/

/-- The rescaled step `t ↦ H((t − R)/a)`: `0` for `t ≤ R`, `1` for `t ≥ R + a` (`a > 0`). -/
noncomputable def scaled (R a t : ℝ) : ℝ := H ((t - R) / a)

/-- The rescaled step `scaled R a` vanishes on `(-∞, R]`. -/
theorem scaled_eq_zero {R a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ R) : scaled R a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha)

/-- The rescaled step `scaled R a` equals `1` on `[R + a, ∞)`. -/
theorem scaled_eq_one {R a t : ℝ} (ha : 0 < a) (ht : R + a ≤ t) : scaled R a t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ ha]; linarith)

/-- The rescaled step is nonnegative. -/
theorem scaled_nonneg (R a t : ℝ) : 0 ≤ scaled R a t := Real.smoothTransition.nonneg _

/-- The rescaled step is at most `1`. -/
theorem scaled_le_one (R a t : ℝ) : scaled R a t ≤ 1 := Real.smoothTransition.le_one _

/-- The rescaled step is bounded by `1` in absolute value. -/
theorem abs_scaled_le_one (R a t : ℝ) : |scaled R a t| ≤ 1 := by
  rw [abs_of_nonneg (scaled_nonneg R a t)]; exact scaled_le_one R a t

/-- The rescaled step is smooth. -/
theorem contDiff_scaled {k : ℕ∞} (R a : ℝ) : ContDiff ℝ k (scaled R a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)

/-- The rescaled step has derivative `H'((t - R) / a) / a` at `t`. -/
theorem hasDerivAt_scaled (R a t : ℝ) :
    HasDerivAt (scaled R a) (deriv H ((t - R) / a) / a) t :=
  ((hasDerivAt ((t - R) / a)).comp t (((hasDerivAt_id t).sub_const R).div_const a)).congr_deriv
    (by ring)

/-- Formula for the derivative of the rescaled step. -/
theorem deriv_scaled (R a t : ℝ) : deriv (scaled R a) t = deriv H ((t - R) / a) / a :=
  (hasDerivAt_scaled R a t).deriv

/-- The derivative of the rescaled step has derivative `H''((t - R) / a) / a²` at `t`. -/
theorem hasDerivAt_deriv_scaled (R a t : ℝ) :
    HasDerivAt (fun s ↦ deriv H ((s - R) / a) / a) (deriv (deriv H) ((t - R) / a) / a / a) t := by
  simpa [div_eq_mul_inv, mul_assoc] using ((hasDerivAt_deriv ((t - R) / a)).comp t
    (((hasDerivAt_id t).sub_const R).div_const a)).div_const a

end SmoothStep

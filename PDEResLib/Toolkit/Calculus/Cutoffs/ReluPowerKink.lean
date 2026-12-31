import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Truncated powers `(x⁺)^m` and compactly supported `Cᵐ`-but-not-`Cᵐ⁺¹` profiles

The *truncated power* (ReLU power) `reluPow m x = (max x 0)^m` is the standard example of a
function that is `C^(m-1)` but not `C^m`: `(x⁺)^(m+1)` has the everywhere-defined derivative
`(m+1)(x⁺)^m` (`hasDerivAt_reluPow_succ`), hence is `Cᵐ` (`contDiff_reluPow_succ`), while its
`m`-th derivative is a multiple of `x⁺`, which is not differentiable at `0`
(`not_contDiffAt_reluPow_succ`).

Multiplying the shifted truncated power `((s - c)⁺)^(m+1)` by a smooth bump centred at `c`
gives a **compactly supported `Cᵐ` profile that is not `C^(m+1)` at the interior point `c`**
(`kinkBump`, `contDiff_kinkBump`, `tsupport_kinkBump_subset`, `not_contDiffAt_kinkBump`).  The
packaged existence statement is `exists_contDiff_tsupport_subset_not_contDiffAt`: for every
`m` and `a < c < b` there is `ψ ∈ Cᵐ(ℝ)` with `tsupport ψ ⊆ [a, b]` which is not `C^(m+1)` at
`c` (so not `C^(m+1)`, and — being differentiable — `ψ'` is not `Cᵐ`, `not_contDiff_deriv`;
pointwise, `ψ'` is not `Cᵐ` at `c`, `not_contDiffAt_deriv`).

These profiles are the generic witnesses for "one derivative is lost" statements: a `Cᵏ`
hypothesis in a PDE problem does not yield a `Cᵏ` conclusion whenever the conclusion forces an
extra derivative of the data.

## Main declarations

* `ReluPower.reluPow`, `ReluPower.hasDerivAt_reluPow_succ`, `ReluPower.contDiff_reluPow_succ`,
  `ReluPower.not_contDiffAt_reluPow_succ`.
* `ReluPower.kinkBump`, `ReluPower.contDiff_kinkBump`, `ReluPower.tsupport_kinkBump_subset`,
  `ReluPower.not_contDiffAt_kinkBump`, `ReluPower.not_contDiff_kinkBump`.
* `ReluPower.exists_contDiff_tsupport_subset_not_contDiffAt`.
* `ReluPower.not_contDiff_deriv` — `f` differentiable and not `C^(m+1)` ⇒ `f'` not `Cᵐ`.
* `ReluPower.contDiffAt_succ_of_contDiffAt_deriv`, `ReluPower.not_contDiffAt_deriv` — the pointwise
  versions: `f` differentiable and `f' ∈ Cᵐ` at `c` ⇒ `f ∈ C^(m+1)` at `c`; contrapositive.
-/

open Filter Topology Set Metric

namespace ReluPower

/-- The truncated power `x ↦ (x⁺)^m = (max x 0)^m`. -/
noncomputable def reluPow (m : ℕ) (x : ℝ) : ℝ := max x 0 ^ m

/-- For `x ≥ 0`, `reluPow m x = x ^ m`. -/
theorem reluPow_of_nonneg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : reluPow m x = x ^ m := by
  simp [reluPow, max_eq_left hx]

/-- For `x ≤ 0` and `m ≠ 0`, `reluPow m x = 0`. -/
theorem reluPow_of_nonpos {m : ℕ} (hm : m ≠ 0) {x : ℝ} (hx : x ≤ 0) : reluPow m x = 0 := by
  simp [reluPow, max_eq_right hx, zero_pow hm]

/-- The truncated power `reluPow m` is continuous. -/
theorem continuous_reluPow (m : ℕ) : Continuous (reluPow m) :=
  (continuous_id.max continuous_const).pow m

/-- `(x⁺)^(m+1) = (x⁺)^m · x` for `m ≥ 1`. -/
theorem reluPow_succ_eq_mul {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    reluPow (m + 1) x = reluPow m x * x := by
  rcases le_total x 0 with hx | hx
  · rw [reluPow_of_nonpos (Nat.succ_ne_zero m) hx, reluPow_of_nonpos (by omega) hx, zero_mul]
  · rw [reluPow_of_nonneg hx, reluPow_of_nonneg hx, pow_succ]

/-- If `g` is continuous at `0` with `g 0 = 0`, then `x ↦ g x * x` has derivative `0` at `0`. -/
theorem hasDerivAt_mul_id_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun x ↦ g x * x) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    simpa [hg0] using hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t : ℝ) ≠ 0 := ht
  simp only [zero_add, hg0, mul_zero, sub_zero, smul_eq_mul]
  rw [mul_comm (g t), ← mul_assoc, inv_mul_cancel₀ ht', one_mul]

/-- **Derivative of the truncated power**: for `m ≥ 1`, `d/dx (x⁺)^(m+1) = (m+1) (x⁺)^m`
at every point (including `0`). -/
theorem hasDerivAt_reluPow_succ {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (reluPow (m + 1)) (((m : ℝ) + 1) * reluPow m x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h' : HasDerivAt (reluPow (m + 1)) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact reluPow_of_nonpos (Nat.succ_ne_zero m) (le_of_lt hy)
    rw [reluPow_of_nonpos (by omega) hx.le, mul_zero]
    exact h'
  · have hmul : reluPow (m + 1) = fun x ↦ reluPow m x * x := funext (reluPow_succ_eq_mul hm)
    rw [hmul, reluPow_of_nonpos (by omega) le_rfl, mul_zero]
    exact hasDerivAt_mul_id_zero (continuous_reluPow m).continuousAt
      (reluPow_of_nonpos (by omega) le_rfl)
  · have h : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1)) x :=
      hasDerivAt_pow (m + 1) x
    have h' : HasDerivAt (reluPow (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1)) x := by
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact reluPow_of_nonneg (le_of_lt hy)
    rw [reluPow_of_nonneg hx.le]
    convert h' using 1
    push_cast
    simp

/-- The derivative of `reluPow (m + 1)` is `(m + 1) * reluPow m`, for `m ≥ 1`. -/
theorem deriv_reluPow_succ {m : ℕ} (hm : 1 ≤ m) :
    deriv (reluPow (m + 1)) = fun x ↦ ((m : ℝ) + 1) * reluPow m x :=
  funext fun x ↦ (hasDerivAt_reluPow_succ hm x).deriv

/-- **`(x⁺)^(m+1)` is `Cᵐ`.** -/
theorem contDiff_reluPow_succ (m : ℕ) : ContDiff ℝ m (reluPow (m + 1)) := by
  induction m with
  | zero => exact contDiff_zero.mpr (continuous_reluPow 1)
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_reluPow_succ (by omega) x).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [deriv_reluPow_succ (by omega)]
      exact contDiff_const.mul ih

/-- `x⁺` is not differentiable at `0` (since `|x| = 2 x⁺ - x`). -/
theorem not_differentiableAt_reluPow_one_zero : ¬ DifferentiableAt ℝ (reluPow 1) 0 := by
  intro h
  have habs : (abs : ℝ → ℝ) = fun x ↦ 2 * reluPow 1 x - x := by
    funext x
    simp only [reluPow, pow_one]
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
  apply not_differentiableAt_abs_zero
  rw [habs]
  exact (h.const_mul 2).sub differentiableAt_id

/-- **`(x⁺)^(m+1)` is not `C^(m+1)` at `0`**: its `m`-th derivative is `(m+1)! x⁺`. -/
theorem not_contDiffAt_reluPow_succ (m : ℕ) : ¬ ContDiffAt ℝ (m + 1) (reluPow (m + 1)) 0 := by
  induction m with
  | zero =>
    intro h
    exact not_differentiableAt_reluPow_one_zero (h.differentiableAt (by simp))
  | succ m ih =>
    intro h
    obtain ⟨f', ⟨u, hu, hf'⟩, hcd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h
    have hev : (fun y ↦ f' y 1) =ᶠ[𝓝 0]
        fun y ↦ (((m + 1 : ℕ) : ℝ) + 1) * reluPow (m + 1) y := by
      filter_upwards [hu] with y hy
      have h1 := (hasDerivAt_reluPow_succ (m := m + 1) (by omega) y).hasFDerivAt
      rw [(hf' y hy).unique h1]
      simp
    have hcd1 : ContDiffAt ℝ (m + 1) (fun y ↦ f' y 1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp 0 hcd
    have hcd2 : ContDiffAt ℝ (m + 1)
        (fun y ↦ (((m + 1 : ℕ) : ℝ) + 1) * reluPow (m + 1) y) 0 :=
      hcd1.congr_of_eventuallyEq hev.symm
    have hne : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hcd3 : ContDiffAt ℝ (m + 1) (reluPow (m + 1)) 0 := by
      have := (contDiffAt_const (c := (((m + 1 : ℕ) : ℝ) + 1)⁻¹)).mul hcd2
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only
      rw [inv_mul_cancel_left₀ hne]
    exact ih hcd3

/-- `f` differentiable but not `C^(m+1)` ⇒ `f'` is not `Cᵐ`. -/
theorem not_contDiff_deriv {f : ℝ → ℝ} {m : ℕ} (hf : Differentiable ℝ f)
    (h : ¬ ContDiff ℝ (m + 1) f) : ¬ ContDiff ℝ m (deriv f) :=
  fun hd ↦ h (contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h (by simp), hd⟩)

/-- **Pointwise version.** If `f` is differentiable and `f'` is `Cᵐ` at `c`, then `f` is
`C^(m+1)` at `c` (via `Cᵐ` regularity of `f'` on an open neighbourhood of `c`). -/
theorem contDiffAt_succ_of_contDiffAt_deriv {f : ℝ → ℝ} {m : ℕ} {c : ℝ}
    (hf : Differentiable ℝ f) (hd : ContDiffAt ℝ m (deriv f) c) : ContDiffAt ℝ (m + 1) f c := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_iff_contDiffOn_nhds (by simp)] at hd
  obtain ⟨u, hu, hdu⟩ := hd
  rw [insert_eq_of_mem (mem_univ c), nhdsWithin_univ] at hu
  obtain ⟨v, hvu, hv, hcv⟩ := _root_.mem_nhds_iff.mp hu
  have hcd : ContDiffOn ℝ (m + 1) f v :=
    (contDiffOn_succ_iff_deriv_of_isOpen hv).mpr
      ⟨hf.differentiableOn, fun h ↦ absurd h (by simp), hdu.mono hvu⟩
  exact hcd.contDiffAt (hv.mem_nhds hcv)

/-- `f` differentiable but not `C^(m+1)` at `c` ⇒ `f'` is not `Cᵐ` at `c`. -/
theorem not_contDiffAt_deriv {f : ℝ → ℝ} {m : ℕ} {c : ℝ} (hf : Differentiable ℝ f)
    (h : ¬ ContDiffAt ℝ (m + 1) f c) : ¬ ContDiffAt ℝ m (deriv f) c :=
  fun hd ↦ h (contDiffAt_succ_of_contDiffAt_deriv hf hd)

/-! ### A compactly supported `Cᵐ` profile with a kink at an interior point -/

/-- The smooth bump centred at `c` with outer radius `r` and inner radius `r/2`. -/
noncomputable def localBump (c : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffBump c :=
  ⟨r / 2, r, by positivity, by linarith⟩

/-- **The kinked bump** `kinkBump m c hr s = ((s - c)⁺)^(m+1) · b(s)`, where `b` is a smooth
bump centred at `c` with support `(c - r, c + r)`, equal to `1` on `[c - r/2, c + r/2]`.
It is `Cᵐ`, supported in `[c - r, c + r]`, and not `C^(m+1)` at `c`. -/
noncomputable def kinkBump (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) : ℝ :=
  reluPow (m + 1) (s - c) * localBump c hr s

/-- The kinked bump `kinkBump m c` is of class `C^m`. -/
theorem contDiff_kinkBump (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ m (kinkBump m c hr) :=
  ((contDiff_reluPow_succ m).comp (contDiff_id.sub contDiff_const)).mul
    (localBump c hr).contDiff

/-- The kinked bump is supported in `[c - r, c + r]`. -/
theorem tsupport_kinkBump_subset (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    tsupport (kinkBump m c hr) ⊆ Icc (c - r) (c + r) := by
  refine (tsupport_mul_subset_right (f := fun s ↦ reluPow (m + 1) (s - c))
    (g := fun s ↦ localBump c hr s)).trans ?_
  rw [(localBump c hr).tsupport_eq]
  intro s hs
  have hrOut : (localBump c hr).rOut = r := rfl
  rw [mem_closedBall, Real.dist_eq, abs_le, hrOut] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The kinked bump has compact support. -/
theorem hasCompactSupport_kinkBump (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (kinkBump m c hr) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_kinkBump_subset m c hr))

/-- Near the kink point the bump equals `1`, so `kinkBump` is just the shifted truncated power. -/
theorem kinkBump_eventuallyEq (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    kinkBump m c hr =ᶠ[𝓝 c] fun s ↦ reluPow (m + 1) (s - c) := by
  filter_upwards [closedBall_mem_nhds c (half_pos hr)] with s hs
  simp only [kinkBump]
  rw [(localBump c hr).one_of_mem_closedBall hs, mul_one]

/-- **The kinked bump is not `C^(m+1)` at its kink point.** -/
theorem not_contDiffAt_kinkBump (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ ContDiffAt ℝ (m + 1) (kinkBump m c hr) c := by
  intro h
  have h2 : ContDiffAt ℝ (m + 1) (fun s ↦ reluPow (m + 1) (s - c)) c :=
    h.congr_of_eventuallyEq (kinkBump_eventuallyEq m c hr).symm
  have h2' : ContDiffAt ℝ (m + 1) (fun s ↦ reluPow (m + 1) (s - c)) ((fun y : ℝ ↦ y + c) 0) := by
    simpa using h2
  have h3 := h2'.comp (0 : ℝ) (contDiffAt_id.add contDiffAt_const)
  refine not_contDiffAt_reluPow_succ m (h3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_))
  simp [Function.comp]

/-- The kinked bump `kinkBump m c` is not of class `C^{m+1}`, because of the kink at `c`. -/
theorem not_contDiff_kinkBump (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ ContDiff ℝ (m + 1) (kinkBump m c hr) :=
  fun h ↦ not_contDiffAt_kinkBump m c hr h.contDiffAt

/-- For `m ≥ 1`, the derivative of the kinked bump is not `Cᵐ`. -/
theorem not_contDiff_deriv_kinkBump {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ ContDiff ℝ m (deriv (kinkBump m c hr)) :=
  not_contDiff_deriv ((contDiff_kinkBump m c hr).differentiable (by norm_cast; omega))
    (not_contDiff_kinkBump m c hr)

/-- **Existence of a compactly supported `Cᵐ` profile that is not `C^(m+1)`**: for every `m`
and every `a < c < b` there is `ψ ∈ Cᵐ(ℝ)` with `tsupport ψ ⊆ [a, b]` which fails to be
`C^(m+1)` at the interior point `c`. -/
theorem exists_contDiff_tsupport_subset_not_contDiffAt (m : ℕ) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ m ψ ∧ tsupport ψ ⊆ Icc a b ∧
      ¬ ContDiffAt ℝ (m + 1) ψ c ∧ ¬ ContDiff ℝ (m + 1) ψ := by
  have hr : 0 < min (c - a) (b - c) := lt_min (by linarith) (by linarith)
  refine ⟨kinkBump m c hr, contDiff_kinkBump m c hr, ?_, not_contDiffAt_kinkBump m c hr,
    not_contDiff_kinkBump m c hr⟩
  refine (tsupport_kinkBump_subset m c hr).trans (Icc_subset_Icc ?_ ?_)
  · have := min_le_left (c - a) (b - c); linarith
  · have := min_le_right (c - a) (b - c); linarith

end ReluPower

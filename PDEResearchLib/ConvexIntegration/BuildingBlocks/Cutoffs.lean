import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Cutoffs for the perturbation (Section 4.2 of Modena–Székelyhidi)

* `TimeCutoff σ`: a smooth `ψ : ℝ → [0,1]` with `ψ = 1` on `[σ, 1 − σ]` and `ψ = 0` outside
  `(σ/2, 1 − σ/2)` (`exists_timeCutoff` for `0 < σ < 1/2`, from a smooth bump).
* `coeffCutoff ε`: a smooth `ζ : ℝ → [0,1]` with `ζ = 0` on `[−ε, ε]` and `ζ = 1` outside
  `(−2ε, 2ε)` — the cutoff `χⱼ = ζ(R₀,ⱼ)` of the paper with `ε = δ/(4d)`.
* `spow q ε r = ζ(r) · sign(r) · |r|^q` and `apow q ε r = ζ(r) · |r|^q`, the smooth versions of
  `sign(R) |R|^{1/p}` and `|R|^{1/p'}` (`contDiff_spow`, `contDiff_apow`), with
  `|spow| ≤ |r|^q`, `|apow| ≤ |r|^q` and the product identity
  `spow (1/p) ε r · apow (1/p') ε r = ζ(r)² r` for conjugate exponents (`spow_mul_apow`).
-/

open Set Filter Topology
open scoped ContDiff

namespace ConvexIntegration

/-! ### The time cutoff -/

/-- A smooth cutoff in time: `ψ = 1` on `[σ, 1−σ]`, `ψ = 0` outside `(σ/2, 1−σ/2)`, `0 ≤ ψ ≤ 1`. -/
structure TimeCutoff (σ : ℝ) where
  /-- the cutoff function -/
  ψ : ℝ → ℝ
  /-- `ψ` is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- For every `t`, `ψ t` is nonnegative. -/
  nonneg : ∀ t, 0 ≤ ψ t
  /-- For every `t`, `ψ t` is bounded above by `1`. -/
  le_one : ∀ t, ψ t ≤ 1
  /-- For every `t ∈ Icc σ (1 - σ)`, `ψ t` equals one. -/
  eq_one : ∀ t ∈ Icc σ (1 - σ), ψ t = 1
  /-- For every `t`, if `t` lies outside `Ioo (σ / 2) (1 - σ / 2)`, then `ψ t` vanishes. -/
  eq_zero : ∀ t, t ∉ Ioo (σ / 2) (1 - σ / 2) → ψ t = 0

/-- If `0 < σ` and `σ < 1 / 2`, then `TimeCutoff σ` is nonempty. -/
theorem exists_timeCutoff {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 2) : Nonempty (TimeCutoff σ) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - σ, 1 / 2 - σ / 2, by linarith, by linarith⟩
  have hrIn : b.rIn = 1 / 2 - σ := rfl
  have hrOut : b.rOut = 1 / 2 - σ / 2 := rfl
  refine ⟨⟨fun t => b t, b.contDiff, fun t => b.nonneg, fun t => b.le_one, ?_, ?_⟩⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hrIn]
    constructor <;> linarith [ht.1, ht.2]
  · intro t ht
    by_contra h
    have : t ∈ Function.support b := h
    rw [b.support_eq, Real.ball_eq_Ioo, hrOut] at this
    apply ht
    constructor <;> linarith [this.1, this.2]

/-! ### The coefficient cutoff -/

/-- The smooth bump used for the coefficient cutoff: `1` on `[−ε, ε]`, supported in `(−2ε, 2ε)`. -/
noncomputable def coeffBump {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε, 2 * ε, hε, by linarith⟩

/-- The coefficient cutoff `ζ = 1 − bump`: `0` on `[−ε, ε]`, `1` outside `(−2ε, 2ε)`. -/
noncomputable def coeffCutoff {ε : ℝ} (hε : 0 < ε) (r : ℝ) : ℝ := 1 - coeffBump hε r

namespace coeffCutoff

variable {ε : ℝ} (hε : 0 < ε)

/-- `coeffCutoff hε` is smooth. -/
theorem contDiff : ContDiff ℝ ∞ (coeffCutoff hε) :=
  contDiff_const.sub (coeffBump hε).contDiff

/-- `coeffCutoff hε r` is nonnegative. -/
theorem nonneg (r : ℝ) : 0 ≤ coeffCutoff hε r := by
  unfold coeffCutoff; linarith [(coeffBump hε).le_one (x := r)]

/-- `coeffCutoff hε r` is bounded above by `1`. -/
theorem le_one (r : ℝ) : coeffCutoff hε r ≤ 1 := by
  unfold coeffCutoff; linarith [(coeffBump hε).nonneg (x := r)]

/-- If `|r| ≤ ε`, then `coeffCutoff hε r` vanishes. -/
theorem eq_zero_of_abs_le {r : ℝ} (hr : |r| ≤ ε) : coeffCutoff hε r = 0 := by
  unfold coeffCutoff
  rw [(coeffBump hε).one_of_mem_closedBall (by
    show dist r 0 ≤ ε; rw [Real.dist_eq, sub_zero]; exact hr)]
  ring

/-- If `2 * ε ≤ |r|`, then `coeffCutoff hε r` equals one. -/
theorem eq_one_of_abs_ge {r : ℝ} (hr : 2 * ε ≤ |r|) : coeffCutoff hε r = 1 := by
  unfold coeffCutoff
  have : coeffBump hε r = 0 := by
    by_contra h
    have hs : r ∈ Function.support (coeffBump hε) := h
    have hrOut : (coeffBump hε).rOut = 2 * ε := rfl
    rw [(coeffBump hε).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, hrOut] at hs
    exact absurd hr (not_le.2 hs)
  rw [this]; ring

/-- The absolute value of `coeffCutoff hε r` is bounded above by `1`. -/
theorem abs_le_one (r : ℝ) : |coeffCutoff hε r| ≤ 1 :=
  abs_le.2 ⟨by linarith [nonneg hε r], le_one hε r⟩

/-- `ζ` vanishes on a neighbourhood of every `r` with `|r| < ε`. -/
theorem eventually_eq_zero {r : ℝ} (hr : |r| < ε) : coeffCutoff hε =ᶠ[𝓝 r] 0 := by
  have : Ioo (-ε) ε ∈ 𝓝 r := Ioo_mem_nhds (by linarith [abs_lt.1 hr]) (abs_lt.1 hr).2
  filter_upwards [this] with s hs
  exact eq_zero_of_abs_le hε (abs_le.2 ⟨hs.1.le, hs.2.le⟩)

end coeffCutoff

/-! ### The smooth signed and absolute powers -/

/-- `spow q ε r = ζ(r) · sign(r) · |r|^q` (smooth version of `sign(r) |r|^q`). -/
noncomputable def spow (q : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) : ℝ :=
  coeffCutoff hε r * (SignType.sign r : ℝ) * |r| ^ q

/-- `apow q ε r = ζ(r) · |r|^q` (smooth version of `|r|^q`). -/
noncomputable def apow (q : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) : ℝ :=
  coeffCutoff hε r * |r| ^ q

section powers

variable {ε : ℝ} (hε : 0 < ε) (q : ℝ)

/-- `sign(r) |r|^q` is smooth away from `0`. -/
theorem contDiffAt_sign_mul_abs_rpow {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (fun s => (SignType.sign s : ℝ) * |s| ^ q) r := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hev : (fun s => (SignType.sign s : ℝ) * |s| ^ q) =ᶠ[𝓝 r] fun s => -((-s) ^ q) := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      rw [sign_neg hs, abs_of_neg hs]; simp
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (contDiffAt_id.neg.rpow_const_of_ne (by simpa using hneg.ne)).neg
  · have hev : (fun s => (SignType.sign s : ℝ) * |s| ^ q) =ᶠ[𝓝 r] fun s => s ^ q := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      rw [sign_pos hs, abs_of_pos hs]; simp
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact contDiffAt_id.rpow_const_of_ne hpos.ne'

/-- If `r ≠ 0`, then the map `fun s => |s| ^ q` is smooth at `r`. -/
theorem contDiffAt_abs_rpow {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ (fun s => |s| ^ q) r := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have hev : (fun s => |s| ^ q) =ᶠ[𝓝 r] fun s => (-s) ^ q := by
      filter_upwards [Iio_mem_nhds hneg] with s hs
      rw [abs_of_neg hs]
    exact ContDiffAt.congr_of_eventuallyEq
      (contDiffAt_id.neg.rpow_const_of_ne (by simpa using hneg.ne)) hev
  · have hev : (fun s => |s| ^ q) =ᶠ[𝓝 r] fun s => s ^ q := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      rw [abs_of_pos hs]
    exact ContDiffAt.congr_of_eventuallyEq (contDiffAt_id.rpow_const_of_ne hpos.ne') hev

/-- `spow q hε` is smooth. -/
theorem contDiff_spow : ContDiff ℝ ∞ (spow q hε) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : |r| < ε
  · have hev : spow q hε =ᶠ[𝓝 r] 0 := by
      filter_upwards [coeffCutoff.eventually_eq_zero hε hr] with s hs
      simp [spow, hs]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr0 : r ≠ 0 := fun h => hr (by rw [h, abs_zero]; exact hε)
    have : spow q hε = fun s => coeffCutoff hε s * ((SignType.sign s : ℝ) * |s| ^ q) := by
      funext s; simp [spow, mul_assoc]
    rw [this]
    exact (coeffCutoff.contDiff hε).contDiffAt.mul (contDiffAt_sign_mul_abs_rpow q hr0)

/-- `apow q hε` is smooth. -/
theorem contDiff_apow : ContDiff ℝ ∞ (apow q hε) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : |r| < ε
  · have hev : apow q hε =ᶠ[𝓝 r] 0 := by
      filter_upwards [coeffCutoff.eventually_eq_zero hε hr] with s hs
      simp [apow, hs]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr0 : r ≠ 0 := fun h => hr (by rw [h, abs_zero]; exact hε)
    exact (coeffCutoff.contDiff hε).contDiffAt.mul (contDiffAt_abs_rpow q hr0)

/-- The absolute value of `spow q hε r` is bounded above by `|r| ^ q`. -/
theorem abs_spow_le (r : ℝ) : |spow q hε r| ≤ |r| ^ q := by
  unfold spow
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) q)]
  calc |coeffCutoff hε r| * |(SignType.sign r : ℝ)| * |r| ^ q
      ≤ 1 * 1 * |r| ^ q := by
        gcongr
        · exact coeffCutoff.abs_le_one hε r
        · rcases lt_trichotomy r 0 with h | h | h <;> simp [h, sign_neg, sign_pos]
    _ = |r| ^ q := by ring

/-- The absolute value of `apow q hε r` is bounded above by `|r| ^ q`. -/
theorem abs_apow_le (r : ℝ) : |apow q hε r| ≤ |r| ^ q := by
  unfold apow
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) q)]
  calc |coeffCutoff hε r| * |r| ^ q ≤ 1 * |r| ^ q := by
        gcongr; exact coeffCutoff.abs_le_one hε r
    _ = |r| ^ q := one_mul _

/-- `apow q hε r` is nonnegative. -/
theorem apow_nonneg (r : ℝ) : 0 ≤ apow q hε r :=
  mul_nonneg (coeffCutoff.nonneg hε r) (Real.rpow_nonneg (abs_nonneg r) q)

/-- If `|r| ≤ ε`, then `spow q hε r` vanishes. -/
theorem spow_eq_zero_of_abs_le {r : ℝ} (hr : |r| ≤ ε) : spow q hε r = 0 := by
  simp [spow, coeffCutoff.eq_zero_of_abs_le hε hr]

/-- If `|r| ≤ ε`, then `apow q hε r` vanishes. -/
theorem apow_eq_zero_of_abs_le {r : ℝ} (hr : |r| ≤ ε) : apow q hε r = 0 := by
  simp [apow, coeffCutoff.eq_zero_of_abs_le hε hr]

/-- `spow (1/p) · apow (1/p') = ζ² · r` for `1/p + 1/p' = 1`. -/
theorem spow_mul_apow {p p' : ℝ} (hpp' : 1 / p + 1 / p' = 1) (r : ℝ) :
    spow (1 / p) hε r * apow (1 / p') hε r = coeffCutoff hε r ^ 2 * r := by
  unfold spow apow
  have h1 : |r| ^ (1 / p) * |r| ^ (1 / p') = |r| := by
    rw [← Real.rpow_add' (abs_nonneg r) (by rw [hpp']; norm_num), hpp', Real.rpow_one]
  have h2 : (SignType.sign r : ℝ) * |r| = r := by
    rcases lt_trichotomy r 0 with h | h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [h]
    · simp [sign_pos h, abs_of_pos h]
  calc coeffCutoff hε r * (SignType.sign r : ℝ) * |r| ^ (1 / p)
        * (coeffCutoff hε r * |r| ^ (1 / p'))
      = coeffCutoff hε r ^ 2 * ((SignType.sign r : ℝ) * (|r| ^ (1 / p) * |r| ^ (1 / p'))) := by
        ring
    _ = coeffCutoff hε r ^ 2 * r := by rw [h1, h2]

end powers

end ConvexIntegration

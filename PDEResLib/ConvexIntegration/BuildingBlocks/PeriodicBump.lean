import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One-dimensional profiles and their periodized concentrations

The building blocks of Mikado flows are products of one-dimensional profiles. A **profile** is a
smooth `φ : ℝ → ℝ` supported in `(0,1)` with `∫ φ = 0` and `∫ φ² = 1` (`Profile`;
`Profile.exists` builds one from a smooth bump). Its **periodized concentration** at scale `μ`,

  `pbump μ φ t = φ (μ · fract t)`,

is a `1`-periodic smooth function supported in the thin set `{fract t < 1/μ}`, with
`∫₀¹ G (pbump μ φ) = μ⁻¹ ∫_ℝ G ∘ φ` for every continuous `G` with `G 0 = 0`
(`integral_Icc_comp_pbump`): in particular `∫₀¹ pbump = 0`, `∫₀¹ pbump² = μ⁻¹`,
`‖pbump‖_{L^r(0,1)}^r = μ⁻¹ ‖φ‖_{L^r(ℝ)}^r`. Its derivative is `μ · pbump μ (deriv φ)`
(`deriv_pbump`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ConvexIntegration

/-- A smooth profile on `ℝ` supported in `(0,1)` with zero mean and unit `L²` norm. -/
structure Profile where
  /-- the profile -/
  φ : ℝ → ℝ
  /-- `φ` is smooth. -/
  smooth : ContDiff ℝ ∞ φ
  /-- The topological support of `φ` is contained in `Ioo (0 : ℝ) 1`. -/
  tsupport_subset : tsupport φ ⊆ Ioo (0 : ℝ) 1
  /-- The profile has mean zero. -/
  integral_eq_zero : ∫ t, φ t = 0
  /-- The squared profile has integral one. -/
  integral_sq_eq_one : ∫ t, φ t ^ 2 = 1

namespace Profile

variable (P : Profile)

/-- `P.φ` is continuous. -/
theorem continuous : Continuous P.φ := P.smooth.continuous

/-- For every `t`, if `P.φ t` is nonzero, then `t` belongs to `Ioo (0 : ℝ) 1`. -/
theorem support_subset : ∀ t, P.φ t ≠ 0 → t ∈ Ioo (0 : ℝ) 1 := fun _ ht =>
  P.tsupport_subset (subset_tsupport _ ht)

/-- The derivative of a profile is again supported in `(0,1)`. -/
theorem deriv_support_subset : ∀ t, deriv P.φ t ≠ 0 → t ∈ Ioo (0 : ℝ) 1 := fun _ ht =>
  P.tsupport_subset (tsupport_deriv_subset (subset_tsupport _ ht))

/-- The derivative of `P.φ` is smooth. -/
theorem deriv_smooth : ContDiff ℝ ∞ (deriv P.φ) := by
  have h : ContDiff ℝ (∞ + 1) P.φ := by simpa using P.smooth
  exact h.deriv'

/-- The derivative of `P.φ` is continuous. -/
theorem deriv_continuous : Continuous (deriv P.φ) := P.deriv_smooth.continuous

/-- If `t ≤ 0`, then `P.φ t` vanishes. -/
theorem eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : P.φ t = 0 := by
  by_contra h
  exact absurd (P.support_subset t h).1 (not_lt.2 ht)

/-- If `1 ≤ t`, then `P.φ t` vanishes. -/
theorem eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : P.φ t = 0 := by
  by_contra h
  exact absurd (P.support_subset t h).2 (not_lt.2 ht)

/-- `P.φ` has compact support. -/
theorem hasCompactSupport : HasCompactSupport P.φ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
  intro t ht
  exact Ioo_subset_Icc_self (P.support_subset t ht)

/-- If `G` is continuous and `G 0 = 0`, then `fun t => G (P.φ t)` is integrable. -/
theorem integrable_comp {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0) :
    Integrable (fun t => G (P.φ t)) := by
  refine (hG.comp P.continuous).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
  intro t ht
  have : P.φ t ≠ 0 := fun h => ht (by simp [h, hG0])
  exact Ioo_subset_Icc_self (P.support_subset t this)

/-- Existence of a profile, from a smooth bump `b` supported in `(0, 1/2)`:
`φ₀ = b − b(· − 1/2)` has zero mean and support in `(0,1)`; normalize its `L²` norm. -/
theorem exists_profile : Nonempty Profile := by
  let b : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hsupp : ∀ t, b t ≠ 0 → t ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
    intro t ht
    have : t ∈ Function.support b := ht
    rw [b.support_eq, Real.ball_eq_Ioo] at this
    norm_num at this
    exact ⟨this.1.le, this.2.le⟩
  set φ₀ : ℝ → ℝ := fun t => b t - b (t - 1 / 2) with hφ₀
  have hφ₀c : ContDiff ℝ ∞ φ₀ := b.contDiff.sub (b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hφ₀supp' : ∀ t, φ₀ t ≠ 0 → t ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
    intro t ht
    by_cases h1 : b t = 0
    · have h2 : b (t - 1 / 2) ≠ 0 := fun h => ht (by
        show b t - b (t - 1 / 2) = 0; rw [h1, h, sub_zero])
      have := hsupp _ h2
      constructor <;> linarith [this.1, this.2]
    · have := hsupp _ h1
      constructor <;> linarith [this.1, this.2]
  have hφ₀supp : ∀ t, φ₀ t ≠ 0 → t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have := hφ₀supp' t ht
    constructor <;> linarith [this.1, this.2]
  have hφ₀int : ∫ t, φ₀ t = 0 := by
    simp only [hφ₀]
    have hint2 : Integrable (fun t => b (t - 1 / 2)) :=
      (b.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (1 / 2 : ℝ)))
    rw [integral_sub b.integrable hint2, integral_sub_right_eq_self (fun t => b t) (1 / 2), sub_self]
  have hφ₀sq_int : Integrable (fun t => φ₀ t ^ 2) := by
    refine (hφ₀c.continuous.pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    have : φ₀ t ≠ 0 := fun h => ht (by simp [h])
    exact Ioo_subset_Icc_self (hφ₀supp t this)
  have hpos : 0 < ∫ t, φ₀ t ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun t => sq_nonneg (φ₀ t)) hφ₀sq_int]
    refine (hφ₀c.continuous.pow 2).isOpen_support.measure_pos volume ⟨1 / 4, ?_⟩
    have h1 : b (1 / 4) = 1 := b.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_self]; norm_num [b])
    have h2 : b (1 / 4 - 1 / 2) = 0 := by
      by_contra h
      have := hsupp _ h
      norm_num at this
    rw [Function.mem_support]
    show (b (1 / 4) - b (1 / 4 - 1 / 2)) ^ 2 ≠ 0
    rw [h1, h2]; norm_num
  set c : ℝ := (∫ t, φ₀ t ^ 2) ^ (-(1 / 2 : ℝ)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hpos _
  refine ⟨⟨fun t => c * φ₀ t, by simpa [smul_eq_mul] using hφ₀c.const_smul c, ?_, ?_, ?_⟩⟩
  · refine (closure_minimal (t := Icc (1 / 8 : ℝ) (7 / 8)) ?_ isClosed_Icc).trans ?_
    · intro t ht
      exact hφ₀supp' t fun h => ht (by simp [h])
    · exact Icc_subset_Ioo (by norm_num) (by norm_num)
  · show ∫ t, c * φ₀ t = 0
    rw [integral_const_mul, hφ₀int, mul_zero]
  · show ∫ t, (c * φ₀ t) ^ 2 = 1
    simp only [mul_pow]
    rw [integral_const_mul, hc, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

end Profile

/-! ### The periodized concentration `pbump μ φ` -/

/-- The `1`-periodic concentration of `φ` at scale `μ`: `pbump μ φ t = φ (μ · fract t)`. -/
noncomputable def pbump (μ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := φ (μ * Int.fract t)

namespace pbump

variable {μ : ℝ} {φ : ℝ → ℝ}

/-- `pbump μ φ` has period `1`. -/
theorem periodic (μ : ℝ) (φ : ℝ → ℝ) : Function.Periodic (pbump μ φ) 1 := fun t => by
  simp [pbump, Int.fract_add_one]

/-- If `t ∈ Ico (0 : ℝ) 1`, then `pbump μ φ t` equals `φ (μ * t)`. -/
theorem apply_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pbump μ φ t = φ (μ * t) := by
  simp [pbump, Int.fract_eq_self.2 ht]

/-- Away from the integers (on `(m − 1/2, m + 1)`), `pbump μ φ` agrees with `φ (μ (· − m))`
provided `supp φ ⊆ (0,1)` and `μ ≥ 2`. -/
theorem eq_on_Ioo (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 2 ≤ μ) (m : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1)) : pbump μ φ t = φ (μ * (t - m)) := by
  unfold pbump
  by_cases hm : (m : ℝ) ≤ t
  · have hfl : ⌊t⌋ = m := Int.floor_eq_iff.2 ⟨hm, ht.2⟩
    rw [← Int.self_sub_floor, hfl]
  · push Not at hm
    have hfl : ⌊t⌋ = m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [ht.1]
    have h1 : φ (μ * Int.fract t) = 0 := by
      apply by_contra fun h => ?_
      have := (hsupp _ h).2
      rw [← Int.self_sub_floor, hfl] at this
      push_cast at this
      nlinarith [ht.1, hμ]
    have h2 : φ (μ * (t - m)) = 0 := by
      apply by_contra fun h => ?_
      have := (hsupp _ h).1
      nlinarith [hμ]
    rw [h1, h2]

/-- If `∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1` and `2 ≤ μ`, then `pbump μ φ` agrees with the map `fun t
=> φ (μ * (t - ⌊t₀⌋))` eventually along `𝓝 t₀`. -/
theorem eventuallyEq (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 2 ≤ μ) (t₀ : ℝ) :
    pbump μ φ =ᶠ[𝓝 t₀] fun t => φ (μ * (t - ⌊t₀⌋)) := by
  have hmem : t₀ ∈ Ioo ((⌊t₀⌋ : ℝ) - 1 / 2) ((⌊t₀⌋ : ℝ) + 1) :=
    ⟨by linarith [Int.floor_le t₀], Int.lt_floor_add_one t₀⟩
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
  exact eq_on_Ioo hsupp hμ _ ht

/-- Assume `φ` is smooth, `∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1`, and `2 ≤ μ`. Then `pbump μ φ` is
smooth. -/
theorem contDiff (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 2 ≤ μ) :
    ContDiff ℝ ∞ (pbump μ φ) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq hsupp hμ t₀)
  exact (hφ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt

/-- Assume `φ` is smooth, `∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1`, and `2 ≤ μ`. Then `pbump μ φ` is
continuous. -/
theorem continuous (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1)
    (hμ : 2 ≤ μ) : Continuous (pbump μ φ) :=
  (contDiff hφ hsupp hμ).continuous

/-- `(pbump μ φ)' = μ · pbump μ φ'`. -/
theorem deriv_eq (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 2 ≤ μ) :
    deriv (pbump μ φ) = fun t => μ * pbump μ (deriv φ) t := by
  funext t₀
  rw [(eventuallyEq hsupp hμ t₀).deriv_eq]
  have hinner : HasDerivAt (fun t : ℝ => μ * (t - ⌊t₀⌋)) (μ * (1 - 0)) t₀ :=
    ((hasDerivAt_id t₀).sub (hasDerivAt_const t₀ _)).const_mul μ
  have hd : HasDerivAt (fun t => φ (μ * (t - ⌊t₀⌋)))
      (deriv φ (μ * (t₀ - ⌊t₀⌋)) * (μ * (1 - 0))) t₀ :=
    (hφ.differentiable (by simp) _).hasDerivAt.comp t₀ hinner
  rw [hd.deriv, sub_zero, mul_one, mul_comm, pbump, ← Int.self_sub_floor]

/-- Assume `∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1`, `0 < μ`, and `μ⁻¹ ≤ Int.fract t`. Then `pbump μ φ
t` vanishes. -/
theorem eq_zero_of_inv_le_fract (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 0 < μ) {t : ℝ}
    (ht : μ⁻¹ ≤ Int.fract t) : pbump μ φ t = 0 := by
  unfold pbump
  by_contra h
  have h2 := (hsupp _ h).2
  have := mul_le_mul_of_nonneg_left ht hμ.le
  rw [mul_inv_cancel₀ hμ.ne'] at this
  linarith

/-- Assume `∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1`, `0 < μ`, and `pbump μ φ t ≠ 0`. Then `Int.fract t`
is strictly less than `μ⁻¹`. -/
theorem fract_lt_of_ne_zero (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1) (hμ : 0 < μ) {t : ℝ}
    (ht : pbump μ φ t ≠ 0) : Int.fract t < μ⁻¹ := by
  by_contra h
  exact ht (eq_zero_of_inv_le_fract hsupp hμ (not_lt.1 h))

/-- `∫₀¹ G (pbump μ φ) = μ⁻¹ ∫_ℝ G ∘ φ` for continuous `G` with `G 0 = 0`, `μ ≥ 1`. -/
theorem integral_Icc_comp (_hφ : Continuous φ) (hsupp : ∀ s, φ s ≠ 0 → s ∈ Ioo (0 : ℝ) 1)
    (hμ : 1 ≤ μ) {G : ℝ → ℝ} (_hG : Continuous G) (hG0 : G 0 = 0) :
    ∫ t in Icc (0 : ℝ) 1, G (pbump μ φ t) = μ⁻¹ * ∫ s, G (φ s) := by
  have hμ0 : 0 < μ := by linarith
  have h1 : ∫ t in Icc (0 : ℝ) 1, G (pbump μ φ t) = ∫ t in (0 : ℝ)..1, G (φ (μ * t)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rcases eq_or_ne t 1 with rfl | h
    · -- `t = 1`: both sides vanish
      have h0 : φ 0 = 0 := by
        by_contra h
        have := (hsupp _ h).1
        linarith
      have h1 : φ μ = 0 := by
        by_contra h
        have := (hsupp _ h).2
        linarith
      simp [pbump, h0, h1]
    · rw [apply_of_mem_Ico ⟨ht.1.le, lt_of_le_of_ne ht.2 h⟩]
  rw [h1, intervalIntegral.integral_comp_mul_left (fun s => G (φ s)) hμ0.ne', mul_zero, mul_one,
    smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le hμ0.le]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  have : φ s = 0 := by
    by_contra h
    have h' := hsupp _ h
    exact hs ⟨h'.1, h'.2.le.trans hμ⟩
  simp [this, hG0]

end pbump

end ConvexIntegration

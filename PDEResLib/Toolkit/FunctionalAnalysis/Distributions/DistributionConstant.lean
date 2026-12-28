import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing

/-!
# Distributions on `ℝᵈ` with vanishing first derivatives are constant

On `ℝᵈ = EuclideanSpace ℝ (Fin d)` we prove, purely algebraically (no continuity of the
functional is used), that a linear functional `F` on the test functions `𝓓(ℝᵈ) = C_c^∞(ℝᵈ)` which
kills every coordinate derivative `∂ⱼψ` is a constant multiple of the integral:
`F φ = c ∫ φ`. In particular a distribution `F ∈ 𝓓'(ℝᵈ)` with `∂ⱼF = 0` for all `j` is constant.

## Method

For a unit vector `v` and a test function `χ` we use the **line average**
`lineAvg v χ x = ∫ χ(x + s v) ds`, the **half-line primitive**
`linePrim v χ x = ∫_{s ≤ 0} χ(x + s v) ds` and the **averaging operator**
`avgOp η₁ v χ x = η₁(⟪x, v⟫) · lineAvg v χ x` (`η₁ ∈ C_c^∞(ℝ)`, `∫ η₁ = 1`). Both `lineAvg` and
`linePrim` are convolutions (in the variable along `v`, with parameter `x`) so they are smooth by
Mathlib's `contDiffOn_convolution_right_with_param`; `χ − avgOp η₁ v χ` has zero line averages,
hence `linePrim v (χ − avgOp η₁ v χ)` is a test function with `∂_v`-derivative `χ − avgOp η₁ v χ`.
Consequently `F χ = F (avgOp η₁ v χ)`. Iterating over the coordinate directions,
`F χ = F (avgOp_{e_d} ⋯ avgOp_{e_1} χ)` and the iterate equals `λ(χ) · η` with
`η(x) = ∏ᵢ η₁(xᵢ)`. Applying the same identity to the integral functional gives
`λ(χ) = ∫χ / ∫η`, whence `F χ = (F η / ∫ η) ∫ χ`.

## Main declarations

* `lineInt`, `contDiff_lineInt` — weighted line integrals `∫ w(t) χ(x − t v) dt` are smooth;
* `lineAvg`, `linePrim`, `avgOp` and their properties;
* `hasLineDerivAt_linePrim` — `∂_v linePrim v χ = χ`;
* `LinearMap.eq_const_mul_integral_of_lineDerivCLM_eq_zero_euclidean` — the algebraic theorem;
* `eq_const_mul_integral_of_lineDerivCLM_eq_zero` — for `F ∈ 𝓓'(ℝᵈ)`;
* `constOneDistribution`, `constDistribution c` — the regular distributions `T_1`, `T_c` of the
  constant functions (`constDistribution_apply`: `⟨T_c, φ⟩ = c ∫ φ`;
  `constDistribution_eq_smul_constOneDistribution`: `T_c = c • T_1`);
* `eq_const_smul_constOneDistribution_of_lineDerivCLM_eq_zero`,
  `eq_constDistribution_of_lineDerivCLM_eq_zero` — `∂ⱼF = 0 ∀ j ⟹ F = c • T_1 = T_c`.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped Distributions ContDiff Convolution InnerProductSpace

namespace PDEResLib.DistributionConstant

open PDEResLib.TestFunctionPairing

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ## Weighted line integrals are smooth -/

/-- The weighted line integral `∫ w(t) χ(x − t v) dt` of `χ` along the line through `x` in
direction `v`. -/
noncomputable def lineInt (w : ℝ → ℝ) (v : Ed) (χ : Ed → ℝ) (x : Ed) : ℝ :=
  ∫ t, w t * χ (x - t • v)

/-- `lineInt w v χ x` is the convolution of `w` with `t ↦ χ(x + t v)`, evaluated at `0`. -/
theorem lineInt_eq_convolution (w : ℝ → ℝ) (v : Ed) (χ : Ed → ℝ) (x : Ed) :
    lineInt w v χ x =
      (w ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t : ℝ ↦ χ (x + t • v))) 0 := by
  rw [convolution_mul]
  simp only [zero_sub, neg_smul, ← sub_eq_add_neg]
  rfl

/-- A compactly supported function vanishes outside a ball. -/
theorem exists_radius_eq_zero_of_norm_gt {X : Type*} [NormedAddCommGroup X] {χ : X → ℝ}
    (hc : HasCompactSupport χ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R < ‖y‖ → χ y = 0 := by
  obtain ⟨R₁, hR₁⟩ := hc.isCompact.isBounded.subset_closedBall (0 : X)
  refine ⟨max R₁ 0, le_max_right _ _, fun y hy ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hR₁ hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  have : R₁ ≤ max R₁ 0 := le_max_left _ _
  linarith

/-- **Smoothness of weighted line integrals.** For `w` locally integrable, `v` a unit vector and
`χ ∈ C_c^∞`, `x ↦ ∫ w(t) χ(x − t v) dt` is `C^∞`. -/
theorem contDiff_lineInt {w : ℝ → ℝ} (hw : LocallyIntegrable w) {v : Ed} (hv : ‖v‖ = 1)
    {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (lineInt w v χ) := by
  obtain ⟨R, _, hsupp⟩ := exists_radius_eq_zero_of_norm_gt hc
  rw [contDiff_iff_contDiffAt]
  intro p₀
  set g : Ed → ℝ → ℝ := fun p t ↦ χ (p + t • v) with hg
  have hcont : ContDiffOn ℝ ∞
      (fun q : Ed × ℝ ↦ (w ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g q.1) q.2)
      (Metric.ball p₀ 1 ×ˢ univ) := by
    refine contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ)
      Metric.isOpen_ball (isCompact_closedBall (0 : ℝ) (R + ‖p₀‖ + 1)) ?_ hw ?_
    · intro p t hp ht
      show χ (p + t • v) = 0
      apply hsupp
      have h1 : ‖p‖ < ‖p₀‖ + 1 := by
        have hd : dist p p₀ < 1 := Metric.mem_ball.mp hp
        rw [dist_eq_norm] at hd
        calc ‖p‖ = ‖p - p₀ + p₀‖ := by simp
          _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
          _ < ‖p₀‖ + 1 := by linarith
      have h2 : R + ‖p₀‖ + 1 < |t| := by
        simpa [Metric.mem_closedBall, Real.norm_eq_abs] using ht
      have h3 : ‖t • v‖ = |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
      have h4 := norm_sub_norm_le (t • v) (-p)
      rw [norm_neg, sub_neg_eq_add, add_comm] at h4
      linarith
    · have : ContDiff ℝ ∞ (fun q : Ed × ℝ ↦ χ (q.1 + q.2 • v)) :=
        hχ.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
      exact this.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (lineInt w v χ) (Metric.ball p₀ 1) := by
    have hemb : ContDiff ℝ ∞ (fun p : Ed ↦ (p, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
    have := hcont.comp hemb.contDiffOn (fun p hp ↦ ⟨hp, mem_univ _⟩)
    refine this.congr ?_
    intro p _
    exact lineInt_eq_convolution w v χ p
  exact h2.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

/-! ## Line averages and half-line primitives -/

/-- The line average `∫ χ(x + s v) ds`. -/
noncomputable def lineAvg (v : Ed) (χ : Ed → ℝ) (x : Ed) : ℝ := ∫ s : ℝ, χ (x + s • v)

/-- The half-line primitive `∫_{s ≤ 0} χ(x + s v) ds`. -/
noncomputable def linePrim (v : Ed) (χ : Ed → ℝ) (x : Ed) : ℝ :=
  ∫ s in Iic (0 : ℝ), χ (x + s • v)

/-- `lineAvg v χ x` equals `lineInt (fun _ ↦ (1 : ℝ)) v χ x`. -/
theorem lineAvg_eq_lineInt (v : Ed) (χ : Ed → ℝ) (x : Ed) :
    lineAvg v χ x = lineInt (fun _ ↦ (1 : ℝ)) v χ x := by
  unfold lineAvg lineInt
  simp only [one_mul]
  rw [← integral_neg_eq_self (fun s : ℝ ↦ χ (x + s • v)) volume]
  simp only [neg_smul, ← sub_eq_add_neg]

/-- `linePrim v χ x` equals `lineInt ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) v χ x`. -/
theorem linePrim_eq_lineInt (v : Ed) (χ : Ed → ℝ) (x : Ed) :
    linePrim v χ x = lineInt ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) v χ x := by
  unfold linePrim lineInt
  have h1 : ∀ t, (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t * χ (x - t • v) =
      (Ici (0 : ℝ)).indicator (fun t ↦ χ (x - t • v)) t := by
    intro t
    by_cases ht : t ∈ Ici (0 : ℝ)
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h2 : ∫ s in Iic (0 : ℝ), χ (x + s • v) =
      ∫ s in Iic (0 : ℝ), (fun t ↦ χ (x - t • v)) (-s) := by
    congr 1; funext s; simp [sub_eq_add_neg, neg_smul]
  have h3 := integral_comp_neg_Iic (0 : ℝ) (fun t ↦ χ (x - t • v))
  rw [neg_zero] at h3
  rw [h2]
  exact h3

/-- Assume `‖v‖ = 1`, `χ` is smooth, and `χ` has compact support. Then `lineAvg v χ` is smooth. -/
theorem contDiff_lineAvg {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ContDiff ℝ ∞ (lineAvg v χ) := by
  have h := contDiff_lineInt (locallyIntegrable_const (1 : ℝ)) hv hχ hc
  have : lineAvg v χ = lineInt (fun _ ↦ (1 : ℝ)) v χ := funext (lineAvg_eq_lineInt v χ)
  rw [this]; exact h

/-- Assume `‖v‖ = 1`, `χ` is smooth, and `χ` has compact support. Then `linePrim v χ` is smooth.
-/
theorem contDiff_linePrim {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ContDiff ℝ ∞ (linePrim v χ) := by
  have h := contDiff_lineInt (w := (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)))
    ((locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_Ici (a := (0 : ℝ)))) hv hχ hc
  have : linePrim v χ = lineInt ((Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) v χ :=
    funext (linePrim_eq_lineInt v χ)
  rw [this]; exact h

/-- Line averages are constant along the line. -/
theorem lineAvg_add_smul (v : Ed) (χ : Ed → ℝ) (x : Ed) (s : ℝ) :
    lineAvg v χ (x + s • v) = lineAvg v χ x := by
  unfold lineAvg
  have : ∀ t : ℝ, χ (x + s • v + t • v) = χ (x + (s + t) • v) := by
    intro t; rw [add_smul, add_assoc]
  simp_rw [this]
  exact integral_add_left_eq_self (fun u ↦ χ (x + u • v)) s

/-! ## Geometry of a unit direction -/

/-- Pythagoras: `‖y‖² = ‖y − ⟪y,v⟫v‖² + ⟪y,v⟫²` for a unit vector `v`. -/
theorem norm_sq_eq_orth_add_inner_sq {v : Ed} (hv : ‖v‖ = 1) (y : Ed) :
    ‖y‖ ^ 2 = ‖y - ⟪y, v⟫_ℝ • v‖ ^ 2 + ⟪y, v⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- If `‖v‖ = 1`, then `⟪x + s • v, v⟫_ℝ` equals `⟪x, v⟫_ℝ + s`. -/
theorem inner_add_smul_self {v : Ed} (hv : ‖v‖ = 1) (x : Ed) (s : ℝ) :
    ⟪x + s • v, v⟫_ℝ = ⟪x, v⟫_ℝ + s := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring

/-- If `‖v‖ = 1`, then `(x + s • v) - ⟪x + s • v, v⟫_ℝ • v` equals `x - ⟪x, v⟫_ℝ • v`. -/
theorem orth_add_smul {v : Ed} (hv : ‖v‖ = 1) (x : Ed) (s : ℝ) :
    (x + s • v) - ⟪x + s • v, v⟫_ℝ • v = x - ⟪x, v⟫_ℝ • v := by
  rw [inner_add_smul_self hv, add_smul]
  abel

/-- If `‖v‖ = 1`, then the absolute value of `⟪y, v⟫_ℝ` is bounded above by the norm of `y`. -/
theorem abs_inner_le_norm_of_unit {v : Ed} (hv : ‖v‖ = 1) (y : Ed) : |⟪y, v⟫_ℝ| ≤ ‖y‖ := by
  have := abs_real_inner_le_norm y v
  rwa [hv, mul_one] at this

/-- If `‖v‖ = 1`, then the norm of `y - ⟪y, v⟫_ℝ • v` is bounded above by the norm of `y`. -/
theorem norm_orth_le {v : Ed} (hv : ‖v‖ = 1) (y : Ed) : ‖y - ⟪y, v⟫_ℝ • v‖ ≤ ‖y‖ := by
  have h := norm_sq_eq_orth_add_inner_sq hv y
  have h2 : ‖y - ⟪y, v⟫_ℝ • v‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ⟪y, v⟫_ℝ]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- If `‖v‖ = 1`, then `|s| - ‖x‖` is bounded above by the norm of `x + s • v`. -/
theorem norm_add_smul_ge {v : Ed} (hv : ‖v‖ = 1) (x : Ed) (s : ℝ) :
    |s| - ‖x‖ ≤ ‖x + s • v‖ := by
  have h3 : ‖s • v‖ = |s| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
  have h4 := norm_sub_norm_le (s • v) (-x)
  rw [norm_neg, sub_neg_eq_add, add_comm, h3] at h4
  exact h4

/-! ## Vanishing along lines -/

/-- If `χ` vanishes outside the ball of radius `R` and the component of `x` orthogonal to `v` has
norm `> R`, then `χ` vanishes on the whole line `x + ℝ v`. -/
theorem eq_zero_on_line_of_orth {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} {R : ℝ}
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) {x : Ed} (hx : R < ‖x - ⟪x, v⟫_ℝ • v‖) (s : ℝ) :
    χ (x + s • v) = 0 := by
  apply hsupp
  calc R < ‖x - ⟪x, v⟫_ℝ • v‖ := hx
    _ = ‖(x + s • v) - ⟪x + s • v, v⟫_ℝ • v‖ := by rw [orth_add_smul hv]
    _ ≤ ‖x + s • v‖ := norm_orth_le hv _

/-- Assume `‖v‖ = 1`, `∀ y, R < ‖y‖ → χ y = 0`, `R < ⟪x, v⟫_ℝ`, and `0 ≤ s`. Then `χ (x + s • v)`
vanishes. -/
theorem eq_zero_of_inner_gt {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} {R : ℝ}
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) {x : Ed} (hx : R < ⟪x, v⟫_ℝ) {s : ℝ} (hs : 0 ≤ s) :
    χ (x + s • v) = 0 := by
  apply hsupp
  have h1 := abs_inner_le_norm_of_unit hv (x + s • v)
  rw [inner_add_smul_self hv] at h1
  have : R < ⟪x, v⟫_ℝ + s := by linarith
  exact lt_of_lt_of_le this ((le_abs_self _).trans h1)

/-- Assume `‖v‖ = 1`, `∀ y, R < ‖y‖ → χ y = 0`, `⟪x, v⟫_ℝ < -R`, and `s ≤ 0`. Then `χ (x + s • v)`
vanishes. -/
theorem eq_zero_of_inner_lt {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} {R : ℝ}
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) {x : Ed} (hx : ⟪x, v⟫_ℝ < -R) {s : ℝ} (hs : s ≤ 0) :
    χ (x + s • v) = 0 := by
  apply hsupp
  have h1 := abs_inner_le_norm_of_unit hv (x + s • v)
  rw [inner_add_smul_self hv] at h1
  have : R < -(⟪x, v⟫_ℝ + s) := by linarith
  exact lt_of_lt_of_le this ((neg_le_abs _).trans h1)

/-- The restriction of a continuous compactly supported function to a line is integrable. -/
theorem integrable_line {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} (hχc : Continuous χ)
    (hc : HasCompactSupport χ) (x : Ed) : Integrable (fun s : ℝ ↦ χ (x + s • v)) := by
  obtain ⟨R, _, hsupp⟩ := exists_radius_eq_zero_of_norm_gt hc
  have hcont : Continuous (fun s : ℝ ↦ χ (x + s • v)) :=
    hχc.comp (continuous_const.add (continuous_id.smul continuous_const))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + ‖x‖)) ?_
  intro s hs
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hs
  apply hsupp
  have := norm_add_smul_ge hv x s
  linarith

/-- Assume `‖v‖ = 1`, `∀ y, R < ‖y‖ → χ y = 0`, and `R < ‖x - ⟪x, v⟫_ℝ • v‖`. Then `lineAvg v χ x`
vanishes. -/
theorem lineAvg_eq_zero_of_orth {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} {R : ℝ}
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) {x : Ed} (hx : R < ‖x - ⟪x, v⟫_ℝ • v‖) :
    lineAvg v χ x = 0 := by
  simp only [lineAvg, eq_zero_on_line_of_orth hv hsupp hx, integral_zero]

/-- If all line averages of `χ` in direction `v` vanish, its half-line primitive vanishes far
away (outside the ball of radius `2R`). -/
theorem linePrim_eq_zero_of_lineAvg_eq_zero {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ}
    (hχc : Continuous χ) (hc : HasCompactSupport χ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) (havg : ∀ x, lineAvg v χ x = 0) {x : Ed}
    (hx : 2 * R < ‖x‖) : linePrim v χ x = 0 := by
  by_cases horth : R < ‖x - ⟪x, v⟫_ℝ • v‖
  · simp only [linePrim, eq_zero_on_line_of_orth hv hsupp horth, integral_zero]
  · push Not at horth
    have hin : R < |⟪x, v⟫_ℝ| := by
      by_contra hle
      push Not at hle
      have h := norm_sq_eq_orth_add_inner_sq hv x
      have h1 : ‖x - ⟪x, v⟫_ℝ • v‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) horth 2
      have h2 : ⟪x, v⟫_ℝ ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h4 : (2 * R) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (by linarith) two_ne_zero
      nlinarith
    rcases lt_abs.mp hin with hpos | hneg
    · have hint := integrable_line hv hχc hc x
      have hsplit : (∫ s in Iic (0 : ℝ), χ (x + s • v)) + ∫ s in Ioi (0 : ℝ), χ (x + s • v) =
          ∫ s : ℝ, χ (x + s • v) := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
          hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
      have hIoi : ∫ s in Ioi (0 : ℝ), χ (x + s • v) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        exact eq_zero_of_inner_gt hv hsupp hpos (le_of_lt hs)
      have h0 := havg x
      unfold lineAvg at h0
      unfold linePrim
      linarith
    · unfold linePrim
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      exact eq_zero_of_inner_lt hv hsupp (by linarith : ⟪x, v⟫_ℝ < -R) hs

/-- Assume `‖v‖ = 1`, `χ` is continuous, `χ` has compact support, and `∀ x, lineAvg v χ x = 0`.
Then `linePrim v χ` has compact support. -/
theorem hasCompactSupport_linePrim_of_lineAvg_eq_zero {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ}
    (hχc : Continuous χ) (hc : HasCompactSupport χ) (havg : ∀ x, lineAvg v χ x = 0) :
    HasCompactSupport (linePrim v χ) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_eq_zero_of_norm_gt hc
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Ed) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact linePrim_eq_zero_of_lineAvg_eq_zero hv hχc hc hR hsupp havg hx

/-! ## The averaging operator -/

/-- `avgOp η₁ v χ x = η₁(⟪x, v⟫) ∫ χ(x + s v) ds`: replaces `χ` along each line in direction `v`
by the fixed profile `η₁` carrying the same total mass. -/
noncomputable def avgOp (η₁ : ℝ → ℝ) (v : Ed) (χ : Ed → ℝ) (x : Ed) : ℝ :=
  η₁ ⟪x, v⟫_ℝ * lineAvg v χ x

/-- Assume `‖v‖ = 1`, `η₁` is smooth, `χ` is smooth, and `χ` has compact support. Then `avgOp η₁ v
χ` is smooth. -/
theorem contDiff_avgOp {v : Ed} (hv : ‖v‖ = 1) {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁)
    {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (avgOp η₁ v χ) :=
  (hη.comp (contDiff_id.inner ℝ contDiff_const)).mul (contDiff_lineAvg hv hχ hc)

/-- Assume `‖v‖ = 1`, `∀ t, Rη < |t| → η₁ t = 0`, `0 ≤ R`, `∀ y, R < ‖y‖ → χ y = 0`, and `R + Rη <
‖x‖`. Then `avgOp η₁ v χ x` vanishes. -/
theorem avgOp_eq_zero {v : Ed} (hv : ‖v‖ = 1) {η₁ : ℝ → ℝ} {Rη : ℝ}
    (hsuppη : ∀ t, Rη < |t| → η₁ t = 0) {χ : Ed → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y, R < ‖y‖ → χ y = 0) {x : Ed} (hx : R + Rη < ‖x‖) :
    avgOp η₁ v χ x = 0 := by
  unfold avgOp
  by_cases hη0 : η₁ ⟪x, v⟫_ℝ = 0
  · rw [hη0, zero_mul]
  · have hin : |⟪x, v⟫_ℝ| ≤ Rη := by
      by_contra h
      push Not at h
      exact hη0 (hsuppη _ h)
    by_cases horth : R < ‖x - ⟪x, v⟫_ℝ • v‖
    · rw [lineAvg_eq_zero_of_orth hv hsupp horth, mul_zero]
    · push Not at horth
      exfalso
      have h := norm_sq_eq_orth_add_inner_sq hv x
      have h1 : ‖x - ⟪x, v⟫_ℝ • v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) horth 2
      have h2 : ⟪x, v⟫_ℝ ^ 2 ≤ Rη ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hin 2
      have hRη : 0 ≤ Rη := (abs_nonneg _).trans hin
      have h4 : (R + Rη) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (by linarith) two_ne_zero
      nlinarith

/-- Assume `‖v‖ = 1`, `η₁` has compact support, and `χ` has compact support. Then `avgOp η₁ v χ`
has compact support. -/
theorem hasCompactSupport_avgOp {v : Ed} (hv : ‖v‖ = 1) {η₁ : ℝ → ℝ} (hηs : HasCompactSupport η₁)
    {χ : Ed → ℝ} (hc : HasCompactSupport χ) : HasCompactSupport (avgOp η₁ v χ) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_eq_zero_of_norm_gt hc
  obtain ⟨Rη, _, hsuppη⟩ := exists_radius_eq_zero_of_norm_gt hηs
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Ed) (R + Rη)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact avgOp_eq_zero hv (fun t ht ↦ hsuppη t (by rw [Real.norm_eq_abs]; exact ht)) hR hsupp hx

/-! ## The zero-average property and the derivative of the primitive -/

/-- Averaging preserves line averages when `∫ η₁ = 1`. -/
theorem lineAvg_avgOp {v : Ed} (hv : ‖v‖ = 1) {η₁ : ℝ → ℝ} (hη1 : ∫ t, η₁ t = 1) (χ : Ed → ℝ)
    (x : Ed) : lineAvg v (avgOp η₁ v χ) x = lineAvg v χ x := by
  show ∫ s : ℝ, avgOp η₁ v χ (x + s • v) = lineAvg v χ x
  simp only [avgOp, inner_add_smul_self hv, lineAvg_add_smul]
  rw [integral_mul_const, integral_add_left_eq_self η₁ ⟪x, v⟫_ℝ, hη1, one_mul]

/-- Assume `‖v‖ = 1`, `χ` is continuous, `χ` has compact support, `ψ` is continuous, and `ψ` has
compact support. Then `lineAvg v (χ - ψ) x` equals `lineAvg v χ x - lineAvg v ψ x`. -/
theorem lineAvg_sub {v : Ed} (hv : ‖v‖ = 1) {χ ψ : Ed → ℝ} (hχc : Continuous χ)
    (hχs : HasCompactSupport χ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (x : Ed) :
    lineAvg v (χ - ψ) x = lineAvg v χ x - lineAvg v ψ x := by
  unfold lineAvg
  simp only [Pi.sub_apply]
  exact integral_sub (integrable_line hv hχc hχs x) (integrable_line hv hψc hψs x)

/-- Assume `‖v‖ = 1`, `η₁` is smooth, `η₁` has compact support, `∫ t, η₁ t = 1`, `χ` is smooth,
and `χ` has compact support. Then `lineAvg v (χ - avgOp η₁ v χ) x` vanishes. -/
theorem lineAvg_sub_avgOp {v : Ed} (hv : ‖v‖ = 1) {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁)
    (hηs : HasCompactSupport η₁) (hη1 : ∫ t, η₁ t = 1) {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (x : Ed) : lineAvg v (χ - avgOp η₁ v χ) x = 0 := by
  rw [lineAvg_sub hv hχ.continuous hc (contDiff_avgOp hv hη hχ hc).continuous
    (hasCompactSupport_avgOp hv hηs hc) x, lineAvg_avgOp hv hη1, sub_self]

/-- **`∂_v linePrim v χ = χ`.** -/
theorem hasLineDerivAt_linePrim {v : Ed} (hv : ‖v‖ = 1) {χ : Ed → ℝ} (hχc : Continuous χ)
    (hc : HasCompactSupport χ) (x : Ed) : HasLineDerivAt ℝ (linePrim v χ) (χ x) x v := by
  obtain ⟨R, _, hsupp⟩ := exists_radius_eq_zero_of_norm_gt hc
  unfold HasLineDerivAt
  set h : ℝ → ℝ := fun u ↦ χ (x + u • v) with hh
  have hcont : Continuous h :=
    hχc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h1 : ∀ t : ℝ, linePrim v χ (x + t • v) = ∫ u in Iic t, h u := by
    intro t
    unfold linePrim
    have hts : ∀ s : ℝ, χ (x + t • v + s • v) = h (t + s) := by
      intro s; simp only [hh, add_smul, add_assoc]
    simp_rw [hts]
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_left_eq_self (fun u ↦ (Iic t).indicator h u) t]
    congr 1
    funext s
    simp only [indicator_apply, mem_Iic, add_le_iff_nonpos_right]
  set a : ℝ := -(R + ‖x‖ + 1) with ha
  have ha0 : a < 0 := by have := norm_nonneg x; linarith
  have hzero : ∀ u, u ≤ a → h u = 0 := by
    intro u hu
    apply hsupp
    have := norm_add_smul_ge hv x u
    have habs : |u| = -u := abs_of_nonpos (by linarith [norm_nonneg x])
    linarith
  have h2 : ∀ t, a < t → (∫ u in Iic t, h u) = ∫ u in a..t, h u := by
    intro t hat
    rw [intervalIntegral.integral_of_le hat.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
    intro u hu
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_and, not_le] at hu
    apply hzero
    by_contra hlt
    push Not at hlt
    exact absurd (hu.2 hlt) (not_lt.mpr hu.1)
  have h3 : HasDerivAt (fun u ↦ ∫ s in a..u, h s) (h 0) 0 :=
    (hcont.integral_hasStrictDerivAt a 0).hasDerivAt
  have h4 : h 0 = χ x := by simp [hh]
  rw [h4] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha0] with t ht
  rw [h1 t, h2 t ht]

/-! ## Bundling and the invariance `F χ = F (avgOp χ)` -/

/-- Bundle a smooth compactly supported function as a test function on `ℝᵈ`. -/
def mkTest (χ : Ed → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    𝓓((⊤ : Opens Ed), ℝ) :=
  ⟨χ, hχ, hc, by rw [Opens.coe_top]; exact subset_univ _⟩

/-- If `χ` is smooth and `χ` has compact support, then `mkTest χ hχ hc x` equals `χ x`. -/
@[simp] theorem mkTest_apply (χ : Ed → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (x : Ed) : mkTest χ hχ hc x = χ x := rfl

/-- `mkTest (φ : Ed → ℝ) φ.contDiff φ.hasCompactSupport` equals `φ`. -/
theorem mkTest_coe (φ : 𝓓((⊤ : Opens Ed), ℝ)) :
    mkTest (φ : Ed → ℝ) φ.contDiff φ.hasCompactSupport = φ :=
  TestFunction.ext fun _ ↦ rfl

/-- If the linear functional `F` kills all `∂_v`-derivatives, then `F χ = F (avgOp η₁ v χ)`. -/
theorem apply_mkTest_eq_apply_mkTest_avgOp (F : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ) {v : Ed}
    (hv : ‖v‖ = 1)
    (hF : ∀ ψ : 𝓓((⊤ : Opens Ed), ℝ), F (TestFunction.lineDerivCLM ℝ v ψ) = 0)
    {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁) (hηs : HasCompactSupport η₁) (hη1 : ∫ t, η₁ t = 1)
    {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    F (mkTest χ hχ hc) = F (mkTest (avgOp η₁ v χ) (contDiff_avgOp hv hη hχ hc)
      (hasCompactSupport_avgOp hv hηs hc)) := by
  set χ' : Ed → ℝ := χ - avgOp η₁ v χ with hχ'
  have hχ's : ContDiff ℝ ∞ χ' := hχ.sub (contDiff_avgOp hv hη hχ hc)
  have hχ'c : HasCompactSupport χ' := hc.sub (hasCompactSupport_avgOp hv hηs hc)
  have havg : ∀ x, lineAvg v χ' x = 0 := lineAvg_sub_avgOp hv hη hηs hη1 hχ hc
  set ψ : 𝓓((⊤ : Opens Ed), ℝ) := mkTest (linePrim v χ') (contDiff_linePrim hv hχ's hχ'c)
    (hasCompactSupport_linePrim_of_lineAvg_eq_zero hv hχ's.continuous hχ'c havg) with hψdef
  have hψ : (TestFunction.lineDerivCLM ℝ v ψ : 𝓓((⊤ : Opens Ed), ℝ)) =
      mkTest χ hχ hc - mkTest (avgOp η₁ v χ) (contDiff_avgOp hv hη hχ hc)
        (hasCompactSupport_avgOp hv hηs hc) := by
    apply TestFunction.ext
    intro x
    rw [TestFunction.lineDerivCLM_apply_of_le le_top]
    show lineDeriv ℝ (linePrim v χ') x v = χ x - avgOp η₁ v χ x
    rw [(hasLineDerivAt_linePrim hv hχ's.continuous hχ'c x).lineDeriv]
    rfl
  have := hF ψ
  rw [hψ, map_sub, sub_eq_zero] at this
  exact this

/-! ## Iterating over the coordinate directions -/

local notation "e[" j "]" => EuclideanSpace.single j (1 : ℝ)

/-- The norm of `e[j]` equals one. -/
theorem norm_single_one (j : Fin d) : ‖e[j]‖ = 1 := by simp

/-- Iterated averaging along a list of coordinate directions. -/
noncomputable def avgIter (η₁ : ℝ → ℝ) : List (Fin d) → (Ed → ℝ) → (Ed → ℝ)
  | [], χ => χ
  | j :: l, χ => avgOp η₁ e[j] (avgIter η₁ l χ)

/-- Iterated coordinate averaging preserves smoothness and compact support. -/
theorem contDiff_avgIter {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁) (hηs : HasCompactSupport η₁) :
    ∀ (l : List (Fin d)) {χ : Ed → ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ContDiff ℝ ∞ (avgIter η₁ l χ) ∧ HasCompactSupport (avgIter η₁ l χ)
  | [], _, hχ, hc => ⟨hχ, hc⟩
  | j :: l, _, hχ, hc => by
      obtain ⟨h1, h2⟩ := contDiff_avgIter hη hηs l hχ hc
      exact ⟨contDiff_avgOp (norm_single_one j) hη h1 h2,
        hasCompactSupport_avgOp (norm_single_one j) hηs h2⟩

/-- The distribution gives the same value on a test function and on its iterated coordinate
average under the averaging hypotheses. -/
theorem apply_mkTest_avgIter (F : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ (j : Fin d) (ψ : 𝓓((⊤ : Opens Ed), ℝ)), F (TestFunction.lineDerivCLM ℝ e[j] ψ) = 0)
    {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁) (hηs : HasCompactSupport η₁) (hη1 : ∫ t, η₁ t = 1) :
    ∀ (l : List (Fin d)) {χ : Ed → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ),
      F (mkTest (avgIter η₁ l χ) (contDiff_avgIter hη hηs l hχ hc).1
        (contDiff_avgIter hη hηs l hχ hc).2) = F (mkTest χ hχ hc)
  | [], _, _, _ => rfl
  | j :: l, χ, hχ, hc => by
      rw [← apply_mkTest_avgIter F hF hη hηs hη1 l hχ hc]
      exact (apply_mkTest_eq_apply_mkTest_avgOp F (norm_single_one j) (hF j) hη hηs hη1
        (contDiff_avgIter hη hηs l hχ hc).1 (contDiff_avgIter hη hηs l hχ hc).2).symm

/-- `⟪x, e[j]⟫_ℝ` equals `x j`. -/
theorem inner_single_one (x : Ed) (j : Fin d) : ⟪x, e[j]⟫_ℝ = x j := by
  rw [EuclideanSpace.inner_single_right]; simp

/-- If `i ≠ j`, then `(x + s • e[j]) i` equals `x i`. -/
theorem add_smul_single_apply (x : Ed) (j i : Fin d) (s : ℝ) (hij : i ≠ j) :
    (x + s • e[j]) i = x i := by
  simp [hij]

/-- **Structure of the iterate**: `avgIter l χ = (∏_{i ∈ l} η₁(xᵢ)) · Ψ` with `Ψ` invariant under
translations along every `e_i`, `i ∈ l`. -/
theorem avgIter_structure {η₁ : ℝ → ℝ} (χ : Ed → ℝ) : ∀ (l : List (Fin d)), l.Nodup →
    ∃ Ψ : Ed → ℝ, (∀ i ∈ l, ∀ (x : Ed) (s : ℝ), Ψ (x + s • e[i]) = Ψ x) ∧
      ∀ x, avgIter η₁ l χ x = (l.map fun i ↦ η₁ (x i)).prod * Ψ x
  | [], _ => ⟨χ, fun _ hi ↦ absurd hi List.not_mem_nil,
      fun x ↦ by rw [List.map_nil, List.prod_nil, one_mul]; rfl⟩
  | j :: l, hnd => by
      obtain ⟨Ψ, hΨinv, hΨ⟩ := avgIter_structure (η₁ := η₁) χ l (List.nodup_cons.mp hnd).2
      have hj : j ∉ l := (List.nodup_cons.mp hnd).1
      refine ⟨fun x ↦ ∫ s : ℝ, Ψ (x + s • e[j]), ?_, ?_⟩
      · intro i hi x t
        rcases List.mem_cons.mp hi with rfl | hil
        · show ∫ s : ℝ, Ψ (x + t • e[i] + s • e[i]) = ∫ s : ℝ, Ψ (x + s • e[i])
          have : ∀ s : ℝ, Ψ (x + t • e[i] + s • e[i]) = Ψ (x + (t + s) • e[i]) := by
            intro s; rw [add_smul, add_assoc]
          simp_rw [this]
          exact integral_add_left_eq_self (fun u ↦ Ψ (x + u • e[i])) t
        · show ∫ s : ℝ, Ψ (x + t • e[i] + s • e[j]) = ∫ s : ℝ, Ψ (x + s • e[j])
          congr 1; funext s
          rw [add_right_comm, hΨinv i hil]
      · intro x
        show avgOp η₁ e[j] (avgIter η₁ l χ) x = _
        unfold avgOp lineAvg
        rw [inner_single_one]
        simp_rw [hΨ]
        rw [List.map_cons, List.prod_cons]
        have hprod : ∀ s : ℝ, ((l.map fun i ↦ η₁ ((x + s • e[j]) i)).prod) =
            (l.map fun i ↦ η₁ (x i)).prod := by
          intro s
          congr 1
          apply List.map_congr_left
          intro i hi
          rw [add_smul_single_apply x j i s (fun h ↦ hj (h ▸ hi))]
        simp_rw [hprod]
        rw [integral_const_mul]
        ring

/-- A function invariant under all coordinate translations is constant. -/
theorem eq_apply_zero_of_forall_invariant {Ψ : Ed → ℝ}
    (hΨ : ∀ (i : Fin d) (x : Ed) (s : ℝ), Ψ (x + s • e[i]) = Ψ x) (x : Ed) : Ψ x = Ψ 0 := by
  have hx : x = ∑ i, x i • e[i] := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using this.symm
  have key : ∀ s : Finset (Fin d), Ψ (∑ i ∈ s, x i • e[i]) = Ψ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_comm, hΨ, ih]
  rw [hx]
  exact key Finset.univ

/-! ## The product bump `η(x) = ∏ᵢ η₁(xᵢ)` -/

/-- `prodBump η₁ x = ∏ᵢ η₁(xᵢ)`. -/
noncomputable def prodBump (d : ℕ) (η₁ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, η₁ (x i)

/-- `((List.finRange d).map fun i ↦ η₁ (x i)).prod` equals `prodBump d η₁ x`. -/
theorem prodBump_eq_list (η₁ : ℝ → ℝ) (x : Ed) :
    ((List.finRange d).map fun i ↦ η₁ (x i)).prod = prodBump d η₁ x := by
  unfold prodBump; rw [Fin.prod_univ_def]

/-- If `η₁` is smooth, then `prodBump d η₁` is smooth. -/
theorem contDiff_prodBump {η₁ : ℝ → ℝ} (hη : ContDiff ℝ ∞ η₁) :
    ContDiff ℝ ∞ (prodBump d η₁) := by
  unfold prodBump
  exact contDiff_prod (t := Finset.univ) (f := fun i (x : Ed) ↦ η₁ (x i))
    (fun i _ ↦ hη.comp (contDiff_euclidean.mp contDiff_id i))

/-- If `η₁` has compact support, then `prodBump d η₁` has compact support. -/
theorem hasCompactSupport_prodBump {η₁ : ℝ → ℝ} (hηs : HasCompactSupport η₁) :
    HasCompactSupport (prodBump d η₁) := by
  obtain ⟨Rη, hRη, hsuppη⟩ := exists_radius_eq_zero_of_norm_gt hηs
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Ed) (Real.sqrt d * Rη)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  by_contra hne
  have hall : ∀ i, |x i| ≤ Rη := by
    intro i
    by_contra hlt
    push Not at hlt
    apply hne
    unfold prodBump
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hsuppη (x i) (by rwa [Real.norm_eq_abs]))
  have h1 : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ i, (x i) ^ 2 ≤ ∑ _i : Fin d, Rη ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall i) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (Real.sqrt d * Rη) ^ 2 = d * Rη ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h4 : (Real.sqrt d * Rη) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
  linarith

/-- If `∀ t, 0 ≤ η₁ t`, then `prodBump d η₁ x` is nonnegative. -/
theorem prodBump_nonneg {η₁ : ℝ → ℝ} (h : ∀ t, 0 ≤ η₁ t) (x : Ed) : 0 ≤ prodBump d η₁ x :=
  Finset.prod_nonneg fun _ _ ↦ h _

/-- If `0 < η₁ 0`, then `prodBump d η₁ 0` is positive. -/
theorem prodBump_zero_pos {η₁ : ℝ → ℝ} (h : 0 < η₁ 0) : 0 < prodBump d η₁ 0 := by
  unfold prodBump
  simp only [PiLp.zero_apply]
  exact Finset.prod_pos fun _ _ ↦ h

/-! ## A normalised bump on `ℝ` -/

/-- A fixed bump function on `ℝ` (`= 1` on `[-1,1]`, supported in `[-2,2]`). -/
noncomputable def stdBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The normalised bump `η₁ = stdBump / ∫ stdBump`. -/
noncomputable def η₁ : ℝ → ℝ := stdBump.normed volume

/-- `η₁` is smooth. -/
theorem contDiff_η₁ : ContDiff ℝ ∞ η₁ := stdBump.contDiff_normed
/-- `η₁` has compact support. -/
theorem hasCompactSupport_η₁ : HasCompactSupport η₁ := stdBump.hasCompactSupport_normed
/-- `∫ t, η₁ t` equals one. -/
theorem integral_η₁ : ∫ t, η₁ t = 1 := stdBump.integral_normed
/-- `η₁ t` is nonnegative. -/
theorem η₁_nonneg (t : ℝ) : 0 ≤ η₁ t := stdBump.nonneg_normed t
/-- `η₁ 0` is positive. -/
theorem η₁_zero_pos : 0 < η₁ 0 := by
  have h : η₁ 0 = stdBump 0 / ∫ x, stdBump x := rfl
  rw [h]
  apply div_pos
  · rw [stdBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    exact one_pos
  · exact stdBump.integral_pos

/-! ## Main theorems -/

/-- `fun x ↦ φ x` is integrable. -/
theorem testFunction_integrable (φ : 𝓓((⊤ : Opens Ed), ℝ)) : Integrable (fun x ↦ φ x) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

/-- The integral, as a linear functional on test functions. -/
noncomputable def integralLM : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, φ x
  map_add' φ ψ := by
    show ∫ x, (φ + ψ) x = (∫ x, φ x) + ∫ x, ψ x
    simp only [FunLike.coe_add, Pi.add_apply]
    exact integral_add (testFunction_integrable φ) (testFunction_integrable ψ)
  map_smul' c φ := by
    show ∫ x, (c • φ) x = c • ∫ x, φ x
    simp only [FunLike.coe_smul, Pi.smul_apply]
    exact integral_smul c _

/-- `integralLM φ` is the integral `∫ x, φ x`. -/
theorem integralLM_apply (φ : 𝓓((⊤ : Opens Ed), ℝ)) : integralLM φ = ∫ x, φ x := rfl

/-- The integral kills all derivatives: `∫ ∂_v ψ = 0`. -/
theorem integralLM_lineDerivCLM (v : Ed) (ψ : 𝓓((⊤ : Opens Ed), ℝ)) :
    integralLM (TestFunction.lineDerivCLM ℝ v ψ) = 0 := by
  rw [integralLM_apply]
  simp_rw [TestFunction.lineDerivCLM_apply_of_le le_top]
  have h := integral_mul_dirDeriv_eq_neg (μ := volume) isOpen_univ (g := fun _ ↦ (1 : ℝ))
    contDiffOn_const (ψ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) ψ.hasCompactSupport
    (subset_univ _) v
  simp only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] at h
  rw [← h]
  congr 1
  funext x
  exact ((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

/-- **Algebraic constancy theorem on `ℝᵈ`.** A linear functional on `𝓓(ℝᵈ)` that kills every
coordinate derivative `∂ⱼψ` is a constant multiple of the integral. -/
theorem _root_.LinearMap.eq_const_mul_integral_of_lineDerivCLM_eq_zero_euclidean
    (F : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ (j : Fin d) (ψ : 𝓓((⊤ : Opens Ed), ℝ)), F (TestFunction.lineDerivCLM ℝ e[j] ψ) = 0) :
    ∃ c : ℝ, ∀ φ : 𝓓((⊤ : Opens Ed), ℝ), F φ = c * ∫ x, φ x := by
  set η : 𝓓((⊤ : Opens Ed), ℝ) := mkTest (prodBump d η₁) (contDiff_prodBump contDiff_η₁)
    (hasCompactSupport_prodBump hasCompactSupport_η₁) with hη
  have hηpos : 0 < ∫ x, η x :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (contDiff_prodBump contDiff_η₁).continuous
      (hasCompactSupport_prodBump hasCompactSupport_η₁)
      (prodBump_nonneg η₁_nonneg) (prodBump_zero_pos η₁_zero_pos).ne'
  -- for every `φ` there is `lam` with `F' φ = lam * F' η` for EVERY admissible `F'`
  have key : ∀ φ : 𝓓((⊤ : Opens Ed), ℝ), ∃ lam : ℝ, ∀ F' : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ,
      (∀ (j : Fin d) (ψ : 𝓓((⊤ : Opens Ed), ℝ)), F' (TestFunction.lineDerivCLM ℝ e[j] ψ) = 0) →
      F' φ = lam * F' η := by
    intro φ
    obtain ⟨Ψ, hΨinv, hΨ⟩ := avgIter_structure (η₁ := η₁) (φ : Ed → ℝ) (List.finRange d)
      (List.nodup_finRange d)
    refine ⟨Ψ 0, fun F' hF' ↦ ?_⟩
    have h1 := apply_mkTest_avgIter F' hF' contDiff_η₁ hasCompactSupport_η₁ integral_η₁
      (List.finRange d) φ.contDiff φ.hasCompactSupport
    have h2 : mkTest (avgIter η₁ (List.finRange d) φ)
        (contDiff_avgIter contDiff_η₁ hasCompactSupport_η₁ (List.finRange d) φ.contDiff
          φ.hasCompactSupport).1
        (contDiff_avgIter contDiff_η₁ hasCompactSupport_η₁ (List.finRange d) φ.contDiff
          φ.hasCompactSupport).2 = (Ψ 0) • η := by
      apply TestFunction.ext
      intro x
      rw [mkTest_apply, hΨ x, prodBump_eq_list,
        eq_apply_zero_of_forall_invariant (fun i ↦ hΨinv i (List.mem_finRange i)) x]
      simp only [hη, FunLike.coe_smul, Pi.smul_apply, mkTest_apply, smul_eq_mul]
      ring
    rw [h2, map_smul, smul_eq_mul, mkTest_coe] at h1
    exact h1.symm
  refine ⟨F η / ∫ x, η x, fun φ ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := key φ
  have h1 := hlam F hF
  have h2 := hlam integralLM (fun j ψ ↦ integralLM_lineDerivCLM e[j] ψ)
  rw [integralLM_apply, integralLM_apply] at h2
  rw [h1, h2]
  field_simp

/-- **A distribution on `ℝᵈ` with vanishing first derivatives is constant** (pairing form):
`∂ⱼF = 0` for all `j` implies `⟨F, φ⟩ = c ∫ φ`. -/
theorem eq_const_mul_integral_of_lineDerivCLM_eq_zero (F : 𝓓'((⊤ : Opens Ed), ℝ))
    (hF : ∀ j : Fin d, (Distribution.lineDerivCLM e[j] F : 𝓓'((⊤ : Opens Ed), ℝ)) = 0) :
    ∃ c : ℝ, ∀ φ : 𝓓((⊤ : Opens Ed), ℝ), F φ = c * ∫ x, φ x := by
  apply LinearMap.eq_const_mul_integral_of_lineDerivCLM_eq_zero_euclidean
    (F : 𝓓((⊤ : Opens Ed), ℝ) →ₗ[ℝ] ℝ)
  intro j ψ
  have h := congrArg (fun T : 𝓓'((⊤ : Opens Ed), ℝ) ↦ T ψ) (hF j)
  simp only [Distribution.lineDerivCLM_apply, zero_apply] at h
  show F (TestFunction.lineDerivCLM ℝ e[j] ψ) = 0
  linarith

/-- The regular distribution of the constant function `1` on `ℝᵈ`. -/
noncomputable abbrev constOneDistribution : 𝓓'((⊤ : Opens Ed), ℝ) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume (fun _ : Ed ↦ (1 : ℝ))

/-- `constOneDistribution φ` is the integral `∫ x, φ x`. -/
theorem constOneDistribution_apply (φ : 𝓓((⊤ : Opens Ed), ℝ)) :
    constOneDistribution φ = ∫ x, φ x := by
  have hloc : LocallyIntegrableOn (fun _ : Ed ↦ (1 : ℝ)) (⊤ : Opens Ed) volume :=
    (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
  exact (TestFunction.integralAgainstBilinCLM_eq_integral hloc).trans (by simp)

/-- **A distribution on `ℝᵈ` with vanishing first derivatives is constant**: `F = c • T_1`. -/
theorem eq_const_smul_constOneDistribution_of_lineDerivCLM_eq_zero (F : 𝓓'((⊤ : Opens Ed), ℝ))
    (hF : ∀ j : Fin d, (Distribution.lineDerivCLM e[j] F : 𝓓'((⊤ : Opens Ed), ℝ)) = 0) :
    ∃ c : ℝ, F = c • constOneDistribution := by
  obtain ⟨c, hc⟩ := eq_const_mul_integral_of_lineDerivCLM_eq_zero F hF
  refine ⟨c, ?_⟩
  ext φ
  rw [hc φ, FunLike.coe_smul, Pi.smul_apply, constOneDistribution_apply, smul_eq_mul]

/-- The regular distribution `T_c` of the constant function `c` on `ℝᵈ`:
`⟨T_c, φ⟩ = ∫ φ(x) c dx` (Mathlib's `TestFunction.integralAgainstBilinCLM` for real
multiplication and Lebesgue measure). -/
noncomputable abbrev constDistribution (c : ℝ) : 𝓓'((⊤ : Opens Ed), ℝ) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume (fun _ : Ed ↦ c)

/-- `constDistribution c φ` equals `c * ∫ x, φ x`. -/
theorem constDistribution_apply (c : ℝ) (φ : 𝓓((⊤ : Opens Ed), ℝ)) :
    constDistribution c φ = c * ∫ x, φ x := by
  have hloc : LocallyIntegrableOn (fun _ : Ed ↦ c) (⊤ : Opens Ed) volume :=
    (locallyIntegrable_const c).locallyIntegrableOn _
  refine (TestFunction.integralAgainstBilinCLM_eq_integral hloc).trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  rw [integral_mul_const, mul_comm]

/-- `T_c = c • T_1`. -/
theorem constDistribution_eq_smul_constOneDistribution (c : ℝ) :
    (constDistribution c : 𝓓'((⊤ : Opens Ed), ℝ)) = c • constOneDistribution := by
  ext φ
  rw [constDistribution_apply, FunLike.coe_smul, Pi.smul_apply, constOneDistribution_apply,
    smul_eq_mul]

/-- **A distribution on `ℝᵈ` with vanishing first derivatives is constant**: `F = T_c` for some
`c ∈ ℝ`, where `T_c` is the regular distribution of the constant function `c`. -/
theorem eq_constDistribution_of_lineDerivCLM_eq_zero (F : 𝓓'((⊤ : Opens Ed), ℝ))
    (hF : ∀ j : Fin d, (Distribution.lineDerivCLM e[j] F : 𝓓'((⊤ : Opens Ed), ℝ)) = 0) :
    ∃ c : ℝ, F = constDistribution c := by
  obtain ⟨c, hc⟩ := eq_const_mul_integral_of_lineDerivCLM_eq_zero F hF
  refine ⟨c, ?_⟩
  ext φ
  rw [hc φ, constDistribution_apply]

end PDEResLib.DistributionConstant

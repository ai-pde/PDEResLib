import Mathlib.MeasureTheory.Function.L2Space

/-!
# `‖g‖² = ∫ ‖g‖²` on `L²(μ)` for an arbitrary measure space

The squared `L²` norm of an element `g : Lp F 2 μ` equals the Bochner integral of `‖g x‖²`
(`L2NormSq.norm_sq_eq_integral`). The library has this fact for Lebesgue measure on an inner product
space (`FourierMultiplierL2.norm_sq_eq_integral`) and on `ℝ`; this is the version for a general
σ-finite-free measure space (e.g. the product `ℝ × ℝⁿ` with its product Lebesgue measure, which is
not an inner product space), together with the companion identity for `MemLp.toLp`
(`L2NormSq.norm_toLp_sq_eq_integral`). Indicators of pairwise disjoint sets of positive finite
measure are linearly independent in `L²(μ)` (`PDEResLib.linearIndependent_indicatorConstLp`).
-/

open MeasureTheory
open scoped ENNReal

namespace L2NormSq

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

/-- `‖g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)`. -/
theorem norm_sq_eq_integral (g : Lp F 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity)]
  have := Real.rpow_inv_natCast_pow (x := ∫ x, ‖g x‖ ^ 2 ∂μ) (n := 2)
    (integral_nonneg fun x ↦ by positivity) two_ne_zero
  simpa using this

/-- `‖toLp g‖² = ∫ ‖g x‖² dμ` for `g ∈ L²(μ, F)` given as a function. -/
theorem norm_toLp_sq_eq_integral {g : α → F} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

end L2NormSq

/-- Indicators of pairwise disjoint sets of positive finite measure, times a fixed vector `e ≠ 0`,
are linearly independent in `L²(μ; G)`. -/
theorem PDEResLib.linearIndependent_indicatorConstLp {α κ G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {A : κ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hfin : ∀ n, μ (A n) ≠ ⊤) (hpos : ∀ n, μ (A n) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint A)) {e : G} (he : e ≠ 0) :
    LinearIndependent ℝ fun n ↦ indicatorConstLp 2 (hA n) (hfin n) e := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun n h ↦ ?_) fun m n hmn ↦ ?_
  · have := congrArg norm h
    simp [norm_indicatorConstLp, he, measureReal_def, ENNReal.toReal_eq_zero_iff, hpos n,
      hfin n] at this
  · beta_reduce
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA n) (hμs := hfin n) (c := e)]
      with y h hy
    rw [h, Set.indicator_of_notMem (Set.disjoint_left.1 (hd hmn) hy), inner_zero_right]

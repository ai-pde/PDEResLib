import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import PDEResLib.Toolkit.FunctionSpaces.Holder.SegmentAverage

/-!
# Uniformly elliptic nonlinear fluxes

The structure conditions for quasilinear equations `−∇·a(∇u) = f`: the flux `a` is of class `C¹` and
its differential is bounded and uniformly positive. The difference `a(q) − a(p)` is the image of
`q − p` under the average of the differential over the segment `[p, q]`, a matrix with the same
ellipticity constants. In this way differences of solutions solve linear equations.

## Main definitions

* `IsEllipticFlux lam Lam a`: the structure conditions.
* `averagedFDeriv a p q`: the average of `Da` over the segment `[p, q]`.

## Main results

* `IsEllipticFlux.averagedFDeriv_apply_sub`: `averagedFDeriv a p q (q − p) = a(q) − a(p)`.
* `IsEllipticFlux.lower_averagedFDeriv`, `IsEllipticFlux.norm_averagedFDeriv_le`: the ellipticity of
  the average.
* `IsEllipticFlux.norm_sub_le`, `IsEllipticFlux.le_inner_sub`: the flux is Lipschitz continuous and
  strongly monotone.
-/

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Uniformly elliptic fluxes**: `a` is of class `C¹`, `⟪Da(p) ξ, ξ⟫ ≥ lam ‖ξ‖²` with `lam > 0`,
and `‖Da(p)‖ ≤ Lam` for all `p`. -/
structure IsEllipticFlux (lam Lam : ℝ) (a : E → E) : Prop where
  /-- The ellipticity constant is positive. -/
  lam_pos : 0 < lam
  /-- The flux is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 a
  /-- The lower bound. -/
  lower : ∀ p ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (fderiv ℝ a p ξ) ξ
  /-- The upper bound. -/
  upper : ∀ p, ‖fderiv ℝ a p‖ ≤ Lam

/-- The **average of the differential** of the flux over the segment `[p, q]`. -/
def averagedFDeriv (a : E → E) (p q : E) : E →L[ℝ] E := segmentAverage (q - p) (fderiv ℝ a) p

variable {lam Lam : ℝ} {a : E → E}

namespace IsEllipticFlux

/-- The upper bound is nonnegative. -/
theorem Lam_nonneg (ha : IsEllipticFlux lam Lam a) : 0 ≤ Lam := (norm_nonneg _).trans (ha.upper 0)

/-- The differential of the flux is integrable along segments. -/
theorem intervalIntegrable_fderiv (ha : IsEllipticFlux lam Lam a) (p w : E) :
    IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ a (p + t • w)) volume 0 1 :=
  ((ha.contDiff.continuous_fderiv one_ne_zero).comp
    (by fun_prop : Continuous fun t : ℝ ↦ p + t • w)).intervalIntegrable _ _

variable [CompleteSpace E]

/-- **The mean value formula** `a(q) − a(p) = averagedFDeriv a p q (q − p)`. -/
theorem averagedFDeriv_apply_sub (ha : IsEllipticFlux lam Lam a) (p q : E) :
    averagedFDeriv a p q (q - p) = a q - a p := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ a (p + t • (q - p)))
      (fderiv ℝ a (p + t • (q - p)) (q - p)) t := fun t ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact (ha.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h2
  rw [averagedFDeriv, segmentAverage,
    ContinuousLinearMap.intervalIntegral_apply (ha.intervalIntegrable_fderiv p (q - p)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h1 t)
      (((ContinuousLinearMap.apply ℝ E (q - p)).continuous.comp
        ((ha.contDiff.continuous_fderiv one_ne_zero).comp
        (by fun_prop : Continuous fun t : ℝ ↦ p + t • (q - p)))).intervalIntegrable _ _)]
  simp

/-- The average of the differential has the lower bound of the differential. -/
theorem lower_averagedFDeriv (ha : IsEllipticFlux lam Lam a) (p q ξ : E) :
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ (averagedFDeriv a p q ξ) ξ := by
  set L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ E ξ) with hL
  have hL' : ∀ M : E →L[ℝ] E, L M = inner ℝ (M ξ) ξ := fun M ↦ by
    simp [hL, real_inner_comm]
  have hi := ha.intervalIntegrable_fderiv p (q - p)
  rw [← hL', averagedFDeriv, segmentAverage, ← L.intervalIntegral_comp_comm hi]
  have hLi : IntervalIntegrable (fun t : ℝ ↦ L (fderiv ℝ a (p + t • (q - p)))) volume 0 1 :=
    (L.continuous.comp ((ha.contDiff.continuous_fderiv one_ne_zero).comp
      (by fun_prop : Continuous fun t : ℝ ↦ p + t • (q - p)))).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := lam * ‖ξ‖ ^ 2))
    hLi fun t _ ↦ by
      rw [hL']
      exact ha.lower _ ξ
  simpa using h1

omit [CompleteSpace E] in
/-- The average of the differential has the upper bound of the differential. -/
theorem norm_averagedFDeriv_le (ha : IsEllipticFlux lam Lam a) (p q : E) :
    ‖averagedFDeriv a p q‖ ≤ Lam := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ha.upper _).trans_eq ?_
  simp

omit [CompleteSpace E] in
/-- The average of the differential depends continuously on the segment. -/
theorem continuous_averagedFDeriv (ha : IsEllipticFlux lam Lam a) :
    Continuous fun z : E × E ↦ averagedFDeriv a z.1 z.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (ha.contDiff.continuous_fderiv one_ne_zero).comp
    (by fun_prop : Continuous fun z : (E × E) × ℝ ↦ z.1.1 + z.2 • (z.1.2 - z.1.1))

omit [CompleteSpace E] in
/-- **Hölder continuity of the average.** If `Da` is Hölder continuous on a convex set, the average
over a segment in this set depends on the end points with the same exponent. -/
theorem norm_averagedFDeriv_sub_le (ha : IsEllipticFlux lam Lam a) {S : Set E} (hS : Convex ℝ S)
    {β M D : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (h : ∀ p ∈ S, ∀ q ∈ S, ‖fderiv ℝ a p - fderiv ℝ a q‖ ≤ M * dist p q ^ β) {p q p' q' : E}
    (hp : p ∈ S) (hq : q ∈ S) (hp' : p' ∈ S) (hq' : q' ∈ S) (hpD : ‖p - p'‖ ≤ D)
    (hqD : ‖q - q'‖ ≤ D) :
    ‖averagedFDeriv a p q - averagedFDeriv a p' q'‖ ≤ M * D ^ β := by
  rw [averagedFDeriv, averagedFDeriv, segmentAverage, segmentAverage,
    ← intervalIntegral.integral_sub (ha.intervalIntegrable_fderiv _ _)
      (ha.intervalIntegrable_fderiv _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * D ^ β)
    fun t ht ↦ ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have hI : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  refine (h _ (hS.add_smul_sub_mem hp hq hI) _ (hS.add_smul_sub_mem hp' hq' hI)).trans ?_
  have h1 : p + t • (q - p) - (p' + t • (q' - p')) = (1 - t) • (p - p') + t • (q - q') := by
    module
  have h2 : dist (p + t • (q - p)) (p' + t • (q' - p')) ≤ D := by
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hI.1, Real.norm_of_nonneg (sub_nonneg.2 hI.2)]
    nlinarith [hI.1, hI.2]
  gcongr

/-- The flux is Lipschitz continuous. -/
theorem norm_sub_le (ha : IsEllipticFlux lam Lam a) (p q : E) : ‖a q - a p‖ ≤ Lam * ‖q - p‖ := by
  rw [← ha.averagedFDeriv_apply_sub]
  exact ContinuousLinearMap.le_of_opNorm_le _ (ha.norm_averagedFDeriv_le p q) _

/-- The flux is strongly monotone. -/
theorem le_inner_sub (ha : IsEllipticFlux lam Lam a) (p q : E) :
    lam * ‖q - p‖ ^ 2 ≤ inner ℝ (a q - a p) (q - p) := by
  rw [← ha.averagedFDeriv_apply_sub]
  exact ha.lower_averagedFDeriv p q _

/-- The flux grows at most linearly. -/
theorem norm_le (ha : IsEllipticFlux lam Lam a) (p : E) : ‖a p‖ ≤ ‖a 0‖ + Lam * ‖p‖ := by
  have h1 := ha.norm_sub_le 0 p
  rw [sub_zero] at h1
  linarith [norm_le_norm_add_norm_sub' (a p) (a 0)]

end IsEllipticFlux

end EllipticRegularity

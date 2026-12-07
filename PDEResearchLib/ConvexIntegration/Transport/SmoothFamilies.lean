import PDEResearchLib.ConvexIntegration.Transport.SpaceTime
import PDEResearchLib.ConvexIntegration.Operators.BilinearAntidivergenceBounds
import PDEResearchLib.ConvexIntegration.Operators.AntidivergenceParam
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth periodic families: integrals, derivatives, uniform bounds

For smooth periodic space-time functions `F : ℝ → 𝕋^ι → E` (`IsSmoothPeriodic`):

* `t ↦ ∫_𝕋 F(t)` is `C^∞` (`IsSmoothPeriodic.contDiff_integral`), and `∂ₜ` commutes with finite sums
  (`IsSmoothPeriodic.dt_sum`);
* the spatial differential `(t, x) ↦ DF(t)(x)` is again smooth periodic
  (`IsSmoothPeriodic.fderiv_slice`);
* on compact time intervals, `F`, `DF`, the `C⁰` and `C¹` norms of the slices are uniformly bounded
  (`exists_bound_nonneg`, `exists_bound_fderiv`, `exists_bound_supNorm`, `exists_bound_c1Norm`,
  `exists_bound_supNorm_fderiv`) — the "slow coefficients" of a convex-integration step have
  bounds independent of the oscillation and concentration parameters.

(Collected from the estimate files of both formalized papers of Modena–Székelyhidi.)
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

namespace IsSmoothPeriodic

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → (ι → ℝ) → E}

/-- `t ↦ ∫_𝕋 F(t, x) dx` is `C^k` for every `k` (differentiation under the integral sign
iterated). -/
theorem contDiff_integral_nat {f : ℝ → (ι → ℝ) → ℝ} (hf : IsSmoothPeriodic f) (k : ℕ) :
    ContDiff ℝ k fun t => ∫ x, f t x ∂(vol ι) := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact hf.continuous_integral
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hf.hasDerivAt_integral t).differentiableAt, by simp, ?_⟩
    have : deriv (fun t => ∫ x, f t x ∂(vol ι)) = fun t => ∫ x, dt f t x ∂(vol ι) :=
      funext fun t => hf.deriv_integral t
    rw [this]
    exact ih hf.dt

/-- If `f` is smooth and periodic, then the map `fun t => ∫ x, f t x ∂(vol ι)` is smooth. -/
theorem contDiff_integral {f : ℝ → (ι → ℝ) → ℝ} (hf : IsSmoothPeriodic f) :
    ContDiff ℝ ∞ fun t => ∫ x, f t x ∂(vol ι) :=
  contDiff_infty.2 fun k => hf.contDiff_integral_nat k

/-- `∂ₜ` of a finite sum. -/
theorem dt_sum {δ : Type*} (s : Finset δ) {F : δ → ℝ → (ι → ℝ) → ℝ}
    (hF : ∀ j ∈ s, IsSmoothPeriodic (F j)) (t : ℝ) (x : ι → ℝ) :
    dt (fun t x => ∑ j ∈ s, F j t x) t x = ∑ j ∈ s, dt (F j) t x :=
  (HasDerivAt.fun_sum fun j hj => (hF j hj).hasDerivAt_dt t x).deriv

/-- If `F` is smooth and periodic, then the Fréchet derivative of `F t` at `x` equals `(fderiv ℝ
(Function.uncurry F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))`. -/
theorem fderiv_slice_eq (hF : IsSmoothPeriodic F) (t : ℝ) (x : ι → ℝ) :
    fderiv ℝ (F t) x = (fderiv ℝ (Function.uncurry F) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) := by
  have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (t, x)) (t, x) :=
    (hF.contDiff.differentiable (by simp) (t, x)).hasFDerivAt
  have h := (h2.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [show F t = Function.uncurry F ∘ fun y : ι → ℝ => (t, y) from rfl, h]

/-- The spatial differential of a smooth periodic function is smooth periodic. -/
theorem fderiv_slice (hF : IsSmoothPeriodic F) :
    IsSmoothPeriodic fun t x => fderiv ℝ (F t) x where
  contDiff := by
    have : Function.uncurry (fun t x => fderiv ℝ (F t) x) = fun p : ℝ × (ι → ℝ) =>
        (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) := by
      funext p; exact hF.fderiv_slice_eq p.1 p.2
    rw [this]
    exact (hF.contDiff.fderiv_right (by simp)).clm_comp contDiff_const
  periodic t := (hF.periodic t).fderiv

/-- A smooth periodic function is bounded on `[a, b] × ℝ^ι`, with a nonnegative bound. -/
theorem exists_bound_nonneg (hF : IsSmoothPeriodic F) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x, ‖F t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hF.exists_bound a b
  exact ⟨max C 0, le_max_right _ _, fun t ht x => (hC t ht x).trans (le_max_left _ _)⟩

/-- The spatial differential of a smooth periodic function is bounded on `[a, b] × ℝ^ι`. -/
theorem exists_bound_fderiv (hF : IsSmoothPeriodic F) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (F t) x‖ ≤ C :=
  hF.fderiv_slice.exists_bound_nonneg a b

/-- The `C⁰` norm of the slices of a smooth periodic family is bounded on compact time intervals. -/
theorem exists_bound_supNorm {F : ℝ → (ι → ℝ) → E} (hF : IsSmoothPeriodic F) (a b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, supNorm (F t) ≤ K := by
  obtain ⟨C, hC⟩ := hF.exists_bound a b
  refine ⟨max C 0, le_max_right _ _, fun t ht => supNorm_le (le_max_right _ _) fun x => ?_⟩
  exact (hC t ht x).trans (le_max_left _ _)

end IsSmoothPeriodic

section bounds

/-- If `∀ a, ∃ K, 0 ≤ K ∧ ∀ t ∈ S, f a t ≤ K`, then there exists `K` such that `K` is nonnegative
and for every `a ∈ s`, for every `t ∈ S`, `f a t` is bounded above by `K`. -/
theorem exists_bound_finset {α : Type*} (s : Finset α) {S : Set ℝ} {f : α → ℝ → ℝ}
    (h : ∀ a, ∃ K, 0 ≤ K ∧ ∀ t ∈ S, f a t ≤ K) : ∃ K, 0 ≤ K ∧ ∀ a ∈ s, ∀ t ∈ S, f a t ≤ K := by
  choose K hK using h
  refine ⟨∑ a ∈ s, K a, Finset.sum_nonneg fun a _ => (hK a).1, fun a ha t ht => ?_⟩
  exact ((hK a).2 t ht).trans (Finset.single_le_sum (f := K) (fun a _ => (hK a).1) ha)

/-- If `F` is smooth and periodic, then there exists `K` such that `K` is nonnegative and for
every `t ∈ Icc a b`, `c1Norm (F t)` is bounded above by `K`. -/
theorem exists_bound_c1Norm {F : ℝ → (Fin d → ℝ) → ℝ} (hF : IsSmoothPeriodic F) (a b : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc a b, c1Norm (F t) ≤ K := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := hF.exists_bound_supNorm a b
  choose C hC using fun i : Fin d => (hF.pd i).exists_bound_supNorm a b
  refine ⟨C₀ + ∑ i, C i, add_nonneg hC₀0 (Finset.sum_nonneg fun i _ => (hC i).1), fun t ht => ?_⟩
  unfold c1Norm
  exact add_le_add (hC₀ t ht) (Finset.sum_le_sum fun i _ => (hC i).2 t ht)

end bounds

end ConvexIntegration

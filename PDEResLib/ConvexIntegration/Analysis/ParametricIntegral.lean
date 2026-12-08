import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth dependence of `∫₀¹ Φ(x, s) ds` on the parameter `x`

For a jointly `C^k` integrand `Φ : X × ℝ → E` (with `X` a proper normed space, e.g. `ℝ^ι`) the
parametric integral `I(x) = ∫ s in Icc 0 1, Φ (x, s)` is `C^k`, with
`DI(x) = ∫ s in Icc 0 1, D_x Φ (x, s)`:

* `ParametricIntegral.continuous_integral_Icc` — continuity for continuous `Φ`;
* `ParametricIntegral.hasFDerivAt_integral_Icc` — differentiation under the integral sign;
* `ParametricIntegral.contDiff_integral_Icc` — `C^k` regularity;
* `ParametricIntegral.fderiv_integral_Icc` — the derivative formula.

The domination argument is the standard one: on `closedBall x₀ 1 × [0,1]` (compact) the derivative
of the integrand is bounded, and Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le` applies.
This is the tool behind the smoothness of the coordinate antiderivatives and averages used to build
antidivergence operators on the torus (`ConvexIntegration/Operators/Antidivergence.lean`).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ParametricIntegral

universe uX uE

variable {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

/-- The measure `ds` on `[0,1]`. -/
noncomputable abbrev μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- `μI univ` equals one. -/
lemma μI_univ : μI univ = 1 := by simp [μI]

/-- `μI` has total mass one. -/
instance : IsProbabilityMeasure μI := ⟨μI_univ⟩

omit [NormedSpace ℝ X] in
/-- A function continuous on `closedBall x₀ 1 × [0,1]` is bounded there, uniformly for
`x ∈ ball x₀ 1` and `s ∈ [0,1]`. -/
lemma exists_bound_prod {E : Type uE} [NormedAddCommGroup E] {Ψ : X × ℝ → E} (hΨ : Continuous Ψ)
    (x₀ : X) : ∃ C, ∀ x ∈ Metric.ball x₀ 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ (x, s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn hΨ.continuousOn
  exact ⟨C, fun x hx s hs => hC (x, s) ⟨Metric.ball_subset_closedBall hx, hs⟩⟩

section continuity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ X]
/-- Continuity of the parametric integral. -/
theorem continuous_integral_Icc {Φ : X × ℝ → E} (hΦ : Continuous Φ) :
    Continuous fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  obtain ⟨C, hC⟩ := exists_bound_prod hΦ x₀
  refine continuousAt_of_dominated (F := fun x s => Φ (x, s)) (bound := fun _ => C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hC x hx s hs
  · exact integrableOn_const (by simp)
  · exact Eventually.of_forall fun s => (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt

omit [NormedSpace ℝ X] [ProperSpace X] [NormedSpace ℝ E] in
/-- If `Φ` is continuous, then `fun s => Φ (x, s)` is integrable with respect to `μI`. -/
theorem integrable_integrand {Φ : X × ℝ → E} (hΦ : Continuous Φ) (x : X) :
    Integrable (fun s => Φ (x, s)) μI :=
  (hΦ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc

end continuity

section derivative

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative of `Φ` in the parameter `x`, as a function of `(x, s)`. -/
noncomputable def partialX (Φ : X × ℝ → E) (p : X × ℝ) : X →L[ℝ] E :=
  (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [ProperSpace X] in
/-- If `Φ` is differentiable, then the Fréchet derivative of `fun x => Φ (x, s)` at `x` is
`partialX Φ (x, s)`. -/
theorem hasFDerivAt_partialX {Φ : X × ℝ → E} (hΦ : Differentiable ℝ Φ) (x : X) (s : ℝ) :
    HasFDerivAt (fun x => Φ (x, s)) (partialX Φ (x, s)) x :=
  (hΦ (x, s)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)

omit [ProperSpace X] in
/-- If `Φ` is differentiable, then the Fréchet derivative of `fun x => Φ (x, s)` at `x` equals
`partialX Φ (x, s)`. -/
theorem fderiv_eq_partialX {Φ : X × ℝ → E} (hΦ : Differentiable ℝ Φ) (x : X) (s : ℝ) :
    fderiv ℝ (fun x => Φ (x, s)) x = partialX Φ (x, s) :=
  (hasFDerivAt_partialX hΦ x s).fderiv

omit [ProperSpace X] in
/-- If `Φ` is of differentiability order `k + 1`, then `partialX Φ` is of differentiability order
`k`. -/
theorem contDiff_partialX {Φ : X × ℝ → E} {k : WithTop ℕ∞} (hΦ : ContDiff ℝ (k + 1) Φ) :
    ContDiff ℝ k (partialX Φ) :=
  (hΦ.fderiv_right le_rfl).clm_comp contDiff_const

/-- **Differentiation under the integral sign**: for `Φ ∈ C¹`,
`D (∫₀¹ Φ(·, s) ds) (x₀) = ∫₀¹ D_x Φ (x₀, s) ds`. -/
theorem hasFDerivAt_integral_Icc {Φ : X × ℝ → E} (hΦ : ContDiff ℝ 1 Φ) (x₀ : X) :
    HasFDerivAt (fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s))
      (∫ s in Icc (0 : ℝ) 1, partialX Φ (x₀, s)) x₀ := by
  have hd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hΨ : Continuous (partialX Φ) := (contDiff_partialX (k := 0) (by simpa using hΦ)).continuous
  obtain ⟨C, hC⟩ := exists_bound_prod hΨ x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μI) (F := fun x s => Φ (x, s))
    (F' := fun x s => partialX Φ (x, s)) (bound := fun _ => C) (s := Metric.ball x₀ 1)
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable_integrand hΦ.continuous x₀
  · exact (hΨ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact fun x hx => hC x hx s hs
  · exact integrableOn_const (by simp)
  · exact Eventually.of_forall fun s x _ => hasFDerivAt_partialX hd x s

/-- If `Φ` is continuously differentiable, then the Fréchet derivative of `(fun x => ∫ s in Icc (0
: ℝ) 1, Φ (x, s))` at `x₀` is the integral `∫ s in Icc (0 : ℝ) 1, partialX Φ (x₀, s)`. -/
theorem fderiv_integral_Icc {Φ : X × ℝ → E} (hΦ : ContDiff ℝ 1 Φ) (x₀ : X) :
    fderiv ℝ (fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s)) x₀
      = ∫ s in Icc (0 : ℝ) 1, partialX Φ (x₀, s) :=
  (hasFDerivAt_integral_Icc hΦ x₀).fderiv

end derivative

/-- Induction engine for `C^k` regularity, quantified over the target space so that the induction
closes (differentiating in `x` produces an integrand with values in `X →L[ℝ] E`). -/
theorem contDiff_integral_Icc_aux (k : ℕ) :
    ∀ (E : Type (max uX uE)) [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : X × ℝ → E),
      ContDiff ℝ k Φ → ContDiff ℝ k (fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s)) := by
  induction k with
  | zero =>
    intro E _ _ Φ hΦ
    rw [Nat.cast_zero, contDiff_zero] at hΦ ⊢
    exact continuous_integral_Icc hΦ
  | succ n ih =>
    intro E _ _ Φ hΦ
    rw [Nat.cast_succ] at hΦ
    have hΨ : ContDiff ℝ n (partialX Φ) := contDiff_partialX hΦ
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ s in Icc (0 : ℝ) 1, partialX Φ (x, s), ?_, ?_⟩
    · exact ih (X →L[ℝ] E) (partialX Φ) hΨ
    · intro x
      exact hasFDerivAt_integral_Icc (hΦ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))) x

/-- **`C^k` regularity of the parametric integral**: if `Φ : X × ℝ → E` is `C^k` then
`x ↦ ∫ s in [0,1], Φ (x, s)` is `C^k`. -/
theorem contDiff_integral_Icc {E : Type (max uX uE)} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : X × ℝ → E} {k : ℕ} (hΦ : ContDiff ℝ k Φ) :
    ContDiff ℝ k (fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s)) :=
  contDiff_integral_Icc_aux k E Φ hΦ

/-- Smooth integrands give smooth parametric integrals. -/
theorem contDiff_integral_Icc_smooth {E : Type (max uX uE)} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : X × ℝ → E} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun x => ∫ s in Icc (0 : ℝ) 1, Φ (x, s)) :=
  contDiff_infty.2 fun k => contDiff_integral_Icc (hΦ.of_le (by exact_mod_cast le_top))

end ParametricIntegral

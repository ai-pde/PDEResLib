import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Background.BackgroundUpperBounds
import PDEResearchLib.KineticTheory.Boltzmann.PhaseSobolev.EnergySpace

/-! # Smooth phase core and its velocity slices

A smooth compactly supported function `f(x, v)` on `ℝ³_x × ℝ³_v` restricts, at every `x`, to a
smooth compactly supported, hence Schwartz, function of `v`. This lets the velocity estimates of
Sections 2 and 3 of [AMUXY12], proved on Schwartz functions, be applied slice by slice.

## Main definitions

* `smoothVelocitySlice f hf hc x`: the Schwartz function `v ↦ f(x, v)`.

## Main results

* `exists_phase_support_radius`: the support of `f` lies in `{|x| ≤ R, |v| ≤ R}`.
* `lineDeriv_smoothVelocitySlice_apply`: `∂_e (f(x, ·))(v) = Df(x, v)(0, e)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open MeasureTheory Metric PDEResLib Set
open scoped ContDiff SchwartzMap LineDeriv

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)

/-- A uniformly bounded phase support gives the same velocity support on
every spatial slice. -/
theorem exists_phase_support_radius {f : Phase → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Phase, f z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Phase)
  refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
  have hz' := mem_closedBall_zero_iff.mp (hR (subset_closure hz))
  rw [Prod.norm_def] at hz'
  exact ⟨(le_max_left _ _).trans (hz'.trans (le_max_left _ _)),
    (le_max_right _ _).trans (hz'.trans (le_max_left _ _))⟩

/-- A smooth, compactly supported phase field restricts to a Schwartz
field at each spatial point. -/
def smoothVelocitySlice (f : Phase → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : V) : S := by
  let g (v : V) := f (x, v)
  have hsc : HasCompactSupport g := by
    obtain ⟨R, _, hR⟩ := exists_phase_support_radius hc
    apply (isCompact_closedBall (0 : V) R).of_isClosed_subset (isClosed_tsupport g)
    apply closure_minimal _ isClosed_closedBall
    intro v hv
    exact mem_closedBall_zero_iff.mpr (hR (x, v) hv).2
  exact hsc.toSchwartzMap (hf.comp (contDiff_const.prodMk contDiff_id))

/-- Evaluation of the velocity slice. -/
@[simp]
theorem smoothVelocitySlice_apply (f : Phase → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x v : V) : smoothVelocitySlice f hf hc x v = f (x, v) := rfl

/-- The velocity derivative of the slice is the phase derivative in the
corresponding pure velocity direction. -/
theorem lineDeriv_smoothVelocitySlice_apply (f : Phase → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x v e : V) :
    (∂_{e} (smoothVelocitySlice f hf hc x)) v = fderiv ℝ f (x, v) (0, e) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let L : V →L[ℝ] Phase := ContinuousLinearMap.inr ℝ V V
  let a : Phase := (x, 0)
  let g (w : V) : Phase := L w + a
  have hg : HasFDerivAt g L v := L.hasFDerivAt.add_const _
  have he (w : V) : g w = (x, w) := by simp [g, L, a]
  have hD := ((hf.differentiable (by simp) (g v)).hasFDerivAt.comp v hg).fderiv
  change fderiv ℝ (fun w : V => f (x, w)) v e = _
  have hFun : (fun w : V => f (x, w)) = f ∘ g := funext fun w => congrArg f (he w).symm
  rw [hFun, hD, ContinuousLinearMap.comp_apply, he]
  rfl

end KineticTheory.Boltzmann.AMUXY.JFA

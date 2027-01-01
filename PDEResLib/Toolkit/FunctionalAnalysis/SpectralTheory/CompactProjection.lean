import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.AnalyticFredholm
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Compact operator integrals and projections -/

open Metric

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A circle integral of a continuous function with values in a closed subspace lies in this
subspace: pass to the quotient. -/
theorem circleIntegral_mem_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : Submodule ℂ E} (hK : IsClosed (K : Set E)) {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere c R)) (h : ∀ z ∈ sphere c R, f z ∈ K) :
    (∮ z in C(c, R), f z) ∈ K := by
  have := hK
  have h' := AnalyticFredholmAux.circleIntegral_clm K.mkQL (hf.circleIntegrable hR)
  have h0 := circleIntegral.integral_congr (f := fun z ↦ K.mkQL (f z)) (g := fun _ ↦ 0) hR
    fun z hz ↦ (Submodule.Quotient.mk_eq_zero K).2 (h z hz)
  exact (Submodule.Quotient.mk_eq_zero K).1
    (h'.symm.trans (h0.trans (by simp [circleIntegral])))

/-- A circle integral of a continuous compact-operator-valued function is compact. -/
theorem isCompactOperator_circleIntegral {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere c R))
    (hK : ∀ z ∈ sphere c R, IsCompactOperator (f z)) :
    IsCompactOperator (∮ z in C(c, R), f z : X →L[ℂ] X) :=
  circleIntegral_mem_of_isClosed (K := compactOperator (RingHom.id ℂ) X X)
    isClosed_setOfPred_isCompactOperator hR hf hK

omit [CompleteSpace X] in
/-- A compact idempotent has finite rank. -/
theorem finiteDimensional_range_of_compact_idempotent {Q : X →L[ℂ] X} (hQ : IsCompactOperator Q)
    (hQQ : Q * Q = Q) : FiniteDimensional ℂ (LinearMap.range (Q : X →ₗ[ℂ] X)) := by
  set Y := LinearMap.range (Q : X →ₗ[ℂ] X) with hY
  have hfix : ∀ y ∈ Y, Q y = y := by
    rintro _ ⟨x, rfl⟩
    change (Q * Q) x = Q x
    rw [hQQ]
  have hYc : IsClosed (Y : Set X) := by
    rw [show (Y : Set X) = {y | Q y = y} from Set.ext fun y ↦ ⟨hfix y, fun hy ↦ ⟨y, hy⟩⟩]
    exact isClosed_eq Q.continuous continuous_id
  have h := (hQ.comp_clm Y.subtypeL).codRestrict (V := Y) (fun y ↦ LinearMap.mem_range_self _ _) hYc
  refine FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) ?_
  rwa [show (id : Y → Y) = Set.codRestrict _ _ _ from
    funext fun y ↦ Subtype.ext (hfix y y.property).symm]

end Spectral

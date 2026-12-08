import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Compact operator integrals and projections -/

open Metric MeasureTheory

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A circle integral of a continuous compact-operator-valued function is compact. -/
theorem isCompactOperator_circleIntegral {f : ℂ → X →L[ℂ] X} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : ContinuousOn f (sphere c R))
    (hK : ∀ z ∈ sphere c R, IsCompactOperator (f z)) :
    IsCompactOperator (∮ z in C(c, R), f z : X →L[ℂ] X) := by
  set Sm : Submodule ℝ (X →L[ℂ] X) :=
    (compactOperator (RingHom.id ℂ) X X).restrictScalars ℝ with hSm
  have hSc : IsClosed (Sm : Set (X →L[ℂ] X)) := isClosed_setOf_isCompactOperator
  let g : ℝ → X →L[ℂ] X := fun θ =>
    deriv (circleMap c R) θ • f (circleMap c R θ)
  have hgS : ∀ θ, g θ ∈ Sm := fun θ =>
    (compactOperator (RingHom.id ℂ) X X).smul_mem _ (hK _ (circleMap_mem_sphere c hR θ))
  have hgc : Continuous g := by
    have h1 : Continuous fun θ => f (circleMap c R θ) :=
      hf.comp_continuous (continuous_circleMap c R) fun θ => circleMap_mem_sphere c hR θ
    have h2 : Continuous fun θ => deriv (circleMap c R) θ := by
      simp only [deriv_circleMap]; fun_prop
    exact h2.smul h1
  change IsCompactOperator (∫ θ in (0 : ℝ)..2 * Real.pi, g θ : X →L[ℂ] X)
  rw [intervalIntegral.integral_of_le (by positivity)]
  set ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hν
  have hνu : ν Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hν0 : ν Set.univ ≠ 0 := by
    rw [hνu]; exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hνt : ν Set.univ ≠ ⊤ := by rw [hνu]; exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνt⟩
  haveI : NeZero ν := ⟨fun h => hν0 (by rw [h]; rfl)⟩
  have hgi : Integrable g ν := hgc.integrableOn_Ioc
  have hμ : (∫ θ, g θ ∂((ν Set.univ)⁻¹ • ν)) ∈ Sm :=
    Convex.integral_mem Sm.convex hSc (Filter.Eventually.of_forall hgS)
      (hgi.smul_measure (ENNReal.inv_ne_top.mpr hν0))
  rw [integral_smul_measure, ENNReal.toReal_inv] at hμ
  have ht : (ν Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hν0, hνt⟩
  have := Sm.smul_mem (ν Set.univ).toReal hμ
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul] at this
  exact this

omit [CompleteSpace X] in
/-- A compact idempotent has finite rank. -/
theorem finiteDimensional_range_of_compact_idempotent {Q : X →L[ℂ] X} (hQ : IsCompactOperator Q)
    (hQQ : Q * Q = Q) : FiniteDimensional ℂ (LinearMap.range (Q : X →ₗ[ℂ] X)) := by
  set Y := LinearMap.range (Q : X →ₗ[ℂ] X) with hY
  have hfix : ∀ y ∈ Y, Q y = y := by
    rintro _ ⟨x, rfl⟩
    change (Q * Q) x = Q x
    rw [hQQ]
  have hYeq : (Y : Set X) = {y | Q y = y} := by
    ext y
    exact ⟨fun hy => hfix y hy, fun hy => ⟨y, hy⟩⟩
  have hYc : IsClosed (Y : Set X) := by rw [hYeq]; exact isClosed_eq Q.continuous continuous_id
  refine FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℂ) one_pos ?_
  have hK : IsCompact (closure ((Q : X →ₗ[ℂ] X) '' closedBall (0 : X) 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (Q : X →ₗ[ℂ] X)) hQ 1
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have himg : (Subtype.val '' closedBall (0 : Y) 1) = closedBall (0 : X) 1 ∩ Y := by
    ext y
    constructor
    · rintro ⟨⟨y, hyY⟩, hy, rfl⟩
      exact ⟨by simpa using hy, hyY⟩
    · rintro ⟨hy, hyY⟩
      exact ⟨⟨y, hyY⟩, by simpa using hy, rfl⟩
  rw [himg]
  exact hK.of_isClosed_subset (isClosed_closedBall.inter hYc)
    fun y hy => subset_closure ⟨y, hy.1, hfix y hy.2⟩


end Spectral

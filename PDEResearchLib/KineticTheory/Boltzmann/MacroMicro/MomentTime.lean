import PDEResearchLib.Toolkit.PDE.WeakSolutions.TestedWeakForm
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-! # Recovering time representatives of Hilbert-valued moments -/

open Filter MeasureTheory PDEResLib Set TimeDependent TopologicalSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A Hilbert-valued moment that satisfies the initial-value weak equation
on a dense family of fixed spatial tests is the primitive of its time
source almost everywhere. -/
theorem ae_eq_moment_primitive_of_dense_tests {a b : ℝ}
    {S : Set E} (hS : Dense S) {q w : ℝ → E} {q₀ : E}
    (hq : IntegrableOn q (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (he : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      -∫ t in Ioo a b, ⟪v, q t⟫ * deriv η t =
        η a * ⟪v, q₀⟫ + ∫ t in Ioo a b, ⟪v, w t⟫ * η t) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), q t = q₀ + ∫ s in a..t, w s := by
  refine ae_eq_add_intervalIntegral_of_forall_weak_initial
    (hS.mono Submodule.subset_span) hq hw ?_
  intro v hv η hη hηb
  simpa only [real_inner_comm] using he v hv η hη hηb


/-- The same time primitive identity with all weak evolution terms
on the left of the initial pairing. -/
theorem ae_eq_moment_primitive_of_weak_tests {a b : ℝ}
    {S : Set E} (hS : Dense S) {q w : ℝ → E} {q₀ : E}
    (hq : IntegrableOn q (Ioo a b)) (hw : IntegrableOn w (Ioo a b))
    (he : ∀ v ∈ S, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, b ≤ t → η t = 0) →
      (∫ t in Ioo a b, -(⟪v, q t⟫ * deriv η t) - ⟪v, w t⟫ * η t) = η a * ⟪v, q₀⟫) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), q t = q₀ + ∫ s in a..t, w s := by
  apply ae_eq_moment_primitive_of_dense_tests hS hq hw
  intro v hv η hη hηb
  let L := innerSL ℝ v
  have hqv : IntegrableOn (fun t => L (q t)) (Ioo a b) := L.integrable_comp hq
  have hwv : IntegrableOn (fun t => L (w t)) (Ioo a b) := L.integrable_comp hw
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hdη : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη₁).2
  have hi₁ : IntegrableOn (fun t => ⟪v, q t⟫ * deriv η t) (Ioo a b) :=
    hqv.mul_continuousOn_of_subset hdη.continuousOn measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self
  have hi₂ : IntegrableOn (fun t => ⟪v, w t⟫ * η t) (Ioo a b) :=
    hwv.mul_continuousOn_of_subset hη.continuous.continuousOn measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self
  have h := he v hv η hη hηb
  have hi₁' : IntegrableOn (fun t => -(⟪v, q t⟫ * deriv η t)) (Ioo a b) := hi₁.neg
  rw [integral_sub hi₁' hi₂, integral_neg] at h
  linarith only [h]

end KineticTheory.Boltzmann

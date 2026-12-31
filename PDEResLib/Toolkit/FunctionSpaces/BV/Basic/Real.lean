import PDEResLib.Toolkit.FunctionSpaces.BV.Basic.Variation
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The variation of a real-valued function

For `u : E → ℝ` the total variation is the usual supremum over vector fields,

  `|Du|(Ω) = sup { ∫_Ω u div φ ∂μ : φ ∈ C_c^∞(Ω; E), |φ| ≤ 1 }`

(`PDEResLib.variation_real_eq_iSup`), where `div φ = tr Dφ`. This is the form used for sets of
finite perimeter and for the coarea formula.

The two suprema agree since `y ↦ ⟪y, ·⟫` is an isometry of `E` onto the space of linear maps
`E → ℝ` with the Frobenius norm (`PDEResLib.HSHom.ofVector`).
-/

open MeasureTheory TopologicalSpace Distributions Module
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The linear functional `⟪y, ·⟫`, as an equivalence of `E` with `HSHom E ℝ`. -/
def HSHom.ofVector : E ≃L[ℝ] HSHom E ℝ :=
  (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.trans (HSHom.ofCLM E ℝ)

/-- The functional `HSHom.ofVector E y` is `v ↦ ⟪y, v⟫`. -/
@[simp]
theorem HSHom.eval_ofVector (y v : E) : HSHom.eval v (HSHom.ofVector E y) = ⟪y, v⟫ := by
  simp [HSHom.ofVector]

/-- `HSHom.ofVector` is an isometry. -/
@[simp]
theorem HSHom.norm_ofVector (y : E) : ‖HSHom.ofVector E y‖ = ‖y‖ := by
  rw [HSHom.ofVector, ContinuousLinearEquiv.trans_apply, HSHom.norm_ofCLM_real]
  exact (InnerProductSpace.toDual ℝ E).norm_map y

/-- The divergence of the field `⟪φ, ·⟫` is the divergence `tr Dφ` of the vector field `φ`. -/
theorem fieldDiv_ofVector {φ : E → E} {x : E} (hφ : DifferentiableAt ℝ φ x) :
    fieldDiv (fun y ↦ HSHom.ofVector E (φ y)) x =
      LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := by
  have h : HasFDerivAt (fun y ↦ HSHom.ofVector E (φ y))
      ((HSHom.ofVector E : E →L[ℝ] HSHom E ℝ) ∘L fderiv ℝ φ x) x :=
    (HSHom.ofVector E).hasFDerivAt.comp x hφ.hasFDerivAt
  rw [fieldDiv_eq_sum (stdOrthonormalBasis ℝ E), h.fderiv,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, HSHom.eval_ofVector,
    real_inner_comm]
  rfl

variable [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- **The variation of a real-valued function** is the supremum of `∫_Ω u div φ` over the smooth
compactly supported vector fields `φ` on `Ω` with `|φ| ≤ 1`. -/
theorem variation_real_eq_iSup (u : E → ℝ) :
    variation μ Ω u = ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ 1), ENNReal.ofReal
      (∫ x in Ω, u x * LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) ∂μ) := by
  have key : ∀ φ : 𝓓(Ω, E), ∀ x, ⟪u x, fieldDiv
      (TestFunction.postcompCLM (HSHom.ofVector E : E →L[ℝ] HSHom E ℝ) φ) x⟫ =
        u x * LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) := fun φ x ↦ by
    rw [← fieldDiv_ofVector (φ.contDiff.differentiable (by simp) x), real_inner_comm]
    rfl
  refine le_antisymm (iSup₂_le fun Φ hΦ ↦ ?_) (iSup₂_le fun φ hφ ↦ ?_)
  · let φ : 𝓓(Ω, E) :=
      TestFunction.postcompCLM ((HSHom.ofVector E).symm : HSHom E ℝ →L[ℝ] E) Φ
    have hφ : TestFunction.postcompCLM (HSHom.ofVector E : E →L[ℝ] HSHom E ℝ) φ = Φ :=
      TestFunction.ext fun x ↦ (HSHom.ofVector E).apply_symm_apply (Φ x)
    refine le_iSup₂_of_le φ (fun x ↦ ?_) ?_
    · rw [← HSHom.norm_ofVector]
      exact ((congrArg norm ((HSHom.ofVector E).apply_symm_apply (Φ x))).trans_le (hΦ x))
    · simp only [← key φ, hφ, le_refl]
  · simp only [← key φ]
    exact ofReal_integral_le_variation _ fun x ↦ (HSHom.norm_ofVector (φ x)).trans_le (hφ x)

end PDEResLib

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace

/-!
# Differentiating the determinant: Jacobi's formula

For a finite-dimensional real normed space `E`, the determinant
`M ↦ det M` on the space `E →L[ℝ] E` of continuous linear endomorphisms is a polynomial in the
matrix entries, hence `C^∞`.  We compute its Fréchet derivative:

* at the identity it is the trace, `D det(1) H = tr H` (`hasFDerivAt_det_one`), obtained from
  the Taylor expansion `det (1 + r • A) = 1 + tr A · r + O(r²)` (`Matrix.det_one_add_smul`);
* at an invertible `M₀` it is `H ↦ det M₀ · tr (M₀⁻¹ H)` (`hasFDerivAt_det`), by multiplicativity
  `det M = det M₀ · det (M₀⁻¹ M)`;
* **Jacobi's formula** for a differentiable curve of invertible operators:
  `(det ∘ M)'(t) = det M(t) · tr (M(t)⁻¹ M'(t))` (`hasDerivAt_det_comp`).

These are the linear-algebraic inputs of Liouville's formula for the Jacobian of a flow.
-/

open Polynomial

namespace DeterminantCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace as a continuous linear functional on `E →L[ℝ] E`. -/
noncomputable def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

/-- `traceCLM M` equals `LinearMap.trace ℝ E (M : E →ₗ[ℝ] E)`. -/
@[simp] theorem traceCLM_apply (M : E →L[ℝ] E) :
    traceCLM M = LinearMap.trace ℝ E (M : E →ₗ[ℝ] E) := rfl

/-- The determinant is a `C^n` function of the operator (a polynomial in the matrix entries). -/
theorem contDiff_det (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun M : E →L[ℝ] E ↦ LinearMap.det (M : E →ₗ[ℝ] E)) := by
  classical
  let b := Module.finBasis ℝ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦
    ((LinearMap.toContinuousLinearMap (b.coord (σ i))).comp
      (ContinuousLinearMap.apply ℝ E (b i))).contDiff)

/-- The determinant is differentiable at every operator. -/
theorem differentiableAt_det (M : E →L[ℝ] E) :
    DifferentiableAt ℝ (fun M : E →L[ℝ] E ↦ LinearMap.det (M : E →ₗ[ℝ] E)) M :=
  (contDiff_det 1).differentiable one_ne_zero M

/-- `det (1 + r • H)` along a line, as a function of `r`: it is `1 + tr H · r + O(r²)`, so its
derivative at `r = 0` is `tr H`. -/
theorem hasDerivAt_det_one_add_smul (H : E →L[ℝ] E) :
    HasDerivAt (fun r : ℝ ↦ LinearMap.det (((1 : E →L[ℝ] E) + r • H : E →L[ℝ] E) : E →ₗ[ℝ] E))
      (LinearMap.trace ℝ E (H : E →ₗ[ℝ] E)) 0 := by
  classical
  let b := Module.finBasis ℝ E
  have h := (Matrix.det (1 + (X : ℝ[X]) •
    (LinearMap.toMatrix b b (H : E →ₗ[ℝ] E)).map C)).hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul, ← LinearMap.trace_eq_matrix_trace] at h
  refine h.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  beta_reduce
  rw [← LinearMap.det_toMatrix b, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  suffices (1 : Matrix _ _ ℝ) i j = eval r ((1 : Matrix _ _ ℝ[X]) i j) by
    simp [ContinuousLinearMap.one_def, this, mul_comm r]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **Derivative of the determinant at the identity**: `D det(1) = tr`. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (fun M : E →L[ℝ] E ↦ LinearMap.det (M : E →ₗ[ℝ] E)) (traceCLM (E := E)) 1 := by
  have hd := (differentiableAt_det (1 : E →L[ℝ] E)).hasFDerivAt
  convert hd using 1
  ext H
  have hline : HasDerivAt (fun r : ℝ ↦ (1 : E →L[ℝ] E) + r • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add (1 : E →L[ℝ] E)
  exact (hasDerivAt_det_one_add_smul H).unique (hd.comp_hasDerivAt_of_eq 0 hline (by simp))

/-- **Derivative of the determinant at an invertible operator**:
`D det(M₀) H = det M₀ · tr (M₀⁻¹ H)`. -/
theorem hasFDerivAt_det {M₀ : E →L[ℝ] E} (h : IsUnit M₀) :
    HasFDerivAt (fun M : E →L[ℝ] E ↦ LinearMap.det (M : E →ₗ[ℝ] E))
      (LinearMap.det (M₀ : E →ₗ[ℝ] E) •
        (traceCLM (E := E)).comp (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (Ring.inverse M₀))) M₀ := by
  set L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (Ring.inverse M₀) with hLdef
  have hL : L M₀ = 1 := by simpa [hLdef] using Ring.inverse_mul_cancel _ h
  have hid (M : E →L[ℝ] E) : LinearMap.det (M : E →ₗ[ℝ] E) =
      LinearMap.det (M₀ : E →ₗ[ℝ] E) * LinearMap.det ((L M : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    rw [← map_mul, ← ContinuousLinearMap.toLinearMap_mul, hLdef, ContinuousLinearMap.mul_apply',
      Ring.mul_inverse_cancel_left _ _ h]
  rw [funext hid]
  have hd := hasFDerivAt_det_one (E := E)
  rw [← hL] at hd
  exact (hd.comp M₀ L.hasFDerivAt).const_mul _

/-- **Jacobi's formula.** For a curve `M` of operators differentiable at `t` with `M t`
invertible, `(det ∘ M)'(t) = det M(t) · tr (M(t)⁻¹ M'(t))`. -/
theorem hasDerivAt_det_comp {M : ℝ → E →L[ℝ] E} {M' : E →L[ℝ] E} {t : ℝ}
    (hM : HasDerivAt M M' t) (hu : IsUnit (M t)) :
    HasDerivAt (fun s ↦ LinearMap.det (M s : E →ₗ[ℝ] E))
      (LinearMap.det (M t : E →ₗ[ℝ] E) *
        LinearMap.trace ℝ E ((Ring.inverse (M t) * M' : E →L[ℝ] E) : E →ₗ[ℝ] E)) t := by
  have h := (hasFDerivAt_det hu).comp_hasDerivAt t hM
  simpa [Function.comp_def, ContinuousLinearMap.mul_apply'] using h

end DeterminantCalculus

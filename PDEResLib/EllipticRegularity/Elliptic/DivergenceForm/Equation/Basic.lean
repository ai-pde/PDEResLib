import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak solutions of elliptic equations in divergence form

The equation is `−∇·(A ∇u) + b·∇u = f − ∇·F` in an open set `Ω` of a Euclidean space, with
coefficients that are only measurable.

## Main definitions

* `IsEllipticCoeff Ω lam Lam A`: `A` is measurable, `⟪A(x) ξ, ξ⟫ ≥ lam ‖ξ‖²` and `‖A(x)‖ ≤ Lam`.
* `weakGrad Ω u`: the weak gradient as a vector field.
* `IsWeakSubsolution`, `IsWeakSupersolution`, `IsWeakSolution`: the weak formulations.

## Implementation notes

The matrix `A(x)` need not be symmetric. The test functions are smooth with compact support in `Ω`,
and nonnegative for sub- and supersolutions.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer,
  2001, Chapter 8.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal

noncomputable section

namespace EllipticRegularity

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniformly elliptic coefficients** on `Ω`: `A` is measurable, `⟪A(x) ξ, ξ⟫ ≥ lam ‖ξ‖²` with
`lam > 0`, and `‖A(x)‖ ≤ Lam`, for almost every `x ∈ Ω`. -/
structure IsEllipticCoeff (Ω : Opens E) (lam Lam : ℝ) (A : E → E →L[ℝ] E) : Prop where
  /-- The ellipticity constant is positive. -/
  lam_pos : 0 < lam
  /-- The coefficients are measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable A (volume.restrict Ω)
  /-- The lower bound. -/
  lower : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ
  /-- The upper bound. -/
  upper : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖A x‖ ≤ Lam

/-- The **weak gradient** of `u` on `Ω`, as a vector field. -/
def weakGrad (Ω : Opens E) (u : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (weakFDeriv volume Ω u x)

/-- The weak gradient represents the weak differential. -/
theorem inner_weakGrad (Ω : Opens E) (u : E → ℝ) (x v : E) :
    inner ℝ (weakGrad Ω u x) v = weakFDeriv volume Ω u x v :=
  InnerProductSpace.toDual_symm_apply

/-- The weak gradient has the norm of the weak differential. -/
theorem norm_weakGrad (Ω : Opens E) (u : E → ℝ) (x : E) :
    ‖weakGrad Ω u x‖ = ‖weakFDeriv volume Ω u x‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The left side `∫ ⟪A ∇u, ∇φ⟫ + (b·∇u) φ` of the weak formulation. -/
def weakForm (Ω : Opens E) (A : E → E →L[ℝ] E) (b : E → E) (u φ : E → ℝ) : ℝ :=
  ∫ x in Ω, (fderiv ℝ φ x (A x (weakGrad Ω u x)) + weakFDeriv volume Ω u x (b x) * φ x)

/-- The right side `∫ f φ + ⟪F, ∇φ⟫` of the weak formulation. -/
def dataForm (Ω : Opens E) (f : E → ℝ) (F : E → E) (φ : E → ℝ) : ℝ :=
  ∫ x in Ω, (f x * φ x + fderiv ℝ φ x (F x))

/-- **Weak subsolutions** `u ∈ H¹(Ω)` of `−∇·(A ∇u) + b·∇u ≤ f − ∇·F`. -/
def IsWeakSubsolution (Ω : Opens E) (A : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ) (F : E → E)
    (u : E → ℝ) : Prop :=
  MemWkp volume Ω 2 1 u ∧ ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
    weakForm Ω A b u φ ≤ dataForm Ω f F φ

/-- **Weak supersolutions** `u ∈ H¹(Ω)` of `−∇·(A ∇u) + b·∇u ≥ f − ∇·F`. -/
def IsWeakSupersolution (Ω : Opens E) (A : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ) (F : E → E)
    (u : E → ℝ) : Prop :=
  MemWkp volume Ω 2 1 u ∧ ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
    dataForm Ω f F φ ≤ weakForm Ω A b u φ

/-- **Weak solutions** `u ∈ H¹(Ω)` of `−∇·(A ∇u) + b·∇u = f − ∇·F`. -/
def IsWeakSolution (Ω : Opens E) (A : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ) (F : E → E)
    (u : E → ℝ) : Prop :=
  MemWkp volume Ω 2 1 u ∧ ∀ φ : 𝓓(Ω, ℝ), weakForm Ω A b u φ = dataForm Ω f F φ

variable {Ω : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {f : E → ℝ} {F : E → E} {u : E → ℝ}

/-- A weak solution is a subsolution. -/
theorem IsWeakSolution.isWeakSubsolution (h : IsWeakSolution Ω A b f F u) :
    IsWeakSubsolution Ω A b f F u :=
  ⟨h.1, fun φ _ ↦ (h.2 φ).le⟩

/-- A weak solution is a supersolution. -/
theorem IsWeakSolution.isWeakSupersolution (h : IsWeakSolution Ω A b f F u) :
    IsWeakSupersolution Ω A b f F u :=
  ⟨h.1, fun φ _ ↦ (h.2 φ).ge⟩

/-- Ellipticity for the weak differential: `lam |Du|² ≤ Du(A ∇u)`. -/
theorem IsEllipticCoeff.ae_mul_sq_le_weakFDeriv_apply {lam Lam : ℝ}
    (hA : IsEllipticCoeff Ω lam Lam A) (u : E → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      lam * ‖weakFDeriv volume Ω u x‖ ^ 2 ≤ weakFDeriv volume Ω u x (A x (weakGrad Ω u x)) := by
  filter_upwards [hA.lower] with x hx
  simpa only [real_inner_comm, inner_weakGrad, norm_weakGrad] using hx (weakGrad Ω u x)

end EllipticRegularity

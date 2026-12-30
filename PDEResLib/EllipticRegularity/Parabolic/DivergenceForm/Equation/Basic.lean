import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak solutions of parabolic equations in divergence form

The equation is `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` in a space-time cylinder `(T₀, T₁) × Ω` over an
open set `Ω` of a Euclidean space, with coefficients that are only measurable in `(t, x)`.

## Main definitions

* `timeCylinder T₀ T₁ Ω`: the open cylinder `(T₀, T₁) × Ω`.
* `MemL2H1 T₀ T₁ Ω u Du`: `u ∈ L²((T₀, T₁); H¹(Ω))` with weak spatial differential `Du`.
* `IsEllipticCoeff Q lam Lam B A b`: the ellipticity of `A` and the bound of `b` on `Q`.
* `IsWeakSubsolution`, `IsWeakSupersolution`, `IsWeakSolution`: the weak formulations.

## Main results

* `IsWeakSupersolution.neg`, `IsWeakSolution.neg`: the change of sign.
* `IsWeakSolution.isWeakSubsolution`, `IsWeakSolution.isWeakSupersolution`.

## Implementation notes

The matrix `A(t, x)` need not be symmetric. The spatial differential `Du` is an argument of the
definitions: it is jointly measurable, and almost every time slice of it is the weak differential of
the slice of `u`. A choice of a weak differential on every slice would not be jointly measurable.
Nothing is assumed about the time derivative of `u`, or about bounds of `u(t)` in `L²(Ω)` uniform in
`t`: both follow from the equation. The time derivative falls on the test functions, which are
smooth with compact support in the cylinder.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasilinear Equations of
  Parabolic Type*, American Mathematical Society, 1968, Chapter III.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter VI.
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Lebesgue measure of space-time is a Haar measure. -/
instance isAddHaarMeasure_volume_prod : (volume : Measure (ℝ × E)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure E)).IsAddHaarMeasure

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The open space-time cylinder `(T₀, T₁) × Ω`. -/
def timeCylinder (T₀ T₁ : ℝ) (Ω : Opens E) : Opens (ℝ × E) :=
  ⟨Ioo T₀ T₁ ×ˢ (Ω : Set E), isOpen_Ioo.prod Ω.isOpen⟩

/-- **`u ∈ L²((T₀, T₁); H¹(Ω))` with spatial differential `Du`**: `u` and `Du` are square integrable
on the cylinder, and `Du(t)` is the weak differential of `u(t)` on `Ω` for almost every `t`. -/
structure MemL2H1 (T₀ T₁ : ℝ) (Ω : Opens E) (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ) : Prop where
  /-- The function is square integrable. -/
  memLp : MemLp u 2 (volume.restrict (timeCylinder T₀ T₁ Ω))
  /-- The spatial differential is square integrable. -/
  memLp_deriv : MemLp Du 2 (volume.restrict (timeCylinder T₀ T₁ Ω))
  /-- The spatial differential is the weak differential of almost every time slice. -/
  hasWeakFDeriv : ∀ᵐ t ∂volume.restrict (Ioo T₀ T₁),
    HasWeakFDeriv volume Ω (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))

/-- **Uniformly elliptic coefficients** on a space-time open set `Q`: `A` and `b` are measurable,
`⟪A(z) ξ, ξ⟫ ≥ lam ‖ξ‖²` with `lam > 0`, `‖A(z)‖ ≤ Lam` and `‖b(z)‖ ≤ B`, for almost every
`z ∈ Q`. -/
structure IsEllipticCoeff (Q : Opens (ℝ × E)) (lam Lam B : ℝ) (A : ℝ × E → E →L[ℝ] E)
    (b : ℝ × E → E) : Prop where
  /-- The ellipticity constant is positive. -/
  lam_pos : 0 < lam
  /-- The coefficients are measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable A (volume.restrict Q)
  /-- The lower bound. -/
  lower : ∀ᵐ z ∂volume.restrict (Q : Set (ℝ × E)), ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ
  /-- The upper bound. -/
  upper : ∀ᵐ z ∂volume.restrict (Q : Set (ℝ × E)), ‖A z‖ ≤ Lam
  /-- The drift is measurable. -/
  aestronglyMeasurable_drift : AEStronglyMeasurable b (volume.restrict Q)
  /-- The bound of the drift. -/
  drift_le : ∀ᵐ z ∂volume.restrict (Q : Set (ℝ × E)), ‖b z‖ ≤ B
  /-- The bound of the drift is nonnegative. -/
  bound_nonneg : 0 ≤ B

/-- The vector that represents a linear form. -/
def gradOf (ℓ : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm ℓ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The vector of a linear form represents it. -/
theorem inner_gradOf (ℓ : E →L[ℝ] ℝ) (v : E) : inner ℝ (gradOf ℓ) v = ℓ v :=
  InnerProductSpace.toDual_symm_apply

omit [MeasurableSpace E] [BorelSpace E] in
/-- The vector of a linear form has the norm of the form. -/
theorem norm_gradOf (ℓ : E →L[ℝ] ℝ) : ‖gradOf ℓ‖ = ‖ℓ‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The left side `∫ (−u ∂ₜφ + ⟪A ∇u, ∇φ⟫ + (b·∇u) φ)` of the weak formulation. -/
def weakForm (Q : Opens (ℝ × E)) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E) (u : ℝ × E → ℝ)
    (Du : ℝ × E → E →L[ℝ] ℝ) (φ : ℝ × E → ℝ) : ℝ :=
  ∫ z in Q, (-(u z * fderiv ℝ φ z (1, 0)) + fderiv ℝ φ z (0, A z (gradOf (Du z))) +
    Du z (b z) * φ z)

/-- The right side `∫ (f φ + ⟪F, ∇φ⟫)` of the weak formulation. -/
def dataForm (Q : Opens (ℝ × E)) (f : ℝ × E → ℝ) (F : ℝ × E → E) (φ : ℝ × E → ℝ) : ℝ :=
  ∫ z in Q, (f z * φ z + fderiv ℝ φ z (0, F z))

/-- **Weak subsolutions** in `L²(H¹)` of `∂ₜu − ∇·(A ∇u) + b·∇u ≤ f − ∇·F` on `(T₀, T₁) × Ω`. -/
def IsWeakSubsolution (T₀ T₁ : ℝ) (Ω : Opens E) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E)
    (f : ℝ × E → ℝ) (F : ℝ × E → E) (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ) : Prop :=
  MemL2H1 T₀ T₁ Ω u Du ∧ ∀ φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ), (∀ z, 0 ≤ φ z) →
    weakForm (timeCylinder T₀ T₁ Ω) A b u Du φ ≤ dataForm (timeCylinder T₀ T₁ Ω) f F φ

/-- **Weak supersolutions** in `L²(H¹)` of `∂ₜu − ∇·(A ∇u) + b·∇u ≥ f − ∇·F` on
`(T₀, T₁) × Ω`. -/
def IsWeakSupersolution (T₀ T₁ : ℝ) (Ω : Opens E) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E)
    (f : ℝ × E → ℝ) (F : ℝ × E → E) (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ) : Prop :=
  MemL2H1 T₀ T₁ Ω u Du ∧ ∀ φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ), (∀ z, 0 ≤ φ z) →
    dataForm (timeCylinder T₀ T₁ Ω) f F φ ≤ weakForm (timeCylinder T₀ T₁ Ω) A b u Du φ

/-- **Weak solutions** in `L²(H¹)` of `∂ₜu − ∇·(A ∇u) + b·∇u = f − ∇·F` on `(T₀, T₁) × Ω`. -/
def IsWeakSolution (T₀ T₁ : ℝ) (Ω : Opens E) (A : ℝ × E → E →L[ℝ] E) (b : ℝ × E → E)
    (f : ℝ × E → ℝ) (F : ℝ × E → E) (u : ℝ × E → ℝ) (Du : ℝ × E → E →L[ℝ] ℝ) : Prop :=
  MemL2H1 T₀ T₁ Ω u Du ∧ ∀ φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ),
    weakForm (timeCylinder T₀ T₁ Ω) A b u Du φ = dataForm (timeCylinder T₀ T₁ Ω) f F φ

variable {T₀ T₁ : ℝ} {Ω : Opens E} {A : ℝ × E → E →L[ℝ] E} {b : ℝ × E → E} {f : ℝ × E → ℝ}
  {F : ℝ × E → E} {u : ℝ × E → ℝ} {Du : ℝ × E → E →L[ℝ] ℝ}

/-- A weak solution is a subsolution. -/
theorem IsWeakSolution.isWeakSubsolution (h : IsWeakSolution T₀ T₁ Ω A b f F u Du) :
    IsWeakSubsolution T₀ T₁ Ω A b f F u Du :=
  ⟨h.1, fun φ _ ↦ (h.2 φ).le⟩

/-- A weak solution is a supersolution. -/
theorem IsWeakSolution.isWeakSupersolution (h : IsWeakSolution T₀ T₁ Ω A b f F u Du) :
    IsWeakSupersolution T₀ T₁ Ω A b f F u Du :=
  ⟨h.1, fun φ _ ↦ (h.2 φ).ge⟩

/-- The class `L²(H¹)` is stable under the change of sign. -/
theorem MemL2H1.neg (h : MemL2H1 T₀ T₁ Ω u Du) : MemL2H1 T₀ T₁ Ω (-u) (-Du) :=
  ⟨h.memLp.neg, h.memLp_deriv.neg, h.hasWeakFDeriv.mono fun _ ht ↦ ht.neg⟩

/-- The left side of the weak formulation is odd in `u`. -/
private theorem weakForm_neg (Q : Opens (ℝ × E)) (φ : ℝ × E → ℝ) :
    weakForm Q A b (-u) (-Du) φ = -weakForm Q A b u Du φ := by
  rw [weakForm, weakForm, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h : gradOf (-Du z) = -gradOf (Du z) := map_neg _ _
  have h' : ((0 : ℝ), -A z (gradOf (Du z))) = -(0, A z (gradOf (Du z))) := by simp
  simp only [Pi.neg_apply, h, map_neg, h', neg_apply]
  ring

/-- The right side of the weak formulation is odd in the data. -/
private theorem dataForm_neg (Q : Opens (ℝ × E)) (φ : ℝ × E → ℝ) :
    dataForm Q (-f) (-F) φ = -dataForm Q f F φ := by
  rw [dataForm, dataForm, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h' : ((0 : ℝ), -F z) = -(0, F z) := by simp
  simp only [Pi.neg_apply, h', map_neg]
  ring

/-- **Change of sign**: if `u` is a supersolution for `f`, `F`, then `−u` is a subsolution for `−f`,
`−F`. -/
theorem IsWeakSupersolution.neg (h : IsWeakSupersolution T₀ T₁ Ω A b f F u Du) :
    IsWeakSubsolution T₀ T₁ Ω A b (-f) (-F) (-u) (-Du) := by
  refine ⟨h.1.neg, fun φ hφ ↦ ?_⟩
  rw [weakForm_neg, dataForm_neg]
  exact neg_le_neg (h.2 φ hφ)

/-- **Change of sign** for weak solutions. -/
theorem IsWeakSolution.neg (h : IsWeakSolution T₀ T₁ Ω A b f F u Du) :
    IsWeakSolution T₀ T₁ Ω A b (-f) (-F) (-u) (-Du) :=
  ⟨h.1.neg, fun φ ↦ by rw [weakForm_neg, h.2 φ, dataForm_neg]⟩

end EllipticRegularity.Parabolic

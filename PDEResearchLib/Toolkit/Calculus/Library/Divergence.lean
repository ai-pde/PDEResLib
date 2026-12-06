import Mathlib
import PDEResearchLib.Toolkit.Calculus.Library.IntervalIntegrals
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Library.RotationGroup

/-!
# Divergence of a vector field; Jacobi's formula for the determinant

Conventions.
* The ambient space is a finite-dimensional real normed space `E` (e.g.
  `EuclideanSpace ℝ (Fin n)`); only `divergence_gradient` and
  `divergence_smul_eq_inner_gradient` (gradient forms), `gradient_inner_add_const` (the gradient
  of an affine function, on a real Hilbert space) and the curl (L177, on
  `EuclideanSpace ℝ (Fin 3)`) use an inner product.
* The Jacobian determinant of a map `ψ : E → E` at `x` is Mathlib's
  `(fderiv ℝ ψ x).det` (`ContinuousLinearMap.det`, the vocabulary of Mathlib's change of
  variables `integral_image_eq_integral_abs_det_fderiv_smul`); no wrapper definition.
* `Library.divergence b x = tr Db(x)`; `div(u b)` is `divergence (fun y => u y • b y)`.

Adapted from the reference snapshot `PDE/Basics/Transport/FlowJacobianFormula.lean` and
`PDE/Background/CalculusMeasureTheory/DeterminantDerivative.lean`.
-/

open Set Filter Topology Metric

namespace Library

/-! ## L35: Divergence of a vector field; Jacobi's formula for the determinant -/

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **divergence** `div b(x) = tr Db(x)` of a vector field `b : E → E`.

Encoding: the coordinate-free trace of the Fréchet derivative (`LinearMap.trace`), so it applies
verbatim on `EuclideanSpace ℝ (Fin n)`, `Fin n → ℝ`, `ℝ × ℝ`, …; in an orthonormal basis it is
`Σᵢ ∂ᵢbᵢ` (`LinearMap.trace_eq_sum_inner`). At points where `b` is not differentiable it is `0`
(junk value of `fderiv`). The divergence of `u b` for a scalar `u` is
`divergence (fun y => u y • b y) x`. -/
noncomputable def divergence (b : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ b x : E →ₗ[ℝ] E)

/-- [tbnode: ref:29b084eb1a554dc7fd0c3f15] **Product rule for the divergence** (shared claim S8):
if `u : E → ℝ` and `b : E → E` are differentiable at `x`, then
`div(u b)(x) = Du(x)[b(x)] + u(x) div b(x)`.

Source: `PDE/Basics/Transport/FlowJacobianFormula.lean` lines 237–261 (`divProd_eq`). [uses: divergence] -/
theorem divergence_smul {b : E → E} {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x)
    (hb : DifferentiableAt ℝ b x) :
    divergence (fun y => u y • b y) x = fderiv ℝ u x (b x) + u x * divergence b x := by
  have h : fderiv ℝ (fun y => u y • b y) x = u x • fderiv ℝ b x + (fderiv ℝ u x).smulRight (b x) :=
    (hu.hasFDerivAt.smul hb.hasFDerivAt).fderiv
  unfold divergence
  rw [h, ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, smul_eq_mul]
  simp only [ContinuousLinearMap.coe_coe]
  ring

end Divergence

section Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The determinant is smooth**: `M ↦ det M` is `C^n` on `E →L[ℝ] E` for every `n` (it is a
polynomial in the matrix entries).

Reuse rationale: fills a Mathlib gap (Mathlib only has `ContinuousLinearMap.continuous_det`);
every regularity statement about Jacobians `det Dψ` of `C^k` maps needs it.
Source: `PDE/Background/CalculusMeasureTheory/DeterminantDerivative.lean` lines 47–65. -/
theorem contDiff_det (n : WithTop ℕ∞) : ContDiff ℝ n (fun M : E →L[ℝ] E => M.det) := by
  classical
  let b := Module.finBasis ℝ E
  have hrepr : (fun M : E →L[ℝ] E => M.det) =
      fun M : E →L[ℝ] E => Matrix.det (LinearMap.toMatrix b b (M : E →ₗ[ℝ] E)) := by
    funext M; rw [LinearMap.det_toMatrix]
  rw [hrepr]
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  have hentry : (fun M : E →L[ℝ] E => LinearMap.toMatrix b b (M : E →ₗ[ℝ] E) (σ i) i) =
      fun M => ((LinearMap.toContinuousLinearMap (b.coord (σ i))).comp
        (ContinuousLinearMap.apply ℝ E (b i))) M := by
    funext M
    simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  rw [hentry]
  exact ContinuousLinearMap.contDiff _

/-- [tbnode: ref:e201b8eaaaf17cdda9d2f68e] **Jacobi's formula** (shared claim S2): if a curve
`M : ℝ → (E →L[ℝ] E)` has derivative `M'` at `t` and `M t` is invertible, then
`s ↦ det M(s)` has derivative `det M(t) · tr(M(t)⁻¹ M')` at `t`.

Fills a Mathlib gap (Mathlib has no derivative of `LinearMap.det`).
Source: `PDE/Background/CalculusMeasureTheory/DeterminantDerivative.lean` lines 113–148
(`hasFDerivAt_det`, `hasDerivAt_det_comp`), cited from
`PDE/Basics/Transport/FlowRegularityFromODE.lean` lines 44–45. [uses: contDiff_det] -/
theorem hasDerivAt_det {M : ℝ → E →L[ℝ] E} {M' : E →L[ℝ] E} {t : ℝ} (hM : HasDerivAt M M' t)
    (hu : IsUnit (M t)) :
    HasDerivAt (fun s => (M s).det)
      ((M t).det * LinearMap.trace ℝ E ((Ring.inverse (M t) ∘L M' : E →L[ℝ] E) : E →ₗ[ℝ] E)) t := by
  classical
  -- the trace as a continuous linear functional
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))
  have htr : ∀ H : E →L[ℝ] E, tr H = LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) := fun _ => rfl
  -- `det (1 + r H) = 1 + r tr H + O(r²)`
  have hline : ∀ H : E →L[ℝ] E,
      HasDerivAt (fun r : ℝ => ((1 : E →L[ℝ] E) + r • H).det) (tr H) 0 := by
    intro H
    let b := Module.finBasis ℝ E
    let A := LinearMap.toMatrix b b (H : E →ₗ[ℝ] E)
    let p : Polynomial ℝ :=
      (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
    have hfun : ∀ r : ℝ, ((1 : E →L[ℝ] E) + r • H).det =
        1 + Matrix.trace A * r + p.eval r * r ^ 2 := by
      intro r
      show LinearMap.det _ = _
      rw [← LinearMap.det_toMatrix b]
      have : LinearMap.toMatrix b b (((1 : E →L[ℝ] E) + r • H : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          1 + r • A := by
        simp [A, ContinuousLinearMap.one_def, map_add, map_smul]
      rw [this, Matrix.det_one_add_smul]
    have hA : Matrix.trace A = LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) :=
      (LinearMap.trace_eq_matrix_trace ℝ b _).symm
    simp_rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ => 1 + Matrix.trace A * r) (Matrix.trace A * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace A)).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => p.eval r * r ^ 2)
        (p.derivative.eval 0 * 0 ^ 2 + p.eval 0 * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))
    rw [htr, ← hA]
    exact (h1.add h2).congr_deriv (by simp)
  -- `D det (1) = tr`
  have hone : HasFDerivAt (fun M : E →L[ℝ] E => M.det) tr 1 := by
    have hd := ((contDiff_det (E := E) 1).differentiable one_ne_zero 1).hasFDerivAt
    have heq : fderiv ℝ (fun M : E →L[ℝ] E => M.det) 1 = tr := by
      ext H
      have hl : HasDerivAt (fun r : ℝ => (1 : E →L[ℝ] E) + r • H) H 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add (1 : E →L[ℝ] E)
      have hd' : HasFDerivAt (fun M : E →L[ℝ] E => M.det)
          (fderiv ℝ (fun M : E →L[ℝ] E => M.det) 1) ((1 : E →L[ℝ] E) + (0 : ℝ) • H) := by
        rw [zero_smul, add_zero]; exact hd
      have h3 := hd'.comp_hasDerivAt (0 : ℝ) hl
      exact h3.unique (hline H)
    rw [← heq]; exact hd
  -- `D det (M₀) H = det M₀ · tr (M₀⁻¹ H)`
  set M₀ := M t
  set L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (Ring.inverse M₀) with hLdef
  have hL : L M₀ = 1 := by
    simp only [hLdef, ContinuousLinearMap.mul_apply']
    exact Ring.inverse_mul_cancel _ hu
  have hid : (fun M : E →L[ℝ] E => M.det) = fun M => M₀.det * (L M).det := by
    funext M
    show LinearMap.det _ = LinearMap.det _ * LinearMap.det _
    simp only [hLdef, ContinuousLinearMap.mul_apply']
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul, ← mul_assoc, ← map_mul,
      ← ContinuousLinearMap.toLinearMap_mul, Ring.mul_inverse_cancel _ hu,
      ContinuousLinearMap.toLinearMap_one, map_one, one_mul]
  have hdet : HasFDerivAt (fun M : E →L[ℝ] E => M.det) (M₀.det • tr.comp L) M₀ := by
    rw [hid]
    have hd : HasFDerivAt (fun M : E →L[ℝ] E => M.det) tr (L M₀) := by rw [hL]; exact hone
    exact (hd.comp M₀ L.hasFDerivAt).const_mul _
  exact hdet.comp_hasDerivAt t hM

end Jacobi


section
open MeasureTheory Bornology
open scoped ContDiff

/-! ### The adjugate of an endomorphism; Jacobi's formula without invertibility; the Piola identity

`Library.adjugate A` is the adjugate (transposed cofactor matrix) of an endomorphism `A`, so the
Evans cofactor field `(cof Du)ᵀ F(u)` is `fun x => adjugate (fderiv ℝ u x) (F (u x))` and the
`i`-th row of `cof Du` is `fun x => adjugate (fderiv ℝ u x) eᵢ`.
-/

section Adjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **adjugate** `adj A = (cof A)ᵀ` of an endomorphism `A` of a finite-dimensional real space:
the endomorphism whose matrix in a basis is `Matrix.adjugate` of the matrix of `A`.

Encoding: defined through Mathlib's `Module.finBasis ℝ E` and `Matrix.adjugate`; the choice of
basis is immaterial (`toMatrix_adjugate`: the matrix of `adjugate A` in **every** basis is the
adjugate of the matrix of `A`), so coordinate users read off cofactors in their own basis while
coordinate-free statements (Piola identities, Jacobi's formula, null Lagrangians) stay on any `E`
alongside `Library.divergence` and `ContinuousLinearMap.det`. Mathlib has no adjugate of a linear
map. Evans' cofactor field `(cof Du)ᵀ F(u)` is `adjugate (fderiv ℝ u x) (F (u x))`.
Reuse rationale: cofactor calculus is the vocabulary of null Lagrangians, the Piola identity,
degree theory and the change of variables for divergences. -/
noncomputable def adjugate (A : E →L[ℝ] E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.finBasis ℝ E) (Module.finBasis ℝ E)
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) (A : E →ₗ[ℝ] E)).adjugate)

end Adjugate

section Piola

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Piola

/-! ### The divergence equation `div F = ρ` with compact support -/

section DivergenceEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end DivergenceEquation

end

section DivergenceInner

open scoped RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end DivergenceInner

section AffineGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end AffineGradient

section NormGradient

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end NormGradient

section DivergenceSub

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- [tbnode: ref:c547b2a0cd996fb14dede90a] **Linearity of the divergence**: if the vector fields
`F, G : E → E` are differentiable at `x`, then `div (F − G)(x) = div F(x) − div G(x)`
(`Library.divergence`, any finite-dimensional real normed space; the reference: `EN m`).
Reference: `Hyperbolic.div_sub` (`PDE/Equations/Hyperbolic/WaveMonotoneDampingUniqueness.lean`,
lines 41–47).
[uses: Library.divergence] -/
theorem divergence_sub {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y - G y) x = divergence F x - divergence G x := by
  simp only [divergence, fderiv_fun_sub hF hG, ContinuousLinearMap.toLinearMap_sub, map_sub]

end DivergenceSub

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end RankOne

section
open scoped RealInnerProductSpace

end

section
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end

/-!
The divergence of a gradient flux `f ∇U`: `div (f ∇U) = ⟪∇f, ∇U⟫ + f ΔU`, the identity behind
every local energy law `∂ₜe = div(u_t ∇u)` of a wave equation (the flux `q = −u_t ∇u`).
-/

section DivergenceGradientFlux

open scoped RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end DivergenceGradientFlux

/-! ## L47: Transport of the Laplacian, the gradient and derivatives along linear isometries -/

section
open scoped RealInnerProductSpace Laplacian

/-- [tbnode: ref:cdf409537677b0fb5bf2f4e8] **Isometric invariance of the Laplacian**: `Δ(u ∘ A)(x) = (Δu)(A x)` for a linear isometry
equivalence `A : E ≃ₗᵢ[ℝ] F` of finite-dimensional real inner product spaces.
Reuse rationale: moves every Laplacian statement between models of `ℝⁿ` (`EN m`,
`EuclideanSpace ℝ (Fin n)`, …).
Reference: `IsometryTransport.laplacian_comp_linearIsometryEquiv`
(`PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean`, lines 44–58).
Also: `GeneralizedDivergenceStandalone.ReflectionND.mathlibLaplacian_comp_linearIsometryEquiv`
(`PDE/Basics/Laplace/ReflectionPrincipleND.lean`, lines 52–67). -/
theorem laplacian_comp_linearIsometryEquiv {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : F → G) (A : E ≃ₗᵢ[ℝ] F) (x : E) :
    Δ (u ∘ A) x = Δ u (A x) := by
  set b := stdOrthonormalBasis ℝ E with hb
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ A) b) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (b.map A)) (A x)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := A.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ
    (Set.mem_univ (A.toContinuousLinearEquiv x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  have hfun : (u ∘ A) = u ∘ A.toContinuousLinearEquiv := rfl
  rw [hfun, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

/-- Directional derivatives transport along a linear isometry equivalence:
`D(u ∘ A)(x)[v] = Du(A x)[A v]` (unconditionally).
Reuse rationale: companion of `laplacian_comp_linearIsometryEquiv` for first-order terms
(drifts, Neumann data).
Reference: `IsometryTransport.fderiv_comp_linearIsometryEquiv`
(`PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean`, lines 70–75). -/
theorem fderiv_comp_linearIsometryEquiv {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (u : F → G) (A : E ≃ₗᵢ[ℝ] F) (x v : E) :
    fderiv ℝ (u ∘ A) x v = fderiv ℝ u (A x) (A v) := by
  have h := A.toContinuousLinearEquiv.comp_right_fderiv (f := u) (x := x)
  rw [show (u ∘ A) = u ∘ A.toContinuousLinearEquiv from rfl, h]
  rfl

/-- **Gradient transport along a linear isometry equivalence**: `∇(u ∘ A)(x) = A⁻¹(∇u(A x))`
(unconditionally).
Reuse rationale: companion of `laplacian_comp_linearIsometryEquiv` for gradient terms.
Reference: `IsometryTransport.gradient_comp_linearIsometryEquiv`
(`PDE/Background/CalculusMeasureTheory/LinearIsometryTransport.lean`, lines 122–132). -/
theorem gradient_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (u : F → ℝ) (A : E ≃ₗᵢ[ℝ] F) (x : E) :
    gradient (u ∘ A) x = A.symm (gradient u (A x)) := by
  apply ext_inner_right ℝ
  intro w
  rw [gradient, gradient, InnerProductSpace.toDual_symm_apply, fderiv_comp_linearIsometryEquiv]
  have h : ⟪A.symm ((InnerProductSpace.toDual ℝ F).symm (fderiv ℝ u (A x))), w⟫ =
      ⟪(InnerProductSpace.toDual ℝ F).symm (fderiv ℝ u (A x)), A w⟫ := by
    conv_rhs => rw [← A.apply_symm_apply ((InnerProductSpace.toDual ℝ F).symm (fderiv ℝ u (A x)))]
    exact (A.inner_map_map _ _).symm
  rw [h, InnerProductSpace.toDual_symm_apply]

end

section
open Filter Topology InnerProductSpace
open scoped Laplacian

end

/-! ### Invariant sets: `Cᵏ` regularity, harmonicity and symmetric derivatives -/

section
open Set Filter Topology
open scoped Laplacian ContDiff

end

end Library

namespace Library

/-! ## L177: The curl of a vector field in `ℝ³` -/

section Curl

open scoped Laplacian

end Curl

end Library

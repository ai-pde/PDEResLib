import Mathlib
import PDEResearchLib.Toolkit.FunctionSpaces.Holder.Library.HolderSpaces
import PDEResearchLib.Toolkit.Calculus.Library.InteriorCutoffs

/-!
# Second-order operators in non-divergence form on `ℝⁿ`

For coefficients `A : ℝⁿ → Matrix (Fin n) (Fin n) ℝ`, `b : ℝⁿ → Fin n → ℝ`, `c : ℝⁿ → ℝ`:

* `Elliptic.ellipticOp A b c u = −Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + Σᵢ bᵢ ∂ᵢu + c u` and its formal adjoint
  `Elliptic.ellipticOpAdjoint A b c v = −Σᵢⱼ ∂ᵢ∂ⱼ(aᵢⱼ v) − Σᵢ ∂ᵢ(bᵢ v) + c v`;
* `Elliptic.IsUniformlyElliptic A U θ`: `θ|ξ|² ≤ ξ·A(x)ξ` on `U`, no symmetry of `A` required;
* `Elliptic.symmetrizeCoeff A = (A + Aᵀ)/2` and the facts that `L` only sees it;
* the divergence-form operator along a family of directions `Elliptic.divFormOpDir` with its
  adjoint `Elliptic.divFormAdjointDir`, the adjoint identity on an arbitrary bounded open set,
  the expansion of the divergence form, and the non-divergence adjoint identity
  `∫_U v Lu = ∫_U u L*v`;
* `Elliptic.sum_quadratic_form_nonneg`: `Σᵢⱼ aᵢⱼ(x) ξᵢ ξⱼ ≥ 0` under uniform ellipticity.

Encoding. The ambient space is `EuclideanSpace ℝ (Fin n)` and every partial derivative is
the Library's coordinate partial `HolderSpace.partialDeriv i u = Du(·) eᵢ` (L24); the Hessian entry
`∂ᵢ∂ⱼu` is `partialDeriv i (partialDeriv j u)`, so Schwarz is `HolderSpace.partialDeriv_comm` and
regularity of partials is `HolderSpace.contDiffOn_partialDeriv`, and no second partial-derivative
vocabulary is introduced. This is also the carrier of Mathlib's Laplacian/gradient on inner
product spaces. The Library's divergence-form vocabulary on `Fin d → ℝ` (`Library.Elliptic.adjointOp`,
`IsUniformlyEllipticSmooth`, L25) is the Sobolev-side encoding; it is not reused here because the
classical maximum principles need the Euclidean metric. Coefficients are plain functions;
regularity is a hypothesis of each theorem (so `ellipticOp` is defined for every `u`).
-/

namespace Library

/-! ## L39: Second-order operators in non-divergence form on `ℝⁿ`: symmetrization, formal adjoint, divergence-form expansion, adjoint identity -/

section
open Set Filter Topology MeasureTheory Bornology HolderSpace
open scoped ContDiff

namespace Elliptic

variable {n : ℕ}

/-- **The second-order operator in non-divergence form**
`Lu(x) = −Σᵢⱼ aᵢⱼ(x) ∂ᵢ∂ⱼu(x) + Σᵢ bᵢ(x) ∂ᵢu(x) + c(x) u(x)` (Evans §6.1 (2)), with the Library's
coordinate partials `HolderSpace.partialDeriv`.
Reference: `Elliptic.ellipticOp`
(`PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`), there with the
`iteratedFDeriv` Hessian; for `u` `C²` at `x` the two agree (`iteratedFDeriv_two_apply`). -/
noncomputable def ellipticOp (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i, ∑ j, A x i j * partialDeriv i (partialDeriv j u) x)
    + (∑ i, b x i * partialDeriv i u x) + c x * u x

/-- **Uniform ellipticity** of `A` on `U` with constant `θ`: `θ > 0` and
`θ|ξ|² ≤ ξ · A(x) ξ` for all `x ∈ U`, `ξ ∈ ℝⁿ`. No symmetry of `A` is assumed.
Reference: `Elliptic.IsUniformlyElliptic`
(`PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`). -/
def IsUniformlyElliptic (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * (∑ i, ξ i ^ 2) ≤ ξ ⬝ᵥ (A x).mulVec ξ

/-- The pointwise symmetric part `(aᵢⱼ + aⱼᵢ)/2` of a coefficient matrix field.
Reference: `Elliptic.symmetrizeCoeff`
(`PDE/Equations/Elliptic/MaximumPrinciples/CoefficientSymmetrization.lean`). -/
noncomputable def symmetrizeCoeff (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
  fun x => Matrix.of fun i j => (A x i j + A x j i) / 2

/-- [tbnode: ref:3639c097dce97f3f266daef5] **The operator only sees the symmetric part of `A`**:
for `u` of class `C²` at `x`, replacing `aᵢⱼ` by `(aᵢⱼ + aⱼᵢ)/2` does not change `Lu(x)`.
Reference: `Elliptic.ellipticOp_symmetrizeCoeff`
(`PDE/Equations/Elliptic/MaximumPrinciples/CoefficientSymmetrization.lean`).
[uses: ellipticOp, symmetrizeCoeff, Library.HolderSpace.partialDeriv_comm] -/
theorem ellipticOp_symmetrizeCoeff {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp (symmetrizeCoeff A) b c u x = ellipticOp A b c u x := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp (hu.eventually (by simp))
  have hVu : ContDiffOn ℝ 2 u V := fun y hy => (hV y hy).contDiffWithinAt
  have hsymm : ∀ i j, partialDeriv i (partialDeriv j u) x = partialDeriv j (partialDeriv i u) x :=
    fun i j => partialDeriv_comm hVo hVu i j hxV
  simp only [ellipticOp, symmetrizeCoeff, Matrix.of_apply]
  congr 2
  have hswap : ∑ i, ∑ j, A x j i * partialDeriv i (partialDeriv j u) x
      = ∑ i, ∑ j, A x i j * partialDeriv i (partialDeriv j u) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]
  have h : ∀ i j, (A x i j + A x j i) / 2 * partialDeriv i (partialDeriv j u) x
      = (A x i j * partialDeriv i (partialDeriv j u) x) / 2
        + (A x j i * partialDeriv i (partialDeriv j u) x) / 2 :=
    fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_div, hswap]
  ring

/-- [tbnode: ref:8b8ae17a86f5844d8dcdd6bf] **Uniform ellipticity survives symmetrization** with
the same constant: the quadratic forms of `A(x)` and `(A(x) + A(x)ᵀ)/2` agree.
Reference: `Elliptic.IsUniformlyElliptic.symmetrizeCoeff`
(`PDE/Equations/Elliptic/MaximumPrinciples/CoefficientSymmetrization.lean`).
[uses: IsUniformlyElliptic, symmetrizeCoeff] -/
theorem IsUniformlyElliptic.symmetrizeCoeff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic A U θ) :
    IsUniformlyElliptic (Elliptic.symmetrizeCoeff A) U θ := by
  refine ⟨hA.1, fun x hx ξ => ?_⟩
  have hq : ξ ⬝ᵥ (Elliptic.symmetrizeCoeff A x).mulVec ξ = ξ ⬝ᵥ (A x).mulVec ξ := by
    simp only [dotProduct, Matrix.mulVec, Elliptic.symmetrizeCoeff, Matrix.of_apply,
      Finset.mul_sum]
    have hswap : ∑ i, ∑ j, ξ i * (A x j i * ξ j) = ∑ i, ∑ j, ξ i * (A x i j * ξ j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h : ∀ i j, ξ i * ((A x i j + A x j i) / 2 * ξ j)
        = (ξ i * (A x i j * ξ j)) / 2 + (ξ i * (A x j i * ξ j)) / 2 := fun i j => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_div, hswap]
    ring
  rw [hq]
  exact hA.2 x hx ξ

end Elliptic

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

end Elliptic

namespace Elliptic

variable {n : ℕ}

end Elliptic
end

section
open Set HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

/-! ### `−Δ` as the non-divergence operator with identity coefficients -/

section
open scoped Laplacian

namespace Elliptic

variable {n : ℕ}

/-- **`−Δ` is the non-divergence operator with identity coefficients**: for `u` of class `C²` at
`x`, `ellipticOp 1 0 0 u x = −Σᵢ ∂ᵢ∂ᵢu(x) = −Δu(x)` (Mathlib's Laplacian).
Reuse rationale: the one bridge between the Library's operator `ellipticOp` (and hence the weak,
strong and Hopf maximum principles of L40) and Mathlib's `Δ`, in which every Laplace-equation
statement is phrased.
[uses: Library.Elliptic.ellipticOp, Library.HolderSpace.partialDeriv] -/
theorem ellipticOp_one_eq_neg_laplacian {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp (fun _ => 1) (fun _ _ => 0) (fun _ => 0) u x = -Δ u x := by
  have hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by simp)
  have hpd : ∀ i : Fin n, HolderSpace.partialDeriv i (HolderSpace.partialDeriv i u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro i
    show fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [ellipticOp, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpd i, iteratedFDeriv_two_apply]
  simp

end Elliptic

end

/-! ### The operator on Gaussian barriers -/

section
open Set Filter Topology
open scoped ContDiff

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Filter Topology HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

section
open Set Bornology

namespace Elliptic

end Elliptic

end

end Library

namespace Library

section
open HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set

namespace Elliptic

variable {n : ℕ}

/-- [tbnode: ref:6e152f743fea2143e188a24e] **Uniform ellipticity bounds the diagonal**: if `A` is
uniformly elliptic on `U` with constant `θ` (`θ|ξ|² ≤ ξ · A(x) ξ` on `U`), then
`θ ≤ aᵢᵢ(x)` for every `x ∈ U` and every `i`.
Reuse rationale: the basic eliminator of `IsUniformlyElliptic` (the bound `tr A(x) ≥ nθ` behind
barrier arguments), re-derived inline as `hdiag` in several maximum principles.
Reference: `Elliptic.IsUniformlyElliptic.le_diag`
(`PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`, lines 157–162).
[uses: Library.Elliptic.IsUniformlyElliptic] -/
theorem IsUniformlyElliptic.le_diag {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic A U θ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i : Fin n) : θ ≤ A x i i := by
  have h := hA.2 x hx (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, sq, ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq'] using h

end Elliptic

end

end Library

namespace Library

section
open HolderSpace

namespace Elliptic

variable {n : ℕ}

end Elliptic

end

end Library

namespace Library

section
open Set Bornology

namespace Elliptic

end Elliptic

end

end Library

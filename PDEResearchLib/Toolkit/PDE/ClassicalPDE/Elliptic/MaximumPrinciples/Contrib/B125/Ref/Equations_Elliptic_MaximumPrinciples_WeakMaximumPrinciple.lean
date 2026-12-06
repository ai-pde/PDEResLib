import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.MaximumPrinciples.Library.NondivergenceOperators
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.CompletePartialOrder

namespace GraduateBatchB125
open _root_.Library

/-! Reference dependency of batch B125, ported from `PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`
(snapshot `../archon_harness/reference_data/source/PDE/Equations/Elliptic/MaximumPrinciples/WeakMaximumPrinciple.lean`): only the declarations missing
from the Library are kept, namespaces moved under `Library`.
Reuse rationale: proof cone of the batch B125 theorems (KdV–Burgers travelling waves and the
heteroclinic bore, travelling waves of reaction–diffusion equations, periodic semilinear
comparison, semilinear entire bounds, drift and viscosity maximum principles, the Modica
estimate); it is stated on reference twins (`KdVBurgersRef`, the reference Laplacian), so it
stays in Contrib. -/

namespace Library
open _root_.Library

/-!
# The Weak Maximum Principle for Second-Order Elliptic Operators

For a uniformly elliptic operator in non-divergence form on a bounded open
`U ⊆ ℝⁿ`,

  `Lu = −Σᵢⱼ aᵢⱼ(x) ∂ᵢⱼu + Σᵢ bᵢ(x) ∂ᵢu + c(x) u`,

the weak maximum principle: a subsolution (`Lu ≤ 0`) with `c ≡ 0` attains its
maximum over `Ū` on the boundary `∂U`; with `c ≥ 0`, the positive part of the
maximum is attained on the boundary (Evans §6.4.1, Gilbarg–Trudinger Ch. 3).

## Design

* Space: `EuclideanSpace ℝ (Fin n)`; the Hessian entry `∂ᵢⱼu` is spelled via
  iterated Fréchet derivatives against the standard basis
  (`EuclideanSpace.single`).
* The **trace inequality crux**: at an interior maximum the Hessian is
  negative semidefinite, and for a positive-semidefinite coefficient matrix
  `A` this forces `Σᵢⱼ Aᵢⱼ Hᵢⱼ ≤ 0`. This is proven via the factorization
  `A = Bᵀ B` (avoiding the spectral theorem): `Σᵢⱼ Aᵢⱼ Hᵢⱼ = trace (A Hᵀ)`
  and `trace (Bᵀ B H) = Σₖ (rowₖ B) H (rowₖ B)ᵀ ≤ 0`.
* Perturbation `u + ε e^{λ x₁}` upgrades the strict case to `Lu ≤ 0`.
-/

open Real Set

namespace Elliptic
open _root_.Library.Elliptic

variable {n : ℕ}

/-- The `(i, j)` Hessian entry of `u : EuclideanSpace ℝ (Fin n) → ℝ` at `x`:
`∂ᵢ∂ⱼ u (x)`, via the second iterated Fréchet derivative against the
standard basis vectors. -/
noncomputable def hessianEntry (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- **Trace inequality for PSD against NSD** (the maximum-principle crux):
if `A` is positive semidefinite and the quadratic form of `H` is nonpositive
(`ξᵀ H ξ ≤ 0` for all `ξ`), with `H` symmetric, then `Σᵢⱼ Aᵢⱼ Hᵢⱼ ≤ 0`. -/
theorem sum_mul_nonpos_of_posSemidef {A H : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hH : ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ H.mulVec ξ ≤ 0)
    (hHsymm : H.IsSymm) :
    ∑ i, ∑ j, A i j * H i j ≤ 0 := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have key : ∑ i, ∑ j, (∑ k, Matrix.vecMulVec (v k) (star (v k))) i j * H i j
      = ∑ k, (v k) ⬝ᵥ H.mulVec (v k) := by
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
      star_trivial, Finset.sum_mul, Finset.mul_sum]
    simp_rw [← Finset.sum_comm (γ := Fin m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hHsymm.apply]; ring
  rw [key]
  exact Finset.sum_nonpos fun k _ => hH (v k)

/-- At a local maximum of a real function on `ℝ` (continuous at the point), the second
derivative `deriv (deriv g)` is nonpositive. -/
lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos h hg.deriv_eq_zero hc
  have heq : g =ᶠ[nhds (0 : ℝ)] fun _ => g 0 :=
    hg.mp (hmin.mono fun s h1 h2 => le_antisymm h2 h1)
  have hz : deriv (deriv g) 0 = 0 := by
    have h1 : deriv g =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      simpa using heq.deriv
    simpa using h1.deriv_eq
  linarith

/-- **Second-order condition**: at an interior local maximum of a `C²` function,
the second derivative along any direction `ξ` is nonpositive
(the Hessian is negative semidefinite). -/
lemma hessian_nsd_at_interior_max {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) (ξ : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] ≤ 0 := by
  set ℓ : ℝ → EuclideanSpace ℝ (Fin n) := fun s => x₀ + s • ξ with hℓdef
  have hℓ0 : ℓ 0 = x₀ := by simp [hℓdef]
  have hℓd : ∀ s : ℝ, HasDerivAt ℓ ξ s := fun s => by
    simpa [hℓdef] using ((hasDerivAt_id s).smul_const ξ).const_add x₀
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have htends : Filter.Tendsto ℓ (nhds 0) (nhds x₀) := by
    rw [← hℓ0]; exact hℓc.continuousAt
  set g : ℝ → ℝ := fun s => u (ℓ s) with hgdef
  have hg_max : IsLocalMax g 0 := by
    have h1 := htends.eventually hmax
    exact h1.mono fun s hs => by simpa [hgdef, hℓ0] using hs
  have hgc : ContinuousAt g 0 := by
    have := (hℓ0 ▸ hu.continuousAt : ContinuousAt u (ℓ 0)).comp hℓc.continuousAt
    exact this
  have hev : ∀ᶠ y in nhds x₀, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hderiv_g : deriv g =ᶠ[nhds (0 : ℝ)] fun s => fderiv ℝ u (ℓ s) ξ := by
    filter_upwards [htends.eventually hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hℓd s)).deriv
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x₀ := hu.fderiv_right (by norm_num)
  have hF : HasDerivAt (fun s => fderiv ℝ u (ℓ s)) (fderiv ℝ (fderiv ℝ u) x₀ ξ) 0 := by
    have h2 := (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hℓ0] at h2
    have h3 := h2.comp_hasDerivAt 0 (hℓd 0)
    exact hℓ0 ▸ h3
  have hFξ : HasDerivAt (fun s => fderiv ℝ u (ℓ s) ξ)
      (fderiv ℝ (fderiv ℝ u) x₀ ξ ξ) 0 := by
    simpa using hF.clm_apply (hasDerivAt_const (0 : ℝ) ξ)
  have hkey : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ u) x₀ ξ ξ := by
    rw [hderiv_g.deriv_eq, hFξ.deriv]
  have hle := deriv_deriv_nonpos_of_isLocalMax hg_max hgc
  rw [iteratedFDeriv_two_apply]
  simpa [hkey] using hle

/-! ### The elliptic operator in non-divergence form -/

/-- The second-order elliptic operator in non-divergence form:
`Lu = −Σᵢⱼ aᵢⱼ(x) ∂ᵢⱼu + Σᵢ bᵢ(x) ∂ᵢu + c(x) u`. -/
noncomputable def ellipticOp_ref (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i, ∑ j, A x i j * hessianEntry u x i j)
    + (∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1))
    + c x * u x

/-- Uniform ellipticity of the coefficient matrix `A` on `U` with ellipticity
constant `θ`: `θ |ξ|² ≤ ξᵀ A(x) ξ` for all `x ∈ U`. -/
def IsUniformlyElliptic_ref (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * (∑ i, ξ i ^ 2) ≤ ξ ⬝ᵥ (A x).mulVec ξ

/-- A symmetric uniformly elliptic coefficient matrix is positive semidefinite. -/
lemma IsUniformlyElliptic_ref.posSemidef {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic_ref A U θ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hsymm : (A x).IsSymm) :
    (A x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun ξ => ?_⟩
  have h1 := hA.2 x hx ξ
  have h2 : (0 : ℝ) ≤ θ * ∑ i, ξ i ^ 2 :=
    mul_nonneg hA.1.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  simpa using h2.trans h1

/-- The quadratic form of the Hessian matrix agrees with the second Fréchet
derivative evaluated along the corresponding direction. -/
lemma dotProduct_hessianEntry_mulVec (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    ξ ⬝ᵥ (Matrix.of fun i j => hessianEntry u x i j).mulVec ξ
      = fderiv ℝ (fderiv ℝ u) x (∑ i, ξ i • EuclideanSpace.single i 1)
          (∑ j, ξ j • EuclideanSpace.single j 1) := by
  simp only [hessianEntry, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Interior maximum forces `Lu ≥ 0`** (for `c ≡ 0`): at an interior local
maximum of a `C²` function, the first-order term vanishes and the second-order
term is nonpositive, so `Lu(x₀) = −Σᵢⱼ aᵢⱼ ∂ᵢⱼu ≥ 0`. -/
lemma ellipticOp_nonneg_at_interior_max
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (hA : IsUniformlyElliptic_ref A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀) :
    0 ≤ ellipticOp_ref A b (fun _ => 0) u x₀ := by
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => hessianEntry u x₀ i j with hHdef
  have hsnd : IsSymmSndFDerivAt ℝ u x₀ := hu.isSymmSndFDerivAt (by simp)
  have hHsymm : H.IsSymm := Matrix.ext fun i j => by
    simp only [hHdef, Matrix.transpose_apply, Matrix.of_apply, hessianEntry,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsnd.eq _ _
  have hH : ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ H.mulVec ξ ≤ 0 := by
    intro ξ
    rw [hHdef, dotProduct_hessianEntry_mulVec]
    have h2 := hessian_nsd_at_interior_max hu hmax (∑ i, ξ i • EuclideanSpace.single i 1)
    rw [iteratedFDeriv_two_apply] at h2
    simpa using h2
  have htrace : ∑ i, ∑ j, A x₀ i j * H i j ≤ 0 :=
    sum_mul_nonpos_of_posSemidef (hA.posSemidef hx₀ (hAsymm x₀ hx₀)) hH hHsymm
  have hf0 : fderiv ℝ u x₀ = 0 := hmax.fderiv_eq_zero
  simp only [ellipticOp_ref, hf0, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_mul, le_neg_iff_add_nonpos_left]
  simpa [hHdef] using htrace

/-! ### The exponential weight `x ↦ exp (λ x₁)` -/

/-! ### The weak maximum principle -/

/-- **Strict case of the weak maximum principle**: a strict subsolution
(`Lv < 0` on `U`, with `c ≡ 0`) attains its maximum over `closure U` at a
boundary point. -/
lemma exists_frontier_isMaxOn_of_ellipticOp_neg
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ : ℝ}
    (hA : IsUniformlyElliptic_ref A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v (closure U))
    (hv_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hstrict : ∀ x ∈ U, ellipticOp_ref A b (fun _ => 0) v x < 0) :
    ∃ x ∈ frontier U, IsMaxOn v (closure U) x := by
  have hcomp : IsCompact (closure U) := hUbdd.isCompact_closure
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := hcomp.exists_isMaxOn hUne.closure hv_cont
  by_cases hx₀U : x₀ ∈ U
  · exfalso
    have hloc : IsLocalMax v x₀ :=
      hx₀max.isLocalMax (Filter.mem_of_superset (hUopen.mem_nhds hx₀U) subset_closure)
    exact absurd (ellipticOp_nonneg_at_interior_max hA hAsymm hx₀U (hv_smooth x₀ hx₀U) hloc)
      (not_le.mpr (hstrict x₀ hx₀U))
  · exact ⟨x₀, hUopen.frontier_eq ▸ ⟨hx₀mem, hx₀U⟩, hx₀max⟩

end Elliptic

end Library

end GraduateBatchB125

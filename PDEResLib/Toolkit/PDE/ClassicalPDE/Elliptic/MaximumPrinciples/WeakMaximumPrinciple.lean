import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Weak
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hHsymm.apply]; ring
  rw [key]
  exact Finset.sum_nonpos fun k _ ↦ hH (v k)

/-- **First-order condition**: at an interior local maximum the (full) Fréchet
derivative vanishes. -/
lemma fderiv_eq_zero_at_interior_max {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hmax : IsLocalMax u x₀) :
    fderiv ℝ u x₀ = 0 :=
  hmax.fderiv_eq_zero

/-! ### The elliptic operator in non-divergence form -/

/-- The second-order elliptic operator in non-divergence form:
`Lu = −Σᵢⱼ aᵢⱼ(x) ∂ᵢⱼu + Σᵢ bᵢ(x) ∂ᵢu + c(x) u`. -/
noncomputable def ellipticOp (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i, ∑ j, A x i j * hessianEntry u x i j)
    + (∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1))
    + c x * u x

/-- Uniform ellipticity of the coefficient matrix `A` on `U` with ellipticity
constant `θ`: `θ |ξ|² ≤ ξᵀ A(x) ξ` for all `x ∈ U`. -/
def IsUniformlyElliptic (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * (∑ i, ξ i ^ 2) ≤ ξ ⬝ᵥ (A x).mulVec ξ

/-- A symmetric uniformly elliptic coefficient matrix is positive semidefinite. -/
lemma IsUniformlyElliptic.posSemidef {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic A U θ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hsymm : (A x).IsSymm) :
    (A x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun ξ ↦ ?_⟩
  have h1 := hA.2 x hx ξ
  have h2 : (0 : ℝ) ≤ θ * ∑ i, ξ i ^ 2 :=
    mul_nonneg hA.1.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  simpa using h2.trans h1

/-- Uniform ellipticity forces the diagonal entries to be at least `θ`. -/
lemma IsUniformlyElliptic.le_diag {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} (hA : IsUniformlyElliptic A U θ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i : Fin n) : θ ≤ A x i i := by
  have h := hA.2 x hx (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, sq, ite_mul, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq'] using h

/-- The quadratic form of the Hessian matrix agrees with the second Fréchet
derivative evaluated along the corresponding direction. -/
lemma dotProduct_hessianEntry_mulVec (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    ξ ⬝ᵥ (Matrix.of fun i j ↦ hessianEntry u x i j).mulVec ξ
      = fderiv ℝ (fderiv ℝ u) x (∑ i, ξ i • EuclideanSpace.single i 1)
          (∑ j, ξ j • EuclideanSpace.single j 1) := by
  simp only [hessianEntry, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Interior maximum forces `Lu ≥ 0`** (for `c ≡ 0`): at an interior local
maximum of a `C²` function, the first-order term vanishes and the second-order
term is nonpositive, so `Lu(x₀) = −Σᵢⱼ aᵢⱼ ∂ᵢⱼu ≥ 0`. -/
lemma ellipticOp_nonneg_at_interior_max
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) (hu : ContDiffAt ℝ 2 u x₀) (hmax : IsLocalMax u x₀) :
    0 ≤ ellipticOp A b (fun _ ↦ 0) u x₀ := by
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ hessianEntry u x₀ i j with hHdef
  have hsnd : IsSymmSndFDerivAt ℝ u x₀ := hu.isSymmSndFDerivAt (by simp)
  have hHsymm : H.IsSymm := Matrix.ext fun i j ↦ by
    simp only [hHdef, Matrix.transpose_apply, Matrix.of_apply, hessianEntry,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hsnd.eq _ _
  have hH : ∀ ξ : Fin n → ℝ, ξ ⬝ᵥ H.mulVec ξ ≤ 0 := by
    intro ξ
    rw [hHdef, dotProduct_hessianEntry_mulVec]
    have h2 := PDEResLib.Laplace.iteratedFDeriv_two_nonpos_of_isLocalMax hu hmax
      (∑ i, ξ i • EuclideanSpace.single i 1)
    rw [iteratedFDeriv_two_apply] at h2
    simpa using h2
  have htrace : ∑ i, ∑ j, A x₀ i j * H i j ≤ 0 :=
    sum_mul_nonpos_of_posSemidef (hA.posSemidef hx₀ (hAsymm x₀ hx₀)) hH hHsymm
  have hf0 : fderiv ℝ u x₀ = 0 := hmax.fderiv_eq_zero
  simp only [ellipticOp, hf0, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, zero_mul, le_neg_iff_add_nonpos_left]
  simpa [hHdef] using htrace

/-! ### The exponential weight `x ↦ exp (λ x₁)` -/

/-- The exponential weight `x ↦ exp (λ ⟨x, e_{i₀}⟩)` used in the perturbation
step of the weak maximum principle. -/
noncomputable def expWeight (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (lam * x i0)

/-- The exponential weight is positive. -/
lemma expWeight_pos (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    0 < expWeight lam i0 x := Real.exp_pos _

/-- The exponential weight is smooth. -/
lemma contDiff_expWeight (lam : ℝ) (i0 : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (expWeight lam i0 (n := n)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff)

/-- The derivative of the exponential weight. -/
lemma expWeight_hasFDerivAt (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (expWeight lam i0)
      ((lam * expWeight lam i0 x) • (EuclideanSpace.proj (𝕜 := ℝ) i0)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ lam * y i0)
      (lam • (EuclideanSpace.proj (𝕜 := ℝ) i0)) x := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i0).hasFDerivAt (x := x)).const_mul lam
  have h2 := (Real.hasDerivAt_exp (lam * x i0)).comp_hasFDerivAt x h1
  exact h2.congr_fderiv (by rw [smul_smul, mul_comm]; rfl)

/-- Formula for the derivative of the exponential weight. -/
lemma fderiv_expWeight (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (expWeight lam i0) x
      = (lam * expWeight lam i0 x) • (EuclideanSpace.proj (𝕜 := ℝ) i0) :=
  (expWeight_hasFDerivAt lam i0 x).fderiv

/-- The partial derivatives of the exponential weight. -/
lemma fderiv_expWeight_single (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (expWeight lam i0) x (EuclideanSpace.single i 1)
      = lam * expWeight lam i0 x * (if i0 = i then 1 else 0) := by
  rw [fderiv_expWeight]
  simp [PiLp.single_apply]

/-- The second partial derivatives of the exponential weight. -/
lemma hessianEntry_expWeight (lam : ℝ) (i0 : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianEntry (expWeight lam i0) x i j
      = lam ^ 2 * expWeight lam i0 x
          * (if i0 = i then 1 else 0) * (if i0 = j then 1 else 0) := by
  have hf : fderiv ℝ (expWeight lam i0)
      = fun y ↦ (lam * expWeight lam i0 y) • (EuclideanSpace.proj (𝕜 := ℝ) i0) :=
    funext fun y ↦ fderiv_expWeight lam i0 y
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ lam * expWeight lam i0 y)
      ((lam * (lam * expWeight lam i0 x)) • (EuclideanSpace.proj (𝕜 := ℝ) i0)) x := by
    simpa [smul_smul] using (expWeight_hasFDerivAt lam i0 x).const_mul lam
  have h2 := hs.smul_const (EuclideanSpace.proj (𝕜 := ℝ) i0)
  rw [hessianEntry, iteratedFDeriv_two_apply, hf, h2.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, PiLp.single_apply]
  linarith

/-- The operator `L` is affine under perturbation by `ε · w`. -/
lemma ellipticOp_add_mul {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (ε : ℝ) :
    ellipticOp A b c (fun y ↦ u y + ε * w y) x
      = ellipticOp A b c u x + ε * ellipticOp A b c w x := by
  have hfun : (fun y ↦ u y + ε * w y) = u + ε • w := by
    funext y; simp [smul_eq_mul]
  have hess : ∀ i j : Fin n, hessianEntry (fun y ↦ u y + ε * w y) x i j
      = hessianEntry u x i j + ε * hessianEntry w x i j := by
    intro i j
    rw [hessianEntry, hfun,
      iteratedFDeriv_add_apply (g := ε • w) hu (hw.const_smul ε),
      iteratedFDeriv_const_smul_apply hw]
    simp [hessianEntry]
  have hd : ∀ i : Fin n, fderiv ℝ (fun y ↦ u y + ε * w y) x (EuclideanSpace.single i 1)
      = fderiv ℝ u x (EuclideanSpace.single i 1)
        + ε * fderiv ℝ w x (EuclideanSpace.single i 1) := by
    intro i
    rw [fderiv_fun_add (hu.differentiableAt two_ne_zero)
      ((hw.differentiableAt two_ne_zero).const_mul ε),
      fderiv_const_mul (hw.differentiableAt two_ne_zero) ε]
    simp
  have htr : ∑ i, ∑ j, A x i j * (hessianEntry u x i j + ε * hessianEntry w x i j)
      = (∑ i, ∑ j, A x i j * hessianEntry u x i j)
        + ε * ∑ i, ∑ j, A x i j * hessianEntry w x i j := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hbt : ∑ i, b x i * (fderiv ℝ u x (EuclideanSpace.single i 1)
        + ε * fderiv ℝ w x (EuclideanSpace.single i 1))
      = (∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1))
        + ε * ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [ellipticOp]
  simp only [hess, hd, htr, hbt]
  ring

/-- **The exponential weight is a strict subsolution**: for `λ` large enough
(`θλ > M`), `L(e^{λ x_{i₀}}) < 0`. -/
lemma ellipticOp_expWeight_neg {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ M : ℝ}
    (hA : IsUniformlyElliptic A U θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hb : ∀ i, |b x i| ≤ M) (i0 : Fin n) {lam : ℝ} (hlam : 0 < lam)
    (hθlam : M < θ * lam) :
    ellipticOp A b (fun _ ↦ 0) (expWeight lam i0) x < 0 := by
  classical
  have htrace : ∑ i, ∑ j, A x i j * hessianEntry (expWeight lam i0) x i j
      = A x i0 i0 * (lam ^ 2 * expWeight lam i0 x) := by
    simp only [hessianEntry_expWeight, mul_ite, mul_zero, mul_one]
    simp [Finset.sum_ite_eq, mul_comm]
  have hbterm : ∑ i, b x i * fderiv ℝ (expWeight lam i0) x (EuclideanSpace.single i 1)
      = b x i0 * (lam * expWeight lam i0 x) := by
    simp only [fderiv_expWeight_single, mul_ite, mul_zero, mul_one]
    simp [Finset.sum_ite_eq, mul_left_comm]
  have hE : 0 < expWeight lam i0 x := expWeight_pos lam i0 x
  have hA00 : θ ≤ A x i0 i0 := hA.le_diag hx i0
  have hb0 : b x i0 ≤ M := (abs_le.mp (hb i0)).2
  have h1 : θ * (lam ^ 2 * expWeight lam i0 x) ≤ A x i0 i0 * (lam ^ 2 * expWeight lam i0 x) :=
    mul_le_mul_of_nonneg_right hA00 (by positivity)
  have h2 : b x i0 * (lam * expWeight lam i0 x) ≤ M * (lam * expWeight lam i0 x) :=
    mul_le_mul_of_nonneg_right hb0 (by positivity)
  have h3 : (M - θ * lam) * (lam * expWeight lam i0 x) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (mul_pos hlam hE)
  simp only [ellipticOp, htrace, hbterm, zero_mul, add_zero]
  nlinarith [h1, h2, h3]

/-! ### The weak maximum principle -/

/-- **Strict case of the weak maximum principle**: a strict subsolution
(`Lv < 0` on `U`, with `c ≡ 0`) attains its maximum over `closure U` at a
boundary point. -/
lemma exists_frontier_isMaxOn_of_ellipticOp_neg
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_cont : ContinuousOn v (closure U))
    (hv_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hstrict : ∀ x ∈ U, ellipticOp A b (fun _ ↦ 0) v x < 0) :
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

/-- **Weak maximum principle above a level**: if `L₀u = −Σ aᵢⱼ ∂ᵢⱼu + Σ bᵢ ∂ᵢu ≤ 0` at all points
of the bounded open set `U` where `u > m`, and `u ≤ m` on `frontier U`, then `u ≤ m` on `closure U`.
The proof compares `u` with the strict subsolutions `u + ε e^{λ x₁}`. -/
theorem le_of_ellipticOp_nonpos_of_lt (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M m : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, m < u x → ellipticOp A b (fun _ ↦ 0) u x ≤ 0)
    (hbd : ∀ x ∈ frontier U, u x ≤ m) : ∀ y ∈ closure U, u y ≤ m := by
  intro y hy
  have hθ : 0 < θ := hA.1
  set lam : ℝ := (|M| + 1) / θ
  have hθlam : M < θ * lam := by
    rw [mul_div_cancel₀ _ hθ.ne']
    linarith [le_abs_self M]
  set w : EuclideanSpace ℝ (Fin n) → ℝ := expWeight lam ⟨0, hn⟩
  have hw : ContDiff ℝ 2 w := contDiff_expWeight lam _
  obtain ⟨z, -, hz⟩ := hUbdd.isCompact_closure.exists_isMaxOn ⟨y, hy⟩ hw.continuous.continuousOn
  have hwz : 0 < w z := expWeight_pos lam _ z
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : 0 < δ / w z := by positivity
  obtain ⟨x₀, hx₀, hmax⟩ := hUbdd.isCompact_closure.exists_isMaxOn ⟨y, hy⟩
    (hu_cont.add (hw.continuous.continuousOn.const_mul (δ / w z)))
  have hux₀ : u x₀ ≤ m := by
    by_contra! hm
    have hx₀U : x₀ ∈ U := by
      by_contra h
      exact hm.not_ge (hbd x₀ (hUopen.frontier_eq ▸ ⟨hx₀, h⟩))
    have h := ellipticOp_nonneg_at_interior_max (b := b) hA hAsymm hx₀U
      ((hu_smooth x₀ hx₀U).add (contDiffAt_const.mul hw.contDiffAt))
      (hmax.isLocalMax (Filter.mem_of_superset (hUopen.mem_nhds hx₀U) subset_closure))
    rw [ellipticOp_add_mul (hu_smooth x₀ hx₀U) hw.contDiffAt] at h
    linarith [hsub x₀ hx₀U hm, mul_neg_of_pos_of_neg hε
      (ellipticOp_expWeight_neg hA hx₀U (hb x₀ hx₀U) ⟨0, hn⟩ (by positivity) hθlam)]
  have h1 : u y + δ / w z * w y ≤ u x₀ + δ / w z * w x₀ := hmax hy
  have h2 : δ / w z * w x₀ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hwz]
    exact mul_le_mul_of_nonneg_left (hz hx₀) hδ.le
  have h3 : 0 < δ / w z * w y := mul_pos hε (expWeight_pos lam _ y)
  linarith

/-- A continuous function on the closure of a nonempty bounded open subset of `ℝⁿ`, `n ≥ 1`, attains
its maximum over the boundary. -/
private theorem exists_isMaxOn_frontier (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure U)) :
    ∃ x ∈ frontier U, IsMaxOn u (frontier U) x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩
  have hU : U ≠ univ := by
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hUbdd
  exact (hUbdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_isMaxOn (nonempty_frontier_iff.2 ⟨hUne, hU⟩)
    (hu.mono frontier_subset_closure)

/-- **The weak maximum principle** (`c ≡ 0`, Evans §6.4.1 Theorem 1): a
subsolution `Lu ≤ 0` of a uniformly elliptic operator with bounded drift on a
bounded open nonempty set attains its maximum over `closure U` on the boundary
`frontier U`. -/
theorem weak_max_principle_c_zero (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ} {θ M : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b (fun _ ↦ 0) u x ≤ 0) :
    ∃ x ∈ frontier U, ∀ y ∈ closure U, u y ≤ u x := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_frontier hn hUbdd hUne hu_cont
  exact ⟨x, hx, le_of_ellipticOp_nonpos_of_lt hn hUopen hUbdd hA hAsymm hb hu_cont hu_smooth
    (fun z hz _ ↦ hsub z hz) hmax⟩

/-- **The weak maximum principle for `c ≥ 0`** (Evans §6.4.1 Theorem 2): if
`c ≥ 0` on `U` and `Lu ≤ 0`, then the maximum of `u` over `closure U` is
bounded by the positive part of the boundary maximum:
`u y ≤ max (u x) 0` for a boundary maximizer `x` of `u`. -/
theorem weak_max_principle_c_nonneg (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {θ M : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hsub : ∀ x ∈ U, ellipticOp A b c u x ≤ 0) :
    ∃ x ∈ frontier U, ∀ y ∈ closure U, u y ≤ max (u x) 0 := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_frontier hn hUbdd hUne hu_cont
  refine ⟨x, hx, le_of_ellipticOp_nonpos_of_lt hn hUopen hUbdd hA hAsymm hb hu_cont hu_smooth
    (fun z hz hm ↦ ?_) fun z hz ↦ (hmax hz).trans (le_max_left _ _)⟩
  have h : ellipticOp A b c u z = ellipticOp A b (fun _ ↦ 0) u z + c z * u z := by
    simp [ellipticOp]
  linarith [hsub z hz, mul_nonneg (hc z hz) ((le_max_right _ _).trans hm.le)]

/-- **Uniqueness for the Dirichlet problem** (`c ≥ 0`): two solutions of
`Lu = f` on `U` that are continuous on `closure U` and agree on the boundary
`frontier U` coincide on all of `closure U`. -/
theorem dirichlet_uniqueness (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUne : U.Nonempty)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {θ M : ℝ}
    (hA : IsUniformlyElliptic A U θ) (hAsymm : ∀ x ∈ U, (A x).IsSymm)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ M) (hc : ∀ x ∈ U, 0 ≤ c x)
    {u₁ u₂ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1_cont : ContinuousOn u₁ (closure U)) (h1_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u₁ x)
    (h1_sol : ∀ x ∈ U, ellipticOp A b c u₁ x = f x)
    (h2_cont : ContinuousOn u₂ (closure U)) (h2_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 u₂ x)
    (h2_sol : ∀ x ∈ U, ellipticOp A b c u₂ x = f x)
    (hbdry : ∀ x ∈ frontier U, u₁ x = u₂ x) :
    ∀ y ∈ closure U, u₁ y = u₂ y := by
  have key {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : ContinuousOn v₁ (closure U))
      (h₁' : ∀ x ∈ U, ContDiffAt ℝ 2 v₁ x ∧ ellipticOp A b c v₁ x = f x)
      (h₂ : ContinuousOn v₂ (closure U))
      (h₂' : ∀ x ∈ U, ContDiffAt ℝ 2 v₂ x ∧ ellipticOp A b c v₂ x = f x)
      (hv : ∀ x ∈ frontier U, v₁ x = v₂ x) : ∀ y ∈ closure U, v₁ y ≤ v₂ y := by
    intro y hy
    obtain ⟨z, hz, hmax⟩ := weak_max_principle_c_nonneg (u := fun z ↦ v₁ z + (-1) * v₂ z)
      hn hUopen hUbdd hUne hA hAsymm hb hc (h₁.add (continuousOn_const.mul h₂))
      (fun x hx ↦ (h₁' x hx).1.add (contDiffAt_const.mul (h₂' x hx).1)) fun x hx ↦ by
        rw [ellipticOp_add_mul (h₁' x hx).1 (h₂' x hx).1, (h₁' x hx).2, (h₂' x hx).2]
        linarith
    have h := hmax y hy
    simp only [hv z hz, neg_one_mul, add_neg_cancel, max_self] at h
    linarith
  exact fun y hy ↦ le_antisymm
    (key h1_cont (fun x hx ↦ ⟨h1_smooth x hx, h1_sol x hx⟩) h2_cont
      (fun x hx ↦ ⟨h2_smooth x hx, h2_sol x hx⟩) hbdry y hy)
    (key h2_cont (fun x hx ↦ ⟨h2_smooth x hx, h2_sol x hx⟩) h1_cont
      (fun x hx ↦ ⟨h1_smooth x hx, h1_sol x hx⟩) (fun x hx ↦ (hbdry x hx).symm) y hy)

end Elliptic

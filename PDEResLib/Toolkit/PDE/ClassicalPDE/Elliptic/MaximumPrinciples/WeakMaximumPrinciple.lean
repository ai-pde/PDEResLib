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

/-- At a local maximum of a real function on `ℝ` (continuous at the point), the second
derivative `deriv (deriv g)` is nonpositive. -/
lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra h
  push Not at h
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos h hg.deriv_eq_zero hc
  have heq : g =ᶠ[nhds (0 : ℝ)] fun _ ↦ g 0 :=
    hg.mp (hmin.mono fun s h1 h2 ↦ le_antisymm h2 h1)
  have hz : deriv (deriv g) 0 = 0 := by
    have h1 : deriv g =ᶠ[nhds (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      simpa using heq.deriv
    simpa using h1.deriv_eq
  linarith

/-- **First-order condition**: at an interior local maximum the (full) Fréchet
derivative vanishes. -/
lemma fderiv_eq_zero_at_interior_max {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hmax : IsLocalMax u x₀) :
    fderiv ℝ u x₀ = 0 :=
  hmax.fderiv_eq_zero

/-- **Second-order condition**: at an interior local maximum of a `C²` function,
the second derivative along any direction `ξ` is nonpositive
(the Hessian is negative semidefinite). -/
lemma hessian_nsd_at_interior_max {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsLocalMax u x₀) (ξ : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 u x₀ ![ξ, ξ] ≤ 0 := by
  set ℓ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ + s • ξ with hℓdef
  have hℓ0 : ℓ 0 = x₀ := by simp [hℓdef]
  have hℓd : ∀ s : ℝ, HasDerivAt ℓ ξ s := fun s ↦ by
    simpa [hℓdef] using ((hasDerivAt_id s).smul_const ξ).const_add x₀
  have hℓc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have htends : Filter.Tendsto ℓ (nhds 0) (nhds x₀) := by
    rw [← hℓ0]; exact hℓc.continuousAt
  set g : ℝ → ℝ := fun s ↦ u (ℓ s) with hgdef
  have hg_max : IsLocalMax g 0 := by
    have h1 := htends.eventually hmax
    exact h1.mono fun s hs ↦ by simpa [hgdef, hℓ0] using hs
  have hgc : ContinuousAt g 0 := by
    have := (hℓ0 ▸ hu.continuousAt : ContinuousAt u (ℓ 0)).comp hℓc.continuousAt
    exact this
  have hev : ∀ᶠ y in nhds x₀, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hderiv_g : deriv g =ᶠ[nhds (0 : ℝ)] fun s ↦ fderiv ℝ u (ℓ s) ξ := by
    filter_upwards [htends.eventually hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hℓd s)).deriv
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) x₀ := hu.fderiv_right (by norm_num)
  have hF : HasDerivAt (fun s ↦ fderiv ℝ u (ℓ s)) (fderiv ℝ (fderiv ℝ u) x₀ ξ) 0 := by
    have h2 := (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hℓ0] at h2
    have h3 := h2.comp_hasDerivAt 0 (hℓd 0)
    exact hℓ0 ▸ h3
  have hFξ : HasDerivAt (fun s ↦ fderiv ℝ u (ℓ s) ξ)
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
    have h2 := hessian_nsd_at_interior_max hu hmax (∑ i, ξ i • EuclideanSpace.single i 1)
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
  by_cases hi : i0 = i <;> by_cases hj : i0 = j <;>
    simp [hi, hj, sq, mul_assoc]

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
  classical
  have hθ : 0 < θ := hA.1
  set i0 : Fin n := ⟨0, hn⟩
  set lam : ℝ := (|M| + 1) / θ with hlamdef
  have hlam : 0 < lam := by positivity
  have hθlam : M < θ * lam := by
    rw [hlamdef, mul_div_cancel₀ _ hθ.ne']
    have := le_abs_self M
    linarith
  set w : EuclideanSpace ℝ (Fin n) → ℝ := expWeight lam i0 with hwdef
  have hw_smooth : ∀ x, ContDiffAt ℝ 2 w x := fun x ↦ (contDiff_expWeight lam i0).contDiffAt
  have hw_cont : Continuous w := (contDiff_expWeight (m := 2) lam i0).continuous
  have hw_pos : ∀ x, 0 < w x := expWeight_pos lam i0
  have hLw : ∀ x ∈ U, ellipticOp A b (fun _ ↦ 0) w x < 0 := fun x hx ↦
    ellipticOp_expWeight_neg hA hx (hb x hx) i0 hlam hθlam
  -- the strict subsolutions `u + ε w`
  have hstrict : ∀ ε : ℝ, 0 < ε → ∃ x ∈ frontier U,
      IsMaxOn (fun y ↦ u y + ε * w y) (closure U) x := by
    intro ε hε
    refine exists_frontier_isMaxOn_of_ellipticOp_neg (b := b) hUopen hUbdd hUne hA hAsymm
      (hu_cont.add ((hw_cont.continuousOn).const_smul ε)) (fun x hx ↦
        (hu_smooth x hx).add ((hw_smooth x).const_smul ε)) (fun x hx ↦ ?_)
    rw [ellipticOp_add_mul (hu_smooth x hx) (hw_smooth x) ε]
    have h1 := hsub x hx
    have h2 := hLw x hx
    nlinarith
  -- frontier data
  have hcomp : IsCompact (closure U) := hUbdd.isCompact_closure
  have hfr_comp : IsCompact (frontier U) :=
    hcomp.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := U))
  have hfr_ne : (frontier U).Nonempty := by
    obtain ⟨x, hx, -⟩ := hstrict 1 one_pos
    exact ⟨x, hx⟩
  obtain ⟨xs, hxs_mem, hxs_max⟩ :=
    hfr_comp.exists_isMaxOn hfr_ne (hu_cont.mono (frontier_subset_closure (s := U)))
  -- bound the exponential weight over the compact closure
  obtain ⟨z, -, hz_max⟩ := hcomp.exists_isMaxOn hUne.closure hw_cont.continuousOn
  set C : ℝ := w z with hCdef
  have hC_pos : 0 < C := hw_pos z
  have hC_bound : ∀ y ∈ closure U, w y ≤ C := fun y hy ↦ hz_max hy
  -- the ε-uniform estimate
  have hkey : ∀ y ∈ closure U, ∀ ε : ℝ, 0 < ε → u y ≤ u xs + ε * C := by
    intro y hy ε hε
    obtain ⟨xε, hxε_mem, hxε_max⟩ := hstrict ε hε
    have h1 : u y ≤ u y + ε * w y := by nlinarith [hw_pos y]
    have h2 : u y + ε * w y ≤ u xε + ε * w xε := hxε_max hy
    have h3 : u xε ≤ u xs := hxs_max hxε_mem
    have h4 : w xε ≤ C := hC_bound xε (frontier_subset_closure (s := U) hxε_mem)
    nlinarith
  refine ⟨xs, hxs_mem, fun y hy ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  set ε : ℝ := (u y - u xs) / (2 * C) with hεdef
  have hε : 0 < ε := by positivity
  have hεC : ε * C = (u y - u xs) / 2 := by
    rw [hεdef]; field_simp
  have := hkey y hy ε hε
  rw [hεC] at this
  linarith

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
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩
  have hcomp : IsCompact (closure U) := hUbdd.isCompact_closure
  have hfr_comp : IsCompact (frontier U) :=
    hcomp.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := U))
  have hfr_ne : (frontier U).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hclopen : IsClopen U := isClopen_iff_frontier_eq_empty.mpr h
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hUne.ne_empty rfl
    · exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hUbdd
  obtain ⟨xs, hxs_mem, hxs_max⟩ :=
    hfr_comp.exists_isMaxOn hfr_ne (hu_cont.mono (frontier_subset_closure (s := U)))
  refine ⟨xs, hxs_mem, ?_⟩
  -- the positivity set `V`
  set V : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | 0 < u x} with hVdef
  have hVsub : V ⊆ U := fun x hx ↦ hx.1
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt u x := (hu_smooth x hx.1).continuousAt
    have h1 : ∀ᶠ y in nhds x, 0 < u y := hcont.eventually (eventually_gt_nhds hx.2)
    filter_upwards [hUopen.mem_nhds hx.1, h1] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  -- points of `U` outside `V` satisfy `u ≤ 0`; boundary points are dominated by `xs`
  have hUV : ∀ y ∈ U, y ∉ V → u y ≤ 0 := fun y hyU hyV ↦
    le_of_not_gt fun h ↦ hyV ⟨hyU, h⟩
  have hclosureU : ∀ y ∈ closure U, y ∈ U ∨ y ∈ frontier U := by
    intro y hy
    rcases (closure_eq_self_union_frontier U ▸ hy : y ∈ U ∪ frontier U) with h | h
    · exact Or.inl h
    · exact Or.inr h
  by_cases hVne : V.Nonempty
  · -- apply the `c ≡ 0` principle on `V`
    have hAV : IsUniformlyElliptic A V θ := ⟨hA.1, fun x hx ↦ hA.2 x (hVsub hx)⟩
    have hAsymmV : ∀ x ∈ V, (A x).IsSymm := fun x hx ↦ hAsymm x (hVsub hx)
    have hbV : ∀ x ∈ V, ∀ i, |b x i| ≤ M := fun x hx ↦ hb x (hVsub hx)
    have hu_contV : ContinuousOn u (closure V) := hu_cont.mono (closure_mono hVsub)
    have hu_smoothV : ∀ x ∈ V, ContDiffAt ℝ 2 u x := fun x hx ↦ hu_smooth x (hVsub hx)
    have hsubV : ∀ x ∈ V, ellipticOp A b (fun _ ↦ 0) u x ≤ 0 := by
      intro x hx
      have h1 := hsub x (hVsub hx)
      have h2 : 0 ≤ c x * u x := mul_nonneg (hc x (hVsub hx)) hx.2.le
      have h3 : ellipticOp A b c u x
          = ellipticOp A b (fun _ ↦ 0) u x + c x * u x := by
        simp [ellipticOp]
      linarith [h3 ▸ h1]
    obtain ⟨xv, hxv_mem, hxv_max⟩ := weak_max_principle_c_zero hn hVopen
      (hUbdd.subset hVsub) hVne hAV hAsymmV hbV hu_contV hu_smoothV hsubV
    -- the boundary point of `V` has `u xv ≤ max (u xs) 0`
    have hxv_bound : u xv ≤ max (u xs) 0 := by
      by_cases hxvU : xv ∈ U
      · -- interior boundary point of `V`: `u xv = 0`
        have hxvV : xv ∉ V := fun h ↦
          (hVopen.frontier_eq ▸ hxv_mem : xv ∈ closure V \ V).2 h
        exact le_max_of_le_right (hUV xv hxvU hxvV)
      · -- genuine boundary point of `U`
        have hxvU' : xv ∈ frontier U := by
          have h1 : xv ∈ closure U :=
            closure_mono hVsub (frontier_subset_closure (s := V) hxv_mem)
          exact (hclosureU xv h1).resolve_left hxvU
        exact le_max_of_le_left (hxs_max hxvU')
    intro y hy
    by_cases hyV : y ∈ closure V
    · exact (hxv_max y hyV).trans hxv_bound
    · rcases hclosureU y hy with hyU | hyF
      · exact le_max_of_le_right (hUV y hyU fun h ↦ hyV (subset_closure h))
      · exact le_max_of_le_left (hxs_max hyF)
  · -- `V` empty: `u ≤ 0` throughout `U`
    rw [Set.not_nonempty_iff_eq_empty] at hVne
    intro y hy
    rcases hclosureU y hy with hyU | hyF
    · exact le_max_of_le_right (hUV y hyU (hVne ▸ Set.notMem_empty y))
    · exact le_max_of_le_left (hxs_max hyF)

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
  have key : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v₁ (closure U) → (∀ x ∈ U, ContDiffAt ℝ 2 v₁ x) →
      (∀ x ∈ U, ellipticOp A b c v₁ x = f x) →
      ContinuousOn v₂ (closure U) → (∀ x ∈ U, ContDiffAt ℝ 2 v₂ x) →
      (∀ x ∈ U, ellipticOp A b c v₂ x = f x) →
      (∀ x ∈ frontier U, v₁ x = v₂ x) →
      ∀ y ∈ closure U, v₁ y ≤ v₂ y := by
    intro v₁ v₂ hv1c hv1s hv1sol hv2c hv2s hv2sol hvb y hy
    set d : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ v₁ z + (-1) * v₂ z with hddef
    have hd_cont : ContinuousOn d (closure U) := hv1c.add ((continuousOn_const).mul hv2c)
    have hd_smooth : ∀ x ∈ U, ContDiffAt ℝ 2 d x := fun x hx ↦
      (hv1s x hx).add (contDiffAt_const.mul (hv2s x hx))
    have hd_sub : ∀ x ∈ U, ellipticOp A b c d x ≤ 0 := by
      intro x hx
      rw [hddef, ellipticOp_add_mul (hv1s x hx) (hv2s x hx) (-1), hv1sol x hx, hv2sol x hx]
      ring_nf
      exact le_refl _
    obtain ⟨xb, hxb_mem, hxb_max⟩ := weak_max_principle_c_nonneg hn hUopen hUbdd hUne hA
      hAsymm hb hc hd_cont hd_smooth hd_sub
    have hdxb : d xb = 0 := by simp [hddef, hvb xb hxb_mem]
    have := hxb_max y hy
    rw [hdxb, max_self] at this
    simpa [hddef] using this
  intro y hy
  exact le_antisymm
    (key u₁ u₂ h1_cont h1_smooth h1_sol h2_cont h2_smooth h2_sol hbdry y hy)
    (key u₂ u₁ h2_cont h2_smooth h2_sol h1_cont h1_smooth h1_sol
      (fun x hx ↦ (hbdry x hx).symm) y hy)

end Elliptic

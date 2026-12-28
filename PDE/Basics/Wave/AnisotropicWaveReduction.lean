import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Reduction of the Anisotropic Wave Equation `u_tt = Σ aᵢⱼ u_{xᵢxⱼ}` to the Wave Equation

For a positive definite `A`, the linear change of variables `x ↦ M x` with `M A Mᵀ = 1`
transforms `Σ aᵢⱼ ∂ᵢ∂ⱼ` into the Laplacian: with `u(x,t) = v(Mx, t)`,
`Σ aᵢⱼ ∂ᵢ∂ⱼ u (x) = (M A Mᵀ)-Laplacian of v at Mx = Δv(Mx)`.

* `anisoLaplacian A f x = Σᵢⱼ aᵢⱼ D²f(x)[eᵢ, eⱼ]`; `anisoLaplacian_one : anisoLaplacian 1 f = Δ f`.
* `anisoLaplacian_comp` — the change-of-variables formula.
* `exists_congr_eq_one_of_posDef` — `A` positive definite gives `M` invertible with `M A Mᵀ = 1`.
* `IsAnisotropicWaveSolution`, `IsWaveSolutionND` — classical solutions of the two Cauchy problems;
  `IsAnisotropicWaveSolution.comp` — `u(M⁻¹·, ·)` solves the standard wave equation.
* `FiniteSpeedND` — statement of finite propagation speed for the standard wave equation in `ℝⁿ`
  (compactly supported data give compactly supported time slices); with it,
  `IsAnisotropicWaveSolution.hasCompactSupport`: the anisotropic equation with compactly supported
  data has compactly supported solutions.
-/

open Matrix InnerProductSpace Laplacian Filter Topology Finset
open scoped MatrixOrder

namespace Wave

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The standard basis vector `eᵢ` of `ℝⁿ`. -/
noncomputable def stdVec (i : Fin n) : E := EuclideanSpace.single i 1

/-- The anisotropic operator `Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ f (x) = Σᵢⱼ aᵢⱼ D²f(x)[eᵢ, eⱼ]`. -/
noncomputable def anisoLaplacian (A : Matrix (Fin n) (Fin n) ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, A i j * iteratedFDeriv ℝ 2 f x ![stdVec i, stdVec j]

/-- For `A = 1` the operator is the Laplacian. -/
theorem anisoLaplacian_one (f : E → ℝ) (x : E) : anisoLaplacian 1 f x = Δ f x := by
  unfold anisoLaplacian stdVec
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp_rw [EuclideanSpace.basisFun_apply]
  congr 1; ext i
  simp [Matrix.one_apply, ite_mul, one_mul, zero_mul, mem_univ]

/-- The continuous linear map `x ↦ M x` on `ℝⁿ`. -/
noncomputable def matCLM (M : Matrix (Fin n) (Fin n) ℝ) : E →L[ℝ] E :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) M

theorem matCLM_stdVec (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    matCLM M (stdVec i) = ∑ k, M k i • stdVec k := by
  apply (WithLp.equiv 2 (Fin n → ℝ)).injective
  show (toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1)).ofLp =
    (∑ k, M k i • EuclideanSpace.single k 1).ofLp
  conv_lhs =>
    rw [show (toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1) : E) =
      (toEuclideanLin M) (EuclideanSpace.single i 1) from by
        rw [← coe_toEuclideanCLM_eq_toEuclideanLin]; rfl]
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [WithLp.ofLp_sum]; simp_rw [WithLp.ofLp_smul]
  funext j
  simp [mulVec, dotProduct, Pi.single_apply, smul_eq_mul, sum_ite_eq', mem_univ]

theorem matCLM_mul (M N : Matrix (Fin n) (Fin n) ℝ) (x : E) :
    matCLM M (matCLM N x) = matCLM (M * N) x := by
  have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) M N
  rw [show matCLM (M * N) = matCLM M * matCLM N from h]; rfl

theorem matCLM_one (x : E) : matCLM (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  have h := map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n))
  rw [show matCLM 1 = 1 from h]; rfl

/-! ### Bilinearity helpers for `ContinuousMultilinearMap` on `Fin 2` -/

private lemma vec2_eq_update0 {b : E} {x : E} :
    (![x, b] : Fin 2 → E) = Function.update (![0, b]) 0 x := by
  funext k; fin_cases k <;> simp [Function.update]

private lemma vec2_eq_update1 {a : E} {x : E} :
    (![a, x] : Fin 2 → E) = Function.update (![a, 0]) 1 x := by
  funext k; fin_cases k <;> simp [Function.update]

private lemma cmm_linear0 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (f : Fin n → E) (b : E) :
    T ![∑ k, f k, b] = ∑ k, T ![f k, b] := by
  have h := T.toMultilinearMap.map_update_sum univ 0 f (![0, b])
  rw [ContinuousMultilinearMap.coe_coe] at h
  rw [← vec2_eq_update0 (b := b) (x := ∑ k, f k)] at h
  rw [h]; congr 1; ext k; congr 1; exact (vec2_eq_update0).symm

private lemma cmm_smul0 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (c : ℝ) (a b : E) : T ![c • a, b] = c • T ![a, b] := by
  have h := T.map_update_smul (![0, b]) 0 c a
  rwa [← vec2_eq_update0, ← vec2_eq_update0] at h

private lemma cmm_linear1 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (a : E) (f : Fin n → E) :
    T ![a, ∑ k, f k] = ∑ k, T ![a, f k] := by
  have h := T.toMultilinearMap.map_update_sum univ 1 f (![a, 0])
  rw [ContinuousMultilinearMap.coe_coe] at h
  rw [← vec2_eq_update1 (a := a) (x := ∑ k, f k)] at h
  rw [h]; congr 1; ext k; congr 1; exact (vec2_eq_update1).symm

private lemma cmm_smul1 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (a : E) (c : ℝ) (b : E) : T ![a, c • b] = c • T ![a, b] := by
  have h := T.map_update_smul (![a, 0]) 1 c b
  rwa [← vec2_eq_update1, ← vec2_eq_update1] at h

/-! ### Sum reordering helpers -/

private lemma sum_comm_three {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid δ] (f : α → β → γ → δ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  simp_rw [show ∀ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, f a b c from fun a ↦ Finset.sum_comm]
  exact Finset.sum_comm

private lemma sum_comm_four {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid ε] (f : α → β → γ → δ → ε) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [sum_comm_three (fun a b c ↦ ∑ d, f a b c d)]
  congr 1; funext c; exact sum_comm_three (fun a b d ↦ f a b c d)

private lemma sum_rearrange (A M : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, A i j * (∑ k, ∑ l, M k i * M l j * T k l) =
    ∑ k, ∑ l, (M * A * Mᵀ) k l * T k l := by
  have hcoeff : ∀ k l, (M * A * Mᵀ) k l = ∑ i, ∑ j, M k i * A i j * M l j := by
    intro k l; simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_four]
  congr 1; funext k; congr 1; funext l; congr 1; funext i; congr 1; funext j; ring

set_option maxHeartbeats 3200000 in
/-- **Change of variables**: `Σ aᵢⱼ ∂ᵢ∂ⱼ (v ∘ M)(x) = Σ (M A Mᵀ)ₖₗ ∂ₖ∂ₗ v (Mx)`. -/
theorem anisoLaplacian_comp (A M : Matrix (Fin n) (Fin n) ℝ) {v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (x : E) : anisoLaplacian A (v ∘ matCLM M) x = anisoLaplacian (M * A * Mᵀ) v (matCLM M x) := by
  unfold anisoLaplacian
  have hCombined : ∀ (i j : Fin n),
      iteratedFDeriv ℝ 2 (v ∘ matCLM M) x ![stdVec i, stdVec j] =
      ∑ k, ∑ l, M k i * M l j *
        (iteratedFDeriv ℝ 2 v (matCLM M x)) ![stdVec k, stdVec l] := by
    intro i j
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (matCLM M) hv x le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have harg : (fun k ↦ matCLM M (![stdVec i, stdVec j] k)) =
      ![matCLM M (stdVec i), matCLM M (stdVec j)] := by
      funext k; fin_cases k <;> rfl
    rw [harg, matCLM_stdVec, matCLM_stdVec]
    let T := iteratedFDeriv ℝ 2 v (matCLM M x)
    rw [cmm_linear0 T (fun k ↦ M k i • stdVec k)]
    congr 1; ext k
    rw [cmm_smul0, cmm_linear1 T (stdVec k) (fun l ↦ M l j • stdVec l)]
    simp_rw [cmm_smul1, smul_eq_mul, mul_assoc]
    rw [Finset.mul_sum]
  simp_rw [hCombined]
  exact sum_rearrange A M (fun k l ↦ (iteratedFDeriv ℝ 2 v (matCLM M x)) ![stdVec k, stdVec l])

/-- A positive definite matrix is congruent to the identity: `M A Mᵀ = 1` for some invertible `M`
(`A = Bᵀ B`, `M = (Bᵀ)⁻¹`). -/
theorem exists_congr_eq_one_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M.det ∧ M * A * Mᵀ = 1 := by
  obtain ⟨B, hAB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hstar : star B = Bᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hstar] at hAB
  have hdetA := hA.det_pos
  rw [hAB, det_mul, det_transpose] at hdetA
  have hdetB : B.det ≠ 0 := by
    intro h; rw [h, mul_zero] at hdetA; exact lt_irrefl _ hdetA
  have hdetBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdetB
  have hdetBT : IsUnit Bᵀ.det := by rwa [det_transpose]
  refine ⟨(Bᵀ)⁻¹, isUnit_nonsing_inv_det Bᵀ hdetBT, ?_⟩
  rw [hAB, transpose_nonsing_inv, transpose_transpose]
  rw [mul_assoc (Bᵀ)⁻¹ (Bᵀ * B) B⁻¹, Matrix.mul_assoc Bᵀ B B⁻¹,
    mul_nonsing_inv B hdetBunit, mul_one, nonsing_inv_mul Bᵀ hdetBT]

/-- A compactly supported function composed with an invertible linear map is compactly
supported. -/
theorem hasCompactSupport_comp_matCLM {f : E → ℝ} (hf : HasCompactSupport f)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    HasCompactSupport (f ∘ matCLM M) := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap (matCLM M) (matCLM M⁻¹)
    (ContinuousLinearMap.ext fun x ↦ by simp [matCLM_mul, mul_nonsing_inv M hM, matCLM_one])
    (ContinuousLinearMap.ext fun x ↦ by simp [matCLM_mul, nonsing_inv_mul M hM, matCLM_one])
  exact hf.comp_homeomorph e.toHomeomorph

/-- Classical solution of the anisotropic wave equation `u_tt = Σ aᵢⱼ u_{xᵢxⱼ}` with data
`u(·,0) = φ`, `u_t(·,0) = ψ`. -/
structure IsAnisotropicWaveSolution (A : Matrix (Fin n) (Fin n) ℝ) (φ ψ : E → ℝ)
    (u : E → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry u)
  waveEq : ∀ x t, 0 < t → deriv (deriv (u x)) t = anisoLaplacian A (fun y ↦ u y t) x
  initPos : ∀ x, u x 0 = φ x
  initVel : ∀ x, deriv (u x) 0 = ψ x

/-- Classical solution of the standard wave equation `v_tt = Δv` in `ℝⁿ` with data `φ, ψ`. -/
structure IsWaveSolutionND (φ ψ : E → ℝ) (v : E → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry v)
  waveEq : ∀ x t, 0 < t → deriv (deriv (v x)) t = Δ (fun y ↦ v y t) x
  initPos : ∀ x, v x 0 = φ x
  initVel : ∀ x, deriv (v x) 0 = ψ x

private lemma mat_inv_congr {A M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hMA : M * A * Mᵀ = 1) : M⁻¹ * Mᵀ⁻¹ = A := by
  have hdetT : IsUnit Mᵀ.det := by rwa [det_transpose]
  have h1 : A * Mᵀ = M⁻¹ := by
    have : M * (A * Mᵀ) = 1 := by rw [← mul_assoc]; exact hMA
    calc A * Mᵀ = M⁻¹ * (M * (A * Mᵀ)) := by rw [nonsing_inv_mul_cancel_left M _ hM]
      _ = M⁻¹ := by rw [this, mul_one]
  calc M⁻¹ * Mᵀ⁻¹ = A * Mᵀ * Mᵀ⁻¹ := by rw [h1]
    _ = A := by rw [mul_nonsing_inv_cancel_right _ _ hdetT]

/-- **Reduction to the wave equation.** If `M A Mᵀ = 1` (`M` invertible) and `u` solves the
anisotropic equation, then `v(y,t) = u(M⁻¹ y, t)` solves `v_tt = Δv` with data `φ ∘ M⁻¹`,
`ψ ∘ M⁻¹`. -/
theorem IsAnisotropicWaveSolution.comp {A M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (hMA : M * A * Mᵀ = 1) {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsAnisotropicWaveSolution A φ ψ u) :
    IsWaveSolutionND (φ ∘ matCLM M⁻¹) (ψ ∘ matCLM M⁻¹) (fun y t ↦ u (matCLM M⁻¹ y) t) where
  contDiff := by
    have heq : Function.uncurry (fun y t ↦ u (matCLM M⁻¹ y) t) =
      (Function.uncurry u) ∘ (Prod.map (matCLM M⁻¹) id) := by
      ext ⟨y, t⟩; simp [Function.uncurry, Prod.map]
    rw [heq]
    exact hu.contDiff.comp ((matCLM M⁻¹).contDiff.prodMap contDiff_id)
  waveEq := by
    intro y t ht
    rw [hu.waveEq _ t ht, ← anisoLaplacian_one]
    have hfut : ContDiff ℝ 2 (fun z : E ↦ u z t) :=
      hu.contDiff.comp (contDiff_id.prodMk contDiff_const)
    rw [show (fun z ↦ u (matCLM M⁻¹ z) t) = (fun z ↦ u z t) ∘ matCLM M⁻¹ from rfl,
      anisoLaplacian_comp 1 M⁻¹ hfut y, mul_one, transpose_nonsing_inv,
      mat_inv_congr hM hMA]
  initPos := fun y ↦ hu.initPos _
  initVel := fun y ↦ hu.initVel _

/-- **Finite propagation speed for the standard wave equation in `ℝⁿ`** (statement; given
material): compactly supported data give compactly supported time slices. -/
def FiniteSpeedND (n : ℕ) : Prop :=
  ∀ (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
    IsWaveSolutionND φ ψ v → HasCompactSupport φ → HasCompactSupport ψ →
      ∀ t, 0 ≤ t → HasCompactSupport (fun y ↦ v y t)

/-- **Compact support for the anisotropic wave equation**: for `A` positive definite and compactly
supported data, every time slice of the solution is compactly supported (via the change of
variables and finite propagation speed for the standard wave equation). -/
theorem IsAnisotropicWaveSolution.hasCompactSupport (hfs : FiniteSpeedND n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsAnisotropicWaveSolution A φ ψ u) (hφ : HasCompactSupport φ)
    (hψ : HasCompactSupport ψ) {t : ℝ} (ht : 0 ≤ t) : HasCompactSupport (fun x ↦ u x t) := by
  obtain ⟨M, hM, hMA⟩ := exists_congr_eq_one_of_posDef hA
  have hv := hu.comp hM hMA
  have hMinv : IsUnit M⁻¹.det := Matrix.isUnit_nonsing_inv_det M hM
  have h1 := hfs _ _ _ hv (hasCompactSupport_comp_matCLM hφ hMinv)
    (hasCompactSupport_comp_matCLM hψ hMinv) t ht
  have h2 := hasCompactSupport_comp_matCLM h1 hM
  have heq : ((fun y ↦ u (matCLM M⁻¹ y) t) ∘ matCLM M) = fun x ↦ u x t := by
    funext x
    simp only [Function.comp, matCLM_mul, Matrix.nonsing_inv_mul M hM, matCLM_one]
  rwa [heq] at h2

end Wave

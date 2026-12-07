import PDEResearchLib.HyperbolicEquations.SymmetricSystems.Quasilinear.Basic

/-!
# Isentropic compressible Euler in sound-speed variables: the coefficients

For the state `U = (σ, u) ∈ ℝ × ℝⁿ` (index `0` is `σ`, index `k.succ` is `uₖ`), isentropic Euler
in the sound-speed variable `σ = 2c/(γ − 1)` reads `∂ₜU + Σₖ Aₖ(U) ∂ₖU = 0` with

  `Aₖ(σ, u) = uₖ I + δ σ (E_{0,k+1} + E_{k+1,0})`,   `δ = (γ − 1)/2`

(`eulerMatrix`), a real symmetric matrix affine in `U`. Writing `U = (σ̄, ū) + U'` around a
constant state, `U'` solves a system with affine coefficients `eulerCoeff γ σc uc`
(`HyperbolicEquations.Quasilinear.AffineCoeff`).

## Main definitions

* `coupling k = E_{0,k+1} + E_{k+1,0}`; `eulerMatrix γ σ u k`;
* `eulerCoeff γ σc uc : AffineCoeff n (n + 1)`.

## Main statements

* `eulerCoeff_eval` — `A⁰ₖ + Σⱼ U'ⱼ Aʲₖ = eulerMatrix γ (σc + U'₀) (uc + tail U') k`;
* `eulerMatrix_mulVec_zero`, `eulerMatrix_mulVec_succ` — the rows of `Aₖ(U) V`.
-/

open HyperbolicEquations.Quasilinear Matrix

noncomputable section

namespace FluidEquations.CompressibleEuler

variable {n : ℕ}

/-- The coefficient `δ = (γ − 1)/2`. -/
def delta (γ : ℝ) : ℝ := (γ - 1) / 2

/-- The symmetric coupling `E_{0,k+1} + E_{k+1,0}` between `σ` and `uₖ`. -/
def coupling (k : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  single 0 k.succ 1 + single k.succ 0 1

/-- The coupling matrix in coordinate direction `k` is symmetric. -/
theorem coupling_isSymm (k : Fin n) : (coupling k).IsSymm := by
  simp only [IsSymm, coupling, transpose_add, transpose_single]
  exact add_comm _ _

/-- The Euler matrix `Aₖ(σ, u) = uₖ I + δ σ (E_{0,k+1} + E_{k+1,0})`. -/
def eulerMatrix (γ σ : ℝ) (u : Fin n → ℝ) (k : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  u k • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + (delta γ * σ) • coupling k

/-- The Euler coefficient matrix in direction `k` is symmetric. -/
theorem eulerMatrix_isSymm (γ σ : ℝ) (u : Fin n → ℝ) (k : Fin n) :
    (eulerMatrix γ σ u k).IsSymm :=
  ((isSymm_one.smul _).add ((coupling_isSymm k).smul _))

/-- The affine coefficients of isentropic Euler around the constant state `(σ̄, ū)`. -/
def eulerCoeff (γ σc : ℝ) (uc : Fin n → ℝ) : AffineCoeff n (n + 1) where
  A0 k := eulerMatrix γ σc uc k
  A1 k j := (if j = 0 then delta γ • coupling k else 0) + (if j = k.succ then 1 else 0)
  symm0 k := eulerMatrix_isSymm γ σc uc k
  symm1 k j := by
    refine IsSymm.add ?_ ?_
    · split_ifs
      exacts [(coupling_isSymm k).smul _, isSymm_zero]
    · split_ifs
      exacts [isSymm_one, isSymm_zero]

/-- The affine coefficients evaluate to the Euler matrix at `(σ̄, ū) + U'`. -/
theorem eulerCoeff_eval (γ σc : ℝ) (uc : Fin n → ℝ) (U : Fin (n + 1) → ℝ) (k : Fin n) :
    (eulerCoeff γ σc uc).A0 k + ∑ j, U j • (eulerCoeff γ σc uc).A1 k j =
      eulerMatrix γ (σc + U 0) (uc + Fin.tail U) k := by
  simp only [eulerCoeff, eulerMatrix, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.add_apply, Fin.tail, add_smul, smul_smul]
  module

/-- `(eulerMatrix γ σ u k *ᵥ V) 0` equals `u k * V 0 + delta γ * σ * V k.succ`. -/
theorem eulerMatrix_mulVec_zero (γ σ : ℝ) (u : Fin n → ℝ) (k : Fin n) (V : Fin (n + 1) → ℝ) :
    (eulerMatrix γ σ u k *ᵥ V) 0 = u k * V 0 + delta γ * σ * V k.succ := by
  simp only [eulerMatrix, coupling, add_mulVec, smul_mulVec, one_mulVec, single_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self,
    Function.update_of_ne (Fin.succ_ne_zero k).symm, Pi.zero_apply]
  ring

/-- `(eulerMatrix γ σ u k *ᵥ V) i.succ` equals `u k * V i.succ + delta γ * σ * (if i = k then V 0
else 0)`. -/
theorem eulerMatrix_mulVec_succ (γ σ : ℝ) (u : Fin n → ℝ) (k i : Fin n) (V : Fin (n + 1) → ℝ) :
    (eulerMatrix γ σ u k *ᵥ V) i.succ =
      u k * V i.succ + delta γ * σ * (if i = k then V 0 else 0) := by
  simp only [eulerMatrix, coupling, add_mulVec, smul_mulVec, one_mulVec, single_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Function.update_of_ne (Fin.succ_ne_zero i), Pi.zero_apply]
  split_ifs with h
  · subst h; simp
  · rw [Function.update_of_ne (fun h' => h (Fin.succ_injective _ h'))]; simp

end FluidEquations.CompressibleEuler

end

import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple

/-!
# The Rayleigh Quotient and Weak Dirichlet Eigenfunctions

For `u ∈ H¹₀(Ω)` (`WkpZero volume Ω 2 1 ℝ`, `Ω ⊆ ℝᵈ` open), `R[u] = ∫|Du|² / ∫u²`. A nonzero
minimiser `u` of `R` over `H¹₀(Ω) \ {0}` is a
**weak eigenfunction**: `∫ Du·Dv = λ ∫ u v` for all `v ∈ H¹₀(Ω)` with `λ = R[u]`
(`IsRayleighMinimizer.isWeakEigenfunction`). Proof: for every `v` and real `t`, `R[u] ≤ R[u + tv]`,
i.e. `A(B + 2tb + t²N) ≤ B(A + 2ta + t²E)` with `A = ∫|Du|²`, `B = ∫u²`, `a = ∫Du·Dv`, `b = ∫uv`,
`E = ∫|Dv|²`, `N = ∫v²`; the quadratic in `t` is nonnegative for all `t`, so its linear coefficient
`aB − bA` vanishes, i.e. `a = λ b`.
-/

open MeasureTheory Set TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `L²(Ω)` inner product of two `H¹` elements. -/
noncomputable def l2Inner (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ := ⟪u.toLp, v.toLp⟫_ℝ

/-- The Rayleigh quotient `R[u] = ∫|Du|² / ∫u²`. -/
noncomputable def rayleigh (u : WkpSpace volume Ω 2 1 ℝ) : ℝ := dirichletEnergy u / l2Inner u u

/-- **Weak Dirichlet eigenfunction**: `u ∈ H¹₀(Ω)` with `∫ Du·Dv = λ ∫ u v` for all
`v ∈ H¹₀(Ω)`. -/
def IsWeakEigenfunction (lam : ℝ) (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  u ∈ WkpZero volume Ω 2 1 ℝ ∧ ∀ v ∈ WkpZero volume Ω 2 1 ℝ, dirichletForm u v = lam * l2Inner u v

/-- `u ≠ 0` minimises the Rayleigh quotient over `H¹₀(Ω) \ {0}`. -/
def IsRayleighMinimizer (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  u ∈ WkpZero volume Ω 2 1 ℝ ∧ u ≠ 0 ∧ ∀ v ∈ WkpZero volume Ω 2 1 ℝ, v ≠ 0 → rayleigh u ≤ rayleigh v

/-- `l2Inner` preserves addition in the second argument. -/
theorem l2Inner_add_right (u v w : WkpSpace volume Ω 2 1 ℝ) :
    l2Inner u (v + w) = l2Inner u v + l2Inner u w := by
  simp only [l2Inner, WkpSpace.toLp_add, inner_add_right]

/-- `l2Inner u (c • v)` equals `c * l2Inner u v`. -/
theorem l2Inner_smul_right (u : WkpSpace volume Ω 2 1 ℝ) (c : ℝ) (v : WkpSpace volume Ω 2 1 ℝ) :
    l2Inner u (c • v) = c * l2Inner u v := by
  simp only [l2Inner, WkpSpace.toLp_smul, real_inner_smul_right]

/-- `l2Inner` is symmetric in its last two arguments. -/
theorem l2Inner_comm (u v : WkpSpace volume Ω 2 1 ℝ) : l2Inner u v = l2Inner v u := by
  simp only [l2Inner, real_inner_comm]

/-- If `u ≠ 0`, then `l2Inner u u` is positive. -/
theorem l2Inner_self_pos {u : WkpSpace volume Ω 2 1 ℝ} (hu : u ≠ 0) : 0 < l2Inner u u := by
  unfold l2Inner; rw [real_inner_self_eq_norm_sq]; apply sq_pos_of_pos; rw [norm_pos_iff]
  intro h; apply hu
  exact WkpSpace.toLp_injective h

/-- **A Rayleigh minimiser is a weak eigenfunction** with eigenvalue `λ = R[u]`. -/
theorem IsRayleighMinimizer.isWeakEigenfunction {u : WkpSpace volume Ω 2 1 ℝ}
    (hu : IsRayleighMinimizer u) : IsWeakEigenfunction (rayleigh u) u := by
  refine ⟨hu.1, fun v hv ↦ ?_⟩
  have hB : 0 < l2Inner u u := l2Inner_self_pos hu.2.1
  -- `E(u) ‖w‖² ≤ ‖u‖² E(w)` on `H¹₀(Ω)`
  have hmin : ∀ w ∈ WkpZero volume Ω 2 1 ℝ,
      dirichletEnergy u * l2Inner w w ≤ l2Inner u u * dirichletEnergy w := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | h0
    · have h := dirichletEnergy_smul (0 : ℝ) u
      have h' := l2Inner_smul_right (0 : WkpSpace volume Ω 2 1 ℝ) 0 u
      simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        at h h'
      rw [h, h', mul_zero, mul_zero]
    · have h := hu.2.2 w hw h0
      rw [rayleigh, rayleigh, div_le_div_iff₀ hB (l2Inner_self_pos h0)] at h
      linarith
  -- the linear coefficient of `t ↦ ‖u‖² E(u + t v) - E(u) ‖u + t v‖² ≥ 0` vanishes
  have hlin := linear_coeff_eq_zero (K := l2Inner u u * dirichletForm u v -
    dirichletEnergy u * l2Inner u v) (M := l2Inner u u * dirichletEnergy v -
    dirichletEnergy u * l2Inner v v) fun t ↦ by
      have h := hmin (u + t • v) (add_mem hu.1 (Submodule.smul_mem _ t hv))
      rw [dirichletEnergy_add, dirichletForm_smul_right, dirichletEnergy_smul, l2Inner_add_right,
        l2Inner_smul_right, l2Inner_comm (u + t • v) u, l2Inner_add_right, l2Inner_smul_right,
        l2Inner_comm (u + t • v) v, l2Inner_add_right, l2Inner_smul_right, l2Inner_comm v u] at h
      linarith
  rw [rayleigh, div_mul_eq_mul_div, eq_div_iff hB.ne']
  linarith

end Elliptic

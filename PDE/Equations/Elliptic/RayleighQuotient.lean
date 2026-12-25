import PDE.Equations.Elliptic.DirichletPrinciple

/-!
# The Rayleigh Quotient and Weak Dirichlet Eigenfunctions

For `u ∈ H¹₀(U)`, `R[u] = ∫|Du|² / ∫u²`. A nonzero minimiser `u` of `R` over `H¹₀(U) \ {0}` is a
**weak eigenfunction**: `∫ Du·Dv = λ ∫ u v` for all `v ∈ H¹₀(U)` with `λ = R[u]`
(`IsRayleighMinimizer.isWeakEigenfunction`). Proof: for every `v` and real `t`, `R[u] ≤ R[u + tv]`,
i.e. `A(B + 2tb + t²N) ≤ B(A + 2ta + t²E)` with `A = ∫|Du|²`, `B = ∫u²`, `a = ∫Du·Dv`, `b = ∫uv`,
`E = ∫|Dv|²`, `N = ∫v²`; the quadratic in `t` is nonnegative for all `t`, so its linear coefficient
`aB − bA` vanishes, i.e. `a = λ b`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The `L²(U)` inner product of two `H¹` elements. -/
noncomputable def l2Inner (u v : WkpU d 1 2 U hU) : ℝ := ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ

/-- The Rayleigh quotient `R[u] = ∫|Du|² / ∫u²`. -/
noncomputable def rayleigh (u : WkpU d 1 2 U hU) : ℝ := dirichletEnergy u / l2Inner u u

/-- **Weak Dirichlet eigenfunction**: `u ∈ H¹₀(U)` with `∫ Du·Dv = λ ∫ u v` for all `v ∈ H¹₀(U)`. -/
def IsWeakEigenfunction (lam : ℝ) (u : WkpU d 1 2 U hU) : Prop :=
  u ∈ WkpU0 d 1 2 U hU ∧ ∀ v ∈ WkpU0 d 1 2 U hU, dirichletForm u v = lam * l2Inner u v

/-- `u ≠ 0` minimises the Rayleigh quotient over `H¹₀(U) \ {0}`. -/
def IsRayleighMinimizer (u : WkpU d 1 2 U hU) : Prop :=
  u ∈ WkpU0 d 1 2 U hU ∧ u ≠ 0 ∧ ∀ v ∈ WkpU0 d 1 2 U hU, v ≠ 0 → rayleigh u ≤ rayleigh v

theorem l2Inner_add_right (u v w : WkpU d 1 2 U hU) :
    l2Inner u (v + w) = l2Inner u v + l2Inner u w := by
  simp only [l2Inner, WkpU.toLp_add, inner_add_right]

theorem l2Inner_smul_right (u : WkpU d 1 2 U hU) (c : ℝ) (v : WkpU d 1 2 U hU) :
    l2Inner u (c • v) = c * l2Inner u v := by
  simp only [l2Inner, WkpU.toLp_smul, real_inner_smul_right]

theorem l2Inner_comm (u v : WkpU d 1 2 U hU) : l2Inner u v = l2Inner v u := by
  simp only [l2Inner, real_inner_comm]

theorem l2Inner_self_pos {u : WkpU d 1 2 U hU} (hu : u ≠ 0) : 0 < l2Inner u u := by
  unfold l2Inner; rw [real_inner_self_eq_norm_sq]; apply sq_pos_of_pos; rw [norm_pos_iff]
  intro h; apply hu
  apply WkpU.eq_zero_of_norm_zero (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply (WkpUNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mpr
  simp only [WkpU.toLp] at h
  have h1 := (WkpU.memLp u).coeFn_toLp
  rw [h] at h1
  exact h1.symm.trans (Lp.coeFn_zero _ _ _)

private lemma linear_coeff_eq_zero {K M : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * K + t ^ 2 * M) :
    K = 0 := by
  by_contra hK
  have h1 := h 1; have hm1 := h (-1)
  have hM : 0 < M := by
    by_contra hM_le; push Not at hM_le; exact hK (by nlinarith)
  have h2 := h (-K / M)
  have hsimp : 2 * (-K / M) * K + (-K / M) ^ 2 * M = -(K ^ 2 / M) := by field_simp; ring
  have hpos : 0 < K ^ 2 / M := div_pos (by positivity) hM
  linarith

/-- **A Rayleigh minimiser is a weak eigenfunction** with eigenvalue `λ = R[u]`. -/
theorem IsRayleighMinimizer.isWeakEigenfunction {u : WkpU d 1 2 U hU}
    (hu : IsRayleighMinimizer u) : IsWeakEigenfunction (rayleigh u) u := by
  refine ⟨hu.1, fun v hv => ?_⟩
  have hune : u ≠ 0 := hu.2.1
  have hB_pos : 0 < l2Inner u u := l2Inner_self_pos hune
  set A := dirichletEnergy u with hA_def
  set B := l2Inner u u with hB_def
  set a := dirichletForm u v with ha_def
  set E := dirichletEnergy v with hE_def
  set b := l2Inner u v with hb_def
  set N := l2Inner v v with hN_def
  -- Step 1: Quadratic inequality ∀ t, 0 ≤ 2t(Ba − Ab) + t²(BE − AN)
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (B * a - A * b) + t ^ 2 * (B * E - A * N) := by
    intro t
    have hDE : dirichletEnergy (u + t • v) = A + 2 * t * a + t * t * E := by
      simp only [hA_def, ha_def, hE_def]
      rw [dirichletEnergy_add, dirichletForm_smul_right, ← dirichletForm_self (t • v),
          dirichletForm_comm (t • v) (t • v), dirichletForm_smul_right (t • v) t v,
          dirichletForm_comm (t • v) v, dirichletForm_smul_right v t v, dirichletForm_self]; ring
    have hL2 : l2Inner (u + t • v) (u + t • v) = B + 2 * t * b + t * t * N := by
      simp only [hB_def, hb_def, hN_def]
      rw [l2Inner_add_right (u + t • v) u (t • v),
          l2Inner_comm (u + t • v) u, l2Inner_add_right u u (t • v), l2Inner_smul_right u t v,
          l2Inner_smul_right (u + t • v) t v,
          l2Inner_comm (u + t • v) v, l2Inner_add_right v u (t • v),
          l2Inner_comm v u, l2Inner_smul_right v t v]; ring
    suffices h : 0 ≤ B * dirichletEnergy (u + t • v) - A * l2Inner (u + t • v) (u + t • v) by
      rw [hDE, hL2] at h; nlinarith
    by_cases hw : u + t • v = 0
    · have hDE0 : dirichletEnergy (u + t • v) = 0 := by
        rw [hw, ← dirichletForm_self]
        have := dirichletForm_smul_right (0 : WkpU d 1 2 U hU) (0 : ℝ) (0 : WkpU d 1 2 U hU)
        simp only [zero_smul, zero_mul] at this; exact this
      have hL20 : l2Inner (u + t • v) (u + t • v) = 0 := by
        rw [hw]; simp only [l2Inner, ← WkpU.toLpCLM_apply, map_zero, inner_self_eq_zero]
      rw [hDE0, hL20]; simp
    · have hmem : u + t • v ∈ WkpU0 d 1 2 U hU :=
        Submodule.add_mem _ hu.1 (Submodule.smul_mem _ t hv)
      have hpos : 0 < l2Inner (u + t • v) (u + t • v) := l2Inner_self_pos hw
      have hle := hu.2.2 (u + t • v) hmem hw
      rw [rayleigh, rayleigh, div_le_div_iff₀ hB_pos hpos] at hle
      linarith
  -- Step 2: Linear coefficient vanishes: Ba = Ab
  have hK := linear_coeff_eq_zero hquad
  have hBa : B * a = A * b := by linarith
  -- Step 3: dirichletForm u v = rayleigh u * l2Inner u v
  rw [rayleigh, div_mul_eq_mul_div, eq_div_iff (ne_of_gt hB_pos)]
  linarith

end Elliptic

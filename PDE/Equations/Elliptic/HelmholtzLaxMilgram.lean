import PDE.Equations.Elliptic.MixedBoundaryLaxMilgram
import PDE.Equations.Elliptic.DivergenceForm.LaxMilgramVariants
import PDE.FunctionSpaces.SobolevSpace.PoincareInequalityL2

/-!
# The Helmholtz form `∫ Du·Dv + K ∫ uv` on `H¹(U)` and its Lax–Milgram problems

For `K ∈ ℝ` the bilinear form of the operator `−Δ + K` on `H¹(U)` is

  `a_K(u, v) = ∫_U Du·Dv dx + K ∫_U u v dx = dirichletForm u v + K ⟪u, v⟫_{L²}`.

* `helmholtzForm K`, its bilinearity, the bound `|a_K(u,v)| ≤ (d + |K|)‖u‖‖v‖`, the packaged
  continuous bilinear map `helmholtzBilin K`, and `helmholtzForm_self : a_K(v,v) = ∫|Dv|² + K∫v²`.
* **Neumann-type problems** (`K > 0`): `a_K` is coercive on all of `H¹(U)` with constant
  `min 1 K` (`helmholtzBilin_isCoercive`), so for every `ℓ ∈ (H¹(U))*` there is a unique
  `u ∈ H¹(U)` with `a_K(u, v) = ℓ(v)` for all `v ∈ H¹(U)` (`existsUnique_helmholtzNeumann`). With
  a bounded trace operator `T : H¹(U) →L Γ` (`Γ` a Hilbert space modelling `L²(∂U)`) and
  `ℓ(v) = ⟪g, Tv⟫_Γ` this is the weak Neumann problem `u − Δu = 0`, `∂_ν u = g` when `K = 1`.
* **Dirichlet problems with boundary data** (`K ≥ 0`, `U` bounded): `a_K` is coercive on `H¹₀(U)`
  by the Poincaré inequality (`helmholtzForm_coercive_on_H1U0`), so for `u_D ∈ H¹(U)` and
  `ℓ ∈ (H¹(U))*` there is a unique `u ∈ H¹(U)` with `u − u_D ∈ H¹₀(U)` and
  `a_K(u, φ) = ℓ(φ)` for all `φ ∈ H¹₀(U)` (`existsUnique_helmholtzDirichlet`): the weak
  formulation of `−Δu + Ku = F` in `U`, `u = u_D` on `∂U`.
-/

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-- The Helmholtz form `a_K(u,v) = ∫ Du·Dv + K ∫ u v` on `H¹(U)`. -/
noncomputable def helmholtzForm (K : ℝ) (u v : HkU d 1 U hU) : ℝ :=
  dirichletForm u v + K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ

theorem helmholtzForm_comm (K : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K u v = helmholtzForm K v u := by
  simp only [helmholtzForm, dirichletForm_comm u v, real_inner_comm]

theorem helmholtzForm_add_right (K : ℝ) (u v v' : HkU d 1 U hU) :
    helmholtzForm K u (v + v') = helmholtzForm K u v + helmholtzForm K u v' := by
  simp only [helmholtzForm, WkpU.toLp_add, inner_add_right, dirichletForm_add_right]
  ring

theorem helmholtzForm_smul_right (K : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K u (c • v) = c * helmholtzForm K u v := by
  simp only [helmholtzForm, WkpU.toLp_smul, real_inner_smul_right, dirichletForm_smul_right]
  ring

theorem helmholtzForm_add_left (K : ℝ) (u u' v : HkU d 1 U hU) :
    helmholtzForm K (u + u') v = helmholtzForm K u v + helmholtzForm K u' v := by
  rw [helmholtzForm_comm K (u + u') v, helmholtzForm_add_right, helmholtzForm_comm K v u,
    helmholtzForm_comm K v u']

theorem helmholtzForm_smul_left (K : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    helmholtzForm K (c • u) v = c * helmholtzForm K u v := by
  rw [helmholtzForm_comm K (c • u) v, helmholtzForm_smul_right, helmholtzForm_comm K v u]

theorem helmholtzForm_sub_left (K : ℝ) (u u' v : HkU d 1 U hU) :
    helmholtzForm K (u - u') v = helmholtzForm K u v - helmholtzForm K u' v := by
  have h := helmholtzForm_add_left K (u - u') u' v
  rw [sub_add_cancel] at h
  linarith

/-- `a_K(v,v) = ∫|Dv|² + K ‖v‖²_{L²}`. -/
theorem helmholtzForm_self (K : ℝ) (v : HkU d 1 U hU) :
    helmholtzForm K v v = dirichletEnergy v + K * ‖WkpU.toLp v‖ ^ 2 := by
  rw [helmholtzForm, dirichletForm_self, real_inner_self_eq_norm_sq]

/-- Boundedness: `|a_K(u,v)| ≤ (d + |K|) ‖u‖ ‖v‖`. -/
theorem abs_helmholtzForm_le (K : ℝ) (u v : HkU d 1 U hU) :
    |helmholtzForm K u v| ≤ ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by
  unfold helmholtzForm
  calc |dirichletForm u v + K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ|
      ≤ |dirichletForm u v| + |K * ⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ| := abs_add_le _ _
    _ = |dirichletForm u v| + |K| * |⟪WkpU.toLp u, WkpU.toLp v⟫_ℝ| := by rw [abs_mul]
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖WkpU.toLp u‖ * ‖WkpU.toLp v‖) := by
        gcongr
        · exact abs_dirichletForm_le u v
        · exact abs_real_inner_le_norm _ _
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖u‖ * ‖v‖) := by
        gcongr
        · exact WkpU.norm_toLp_le u
        · exact WkpU.norm_toLp_le v
    _ = ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by ring

/-- The Helmholtz form as a continuous bilinear map on `H¹(U)`. -/
noncomputable def helmholtzBilin (K : ℝ) : HkU d 1 U hU →L[ℝ] HkU d 1 U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => helmholtzForm K u v
          map_add' := helmholtzForm_add_right K u
          map_smul' := fun c v => by simp [helmholtzForm_smul_right] }
      map_add' := fun u u' => LinearMap.ext fun v => helmholtzForm_add_left K u u' v
      map_smul' := fun c u => LinearMap.ext fun v => by simp [helmholtzForm_smul_left] }
    ((Fintype.card (Fin d) : ℝ) + |K|)
    (fun u v => by
      show ‖helmholtzForm K u v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_helmholtzForm_le K u v)

@[simp] theorem helmholtzBilin_apply (K : ℝ) (u v : HkU d 1 U hU) :
    helmholtzBilin (hU := hU) K u v = helmholtzForm K u v := rfl

/-! ### Neumann-type problems: `K > 0` -/

/-- For `K > 0`, `a_K(v,v) ≥ min 1 K ‖v‖²_{H¹}` on all of `H¹(U)`. -/
theorem helmholtzBilin_isCoercive {K : ℝ} (hK : 0 < K) :
    IsCoercive (helmholtzBilin (hU := hU) K) := by
  refine ⟨min 1 K, lt_min one_pos hK, fun v => ?_⟩
  rw [helmholtzBilin_apply, helmholtzForm_self]
  have hDE := dirichletEnergy_nonneg v
  have hL : (0 : ℝ) ≤ ‖WkpU.toLp v‖ ^ 2 := sq_nonneg _
  have h1 : min 1 K * dirichletEnergy v ≤ 1 * dirichletEnergy v :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hDE
  have h2 : min 1 K * ‖WkpU.toLp v‖ ^ 2 ≤ K * ‖WkpU.toLp v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hL
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  calc min 1 K * ‖v‖ * ‖v‖ = min 1 K * ‖v‖ ^ 2 := by ring
    _ = min 1 K * ‖WkpU.toLp v‖ ^ 2 + min 1 K * dirichletEnergy v := by rw [hn]; ring
    _ ≤ dirichletEnergy v + K * ‖WkpU.toLp v‖ ^ 2 := by linarith

/-- **Weak solution of the Neumann-type problem** `−Δu + Ku = ℓ` (natural boundary condition):
`a_K(u, v) = ℓ(v)` for all `v ∈ H¹(U)`. -/
def IsHelmholtzNeumannWeakSolution (K : ℝ) (ℓ : HkU d 1 U hU →L[ℝ] ℝ) (u : HkU d 1 U hU) : Prop :=
  ∀ v : HkU d 1 U hU, helmholtzForm K u v = ℓ v

/-- **Existence and uniqueness (Lax–Milgram)** for `K > 0` and any `ℓ ∈ (H¹(U))*`. -/
theorem existsUnique_helmholtzNeumann {K : ℝ} (hK : 0 < K) (ℓ : HkU d 1 U hU →L[ℝ] ℝ) :
    ∃! u : HkU d 1 U hU, IsHelmholtzNeumannWeakSolution K ℓ u :=
  laxMilgram (helmholtzBilin (hU := hU) K) (helmholtzBilin_isCoercive hK) ℓ

/-- The right-hand side `ℓ(v) = ⟪g, Tv⟫_Γ` given by boundary data `g ∈ Γ` through a bounded trace
operator `T : H¹(U) →L Γ`. -/
noncomputable def traceRHS {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]
    (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ) : HkU d 1 U hU →L[ℝ] ℝ :=
  (innerSL ℝ g).comp T

theorem traceRHS_apply {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]
    (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ) (v : HkU d 1 U hU) :
    traceRHS T g v = ⟪g, T v⟫_ℝ := rfl

/-! ### Dirichlet problems with boundary data: `K ≥ 0`, `U` bounded -/

/-- `Σᵢ ‖∂ᵢv‖² = dirichletEnergy v`, reindexed from the `Fin 1 → Fin d` multi-indices. -/
theorem dirichletEnergy_eq_sum_derivtoLp (v : HkU d 1 U hU) :
    dirichletEnergy v = ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp v (1 : ℕ+) (le_refl 1) s‖ ^ 2 := by
  rw [sum_funUnique_fin (fun s => ‖WkpU.derivtoLp v (1 : ℕ+) (le_refl 1) s‖ ^ 2)]
  rfl

/-- **Coercivity on `H¹₀(U)` for `K ≥ 0`** (Poincaré): `a_K(v,v) ≥ ∫|Dv|² ≥ ‖v‖²/(1 + C_P)`. -/
theorem helmholtzForm_coercive_on_H1U0 {K Cp : ℝ} (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1U0 d U hU, ‖WkpU.toLp u.val‖ ^ 2
      ≤ Cp * ∑ s : Fin 1 → Fin d, ‖WkpU.derivtoLp u.val (1 : ℕ+) (le_refl 1) s‖ ^ 2)
    (v : HkU d 1 U hU) (hv : v ∈ H1U0 d U hU) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzForm K v v := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hP : ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v := by
    have h := hPoincare ⟨v, hv⟩
    rw [dirichletEnergy_eq_sum_derivtoLp]
    exact h
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hDE := dirichletEnergy_nonneg v
  have hL : (0 : ℝ) ≤ ‖WkpU.toLp v‖ ^ 2 := sq_nonneg _
  rw [helmholtzForm_self]
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp
    _ ≤ dirichletEnergy v + K * ‖WkpU.toLp v‖ ^ 2 := by nlinarith [mul_nonneg hK hL]

/-- **Weak solution of the Dirichlet problem with boundary data** `u_D ∈ H¹(U)`:
`u ∈ H¹(U)`, `u − u_D ∈ H¹₀(U)`, and `a_K(u, φ) = ℓ(φ)` for all `φ ∈ H¹₀(U)`. -/
def IsHelmholtzDirichletWeakSolution (K : ℝ) (uD : HkU d 1 U hU) (ℓ : HkU d 1 U hU →L[ℝ] ℝ)
    (u : HkU d 1 U hU) : Prop :=
  u - uD ∈ H1U0 d U hU ∧ ∀ φ ∈ H1U0 d U hU, helmholtzForm K u φ = ℓ φ

/-- **Existence and uniqueness (Lax–Milgram with an affine constraint)** for `K ≥ 0` on a bounded
domain, for every boundary datum `u_D ∈ H¹(U)` and every `ℓ ∈ (H¹(U))*`. -/
theorem existsUnique_helmholtzDirichlet (hb : Bornology.IsBounded U) {K : ℝ} (hK : 0 ≤ K)
    (uD : HkU d 1 U hU) (ℓ : HkU d 1 U hU →L[ℝ] ℝ) :
    ∃! u : HkU d 1 U hU, IsHelmholtzDirichletWeakSolution K uD ℓ u := by
  obtain ⟨Cp, hCp, hPoincare⟩ := Sobolev.exists_poincare_const_sq (hU := hU) hb
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  exact existsUnique_of_isCoercive_on (helmholtzBilin (hU := hU) K) (H1U0 d U hU)
    isClosed_closure (by positivity)
    (fun v hv => helmholtzForm_coercive_on_H1U0 hK hCp hPoincare v hv) uD ℓ

/-- The right-hand side `ℓ(φ) = ⟪f, φ⟫_{L²}` for `f ∈ L²(U)`. -/
noncomputable def l2RHS (f : Lp ℝ 2 (μU d U)) : HkU d 1 U hU →L[ℝ] ℝ :=
  (innerSL ℝ f).comp WkpU.toLpCLM

theorem l2RHS_apply (f : Lp ℝ 2 (μU d U)) (v : HkU d 1 U hU) :
    l2RHS f v = ⟪f, WkpU.toLp v⟫_ℝ := rfl

end Elliptic

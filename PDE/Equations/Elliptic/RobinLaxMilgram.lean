import PDE.Equations.Elliptic.DirichletPrinciple
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak Solutions of the Robin Problem via Lax–Milgram

For the Robin problem `−Δu = f` in `U`, `∂_ν u + κ u = g` on `∂U`, a weak solution is
`u ∈ H¹(U)` with

`∫_U Du · Dv + κ ∫_{∂U} u v = ∫_U f v + ∫_{∂U} g v` for all `v ∈ H¹(U)`.

The boundary integrals are expressed through a bounded **trace operator** `T : H¹(U) →L Γ` into a
Hilbert space `Γ` (modelling `L²(∂U)`); the trace theorem (boundedness of `T`) and the **boundary
Poincaré inequality** `‖v‖²_{H¹} ≤ C (∫|Dv|² + ‖Tv‖²_Γ)` are the given material of the source
problems and enter as hypotheses (`BoundaryPoincare`).

* `robinForm T κ u v = a(u,v) = ∫ Du·Dv + κ ⟪Tu, Tv⟫_Γ`, packaged as a continuous bilinear map
  `robinBilin`; `robinBilin_isCoercive` (for `κ > 0` under the boundary Poincaré inequality).
* `IsRobinWeakSolution T κ ℓ u`: `a(u, v) = ℓ v` for all `v`, with an arbitrary continuous linear
  right-hand side `ℓ ∈ (H¹(U))*` — this covers `ℓ v = ∫ f v + ⟪g, Tv⟫` for `f ∈ L²(U)`,
  `g ∈ L²(∂U)` (`robinRHS`) and, more generally, boundary data `g` in the dual of the trace space
  (the relaxation `g ∈ H^{−1/2}(∂U)` of the source).
* `existsUnique_robinWeakSolution` — **Lax–Milgram**: existence and uniqueness of the weak solution.
-/

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}
variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

/-- The Robin bilinear form `a(u,v) = ∫_U Du·Dv + κ ⟪Tu, Tv⟫_Γ`. -/
noncomputable def robinForm (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u v : HkU d 1 U hU) : ℝ :=
  dirichletForm u v + κ * ⟪T u, T v⟫_ℝ

theorem robinForm_add_left (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u u' v : HkU d 1 U hU) :
    robinForm T κ (u + u') v = robinForm T κ u v + robinForm T κ u' v := by
  simp only [robinForm, map_add, inner_add_left]
  rw [dirichletForm_comm (u + u') v, dirichletForm_add_right, dirichletForm_comm v u,
      dirichletForm_comm v u']
  ring

theorem robinForm_smul_left (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    robinForm T κ (c • u) v = c * robinForm T κ u v := by
  simp only [robinForm, map_smul, real_inner_smul_left]
  rw [dirichletForm_comm (c • u) v, dirichletForm_smul_right, dirichletForm_comm v u]
  ring

theorem robinForm_add_right (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u v v' : HkU d 1 U hU) :
    robinForm T κ u (v + v') = robinForm T κ u v + robinForm T κ u v' := by
  simp only [robinForm, map_add, inner_add_right, dirichletForm_add_right]
  ring

theorem robinForm_smul_right (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (c : ℝ) (u v : HkU d 1 U hU) :
    robinForm T κ u (c • v) = c * robinForm T κ u v := by
  simp only [robinForm, map_smul, real_inner_smul_right, dirichletForm_smul_right]
  ring

/-- Boundedness of the Robin form: `|a(u,v)| ≤ (d + |κ| ‖T‖²) ‖u‖ ‖v‖`. -/
theorem abs_robinForm_le (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u v : HkU d 1 U hU) :
    |robinForm T κ u v| ≤ ((Fintype.card (Fin d) : ℝ) + |κ| * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by
  unfold robinForm
  calc |dirichletForm u v + κ * ⟪T u, T v⟫_ℝ|
      ≤ |dirichletForm u v| + |κ * ⟪T u, T v⟫_ℝ| := abs_add_le _ _
    _ = |dirichletForm u v| + |κ| * |⟪T u, T v⟫_ℝ| := by rw [abs_mul]
    _ ≤ |dirichletForm u v| + |κ| * (‖T u‖ * ‖T v‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |κ| * (‖T‖ * ‖u‖ * (‖T‖ * ‖v‖)) := by
        gcongr
        · exact abs_dirichletForm_le u v
        · exact T.le_opNorm u
        · exact T.le_opNorm v
    _ = ((Fintype.card (Fin d) : ℝ) + |κ| * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- The Robin form as a continuous bilinear map. -/
noncomputable def robinBilin (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) :
    HkU d 1 U hU →L[ℝ] HkU d 1 U hU →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => robinForm T κ u v
          map_add' := robinForm_add_right T κ u
          map_smul' := fun c v => by simp [robinForm_smul_right] }
      map_add' := fun u u' => LinearMap.ext fun v => robinForm_add_left T κ u u' v
      map_smul' := fun c u => LinearMap.ext fun v => by simp [robinForm_smul_left] }
    ((Fintype.card (Fin d) : ℝ) + |κ| * ‖T‖ ^ 2)
    (fun u v => by
      show ‖robinForm T κ u v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_robinForm_le T κ u v)

@[simp] theorem robinBilin_apply (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (u v : HkU d 1 U hU) :
    robinBilin T κ u v = robinForm T κ u v := rfl

/-- **Boundary Poincaré inequality** (given material): `‖v‖²_{H¹} ≤ C (∫_U |Dv|² + ‖Tv‖²_Γ)`. -/
def BoundaryPoincare (T : HkU d 1 U hU →L[ℝ] Γ) (C : ℝ) : Prop :=
  ∀ v : HkU d 1 U hU, ‖v‖ ^ 2 ≤ C * (dirichletEnergy v + ‖T v‖ ^ 2)

/-- **Coercivity** of the Robin form for `κ > 0` under the boundary Poincaré inequality:
`a(v,v) ≥ (min 1 κ / C) ‖v‖²`. -/
theorem robinBilin_isCoercive (T : HkU d 1 U hU →L[ℝ] Γ) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hP : BoundaryPoincare T C) : IsCoercive (robinBilin T κ) := by
  refine ⟨min 1 κ / C, div_pos (lt_min one_pos hκ) hC, fun v => ?_⟩
  -- robinForm T κ v v = dirichletEnergy v + κ * ‖T v‖²
  have hself : robinBilin T κ v v = dirichletEnergy v + κ * ‖T v‖ ^ 2 := by
    simp [robinForm, dirichletForm_self]
  rw [hself]
  have hDE := dirichletEnergy_nonneg v
  have hTsq : (0 : ℝ) ≤ ‖T v‖ ^ 2 := sq_nonneg _
  -- min 1 κ * (dirichletEnergy v + ‖T v‖²) ≤ dirichletEnergy v + κ * ‖T v‖²
  have hmin : min 1 κ * (dirichletEnergy v + ‖T v‖ ^ 2) ≤
      dirichletEnergy v + κ * ‖T v‖ ^ 2 := by
    have h1 : min 1 κ * dirichletEnergy v ≤ 1 * dirichletEnergy v :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hDE
    have h2 : min 1 κ * ‖T v‖ ^ 2 ≤ κ * ‖T v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hTsq
    linarith
  -- ‖v‖² ≤ C * (dirichletEnergy v + ‖T v‖²) by BoundaryPoincare
  have hPv := hP v
  calc min 1 κ / C * ‖v‖ * ‖v‖
      = min 1 κ / C * ‖v‖ ^ 2 := by ring
    _ ≤ min 1 κ / C * (C * (dirichletEnergy v + ‖T v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hPv (div_nonneg (le_min zero_le_one hκ.le) hC.le)
    _ = min 1 κ * (dirichletEnergy v + ‖T v‖ ^ 2) := by field_simp
    _ ≤ dirichletEnergy v + κ * ‖T v‖ ^ 2 := hmin

/-- **Weak solution of the Robin problem** with right-hand side `ℓ ∈ (H¹(U))*`:
`a(u, v) = ℓ v` for all `v ∈ H¹(U)`. -/
def IsRobinWeakSolution (T : HkU d 1 U hU →L[ℝ] Γ) (κ : ℝ) (ℓ : HkU d 1 U hU →L[ℝ] ℝ)
    (u : HkU d 1 U hU) : Prop :=
  ∀ v : HkU d 1 U hU, robinForm T κ u v = ℓ v

/-- **Existence and uniqueness (Lax–Milgram).** -/
theorem existsUnique_robinWeakSolution (T : HkU d 1 U hU →L[ℝ] Γ) {κ C : ℝ} (hκ : 0 < κ)
    (hC : 0 < C) (hP : BoundaryPoincare T C) (ℓ : HkU d 1 U hU →L[ℝ] ℝ) :
    ∃! u : HkU d 1 U hU, IsRobinWeakSolution T κ ℓ u := by
  have hco := robinBilin_isCoercive T hκ hC hP
  set f : HkU d 1 U hU := (toDual ℝ (HkU d 1 U hU)).symm ℓ with hf
  have hfw : ∀ w, ⟪f, w⟫_ℝ = ℓ w := fun w => toDual_symm_apply
  refine ⟨hco.continuousLinearEquivOfBilin.symm f, ?_, ?_⟩
  · intro v
    have h := hco.continuousLinearEquivOfBilin_apply (hco.continuousLinearEquivOfBilin.symm f) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← robinBilin_apply, ← h, hfw]
  · intro u' hu'
    have h : ∀ w, ⟪f, w⟫_ℝ = robinBilin T κ u' w := fun w => by rw [hfw, robinBilin_apply, hu' w]
    have := hco.unique_continuousLinearEquivOfBilin h
    rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- The `L²(U)`-projection `H¹(U) → L²(U)` as a continuous linear map. -/
noncomputable def toL2CLM : HkU d 1 U hU →L[ℝ] Lp ℝ 2 (μU d U) :=
  WkpU.toLpCLM

theorem toL2CLM_apply (v : HkU d 1 U hU) : toL2CLM v = WkpU.toLp v :=
  rfl

/-- The right-hand side `ℓ v = ∫_U f v + ⟪g, Tv⟫_Γ` for `f ∈ L²(U)`, `g ∈ Γ`. -/
noncomputable def robinRHS (T : HkU d 1 U hU →L[ℝ] Γ) (f : Lp ℝ 2 (μU d U)) (g : Γ) :
    HkU d 1 U hU →L[ℝ] ℝ :=
  (innerSL ℝ f).comp toL2CLM + (innerSL ℝ g).comp T

theorem robinRHS_apply (T : HkU d 1 U hU →L[ℝ] Γ) (f : Lp ℝ 2 (μU d U)) (g : Γ)
    (v : HkU d 1 U hU) : robinRHS T f g v = ⟪f, WkpU.toLp v⟫_ℝ + ⟪g, T v⟫_ℝ := by
  simp [robinRHS, toL2CLM_apply]

end Elliptic

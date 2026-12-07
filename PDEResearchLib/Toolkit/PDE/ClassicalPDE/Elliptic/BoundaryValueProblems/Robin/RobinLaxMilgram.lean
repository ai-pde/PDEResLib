import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.HelmholtzLaxMilgram

/-!
# Weak Solutions of the Robin Problem via Lax–Milgram

For the Robin problem `−Δu = f` in `Ω`, `∂_ν u + κ u = g` on `∂Ω` (`Ω` an open subset of a
finite-dimensional real inner product space `E`), a weak solution is
`u ∈ H¹(Ω) = WkpSpace volume Ω 2 1 ℝ` with

`∫_Ω Du · Dv + κ ∫_{∂Ω} u v = ∫_Ω f v + ∫_{∂Ω} g v` for all `v ∈ H¹(Ω)`.

The boundary integrals are expressed through a bounded **trace operator** `T : H¹(Ω) →L Γ` into a
Hilbert space `Γ` (modelling `L²(∂Ω)`; e.g. `PDEResLib.trace` of `Sobolev/Traces/Operator.lean`);
the trace theorem (boundedness of `T`) and the **boundary Poincaré inequality**
`‖v‖²_{H¹} ≤ C (∫|Dv|² + ‖Tv‖²_Γ)` enter as hypotheses (`BoundaryPoincare`).

* `robinForm T κ u v = a(u,v) = ∫ Du·Dv + κ ⟪Tu, Tv⟫_Γ`, packaged as a continuous bilinear map
  `robinBilin`; `robinBilin_isCoercive` (for `κ > 0` under the boundary Poincaré inequality).
* `IsRobinWeakSolution T κ ℓ u`: `a(u, v) = ℓ v` for all `v`, with an arbitrary continuous linear
  right-hand side `ℓ ∈ (H¹(Ω))*` — this covers `ℓ v = ∫ f v + ⟪g, Tv⟫` for `f ∈ L²(Ω)`,
  `g ∈ L²(∂Ω)` (`robinRHS`) and, more generally, boundary data `g` in the dual of the trace space
  (the relaxation `g ∈ H^{−1/2}(∂Ω)` of the source).
* `existsUnique_robinWeakSolution` — **Lax–Milgram** (`IsCoercive.existsUnique_forall_eq`):
  existence and uniqueness of the weak solution.
-/

open MeasureTheory InnerProductSpace TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

/-- The Robin bilinear form `a(u,v) = ∫_Ω Du·Dv + κ ⟪Tu, Tv⟫_Γ`. -/
noncomputable def robinForm (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  dirichletForm u v + κ * ⟪T u, T v⟫_ℝ

/-- `robinForm` preserves addition in the first argument. -/
theorem robinForm_add_left (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (u u' v : WkpSpace volume Ω 2 1 ℝ) :
    robinForm T κ (u + u') v = robinForm T κ u v + robinForm T κ u' v := by
  simp only [robinForm, map_add, inner_add_left]
  rw [dirichletForm_comm (u + u') v, dirichletForm_add_right, dirichletForm_comm v u,
      dirichletForm_comm v u']
  ring

/-- `robinForm T κ (c • u) v` equals `c * robinForm T κ u v`. -/
theorem robinForm_smul_left (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ) (c : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) :
    robinForm T κ (c • u) v = c * robinForm T κ u v := by
  simp only [robinForm, map_smul, real_inner_smul_left]
  rw [dirichletForm_comm (c • u) v, dirichletForm_smul_right, dirichletForm_comm v u]
  ring

/-- `robinForm` preserves addition in the second argument. -/
theorem robinForm_add_right (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (u v v' : WkpSpace volume Ω 2 1 ℝ) :
    robinForm T κ u (v + v') = robinForm T κ u v + robinForm T κ u v' := by
  simp only [robinForm, map_add, inner_add_right, dirichletForm_add_right]
  ring

/-- `robinForm T κ u (c • v)` equals `c * robinForm T κ u v`. -/
theorem robinForm_smul_right (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ) (c : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) :
    robinForm T κ u (c • v) = c * robinForm T κ u v := by
  simp only [robinForm, map_smul, real_inner_smul_right, dirichletForm_smul_right]
  ring

/-- Boundedness of the Robin form: `|a(u,v)| ≤ (dim E + |κ| ‖T‖²) ‖u‖ ‖v‖`. -/
theorem abs_robinForm_le (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) :
    |robinForm T κ u v| ≤ ((Module.finrank ℝ E : ℝ) + |κ| * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by
  unfold robinForm
  calc |dirichletForm u v + κ * ⟪T u, T v⟫_ℝ|
      ≤ |dirichletForm u v| + |κ| * |⟪T u, T v⟫_ℝ| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (Module.finrank ℝ E : ℝ) * ‖u‖ * ‖v‖ + |κ| * ((‖T‖ * ‖u‖) * (‖T‖ * ‖v‖)) := by
        gcongr
        · exact abs_dirichletForm_le u v
        · exact (abs_real_inner_le_norm _ _).trans (by gcongr <;> exact T.le_opNorm _)
    _ = ((Module.finrank ℝ E : ℝ) + |κ| * ‖T‖ ^ 2) * ‖u‖ * ‖v‖ := by ring

/-- The Robin form as a continuous bilinear map. -/
noncomputable def robinBilin (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => robinForm T κ u v
          map_add' := robinForm_add_right T κ u
          map_smul' := fun c v => by simp [robinForm_smul_right] }
      map_add' := fun u u' => LinearMap.ext fun v => robinForm_add_left T κ u u' v
      map_smul' := fun c u => LinearMap.ext fun v => by simp [robinForm_smul_left] }
    ((Module.finrank ℝ E : ℝ) + |κ| * ‖T‖ ^ 2)
    (fun u v => by
      show ‖robinForm T κ u v‖ ≤ _
      rw [Real.norm_eq_abs]
      exact abs_robinForm_le T κ u v)

/-- `robinBilin T κ u v` equals `robinForm T κ u v`. -/
@[simp] theorem robinBilin_apply (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (u v : WkpSpace volume Ω 2 1 ℝ) :
    robinBilin T κ u v = robinForm T κ u v := rfl

/-- **Boundary Poincaré inequality** (given material): `‖v‖²_{H¹} ≤ C (∫_Ω |Dv|² + ‖Tv‖²_Γ)`. -/
def BoundaryPoincare (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (C : ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, ‖v‖ ^ 2 ≤ C * (dirichletEnergy v + ‖T v‖ ^ 2)

/-- **Coercivity** of the Robin form for `κ > 0` under the boundary Poincaré inequality:
`a(v,v) ≥ (min 1 κ / C) ‖v‖²`. -/
theorem robinBilin_isCoercive (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) {κ C : ℝ} (hκ : 0 < κ)
    (hC : 0 < C)
    (hP : BoundaryPoincare T C) : IsCoercive (robinBilin T κ) := by
  refine ⟨min 1 κ / C, div_pos (lt_min one_pos hκ) hC, fun v => ?_⟩
  refine le_of_le_of_eq ?_ (robinBilin_apply T κ v v).symm
  rw [robinForm, dirichletForm_self, real_inner_self_eq_norm_sq]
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

/-- **Weak solution of the Robin problem** with right-hand side `ℓ ∈ (H¹(Ω))*`:
`a(u, v) = ℓ v` for all `v ∈ H¹(Ω)`. -/
def IsRobinWeakSolution (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (κ : ℝ)
    (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ)
    (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, robinForm T κ u v = ℓ v

/-- **Existence and uniqueness (Lax–Milgram).** -/
theorem existsUnique_robinWeakSolution (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) {κ C : ℝ} (hκ : 0 < κ)
    (hC : 0 < C) (hP : BoundaryPoincare T C) (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsRobinWeakSolution T κ ℓ u :=
  (robinBilin_isCoercive T hκ hC hP).existsUnique_forall_eq ℓ

/-- The right-hand side `ℓ v = ∫_Ω f v + ⟪g, Tv⟫_Γ` for `f ∈ L²(Ω)`, `g ∈ Γ`. -/
noncomputable def robinRHS (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (g : Γ) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  l2RHS f + traceRHS T g

/-- `robinRHS T f g v` equals `⟪f, v.toLp⟫_ℝ + ⟪g, T v⟫_ℝ`. -/
theorem robinRHS_apply (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (g : Γ)
    (v : WkpSpace volume Ω 2 1 ℝ) : robinRHS T f g v = ⟪f, v.toLp⟫_ℝ + ⟪g, T v⟫_ℝ :=
  rfl

end Elliptic

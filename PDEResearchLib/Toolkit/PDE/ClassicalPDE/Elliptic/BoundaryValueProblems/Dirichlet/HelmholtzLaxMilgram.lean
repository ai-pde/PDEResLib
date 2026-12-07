import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.DirichletPrinciple
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.LaxMilgramVariants
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Zero

/-!
# The Helmholtz form `∫ Du·Dv + K ∫ uv` on `H¹(Ω)` and its Lax–Milgram problems

For an open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` and `K ∈ ℝ` the bilinear form of the operator
`−Δ + K` on `H¹(Ω) = WkpSpace volume Ω 2 1 ℝ` is

  `a_K(u, v) = ∫_Ω Du·Dv dx + K ∫_Ω u v dx = dirichletForm u v + K ⟪u, v⟫_{L²}`.

* `helmholtzForm K`, its bilinearity, the bound `|a_K(u,v)| ≤ (d + |K|)‖u‖‖v‖`, the packaged
  continuous bilinear map `helmholtzBilin K`, and `helmholtzForm_self : a_K(v,v) = ∫|Dv|² + K∫v²`.
* **Neumann-type problems** (`K > 0`): `a_K` is coercive on all of `H¹(Ω)` with constant
  `min 1 K` (`helmholtzBilin_isCoercive`), so for every `ℓ ∈ (H¹(Ω))*` there is a unique
  `u ∈ H¹(Ω)` with `a_K(u, v) = ℓ(v)` for all `v ∈ H¹(Ω)` (`existsUnique_helmholtzNeumann`). With
  a bounded trace operator `T : H¹(Ω) →L Γ` (`Γ` a Hilbert space modelling `L²(∂Ω)`) and
  `ℓ(v) = ⟪g, Tv⟫_Γ` this is the weak Neumann problem `u − Δu = 0`, `∂_ν u = g` when `K = 1`.
* **Dirichlet problems with boundary data** (`K ≥ 0`, `Ω` bounded, `d ≥ 1`): `a_K` is coercive
  on `H¹₀(Ω)` by the Poincaré inequality (`helmholtzForm_coercive_on_H1Zero`), so for
  `u_D ∈ H¹(Ω)` and `ℓ ∈ (H¹(Ω))*` there is a unique `u ∈ H¹(Ω)` with `u − u_D ∈ H¹₀(Ω)` and
  `a_K(u, φ) = ℓ(φ)` for all `φ ∈ H¹₀(Ω)` (`existsUnique_helmholtzDirichlet`): the weak
  formulation of `−Δu + Ku = F` in `Ω`, `u = u_D` on `∂Ω`.
-/

open MeasureTheory InnerProductSpace TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

section Euclidean

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Helmholtz form `a_K(u,v) = ∫ Du·Dv + K ∫ u v` on `H¹(Ω)`. -/
noncomputable def helmholtzForm (K : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) : ℝ :=
  dirichletForm u v + K * ⟪u.toLp, v.toLp⟫_ℝ

/-- `helmholtzForm K` is symmetric in its last two arguments. -/
theorem helmholtzForm_comm (K : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K u v = helmholtzForm K v u := by
  simp only [helmholtzForm, dirichletForm_comm u v, real_inner_comm]

/-- `helmholtzForm` preserves addition in the second argument. -/
theorem helmholtzForm_add_right (K : ℝ) (u v v' : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K u (v + v') = helmholtzForm K u v + helmholtzForm K u v' := by
  simp only [helmholtzForm, WkpSpace.toLp_add, inner_add_right, dirichletForm_add_right]
  ring

/-- `helmholtzForm K u (c • v)` equals `c * helmholtzForm K u v`. -/
theorem helmholtzForm_smul_right (K : ℝ) (c : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K u (c • v) = c * helmholtzForm K u v := by
  simp only [helmholtzForm, WkpSpace.toLp_smul, real_inner_smul_right, dirichletForm_smul_right]
  ring

/-- `helmholtzForm` preserves addition in the first argument. -/
theorem helmholtzForm_add_left (K : ℝ) (u u' v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K (u + u') v = helmholtzForm K u v + helmholtzForm K u' v := by
  rw [helmholtzForm_comm K (u + u') v, helmholtzForm_add_right, helmholtzForm_comm K v u,
    helmholtzForm_comm K v u']

/-- `helmholtzForm K (c • u) v` equals `c * helmholtzForm K u v`. -/
theorem helmholtzForm_smul_left (K : ℝ) (c : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K (c • u) v = c * helmholtzForm K u v := by
  rw [helmholtzForm_comm K (c • u) v, helmholtzForm_smul_right, helmholtzForm_comm K v u]

/-- `helmholtzForm` preserves subtraction in the first argument. -/
theorem helmholtzForm_sub_left (K : ℝ) (u u' v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K (u - u') v = helmholtzForm K u v - helmholtzForm K u' v := by
  have h := helmholtzForm_add_left K (u - u') u' v
  rw [sub_add_cancel] at h
  linarith

/-- `a_K(v,v) = ∫|Dv|² + K ‖v‖²_{L²}`. -/
theorem helmholtzForm_self (K : ℝ) (v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzForm K v v = dirichletEnergy v + K * ‖v.toLp‖ ^ 2 := by
  rw [helmholtzForm, dirichletForm_self, real_inner_self_eq_norm_sq]

/-- Boundedness: `|a_K(u,v)| ≤ (d + |K|) ‖u‖ ‖v‖`. -/
theorem abs_helmholtzForm_le (K : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    |helmholtzForm K u v| ≤ ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by
  unfold helmholtzForm
  calc |dirichletForm u v + K * ⟪u.toLp, v.toLp⟫_ℝ|
      ≤ |dirichletForm u v| + |K * ⟪u.toLp, v.toLp⟫_ℝ| := abs_add_le _ _
    _ = |dirichletForm u v| + |K| * |⟪u.toLp, v.toLp⟫_ℝ| := by rw [abs_mul]
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖u.toLp‖ * ‖v.toLp‖) := by
        gcongr
        · exact (abs_dirichletForm_le u v).trans_eq (by rw [finrank_euclideanSpace])
        · exact abs_real_inner_le_norm _ _
    _ ≤ (Fintype.card (Fin d) : ℝ) * ‖u‖ * ‖v‖ + |K| * (‖u‖ * ‖v‖) := by
        gcongr
        · exact u.norm_toLp_le
        · exact v.norm_toLp_le
    _ = ((Fintype.card (Fin d) : ℝ) + |K|) * ‖u‖ * ‖v‖ := by ring

/-- The Helmholtz form as a continuous bilinear map on `H¹(Ω)`. -/
noncomputable def helmholtzBilin (K : ℝ) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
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

/-- `helmholtzBilin (Ω := Ω) K u v` equals `helmholtzForm K u v`. -/
@[simp] theorem helmholtzBilin_apply (K : ℝ) (u v : WkpSpace volume Ω 2 1 ℝ) :
    helmholtzBilin (Ω := Ω) K u v = helmholtzForm K u v := rfl

/-! ### Neumann-type problems: `K > 0` -/

/-- For `K > 0`, `a_K(v,v) ≥ min 1 K ‖v‖²_{H¹}` on all of `H¹(Ω)`. -/
theorem helmholtzBilin_isCoercive {K : ℝ} (hK : 0 < K) :
    IsCoercive (helmholtzBilin (Ω := Ω) K) := by
  refine ⟨min 1 K, lt_min one_pos hK, fun v => ?_⟩
  refine le_of_le_of_eq ?_ (helmholtzBilin_apply K v v).symm
  rw [helmholtzForm_self]
  have hDE := dirichletEnergy_nonneg v
  have hL : (0 : ℝ) ≤ ‖v.toLp‖ ^ 2 := sq_nonneg _
  have h1 : min 1 K * dirichletEnergy v ≤ 1 * dirichletEnergy v :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hDE
  have h2 : min 1 K * ‖v.toLp‖ ^ 2 ≤ K * ‖v.toLp‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hL
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  calc min 1 K * ‖v‖ * ‖v‖ = min 1 K * ‖v‖ ^ 2 := by ring
    _ = min 1 K * ‖v.toLp‖ ^ 2 + min 1 K * dirichletEnergy v := by rw [hn]; ring
    _ ≤ dirichletEnergy v + K * ‖v.toLp‖ ^ 2 := by linarith

/-- **Weak solution of the Neumann-type problem** `−Δu + Ku = ℓ` (natural boundary condition):
`a_K(u, v) = ℓ(v)` for all `v ∈ H¹(Ω)`. -/
def IsHelmholtzNeumannWeakSolution (K : ℝ) (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ)
    (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, helmholtzForm K u v = ℓ v

/-- **Existence and uniqueness (Lax–Milgram)** for `K > 0` and any `ℓ ∈ (H¹(Ω))*`. -/
theorem existsUnique_helmholtzNeumann {K : ℝ} (hK : 0 < K) (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsHelmholtzNeumannWeakSolution K ℓ u :=
  (helmholtzBilin_isCoercive (Ω := Ω) hK).existsUnique_forall_eq ℓ

/-! ### Dirichlet problems with boundary data: `K ≥ 0`, `Ω` bounded -/

/-- **Coercivity on `H¹₀(Ω)` for `K ≥ 0`** (Poincaré): `a_K(v,v) ≥ ∫|Dv|² ≥ ‖v‖²/(1 + C_P)`. -/
theorem helmholtzForm_coercive_on_H1Zero {K Cp : ℝ} (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hPoincare : ∀ u : H1Zero volume Ω ℝ,
      ‖u.1.toLp‖ ^ 2 ≤ Cp * ‖u.1.derivLp 1 le_rfl‖ ^ 2)
    (v : WkpSpace volume Ω 2 1 ℝ) (hv : v ∈ WkpZero volume Ω 2 1 ℝ) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzForm K v v := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hP : ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v := by
    rw [dirichletEnergy_eq_norm_derivLp_sq]
    exact hPoincare ⟨v, hv⟩
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hDE := dirichletEnergy_nonneg v
  have hL : (0 : ℝ) ≤ ‖v.toLp‖ ^ 2 := sq_nonneg _
  rw [helmholtzForm_self]
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp
    _ ≤ dirichletEnergy v + K * ‖v.toLp‖ ^ 2 := by nlinarith [mul_nonneg hK hL]

/-- **Weak solution of the Dirichlet problem with boundary data** `u_D ∈ H¹(Ω)`:
`u ∈ H¹(Ω)`, `u − u_D ∈ H¹₀(Ω)`, and `a_K(u, φ) = ℓ(φ)` for all `φ ∈ H¹₀(Ω)`. -/
def IsHelmholtzDirichletWeakSolution (K : ℝ) (uD : WkpSpace volume Ω 2 1 ℝ)
    (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  u - uD ∈ WkpZero volume Ω 2 1 ℝ ∧ ∀ φ ∈ WkpZero volume Ω 2 1 ℝ, helmholtzForm K u φ = ℓ φ

/-- **Existence and uniqueness (Lax–Milgram with an affine constraint)** for `K ≥ 0` on a bounded
domain (`d ≥ 1`), for every boundary datum `u_D ∈ H¹(Ω)` and every `ℓ ∈ (H¹(Ω))*`. -/
theorem existsUnique_helmholtzDirichlet [NeZero d]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {K : ℝ} (hK : 0 ≤ K)
    (uD : WkpSpace volume Ω 2 1 ℝ) (ℓ : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, IsHelmholtzDirichletWeakSolution K uD ℓ u := by
  obtain ⟨Cp, hCp, hPoincare⟩ := HkZero.exists_norm_toLp_sq_le_of_isBounded (μ := volume)
    (F := ℝ) hb
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  exact existsUnique_of_isCoercive_on (helmholtzBilin (Ω := Ω) K) (WkpZero volume Ω 2 1 ℝ)
    isClosed_WkpZero (by positivity)
    (fun v hv => helmholtzForm_coercive_on_H1Zero hK hCp.le hPoincare v hv) uD ℓ

end Euclidean

/-! ### Right-hand sides on a general space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- The right-hand side `ℓ(v) = ⟪g, Tv⟫_Γ` given by boundary data `g ∈ Γ` through a bounded trace
operator `T : H¹(Ω) →L Γ`. -/
noncomputable def traceRHS {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ) : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  (innerSL ℝ g).comp T

/-- `traceRHS T g v` equals `⟪g, T v⟫_ℝ`. -/
theorem traceRHS_apply {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ) (v : WkpSpace volume Ω 2 1 ℝ) :
    traceRHS T g v = ⟪g, T v⟫_ℝ := rfl

/-- The right-hand side `ℓ(φ) = ⟪f, φ⟫_{L²}` for `f ∈ L²(Ω)`. -/
noncomputable def l2RHS (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  (innerSL ℝ f).comp (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)

/-- `l2RHS f v` equals `⟪f, v.toLp⟫_ℝ`. -/
theorem l2RHS_apply (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (v : WkpSpace volume Ω 2 1 ℝ) : l2RHS f v = ⟪f, v.toLp⟫_ℝ := rfl

end General

end Elliptic

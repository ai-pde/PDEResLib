import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Dirichlet.HelmholtzLaxMilgram
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Compactness.Constancy

/-!
# The weak Neumann problem `−Δu = f`, `∂_νu = g` on the mean-zero subspace of `H¹(Ω)`

For a bounded open set `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)`, the weak formulation of the Neumann
problem is: find `u ∈ H¹(Ω) = WkpSpace volume Ω 2 1 ℝ` with

  `∫_Ω Du·Dv dx = ∫_Ω f v dx + ∫_{∂Ω} g v dS`  for all `v ∈ H¹(Ω)`,

where the boundary term is modelled abstractly through a bounded trace operator
`T : H¹(Ω) →L Γ` into a Hilbert space `Γ` (a model of `L²(∂Ω)`) and `g ∈ Γ`:
`IsNeumannWeakSolution f T g u : ∀ v, dirichletForm u v = ⟪f, v⟫_{L²} + ⟪g, T v⟫_Γ`.

* `meanCLM hb : H¹(Ω) →L ℝ`, `v ↦ ∫_Ω v dx`, and the **mean-zero subspace**
  `meanZero hb = ker (meanCLM hb)`, a closed subspace (`isClosed_meanZero`).
* `oneH1 hb`: the constant function `1 ∈ H¹(Ω)`; `dirichletForm (oneH1 hb) v = 0`.
* `existsUnique_neumannWeakSolution_meanZero`: under the **mean-zero Poincaré inequality**
  `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on `meanZero hb` (taken as a hypothesis, as the source problem allows)
  and the **compatibility condition** `∫_Ω f + ∫_{∂Ω} g = 0` (abstractly
  `⟪f, 1⟫_{L²} + ⟪g, T 1⟫_Γ = 0`), there is exactly one mean-zero weak solution. Proof:
  Lax–Milgram on the closed subspace `V = meanZero hb` (the Dirichlet form is coercive on `V` by
  Poincaré), then extension of the identity from `V` to all of `H¹(Ω)` by decomposing
  `v = v₀ + c·1` with `v₀ ∈ V` and using compatibility.
* `IsNeumannWeakSolution.sub_ae_eq_const`: **uniqueness up to constants** — two weak solutions
  on a connected `Ω` differ by an a.e. constant (zero weak gradient ⇒ constant,
  `WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero`).
-/

open MeasureTheory Filter TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### The mean functional and the mean-zero subspace -/

/-- `L²(Ω)` has finite total mass for bounded `Ω`. -/
theorem isFiniteMeasure_restrict_of_isBounded
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  isFiniteMeasure_restrict.2 hb.measure_lt_top.ne

/-- The constant function `1 ∈ L²(Ω)` (`Ω` bounded). -/
noncomputable def oneL2 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  haveI := isFiniteMeasure_restrict_of_isBounded hb
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ)

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then the underlying function of `oneL2
hb` agrees with the map `fun _ => (1 : ℝ)` almost everywhere with respect to `volume.restrict (Ω :
Set (EuclideanSpace ℝ (Fin d)))`. -/
theorem oneL2_coeFn (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ⇑(oneL2 hb) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ => (1 : ℝ) := by
  refine indicatorConstLp_coeFn.trans (Eventually.of_forall fun x => ?_)
  simp

/-- `⟪1, f⟫_{L²} = ∫_Ω f`. -/
theorem inner_oneL2 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪oneL2 hb, f⟫_ℝ = ∫ x in Ω, f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneL2_coeFn hb] with x hx
  rw [hx]
  simp

/-- The **mean functional** `v ↦ ∫_Ω v dx` on `H¹(Ω)`. -/
noncomputable def meanCLM (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  (innerSL ℝ (oneL2 hb)).comp (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `meanCLM hb v` is the integral `∫ x
in Ω, v x`. -/
theorem meanCLM_apply (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : WkpSpace volume Ω 2 1 ℝ) : meanCLM hb v = ∫ x in Ω, v x := by
  show ⟪oneL2 hb, v.toLp⟫_ℝ = _
  rw [inner_oneL2]

/-- The **mean-zero subspace** `V = {v ∈ H¹(Ω) : ∫_Ω v = 0}`. -/
noncomputable def meanZero (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Submodule ℝ (WkpSpace volume Ω 2 1 ℝ) :=
  LinearMap.ker (meanCLM hb : WkpSpace volume Ω 2 1 ℝ →ₗ[ℝ] ℝ)

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `v` belongs to `meanZero hb` if and
only if `∫ x in Ω, v x` vanishes. -/
theorem mem_meanZero_iff (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : WkpSpace volume Ω 2 1 ℝ) : v ∈ meanZero hb ↔ ∫ x in Ω, v x = 0 := by
  rw [meanZero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, meanCLM_apply]

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `(meanZero hb : Set (WkpSpace
volume Ω 2 1 ℝ))` is closed. -/
theorem isClosed_meanZero (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsClosed (meanZero hb : Set (WkpSpace volume Ω 2 1 ℝ)) :=
  (meanCLM hb).isClosed_ker

/-! ### The constant function `1 ∈ H¹(Ω)` -/

/-- Constants belong to `H¹(Ω)` for bounded `Ω`. -/
theorem memWkp_const (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c : ℝ) :
    MemWkp volume Ω 2 1 (fun _ : EuclideanSpace ℝ (Fin d) => c) :=
  haveI := isFiniteMeasure_restrict_of_isBounded hb
  memWkp_one_iff.2 ⟨memLp_const c, 0, hasWeakFDeriv_const c,
    MemLp.zero (ε := EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)⟩

/-- The constant function `1` as an element of `H¹(Ω)`. -/
noncomputable def oneH1 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    WkpSpace volume Ω 2 1 ℝ :=
  WkpSpace.ofMemWkp (memWkp_const hb 1)

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then the underlying function of `oneH1
hb` agrees with the map `fun _ => (1 : ℝ)` almost everywhere with respect to `volume.restrict (Ω :
Set (EuclideanSpace ℝ (Fin d)))`. -/
theorem oneH1_coeFn (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ⇑(oneH1 hb) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ => (1 : ℝ) :=
  WkpSpace.coeFn_ofMemWkp _

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `(oneH1 hb).partialDerivLp i
le_rfl` vanishes. -/
theorem partialDerivLp_oneH1 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) : (oneH1 hb).partialDerivLp i le_rfl = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [(oneH1 hb).coeFn_partialDerivLp_eq_weakFDeriv i le_rfl,
    weakFDeriv_congr_ae (oneH1_coeFn hb), weakFDeriv_ae_eq_fderiv (contDiffOn_const (c := (1 : ℝ)))]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `dirichletForm (oneH1 hb) v`
vanishes. -/
theorem dirichletForm_oneH1_left (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : WkpSpace volume Ω 2 1 ℝ) : dirichletForm (oneH1 hb) v = 0 := by
  simp [dirichletForm_eq_sum, partialDerivLp_oneH1]

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `dirichletForm v (oneH1 hb)`
vanishes. -/
theorem dirichletForm_oneH1_right (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : WkpSpace volume Ω 2 1 ℝ) : dirichletForm v (oneH1 hb) = 0 := by
  rw [dirichletForm_comm, dirichletForm_oneH1_left]

/-- `∫_Ω 1 = |Ω|`. -/
theorem meanCLM_oneH1 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    meanCLM hb (oneH1 hb) = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
  rw [meanCLM_apply, integral_congr_ae (oneH1_coeFn hb), integral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply_univ]

/-- If `(Ω : Set (EuclideanSpace ℝ (Fin d)))` is bounded, then `(volume (Ω : Set (EuclideanSpace ℝ
(Fin d)))).toReal` is positive. -/
theorem volume_toReal_pos (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal :=
  ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne

/-! ### The weak Neumann problem -/

variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

/-- **Weak solution of the Neumann problem** `−Δu = f` in `Ω`, `∂_νu = g` on `∂Ω`:
`u ∈ H¹(Ω)` with `∫_Ω Du·Dv = ∫_Ω f v + ∫_{∂Ω} g v dS` for all `v ∈ H¹(Ω)`, the boundary
integral being `⟪g, T v⟫_Γ` for the trace operator `T`. -/
def IsNeumannWeakSolution (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ) (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, dirichletForm u v = ⟪f, v.toLp⟫_ℝ + ⟪g, T v⟫_ℝ

/-- The right-hand side `ℓ(v) = ∫_Ω f v + ∫_{∂Ω} g v dS` as a bounded functional on `H¹(Ω)`. -/
noncomputable def neumannRHS
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ) : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ :=
  l2RHS f + traceRHS T g

/-- `neumannRHS f T g v` equals `⟪f, v.toLp⟫_ℝ + ⟪g, T v⟫_ℝ`. -/
theorem neumannRHS_apply (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ) (v : WkpSpace volume Ω 2 1 ℝ) :
    neumannRHS f T g v = ⟪f, v.toLp⟫_ℝ + ⟪g, T v⟫_ℝ :=
  rfl

/-- **Coercivity of the Dirichlet form on the mean-zero subspace** under the mean-zero Poincaré
inequality: `E(v) ≥ ‖v‖²_{H¹}/(1 + C_P)` for `v ∈ V`. -/
theorem dirichletForm_coercive_on_meanZero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ meanZero hb, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (v : WkpSpace volume Ω 2 1 ℝ) (hv : v ∈ meanZero hb) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzBilin (Ω := Ω) 0 v v := by
  rw [helmholtzBilin_apply, helmholtzForm_self, zero_mul, add_zero]
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hP' := hP v hv
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp

/-- **Existence and uniqueness of the mean-zero weak solution** of the Neumann problem, under the
mean-zero Poincaré inequality and the compatibility condition `∫_Ω f + ∫_{∂Ω} g = 0`
(`⟪f, 1⟫ + ⟪g, T 1⟫ = 0`). -/
theorem existsUnique_neumannWeakSolution_meanZero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ meanZero hb, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ) (g : Γ)
    (hcompat : ⟪f, (oneH1 hb).toLp⟫_ℝ + ⟪g, T (oneH1 hb)⟫_ℝ = 0) :
    ∃! u : WkpSpace volume Ω 2 1 ℝ, u ∈ meanZero hb ∧ IsNeumannWeakSolution f T g u := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  obtain ⟨u, ⟨hu_mem, hu_V⟩, huniq⟩ := existsUnique_of_isCoercive_on (helmholtzBilin (Ω := Ω) 0)
    (meanZero hb) (isClosed_meanZero hb) (by positivity : (0 : ℝ) < 1 / (1 + Cp))
    (fun v hv => dirichletForm_coercive_on_meanZero hb hCp hP v hv) 0 (neumannRHS f T g)
  rw [sub_zero] at hu_mem
  have hℓ1 : neumannRHS f T g (oneH1 hb) = 0 := by rw [neumannRHS_apply]; exact hcompat
  have hvol : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal ≠ 0 :=
    (volume_toReal_pos hb hne).ne'
  -- the identity for all test functions
  have hu_all : IsNeumannWeakSolution f T g u := by
    intro v
    set c : ℝ := meanCLM hb v / (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal with hc
    set v₀ : WkpSpace volume Ω 2 1 ℝ := v - c • oneH1 hb with hv₀
    have hv₀_mem : v₀ ∈ meanZero hb := by
      show v₀ ∈ LinearMap.ker (meanCLM hb : WkpSpace volume Ω 2 1 ℝ →ₗ[ℝ] ℝ)
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hv₀, map_sub, map_smul, smul_eq_mul,
        meanCLM_oneH1, hc, div_mul_cancel₀ _ hvol, sub_self]
    have hv_dec : v = v₀ + c • oneH1 hb := by rw [hv₀]; abel
    have h₀ := hu_V v₀ hv₀_mem
    rw [helmholtzBilin_apply, helmholtzForm, zero_mul, add_zero] at h₀
    rw [← neumannRHS_apply, hv_dec, dirichletForm_add_right, dirichletForm_smul_right,
      dirichletForm_oneH1_right, mul_zero, add_zero, map_add, map_smul, hℓ1, smul_zero, add_zero]
    exact h₀
  refine ⟨u, ⟨hu_mem, hu_all⟩, fun u' ⟨hu'_mem, hu'⟩ => ?_⟩
  refine huniq u' ⟨by rw [sub_zero]; exact hu'_mem, fun φ _ => ?_⟩
  rw [helmholtzBilin_apply, helmholtzForm, zero_mul, add_zero, neumannRHS_apply]
  exact hu' φ

/-- `dirichletForm (u − u') v = dirichletForm u v − dirichletForm u' v`. -/
theorem dirichletForm_sub_left (u u' v : WkpSpace volume Ω 2 1 ℝ) :
    dirichletForm (u - u') v = dirichletForm u v - dirichletForm u' v := by
  simp only [dirichletForm_eq_sum, WkpSpace.partialDerivLp_sub, inner_sub_left,
    Finset.sum_sub_distrib]

/-- **Uniqueness up to constants**: on a connected `Ω`, two weak solutions of the Neumann problem
differ by an a.e. constant. -/
theorem IsNeumannWeakSolution.sub_ae_eq_const
    (hΩc : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {T : WkpSpace volume Ω 2 1 ℝ →L[ℝ] Γ} {g : Γ} {u₁ u₂ : WkpSpace volume Ω 2 1 ℝ}
    (h₁ : IsNeumannWeakSolution f T g u₁) (h₂ : IsNeumannWeakSolution f T g u₂) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (u₁ - u₂ : WkpSpace volume Ω 2 1 ℝ) x = C := by
  set w : WkpSpace volume Ω 2 1 ℝ := u₁ - u₂ with hw
  have hzero : ∀ v : WkpSpace volume Ω 2 1 ℝ, dirichletForm w v = 0 := by
    intro v
    rw [hw, dirichletForm_sub_left, h₁ v, h₂ v, sub_self]
  have hE : ‖w.derivLp 1 le_rfl‖ ^ 2 = 0 := by
    rw [← dirichletEnergy_eq_norm_derivLp_sq, ← dirichletForm_self]; exact hzero w
  exact WkpSpace.exists_ae_eq_const_of_derivLp_eq_zero hΩc le_rfl
    (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hE))

end Elliptic

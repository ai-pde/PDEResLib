import PDE.Equations.Elliptic.HelmholtzLaxMilgram
import PDE.Equations.Elliptic.PoissonWeakSolution
import PDE.FunctionSpaces.SobolevSpace.BoundedDomainSmoothElements
import PDE.FunctionSpaces.SobolevSpace.ConstantOfZeroGradient

/-!
# The weak Neumann problem `−Δu = f`, `∂_νu = g` on the mean-zero subspace of `H¹(U)`

For a bounded open set `U ⊆ ℝᵈ`, the weak formulation of the Neumann problem is: find
`u ∈ H¹(U)` with

  `∫_U Du·Dv dx = ∫_U f v dx + ∫_{∂U} g v dS`  for all `v ∈ H¹(U)`,

where the boundary term is modelled abstractly through a bounded trace operator
`T : H¹(U) →L Γ` into a Hilbert space `Γ` (a model of `L²(∂U)`) and `g ∈ Γ`:
`IsNeumannWeakSolution f T g u : ∀ v, dirichletForm u v = ⟪f, v⟫_{L²} + ⟪g, T v⟫_Γ`.

* `meanCLM hb : H¹(U) →L ℝ`, `v ↦ ∫_U v dx`, and the **mean-zero subspace**
  `meanZero hb = ker (meanCLM hb)`, a closed subspace (`isClosed_meanZero`).
* `oneH1 hb`: the constant function `1 ∈ H¹(U)`; `dirichletForm (oneH1 hb) v = 0`.
* `existsUnique_neumannWeakSolution_meanZero`: under the **mean-zero Poincaré inequality**
  `‖v‖²_{L²} ≤ C_P ∫|Dv|²` on `meanZero hb` (taken as a hypothesis, as the source problem allows)
  and the **compatibility condition** `∫_U f + ∫_{∂U} g = 0` (abstractly
  `⟪f, 1⟫_{L²} + ⟪g, T 1⟫_Γ = 0`), there is exactly one mean-zero weak solution. Proof:
  Lax–Milgram on the closed subspace `V = meanZero hb` (the Dirichlet form is coercive on `V` by
  Poincaré), then extension of the identity from `V` to all of `H¹(U)` by decomposing
  `v = v₀ + c·1` with `v₀ ∈ V` and using compatibility.
* `IsNeumannWeakSolution.sub_ae_eq_const`: **uniqueness up to constants** — two weak solutions
  on a connected `U` differ by an a.e. constant (zero weak gradient ⇒ constant).
-/

open MeasureTheory Filter Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### The mean functional and the mean-zero subspace -/

/-- The constant function `1 ∈ L²(U)` (`U` bounded). -/
noncomputable def oneL2 (hb : Bornology.IsBounded U) : Lp ℝ 2 (μU d U) :=
  indicatorConstLp 2 MeasurableSet.univ (measure_lt_top_of_isBounded hb).ne (1 : ℝ)

theorem oneL2_coeFn (hb : Bornology.IsBounded U) :
    ⇑(oneL2 hb) =ᵐ[μU d U] fun _ => (1 : ℝ) := by
  refine indicatorConstLp_coeFn.trans (Eventually.of_forall fun x => ?_)
  simp

/-- `⟪1, f⟫_{L²} = ∫_U f`. -/
theorem inner_oneL2 (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U)) :
    ⟪oneL2 hb, f⟫_ℝ = ∫ x, f x ∂(μU d U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneL2_coeFn hb] with x hx
  rw [hx]
  simp

/-- The **mean functional** `v ↦ ∫_U v dx` on `H¹(U)`. -/
noncomputable def meanCLM (hb : Bornology.IsBounded U) : HkU d 1 U hU →L[ℝ] ℝ :=
  (innerSL ℝ (oneL2 hb)).comp WkpU.toLpCLM

theorem meanCLM_apply (hb : Bornology.IsBounded U) (v : HkU d 1 U hU) :
    meanCLM hb v = ∫ x, v x ∂(μU d U) := by
  show ⟪oneL2 hb, WkpU.toLp v⟫_ℝ = _
  rw [inner_oneL2]
  exact integral_congr_ae (WkpU.memLp v).coeFn_toLp

/-- The **mean-zero subspace** `V = {v ∈ H¹(U) : ∫_U v = 0}`. -/
noncomputable def meanZero (hb : Bornology.IsBounded U) : Submodule ℝ (HkU d 1 U hU) :=
  LinearMap.ker (meanCLM (hU := hU) hb : HkU d 1 U hU →ₗ[ℝ] ℝ)

theorem mem_meanZero_iff (hb : Bornology.IsBounded U) (v : HkU d 1 U hU) :
    v ∈ meanZero hb ↔ ∫ x, v x ∂(μU d U) = 0 := by
  rw [meanZero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, meanCLM_apply]

theorem isClosed_meanZero (hb : Bornology.IsBounded U) :
    IsClosed (meanZero (hU := hU) hb : Set (HkU d 1 U hU)) :=
  (meanCLM (hU := hU) hb).isClosed_ker

/-! ### The constant function `1 ∈ H¹(U)` -/

/-- The constant function `1` as an element of `H¹(U)`. -/
noncomputable def oneH1 (hb : Bornology.IsBounded U) : HkU d 1 U hU := constClass hU hb 1

theorem oneH1_coeFn (hb : Bornology.IsBounded U) :
    ⇑(oneH1 (hU := hU) hb) =ᵐ[μU d U] fun _ => (1 : ℝ) :=
  constClass_coe hU hb 1

theorem gradComp_oneH1 (hb : Bornology.IsBounded U) (i : Fin d) :
    gradComp (oneH1 (hU := hU) hb) i = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ((WkpU.weakDeriv_memLp (oneH1 hb) 1 le_rfl (fun _ => i)).coeFn_toLp).trans ?_
  exact constClass_weakDeriv hU hb 1 i

theorem dirichletForm_oneH1_left (hb : Bornology.IsBounded U) (v : HkU d 1 U hU) :
    dirichletForm (oneH1 (hU := hU) hb) v = 0 := by
  simp [dirichletForm, gradComp_oneH1]

theorem dirichletForm_oneH1_right (hb : Bornology.IsBounded U) (v : HkU d 1 U hU) :
    dirichletForm v (oneH1 (hU := hU) hb) = 0 := by
  rw [dirichletForm_comm, dirichletForm_oneH1_left]

/-- `∫_U 1 = |U|`. -/
theorem meanCLM_oneH1 (hb : Bornology.IsBounded U) :
    meanCLM hb (oneH1 (hU := hU) hb) = (volume U).toReal := by
  rw [meanCLM_apply, integral_congr_ae (oneH1_coeFn hb), integral_const, smul_eq_mul, mul_one,
    measureReal_def, μU, Measure.restrict_apply_univ]

include hU in
theorem volume_toReal_pos (hb : Bornology.IsBounded U) (hne : U.Nonempty) :
    0 < (volume U).toReal :=
  ENNReal.toReal_pos (hU.measure_pos volume hne).ne' hb.measure_lt_top.ne

/-! ### The weak Neumann problem -/

variable {Γ : Type*} [NormedAddCommGroup Γ] [InnerProductSpace ℝ Γ]

/-- **Weak solution of the Neumann problem** `−Δu = f` in `U`, `∂_νu = g` on `∂U`:
`u ∈ H¹(U)` with `∫_U Du·Dv = ∫_U f v + ∫_{∂U} g v dS` for all `v ∈ H¹(U)`, the boundary
integral being `⟪g, T v⟫_Γ` for the trace operator `T`. -/
def IsNeumannWeakSolution (f : Lp ℝ 2 (μU d U)) (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ)
    (u : HkU d 1 U hU) : Prop :=
  ∀ v : HkU d 1 U hU, dirichletForm u v = ⟪f, WkpU.toLp v⟫_ℝ + ⟪g, T v⟫_ℝ

/-- The right-hand side `ℓ(v) = ∫_U f v + ∫_{∂U} g v dS` as a bounded functional on `H¹(U)`. -/
noncomputable def neumannRHS (f : Lp ℝ 2 (μU d U)) (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ) :
    HkU d 1 U hU →L[ℝ] ℝ :=
  l2RHS f + traceRHS T g

theorem neumannRHS_apply (f : Lp ℝ 2 (μU d U)) (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ)
    (v : HkU d 1 U hU) :
    neumannRHS f T g v = ⟪f, WkpU.toLp v⟫_ℝ + ⟪g, T v⟫_ℝ := by
  rw [neumannRHS, ContinuousLinearMap.add_apply, l2RHS_apply, traceRHS_apply]

/-- **Coercivity of the Dirichlet form on the mean-zero subspace** under the mean-zero Poincaré
inequality: `E(v) ≥ ‖v‖²_{H¹}/(1 + C_P)` for `v ∈ V`. -/
theorem dirichletForm_coercive_on_meanZero (hb : Bornology.IsBounded U) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ meanZero (hU := hU) hb, ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (v : HkU d 1 U hU) (hv : v ∈ meanZero hb) :
    1 / (1 + Cp) * ‖v‖ ^ 2 ≤ helmholtzBilin (hU := hU) 0 v v := by
  rw [helmholtzBilin_apply, helmholtzForm_self, zero_mul, add_zero]
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  have hn := norm_sq_eq_toLp_add_dirichletEnergy v
  have hP' := hP v hv
  have hkey : ‖v‖ ^ 2 ≤ (1 + Cp) * dirichletEnergy v := by rw [hn]; linarith
  calc 1 / (1 + Cp) * ‖v‖ ^ 2 ≤ 1 / (1 + Cp) * ((1 + Cp) * dirichletEnergy v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = dirichletEnergy v := by field_simp

/-- **Existence and uniqueness of the mean-zero weak solution** of the Neumann problem, under the
mean-zero Poincaré inequality and the compatibility condition `∫_U f + ∫_{∂U} g = 0`
(`⟪f, 1⟫ + ⟪g, T 1⟫ = 0`). -/
theorem existsUnique_neumannWeakSolution_meanZero (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ v ∈ meanZero (hU := hU) hb, ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v)
    (f : Lp ℝ 2 (μU d U)) (T : HkU d 1 U hU →L[ℝ] Γ) (g : Γ)
    (hcompat : ⟪f, WkpU.toLp (oneH1 (hU := hU) hb)⟫_ℝ + ⟪g, T (oneH1 hb)⟫_ℝ = 0) :
    ∃! u : HkU d 1 U hU, u ∈ meanZero hb ∧ IsNeumannWeakSolution f T g u := by
  have h1Cp : (0 : ℝ) < 1 + Cp := by linarith
  obtain ⟨u, ⟨hu_mem, hu_V⟩, huniq⟩ := existsUnique_of_isCoercive_on (helmholtzBilin (hU := hU) 0)
    (meanZero hb) (isClosed_meanZero hb) (by positivity : (0 : ℝ) < 1 / (1 + Cp))
    (fun v hv => dirichletForm_coercive_on_meanZero hb hCp hP v hv) 0 (neumannRHS f T g)
  rw [sub_zero] at hu_mem
  have hℓ1 : neumannRHS f T g (oneH1 hb) = 0 := by rw [neumannRHS_apply]; exact hcompat
  have hvol : (volume U).toReal ≠ 0 := (volume_toReal_pos (hU := hU) hb hne).ne'
  -- the identity for all test functions
  have hu_all : IsNeumannWeakSolution f T g u := by
    intro v
    set c : ℝ := meanCLM hb v / (volume U).toReal with hc
    set v₀ : HkU d 1 U hU := v - c • oneH1 hb with hv₀
    have hv₀_mem : v₀ ∈ meanZero hb := by
      show v₀ ∈ LinearMap.ker (meanCLM (hU := hU) hb : HkU d 1 U hU →ₗ[ℝ] ℝ)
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
theorem dirichletForm_sub_left (u u' v : WkpU d 1 2 U hU) :
    dirichletForm (u - u') v = dirichletForm u v - dirichletForm u' v := by
  rw [sub_eq_add_neg, dirichletForm_add_left, ← neg_one_smul ℝ u', dirichletForm_smul_left]
  ring

/-- **Uniqueness up to constants**: on a connected `U`, two weak solutions of the Neumann problem
differ by an a.e. constant. -/
theorem IsNeumannWeakSolution.sub_ae_eq_const (hUc : IsConnected U)
    {f : Lp ℝ 2 (μU d U)} {T : HkU d 1 U hU →L[ℝ] Γ} {g : Γ} {u₁ u₂ : HkU d 1 U hU}
    (h₁ : IsNeumannWeakSolution f T g u₁) (h₂ : IsNeumannWeakSolution f T g u₂) :
    ∃ C : ℝ, ∀ᵐ x ∂(μU d U), (u₁ - u₂ : HkU d 1 U hU) x = C := by
  set w : HkU d 1 U hU := u₁ - u₂ with hw
  have hzero : ∀ v : HkU d 1 U hU, dirichletForm w v = 0 := by
    intro v
    rw [hw, dirichletForm_sub_left, h₁ v, h₂ v, sub_self]
  have hE : dirichletEnergy w = 0 := by rw [← dirichletForm_self]; exact hzero w
  have hgrad : ∀ i : Fin d, gradComp w i = 0 := by
    intro i
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖gradComp w j‖)).mp hE i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsum)
  refine WkpU.exists_ae_eq_const_of_weakDeriv_zero hU hUc w fun i => ?_
  have h := Lp.eq_zero_iff_ae_eq_zero.mp (hgrad i)
  exact ((WkpU.weakDeriv_memLp w 1 le_rfl (fun _ => i)).coeFn_toLp).symm.trans h

end Elliptic

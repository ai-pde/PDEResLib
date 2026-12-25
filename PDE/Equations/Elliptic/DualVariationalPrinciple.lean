import PDE.Equations.Elliptic.PoissonWeakSolution

/-!
# The dual variational principle for Poisson's equation (Evans, Chapter 8, Problem 13)

For a bounded open set `U ⊆ ℝᵈ` and `f ∈ L²(U)`,

  `min_{w ∈ H¹₀(U)} ∫_U (½|Dw|² − f w) dx  =  max_{ξ ∈ L²(U;ℝᵈ), div ξ = f} (−½ ∫_U |ξ|² dx)`.

* the **primal energy** `I[w] = ½ ∫|Dw|² − ∫ f w` is `poissonEnergy f w`;
* a vector field `ξ ∈ L²(U;ℝᵈ)` is modelled componentwise, `ξ : Fin d → L²(U)`; the constraint
  `div ξ = f` is meant in the sense of distributions, `∫_U ξ · Dφ = −∫_U f φ` for all
  `φ ∈ C_c^∞(U)` (`HasWeakDivergence ξ f`), which extends to all test functions `w ∈ H¹₀(U)` by
  density (`HasWeakDivergence.sum_inner_gradComp`);
* the **dual energy** is `J[ξ] = −½ Σᵢ ‖ξᵢ‖²_{L²} = −½ ∫|ξ|²` (`dualEnergy ξ`).

Completing the square, `I[w] = ½ ∫|Dw + ξ|² + J[ξ] ≥ J[ξ]` for every admissible `ξ` and every
`w` (`dualEnergy_le_poissonEnergy`). If `u ∈ H¹₀(U)` is the weak solution of `−Δu = f`, then
`ξ = −Du` is admissible (`hasWeakDivergence_neg_grad`) and `I[u] = J[−Du]`
(`poissonEnergy_eq_dualEnergy_neg_grad`); hence both extrema are attained and equal
(`dual_variational_principle`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### The two energies and the admissibility constraint -/

/-- The energy `I[w] = ∫_U (½|Dw|² − f w) dx` of `w ∈ H¹₀(U)`. -/
noncomputable def poissonEnergy (f : Lp ℝ 2 (μU d U)) (w : H1U0 d U hU) : ℝ :=
  (1 / 2) * dirichletEnergy w.val - ⟪f, WkpU.toLp w.val⟫_ℝ

/-- The dual energy `J[ξ] = −½ ∫_U |ξ|² dx = −½ Σᵢ ‖ξᵢ‖²_{L²}` of `ξ ∈ L²(U;ℝᵈ)`. -/
noncomputable def dualEnergy (ξ : Fin d → Lp ℝ 2 (μU d U)) : ℝ :=
  -(1 / 2) * ∑ i, ‖ξ i‖ ^ 2

/-- **`div ξ = f` in the sense of distributions**: `∫_U ξ · Dφ dx = −∫_U f φ dx` for every
`φ ∈ C_c^∞(U)`. -/
def HasWeakDivergence (ξ : Fin d → Lp ℝ 2 (μU d U)) (f : Lp ℝ 2 (μU d U)) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℝ, φ ∈ Cc_inftyU d U →
    ∑ i, ∫ x, (ξ i : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1) ∂(μU d U)
      = -∫ x, (f : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U)

/-! ### Continuity of the gradient components and the `L²` part -/

/-- `w ↦ ∂ᵢw` is continuous `H¹(U) → L²(U)`. -/
theorem continuous_gradComp (i : Fin d) :
    Continuous (fun w : WkpU d 1 2 U hU => gradComp w i) := by
  have hLip : LipschitzWith 1 (fun w : WkpU d 1 2 U hU => gradComp w i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← gradComp_sub]
    exact WkpU.norm_derivtoLp_le (w₁ - w₂) 1 le_rfl (fun _ => i)
  exact hLip.continuous

/-- `w ↦ w` is continuous `H¹(U) → L²(U)`. -/
theorem continuous_toLp : Continuous (fun w : WkpU d 1 2 U hU => WkpU.toLp w) := by
  have hLip : LipschitzWith 1 (fun w : WkpU d 1 2 U hU => WkpU.toLp w) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← WkpU.toLp_sub]
    exact WkpU.norm_toLp_le (w₁ - w₂)
  exact hLip.continuous

/-! ### Pairings with test-function representatives -/

/-- For `w ∈ H¹(U)` a.e. equal to `φ ∈ C_c^∞(U)`: `∫_U ξᵢ ∂ᵢφ = ⟪ξᵢ, ∂ᵢw⟫_{L²}`. -/
theorem integral_mul_fderiv_eq_inner (ξ : Lp ℝ 2 (μU d U)) (w : WkpU d 1 2 U hU)
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (hw : ⇑w =ᵐ[μU d U] φ) (i : Fin d) :
    ∫ x, (ξ : (Fin d → ℝ) → ℝ) x * fderiv ℝ φ x (Pi.single i 1) ∂(μU d U)
      = ⟪ξ, gradComp w i⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradComp_ae_eq_of_repr w hφ hw i] with x hx
  rw [RCLike.inner_apply, RCLike.conj_to_real, hx]; ring

/-- For `w ∈ H¹(U)` a.e. equal to `φ ∈ C_c^∞(U)`: `∫_U f φ = ⟪f, w⟫_{L²}`. -/
theorem integral_mul_eq_inner_toLp (f : Lp ℝ 2 (μU d U)) (w : WkpU d 1 2 U hU)
    {φ : (Fin d → ℝ) → ℝ} (hw : ⇑w =ᵐ[μU d U] φ) :
    ∫ x, (f : (Fin d → ℝ) → ℝ) x * φ x ∂(μU d U) = ⟪f, WkpU.toLp w⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WkpU.memLp w).coeFn_toLp, hw] with x hx hx'
  rw [RCLike.inner_apply, RCLike.conj_to_real]
  have hx'' : (WkpU.toLp w : (Fin d → ℝ) → ℝ) x = φ x := hx.trans hx'
  rw [hx'']; ring

/-- **Extension of the constraint to `H¹₀(U)`**: if `div ξ = f` weakly then
`Σᵢ ⟪ξᵢ, ∂ᵢw⟫_{L²} = −⟪f, w⟫_{L²}` for every `w ∈ H¹₀(U)` (density of `C_c^∞(U)`). -/
theorem HasWeakDivergence.sum_inner_gradComp {ξ : Fin d → Lp ℝ 2 (μU d U)}
    {f : Lp ℝ 2 (μU d U)} (hξ : HasWeakDivergence ξ f) (w : H1U0 d U hU) :
    ∑ i, ⟪ξ i, gradComp w.val i⟫_ℝ = -⟪f, WkpU.toLp w.val⟫_ℝ := by
  have hclosed : IsClosed {v : WkpU d 1 2 U hU |
      ∑ i, ⟪ξ i, gradComp v i⟫_ℝ = -⟪f, WkpU.toLp v⟫_ℝ} := by
    refine isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun i _ =>
        (innerSL ℝ (ξ i)).continuous.comp (continuous_gradComp i)
    · exact ((innerSL ℝ f).continuous.comp continuous_toLp).neg
  have hbase : WkpU0.baseSet d 1 2 U hU ⊆
      {v : WkpU d 1 2 U hU | ∑ i, ⟪ξ i, gradComp v i⟫_ℝ = -⟪f, WkpU.toLp v⟫_ℝ} := by
    intro v ⟨φ, hφ, hv⟩
    show ∑ i, ⟪ξ i, gradComp v i⟫_ℝ = -⟪f, WkpU.toLp v⟫_ℝ
    rw [← integral_mul_eq_inner_toLp f v hv, ← hξ φ hφ]
    exact Finset.sum_congr rfl fun i _ => (integral_mul_fderiv_eq_inner (ξ i) v hφ hv i).symm
  exact closure_minimal hbase hclosed w.property

/-! ### The weak inequality `J[ξ] ≤ I[w]` -/

/-- **Completing the square**: for admissible `ξ` (`div ξ = f`) and any `w ∈ H¹₀(U)`,
`I[w] = ½ Σᵢ ‖∂ᵢw + ξᵢ‖² + J[ξ]`. -/
theorem poissonEnergy_eq_of_hasWeakDivergence {ξ : Fin d → Lp ℝ 2 (μU d U)}
    {f : Lp ℝ 2 (μU d U)} (hξ : HasWeakDivergence ξ f) (w : H1U0 d U hU) :
    poissonEnergy f w = (1 / 2) * (∑ i, ‖gradComp w.val i + ξ i‖ ^ 2) + dualEnergy ξ := by
  have h := hξ.sum_inner_gradComp w
  have hexp : ∑ i, ‖gradComp w.val i + ξ i‖ ^ 2
      = dirichletEnergy w.val + 2 * ∑ i, ⟪ξ i, gradComp w.val i⟫_ℝ + ∑ i, ‖ξ i‖ ^ 2 := by
    simp only [dirichletEnergy, @norm_add_sq_real (Lp ℝ 2 (μU d U)), Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [poissonEnergy, dualEnergy, hexp, h]; ring

/-- **The dual value never exceeds the primal value**: `J[ξ] ≤ I[w]` whenever `div ξ = f`. -/
theorem dualEnergy_le_poissonEnergy {ξ : Fin d → Lp ℝ 2 (μU d U)} {f : Lp ℝ 2 (μU d U)}
    (hξ : HasWeakDivergence ξ f) (w : H1U0 d U hU) : dualEnergy ξ ≤ poissonEnergy f w := by
  rw [poissonEnergy_eq_of_hasWeakDivergence hξ w]
  have : 0 ≤ ∑ i, ‖gradComp w.val i + ξ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-! ### The optimal pair `(u, −Du)` -/

/-- If `u` is the weak solution of `−Δu = f`, `u = 0` on `∂U`, then `ξ = −Du` satisfies
`div ξ = f` weakly. -/
theorem IsWeakSolutionPoisson.hasWeakDivergence_neg_grad {f : Lp ℝ 2 (μU d U)}
    {u : H1U0 d U hU} (hu : IsWeakSolutionPoisson f u) :
    HasWeakDivergence (fun i => -gradComp u.val i) f := by
  intro φ hφ
  set w : WkpU d 1 2 U hU := testFn (hU := hU) hφ
  have hw : ⇑w =ᵐ[μU d U] φ := ccClass_coe hφ.2.2.continuous hφ.1
  have hsum : ∑ i, ∫ x, ((-gradComp u.val i : Lp ℝ 2 (μU d U)) : (Fin d → ℝ) → ℝ) x *
      fderiv ℝ φ x (Pi.single i 1) ∂(μU d U) = -dirichletForm u.val w := by
    unfold dirichletForm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_fderiv_eq_inner (-gradComp u.val i) w hφ hw i, inner_neg_left]
  rw [hsum, hu ⟨w, testFn_mem_WkpU0 hφ⟩, integral_mul_eq_inner_toLp f w hw]

/-- At the weak solution `u` and `ξ = −Du`, the two energies agree: `I[u] = J[−Du] = −½ ∫|Du|²`. -/
theorem IsWeakSolutionPoisson.poissonEnergy_eq_dualEnergy_neg_grad {f : Lp ℝ 2 (μU d U)}
    {u : H1U0 d U hU} (hu : IsWeakSolutionPoisson f u) :
    poissonEnergy f u = dualEnergy (fun i => -gradComp u.val i) := by
  rw [poissonEnergy, dualEnergy, ← hu.dirichletEnergy_eq]
  simp only [norm_neg]
  unfold dirichletEnergy; ring

/-- **The dual variational principle** (Evans, Chapter 8, Problem 13). For bounded `U` and
`f ∈ L²(U)` there are `u ∈ H¹₀(U)` (the weak solution of `−Δu = f`, `u = 0` on `∂U`) and
`ξ ∈ L²(U;ℝᵈ)` with `div ξ = f` (namely `ξ = −Du`) such that

* `I[u] = min_{w ∈ H¹₀(U)} I[w]` (the minimum is attained at `u`),
* `J[ξ] = max_{div η = f} J[η]` (the maximum is attained at `ξ`),
* `I[u] = J[ξ]`. -/
theorem dual_variational_principle (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U)) :
    ∃ (u : H1U0 d U hU) (ξ : Fin d → Lp ℝ 2 (μU d U)),
      IsWeakSolutionPoisson f u ∧ HasWeakDivergence ξ f ∧
      IsLeast (Set.range (poissonEnergy (hU := hU) f)) (poissonEnergy f u) ∧
      IsGreatest (dualEnergy '' {η : Fin d → Lp ℝ 2 (μU d U) | HasWeakDivergence η f})
        (dualEnergy ξ) ∧
      poissonEnergy f u = dualEnergy ξ := by
  obtain ⟨u, hu, -⟩ := existsUnique_weakSolutionPoisson (hU := hU) hb f
  have hξ := hu.hasWeakDivergence_neg_grad
  have heq := hu.poissonEnergy_eq_dualEnergy_neg_grad
  refine ⟨u, fun i => -gradComp u.val i, hu, hξ, ⟨⟨u, rfl⟩, ?_⟩, ⟨⟨_, hξ, rfl⟩, ?_⟩, heq⟩
  · rintro _ ⟨w, rfl⟩
    rw [heq]; exact dualEnergy_le_poissonEnergy hξ w
  · rintro _ ⟨η, hη, rfl⟩
    rw [← heq]; exact dualEnergy_le_poissonEnergy hη u

end Elliptic

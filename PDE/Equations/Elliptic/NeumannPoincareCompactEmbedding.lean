import PDE.Equations.Elliptic.MixedDirichletNeumannLaxMilgram

/-!
# Mean-zero Poincaré, Poincaré–Wirtinger and the Neumann–Poisson problem under the compact
embedding `H¹(U) ↪ L²(U)`

Let `U ⊆ ℝᵈ` be a bounded connected open set on which the embedding `H¹(U) ↪ L²(U)` is compact
(`Sobolev.CompactEmbeddingH1L2 U hU`, Rellich–Kondrachov; unconditional for the library's model
ball, `Sobolev.compactEmbeddingH1L2_ball`, and the standing hypothesis for general bounded
`C¹`/Lipschitz domains).

* `Elliptic.exists_poincare_const_meanZero`: the **mean-zero Poincaré inequality**
  `‖v‖²_{L²} ≤ C_P ∫_U |Dv|²` for `v ∈ H¹(U)` with `∫_U v = 0` — the closed subspace
  `meanZero hb = {∫ v = 0}` contains no nonzero constant, so
  `Sobolev.exists_poincare_const_of_closed_subspace` applies.
* `Elliptic.poincare_wirtinger_of_compact`: the **Poincaré–Wirtinger inequality**
  `∫_U (v − v_U)² ≤ C ∫_U |Dv|²`, `v_U = ⨍_U v`, for every `v ∈ H¹(U)` (apply the previous
  inequality to `v − v_U · 1`, whose gradient is that of `v`).
* `Elliptic.IsNeumannPoissonWeakSolution f u`: `u ∈ H¹(U)` with `∫_U Du·Dv = ∫_U f v` for all
  `v ∈ H¹(U)` — the weak formulation of `−Δu = f` in `U`, `∂_νu = 0` on `∂U`.
* `Elliptic.neumannPoisson_exists_iff`: for `f ∈ L²(U)`, a weak solution exists **iff**
  `∫_U f = 0` (necessity: test with `v ≡ 1`; sufficiency: Lax–Milgram/Riesz on the mean-zero
  subspace, `existsUnique_neumannWeakSolution_meanZero`, with the mean-zero Poincaré inequality
  providing coercivity), and `IsNeumannPoissonWeakSolution.sub_ae_eq_const`: two weak solutions
  differ by an a.e. constant.
-/

open MeasureTheory Filter Sobolev
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

/-! ### Mean-zero Poincaré inequality -/

/-- **Mean-zero Poincaré inequality** under the compact embedding `H¹(U) ↪ L²(U)`: there is
`C_P ≥ 0` with `‖v‖²_{L²(U)} ≤ C_P ∫_U |Dv|²` for every `v ∈ H¹(U)` with `∫_U v = 0`. -/
theorem exists_poincare_const_meanZero (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v ∈ meanZero (hU := hU) hb,
      ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  have hvol : (volume U).toReal ≠ 0 := (volume_toReal_pos (hU := hU) hb hUc.nonempty).ne'
  have hV0 : ∀ v ∈ meanZero (hU := hU) hb, ∀ c : ℝ,
      ((v : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun _ => c) → c = 0 := by
    intro v hv c hc
    have hv' : meanCLM (hU := hU) hb v = 0 := by
      rw [meanCLM_apply]; exact (mem_meanZero_iff hb v).mp hv
    rw [eq_smul_oneH1_of_ae_eq_const hb hc, map_smul, smul_eq_mul, meanCLM_oneH1] at hv'
    exact (mul_eq_zero.mp hv').resolve_right hvol
  obtain ⟨C, hC⟩ := exists_poincare_const_of_closed_subspace hUc hcpt (meanZero hb)
    (isClosed_meanZero hb) hV0
  refine ⟨max C 0, le_max_right _ _, fun v hv => ?_⟩
  have h := hC v hv
  have hE : dirichletEnergy v = ∑ i, ‖WkpU.derivtoLp v 1 le_rfl (fun _ => i)‖ ^ 2 := rfl
  rw [hE]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- The same inequality with the hypothesis written as `∫_U v = 0`. -/
theorem exists_poincare_const_of_integral_zero (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v : HkU d 1 U hU, ∫ x, v x ∂(μU d U) = 0 →
      ‖WkpU.toLp v‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  obtain ⟨Cp, hCp, hP⟩ := exists_poincare_const_meanZero hb hUc hcpt
  exact ⟨Cp, hCp, fun v hv => hP v ((mem_meanZero_iff hb v).mpr hv)⟩

/-! ### Poincaré–Wirtinger inequality -/

/-- **Poincaré–Wirtinger inequality** under the compact embedding `H¹(U) ↪ L²(U)`: there is
`C ≥ 0` with `∫_U (v − v_U)² ≤ C ∫_U |Dv|²`, `v_U = ⨍_U v`, for every `v ∈ H¹(U)`. -/
theorem poincare_wirtinger_of_compact (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HkU d 1 U hU,
      (eLpNorm (fun x => (u : (Fin d → ℝ) → ℝ) x - ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d U))
          2 (μU d U)).toReal ^ 2 ≤ C * dirichletEnergy u := by
  obtain ⟨C, hC0, hC⟩ := exists_poincare_const_meanZero hb hUc hcpt
  refine ⟨C, hC0, fun u => ?_⟩
  haveI : IsFiniteMeasure (μU d U) :=
    ⟨by rw [μU, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hvol : 0 < (μU d U).real Set.univ := by
    rw [μU, measureReal_restrict_apply_univ, measureReal_def]
    exact volume_toReal_pos (hU := hU) hb hUc.nonempty
  set c : ℝ := ⨍ y, (u : (Fin d → ℝ) → ℝ) y ∂(μU d U) with hc
  set w : HkU d 1 U hU := u - c • oneH1 hb with hw
  have hw_coe : (⇑w : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] fun x => (u : (Fin d → ℝ) → ℝ) x - c := by
    filter_upwards [WkpU.coeFn_sub' u (c • oneH1 hb), WkpU.coeFn_smul c (oneH1 hb),
      oneH1_coeFn (hU := hU) hb] with x h1 h2 h3
    rw [h1, h2, smul_eq_mul]
    show (u : (Fin d → ℝ) → ℝ) x - c * (oneH1 (hU := hU) hb : (Fin d → ℝ) → ℝ) x = _
    rw [h3, mul_one]
  have hw_mem : w ∈ meanZero (hU := hU) hb := by
    rw [mem_meanZero_iff, integral_congr_ae hw_coe,
      integral_sub ((WkpU.memLp u).integrable one_le_two) (integrable_const c), integral_const,
      smul_eq_mul, hc, average_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul,
      sub_self]
  have hw_grad : ∀ i, gradComp w i = gradComp u i := by
    intro i
    rw [hw, gradComp_sub, gradComp_smul, gradComp_oneH1, smul_zero, sub_zero]
  have h := hC w hw_mem
  rw [WkpU.norm_toLp_eq, eLpNorm_congr_ae hw_coe] at h
  have hE : dirichletEnergy w = dirichletEnergy u := by
    simp only [dirichletEnergy, hw_grad]
  rw [hE] at h
  exact h

/-! ### The Neumann problem for Poisson's equation -/

/-- **Weak solution of the Neumann–Poisson problem** `−Δu = f` in `U`, `∂_νu = 0` on `∂U`:
`u ∈ H¹(U)` with `∫_U Du·Dv = ∫_U f v` for every `v ∈ H¹(U)`. -/
def IsNeumannPoissonWeakSolution (f : Lp ℝ 2 (μU d U)) (u : HkU d 1 U hU) : Prop :=
  ∀ v : HkU d 1 U hU, dirichletForm u v = ⟪f, WkpU.toLp v⟫_ℝ

/-- `⟪f, 1⟫_{L²} = ∫_U f`. -/
theorem inner_toLp_oneH1 (hb : Bornology.IsBounded U) (f : Lp ℝ 2 (μU d U)) :
    ⟪f, WkpU.toLp (oneH1 (hU := hU) hb)⟫_ℝ = ∫ x, f x ∂(μU d U) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(WkpU.memLp (oneH1 (hU := hU) hb)).coeFn_toLp, oneH1_coeFn (hU := hU) hb]
    with x h1 h2
  have h1' : (WkpU.toLp (oneH1 (hU := hU) hb) : (Fin d → ℝ) → ℝ) x
      = (oneH1 (hU := hU) hb : (Fin d → ℝ) → ℝ) x := h1
  rw [h1', h2]
  simp

/-- The Neumann–Poisson weak formulation is the abstract Neumann problem with zero boundary
data (`T = 0`, `g = 0`). -/
theorem isNeumannPoissonWeakSolution_iff (f : Lp ℝ 2 (μU d U)) (u : HkU d 1 U hU) :
    IsNeumannPoissonWeakSolution f u ↔
      IsNeumannWeakSolution f (0 : HkU d 1 U hU →L[ℝ] ℝ) (0 : ℝ) u := by
  simp only [IsNeumannPoissonWeakSolution, IsNeumannWeakSolution, zero_apply,
    inner_zero_left, add_zero]

/-- **Existence criterion for the Neumann–Poisson problem.** Let `U` be bounded, connected and
open with compact embedding `H¹(U) ↪ L²(U)`, and `f ∈ L²(U)`. A weak solution of `−Δu = f`,
`∂_νu = 0` exists if and only if `∫_U f = 0`. -/
theorem neumannPoisson_exists_iff (hb : Bornology.IsBounded U) (hUc : IsConnected U)
    (hcpt : CompactEmbeddingH1L2 U hU) (f : Lp ℝ 2 (μU d U)) :
    (∃ u : HkU d 1 U hU, IsNeumannPoissonWeakSolution f u) ↔ ∫ x, f x ∂(μU d U) = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have h := hu (oneH1 hb)
    rw [dirichletForm_oneH1_right, inner_toLp_oneH1] at h
    exact h.symm
  · intro hf
    obtain ⟨Cp, hCp, hP⟩ := exists_poincare_const_meanZero hb hUc hcpt
    have hcompat : ⟪f, WkpU.toLp (oneH1 (hU := hU) hb)⟫_ℝ
        + ⟪(0 : ℝ), (0 : HkU d 1 U hU →L[ℝ] ℝ) (oneH1 hb)⟫_ℝ = 0 := by
      rw [inner_toLp_oneH1, hf, zero_apply, inner_zero_left, add_zero]
    obtain ⟨u, ⟨_, hu⟩, _⟩ := existsUnique_neumannWeakSolution_meanZero hb hUc.nonempty hCp hP f
      (0 : HkU d 1 U hU →L[ℝ] ℝ) (0 : ℝ) hcompat
    exact ⟨u, (isNeumannPoissonWeakSolution_iff f u).mpr hu⟩

/-- **Uniqueness up to constants**: on a connected `U`, two weak solutions of the Neumann–Poisson
problem differ by an a.e. constant. -/
theorem IsNeumannPoissonWeakSolution.sub_ae_eq_const (hUc : IsConnected U)
    {f : Lp ℝ 2 (μU d U)} {u₁ u₂ : HkU d 1 U hU}
    (h₁ : IsNeumannPoissonWeakSolution f u₁) (h₂ : IsNeumannPoissonWeakSolution f u₂) :
    ∃ C : ℝ, ∀ᵐ x ∂(μU d U), (u₁ - u₂ : HkU d 1 U hU) x = C :=
  IsNeumannWeakSolution.sub_ae_eq_const hUc ((isNeumannPoissonWeakSolution_iff f u₁).mp h₁)
    ((isNeumannPoissonWeakSolution_iff f u₂).mp h₂)

/-- Every translate `u + C·1` of a weak solution is again a weak solution. -/
theorem IsNeumannPoissonWeakSolution.add_const (hb : Bornology.IsBounded U)
    {f : Lp ℝ 2 (μU d U)} {u : HkU d 1 U hU} (hu : IsNeumannPoissonWeakSolution f u) (C : ℝ) :
    IsNeumannPoissonWeakSolution f (u + C • oneH1 hb) := by
  intro v
  rw [dirichletForm_add_left, dirichletForm_smul_left, dirichletForm_oneH1_left, mul_zero,
    add_zero]
  exact hu v

end Elliptic

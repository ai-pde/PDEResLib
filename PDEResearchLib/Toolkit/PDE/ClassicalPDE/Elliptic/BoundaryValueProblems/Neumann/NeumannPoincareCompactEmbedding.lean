import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.BoundaryValueProblems.Neumann.MixedDirichletNeumannLaxMilgram

/-!
# Mean-zero Poincaré, Poincaré–Wirtinger and the Neumann–Poisson problem under the compact
embedding `H¹(Ω) ↪ L²(Ω)`

Let `Ω ⊆ ℝᵈ = EuclideanSpace ℝ (Fin d)` be a bounded connected open set on which the embedding
`H¹(Ω) ↪ L²(Ω)` is compact (`IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)`;
Rellich–Kondrachov, e.g. `WkpSpace.isCompactOperator_toLpCLM_of_hasLipschitzBoundary` for bounded
Lipschitz domains and `WkpSpace.isCompactOperator_toLpCLM_of_convex` for bounded convex sets).

* `Elliptic.exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_meanZero`: the **mean-zero
  Poincaré inequality**
  `‖v‖²_{L²} ≤ C_P ∫_Ω |Dv|²` for `v ∈ H¹(Ω)` with `∫_Ω v = 0` — the closed subspace
  `meanZero hb = {∫ v = 0}` contains no nonzero constant, so
  `Elliptic.exists_norm_toLp_sq_le_mul_dirichletEnergy_of_isClosed` applies.
* `Elliptic.exists_eLpNorm_sub_setAverage_sq_le_mul_dirichletEnergy`: the
  **Poincaré–Wirtinger inequality**
  `∫_Ω (v − v_Ω)² ≤ C ∫_Ω |Dv|²`, `v_Ω = ⨍_Ω v`, for every `v ∈ H¹(Ω)` (apply the previous
  inequality to `v − v_Ω · 1`, whose gradient is that of `v`).
* `Elliptic.IsNeumannPoissonWeakSolution f u`: `u ∈ H¹(Ω)` with `∫_Ω Du·Dv = ∫_Ω f v` for all
  `v ∈ H¹(Ω)` — the weak formulation of `−Δu = f` in `Ω`, `∂_νu = 0` on `∂Ω`.
* `Elliptic.neumannPoisson_exists_iff`: for `f ∈ L²(Ω)`, a weak solution exists **iff**
  `∫_Ω f = 0` (necessity: test with `v ≡ 1`; sufficiency: Lax–Milgram/Riesz on the mean-zero
  subspace, `existsUnique_neumannWeakSolution_meanZero`, with the mean-zero Poincaré inequality
  providing coercivity), and `IsNeumannPoissonWeakSolution.sub_ae_eq_const`: two weak solutions
  differ by an a.e. constant.
-/

open MeasureTheory Filter TopologicalSpace PDEResLib
open scoped InnerProductSpace ENNReal

namespace Elliptic

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Mean-zero Poincaré inequality -/

/-- **Mean-zero Poincaré inequality** under the compact embedding `H¹(Ω) ↪ L²(Ω)`: there is
`C_P ≥ 0` with `‖v‖²_{L²(Ω)} ≤ C_P ∫_Ω |Dv|²` for every `v ∈ H¹(Ω)` with `∫_Ω v = 0`. -/
theorem exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_meanZero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v ∈ meanZero hb, ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  have hvol : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal ≠ 0 :=
    (volume_toReal_pos hb hΩc.nonempty).ne'
  refine exists_norm_toLp_sq_le_mul_dirichletEnergy_of_isClosed hΩc.isPreconnected hcpt
    (meanZero hb)
    (isClosed_meanZero hb) fun v hv c hc => ?_
  have hv' : meanCLM hb v = 0 := by
    rw [meanCLM_apply]; exact (mem_meanZero_iff hb v).mp hv
  rw [eq_smul_oneH1_of_ae_eq_const hb hc, map_smul, smul_eq_mul, meanCLM_oneH1] at hv'
  rw [eq_smul_oneH1_of_ae_eq_const hb hc, (mul_eq_zero.mp hv').resolve_right hvol, zero_smul]

/-- The same inequality with the hypothesis written as `∫_Ω v = 0`. -/
theorem exists_norm_toLp_sq_le_mul_dirichletEnergy_of_integral_eq_zero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ v : WkpSpace volume Ω 2 1 ℝ, ∫ x in Ω, v x = 0 →
      ‖v.toLp‖ ^ 2 ≤ Cp * dirichletEnergy v := by
  obtain ⟨Cp, hCp, hP⟩ := exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_meanZero hb hΩc hcpt
  exact ⟨Cp, hCp, fun v hv => hP v ((mem_meanZero_iff hb v).mpr hv)⟩

/-! ### Poincaré–Wirtinger inequality -/

/-- **Poincaré–Wirtinger inequality** under the compact embedding `H¹(Ω) ↪ L²(Ω)`: there is
`C ≥ 0` with `∫_Ω (v − v_Ω)² ≤ C ∫_Ω |Dv|²`, `v_Ω = ⨍_Ω v`, for every `v ∈ H¹(Ω)`. -/
theorem exists_eLpNorm_sub_setAverage_sq_le_mul_dirichletEnergy
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : WkpSpace volume Ω 2 1 ℝ,
      (eLpNorm (fun x => u x - ⨍ y in Ω, u y) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ^ 2
        ≤ C * dirichletEnergy u := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_meanZero hb hΩc hcpt
  refine ⟨C, hC0, fun u => ?_⟩
  haveI := isFiniteMeasure_restrict_of_isBounded hb
  have hvol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [measureReal_def]
    exact (volume_toReal_pos hb hΩc.nonempty).ne'
  set c : ℝ := ⨍ y in Ω, u y with hc
  set w : WkpSpace volume Ω 2 1 ℝ := u - c • oneH1 hb with hw
  have hw_coe : (⇑w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x => u x - c := by
    filter_upwards [Lp.coeFn_sub u.toLp (c • oneH1 hb).toLp,
      Lp.coeFn_smul c (oneH1 hb).toLp, oneH1_coeFn hb] with x h1 h2 h3
    rw [hw, WkpSpace.coeFn_def, WkpSpace.toLp_sub, h1, Pi.sub_apply, WkpSpace.toLp_smul, h2,
      Pi.smul_apply, smul_eq_mul, ← WkpSpace.coeFn_def (oneH1 hb), h3, mul_one]
  have hw_mem : w ∈ meanZero hb := by
    rw [mem_meanZero_iff, integral_congr_ae hw_coe,
      integral_sub ((Lp.memLp u.toLp).integrable one_le_two) (integrable_const c), integral_const,
      smul_eq_mul, hc, setAverage_eq, smul_eq_mul,
      measureReal_restrict_apply_univ, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul, sub_self]
  have hw_grad : ∀ i, w.partialDerivLp i le_rfl = u.partialDerivLp i le_rfl := by
    intro i
    rw [hw, WkpSpace.partialDerivLp_sub, WkpSpace.partialDerivLp_smul, partialDerivLp_oneH1,
      smul_zero, sub_zero]
  have h := hC w hw_mem
  rw [Lp.norm_def, ← WkpSpace.coeFn_def, eLpNorm_congr_ae hw_coe] at h
  have hE : dirichletEnergy w = dirichletEnergy u := by
    simp only [dirichletEnergy_eq_sum, hw_grad]
  rw [hE] at h
  exact h

/-! ### The Neumann problem for Poisson's equation -/

/-- **Weak solution of the Neumann–Poisson problem** `−Δu = f` in `Ω`, `∂_νu = 0` on `∂Ω`:
`u ∈ H¹(Ω)` with `∫_Ω Du·Dv = ∫_Ω f v` for every `v ∈ H¹(Ω)`. -/
def IsNeumannPoissonWeakSolution
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WkpSpace volume Ω 2 1 ℝ) : Prop :=
  ∀ v : WkpSpace volume Ω 2 1 ℝ, dirichletForm u v = ⟪f, v.toLp⟫_ℝ

/-- `⟪f, 1⟫_{L²} = ∫_Ω f`. -/
theorem inner_toLp_oneH1 (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪f, (oneH1 hb).toLp⟫_ℝ = ∫ x in Ω, f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneH1_coeFn hb] with x h2
  rw [← WkpSpace.coeFn_def, h2]
  simp

/-- The Neumann–Poisson weak formulation is the abstract Neumann problem with zero boundary
data (`T = 0`, `g = 0`). -/
theorem isNeumannPoissonWeakSolution_iff
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WkpSpace volume Ω 2 1 ℝ) :
    IsNeumannPoissonWeakSolution f u ↔
      IsNeumannWeakSolution f (0 : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) (0 : ℝ) u := by
  simp only [IsNeumannPoissonWeakSolution, IsNeumannWeakSolution, inner_zero_left, add_zero]

/-- **Existence criterion for the Neumann–Poisson problem.** Let `Ω` be bounded, connected and
open with compact embedding `H¹(Ω) ↪ L²(Ω)`, and `f ∈ L²(Ω)`. A weak solution of `−Δu = f`,
`∂_νu = 0` exists if and only if `∫_Ω f = 0`. -/
theorem neumannPoisson_exists_iff (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩc : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : IsCompactOperator (WkpSpace.toLpCLM ℝ volume Ω 2 1 ℝ))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∃ u : WkpSpace volume Ω 2 1 ℝ, IsNeumannPoissonWeakSolution f u) ↔ ∫ x in Ω, f x = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    have h := hu (oneH1 hb)
    rw [dirichletForm_oneH1_right, inner_toLp_oneH1] at h
    exact h.symm
  · intro hf
    obtain ⟨Cp, hCp, hP⟩ := exists_norm_toLp_sq_le_mul_dirichletEnergy_of_mem_meanZero hb hΩc hcpt
    have hcompat : ⟪f, (oneH1 hb).toLp⟫_ℝ
        + ⟪(0 : ℝ), (0 : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) (oneH1 hb)⟫_ℝ = 0 := by
      rw [inner_toLp_oneH1, hf, inner_zero_left, add_zero]
    obtain ⟨u, ⟨_, hu⟩, _⟩ := existsUnique_neumannWeakSolution_meanZero hb hΩc.nonempty hCp hP f
      (0 : WkpSpace volume Ω 2 1 ℝ →L[ℝ] ℝ) (0 : ℝ) hcompat
    exact ⟨u, (isNeumannPoissonWeakSolution_iff f u).mpr hu⟩

/-- **Uniqueness up to constants**: on a connected `Ω`, two weak solutions of the Neumann–Poisson
problem differ by an a.e. constant. -/
theorem IsNeumannPoissonWeakSolution.sub_ae_eq_const
    (hΩc : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₁ u₂ : WkpSpace volume Ω 2 1 ℝ}
    (h₁ : IsNeumannPoissonWeakSolution f u₁) (h₂ : IsNeumannPoissonWeakSolution f u₂) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (u₁ - u₂ : WkpSpace volume Ω 2 1 ℝ) x = C :=
  IsNeumannWeakSolution.sub_ae_eq_const hΩc ((isNeumannPoissonWeakSolution_iff f u₁).mp h₁)
    ((isNeumannPoissonWeakSolution_iff f u₂).mp h₂)

/-- Every translate `u + C·1` of a weak solution is again a weak solution. -/
theorem IsNeumannPoissonWeakSolution.add_const
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : WkpSpace volume Ω 2 1 ℝ} (hu : IsNeumannPoissonWeakSolution f u) (C : ℝ) :
    IsNeumannPoissonWeakSolution f (u + C • oneH1 hb) := by
  intro v
  rw [dirichletForm_comm, dirichletForm_add_right, dirichletForm_smul_right,
    dirichletForm_oneH1_right, mul_zero, add_zero, dirichletForm_comm]
  exact hu v

end Elliptic

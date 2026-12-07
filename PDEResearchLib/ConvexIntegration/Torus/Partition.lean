import PDEResearchLib.ConvexIntegration.Torus.LpNorm

/-!
# Partition of the cube into `n^d` small cubes

For `n ∈ ℕ`, `n ≠ 0`, the cube `[0,1)^ι` is the disjoint union of the `n^{|ι|}` small cubes
`n⁻¹ (m + [0,1)^ι)`, `m ∈ {0,…,n-1}^ι`, and accordingly

  `∫_{[0,1)^ι} φ = n^{-|ι|} Σ_m ∫_{[0,1)^ι} φ (n⁻¹ (m + y)) dy`

(`Torus.setIntegral_cube_eq_sum_box`). This is the bookkeeping behind the fast-oscillation
estimates (Lemmas 2.1 and 2.6 of Modena–Székelyhidi): a slowly varying factor is almost constant on
each small cube, where the fast factor `G(n x)` runs through a full period.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Torus

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫_{m + Q} ψ = ∫_Q ψ(m + ·)` (translation of the domain, no periodicity needed). -/
theorem setIntegral_vadd_cube (ψ : (ι → ℝ) → E) (m : ι → ℝ) :
    ∫ x in m +ᵥ cube ι, ψ x = ∫ y in cube ι, ψ (m + y) := by
  have := (measurePreserving_add_left (volume : Measure (ι → ℝ)) m).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft m).measurableEmbedding ψ (m +ᵥ cube ι)
  rw [preimage_addLeft_vadd] at this
  exact this.symm

omit [NormedSpace ℝ E] in
/-- If `ψ` is continuous, then `ψ` is integrable on `m +ᵥ cube ι`. -/
theorem integrableOn_vadd_cube_of_continuous {ψ : (ι → ℝ) → E} (hψ : Continuous ψ) (m : ι → ℝ) :
    IntegrableOn ψ (m +ᵥ cube ι) :=
  (hψ.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).vadd m)).mono_set
    (Set.vadd_set_mono cube_subset_Icc)

/-- `‖y‖ ≤ 1` on the cube (sup norm). -/
theorem norm_le_one_of_mem_cube {y : ι → ℝ} (hy : y ∈ cube ι) : ‖y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  obtain ⟨h0, h1⟩ := mem_cube_iff.1 hy i
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1.le

variable [DecidableEq ι]

/-- **Partition formula**: `∫_Q φ = n^{-|ι|} Σ_{m ∈ {0,…,n-1}^ι} ∫_Q φ (n⁻¹ (m + y)) dy`. -/
theorem setIntegral_cube_eq_sum_box {φ : (ι → ℝ) → E} (hφ : Continuous φ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x in cube ι, φ x = ((n : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ m ∈ box ι n, ∫ y in cube ι, φ ((n : ℝ)⁻¹ • (latticePt m + y)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h1 := Measure.setIntegral_comp_smul (μ := (volume : Measure (ι → ℝ)))
    (fun y : ι → ℝ => φ ((n : ℝ)⁻¹ • y)) (cube ι) hn'
  simp only [smul_smul, inv_mul_cancel₀ hn', one_smul] at h1
  have hint : ∀ m ∈ box ι n, IntegrableOn (fun x => φ ((n : ℝ)⁻¹ • x)) (latticePt m +ᵥ cube ι) :=
    fun m _ => integrableOn_vadd_cube_of_continuous (hφ.comp (continuous_const_smul _)) _
  rw [h1, Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity), nsmul_cube_eq_biUnion hn,
    integral_biUnion_finset (box ι n) (fun m _ => measurableSet_latticePt_vadd_cube m)
      (pairwise_disjoint_latticePt_vadd_cube.set_pairwise _) hint]
  congr 1
  exact Finset.sum_congr rfl fun m _ => setIntegral_vadd_cube _ _

end Torus

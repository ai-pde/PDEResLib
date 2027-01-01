import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The `L¹` norm as a supremum over test functions

Let `g` be locally integrable on an open set `Ω` of a finite-dimensional space, with values in a
real inner-product space `H`. Then

  `∫_Ω |g| ∂μ = sup { ∫_Ω ⟪g, ψ⟫ ∂μ : ψ ∈ C_c^∞(Ω; H), |ψ| ≤ 1 }`   (in `[0, ∞]`).

This is `PDEResLib.lintegral_eNorm_eq_iSup_testFunction`. The nontrivial inequality is
`PDEResLib.lintegral_eNorm_le_of_forall_testFunction`.

## Proof

On a compact set `K ⊆ Ω`, approximate `𝟙_K g / |g|` in `L¹` by smooth `hₙ`, which converge almost
everywhere along a subsequence. Let `χ` be a cutoff function with `χ = 1` on `K` and compact support
in `Ω`. The test functions `ψₙ = χ · 2 hₙ / (1 + |hₙ|²)` satisfy `|ψₙ| ≤ 1` and converge almost
everywhere to `𝟙_K g / |g|`, so `∫_Ω ⟪g, ψₙ⟫ → ∫_K |g|` by dominated convergence. Then exhaust `Ω`
by compact sets.
-/

open MeasureTheory TopologicalSpace Distributions Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

section Normalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- The map `v ↦ 2 (1 + |v|²)⁻¹ v` has values in the unit ball. -/
private theorem norm_two_mul_inv_smul_le [NormedSpace ℝ H] (v : H) :
    ‖(2 * (1 + ‖v‖ ^ 2)⁻¹) • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_right_comm, ← div_eq_mul_inv,
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (‖v‖ - 1)]

end Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Ω : Opens E} {g : E → H}

/-- The duality inequality on a compact subset of `Ω`. -/
private theorem setLIntegral_eNorm_le_of_forall_testFunction (hg : LocallyIntegrableOn g Ω μ)
    {C : ℝ≥0∞} (hC : ∀ ψ : 𝓓(Ω, H), (∀ x, ‖ψ x‖ ≤ 1) →
      ENNReal.ofReal (∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) ≤ C)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∫⁻ x in K, ‖g x‖ₑ ∂μ ≤ C := by
  obtain ⟨χ, hχ, hχc, hχs, hχK, hχI⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK Ω.isOpen hKΩ
  have hgK := hg.integrableOn_compact_subset hKΩ hK
  -- the direction of `g` on `K` is a limit of smooth functions
  set σ : E → H := K.indicator fun x ↦ ‖g x‖⁻¹ • g x
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hσ : MemLp σ 1 μ := memLp_one_iff_integrable.2 <|
    (integrable_indicator_iff hK.measurableSet).2 <| Integrable.of_bound
      (hgK.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
        hgK.aestronglyMeasurable) 1 (.of_forall fun x ↦ by simpa [norm_smul] using inv_mul_le_one)
  choose h hhc hh hhσ using fun n : ℕ ↦ hσ.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hlim : Tendsto (fun n ↦ eLpNorm (h n - σ) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun _ ↦ zero_le) fun n ↦ (eLpNorm_sub_comm _ _ _ _).trans_le (hhσ n)
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim).exists_seq_tendsto_ae
  -- the test functions
  let ψ (n : ℕ) : 𝓓(Ω, H) := ⟨fun x ↦ χ x • (2 * (1 + ‖h (φ n) x‖ ^ 2)⁻¹) • h (φ n) x,
    hχ.smul ((contDiff_const.mul ((contDiff_const.add ((hh _).norm_sq ℝ)).inv
      fun x ↦ by positivity)).smul (hh _)), hχc.smul_right,
    (tsupport_smul_subset_left _ _).trans hχs⟩
  have hψ1 (n x) : ‖ψ n x‖ ≤ 1 :=
    (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_two_mul_inv_smul_le _)).trans (by simpa [abs_of_nonneg (hχI x).1] using (hχI x).2))
  have hχg := hg.integrableOn_compact_subset hχs hχc
  have key : Tendsto (fun n ↦ ∫ x in Ω, ⟪g x, ψ n x⟫ ∂μ) atTop
      (𝓝 (∫ x in Ω, K.indicator (fun x ↦ ‖g x‖) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence ((tsupport χ).indicator fun x ↦ ‖g x‖)
      (fun n ↦ (((ψ n).integrable_bilin (innerSL ℝ) hg).congr
        (.of_forall fun x ↦ real_inner_comm _ _)).1.restrict)
      ((integrable_indicator_iff hχc.measurableSet).2 hχg.norm).restrict
      (fun n ↦ .of_forall fun x ↦ ?_) (ae_restrict_of_ae (hφ.mono fun x hx ↦ ?_))
    · by_cases hx : x ∈ tsupport χ
      · simpa [hx] using (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hψ1 n x))
      · simp [ψ, hx, image_eq_zero_of_notMem_tsupport hx]
    · have hT : Continuous fun v : H ↦ ⟪g x, χ x • (2 * (1 + ‖v‖ ^ 2)⁻¹) • v⟫ := by
        fun_prop (disch := intros; positivity)
      refine (congrArg 𝓝 ?_).subst (motive := Tendsto _ _) ((hT.tendsto (σ x)).comp hx)
      by_cases hxK : x ∈ K
      · rcases eq_or_ne (g x) 0 with h0 | h0
        · simp [hxK, h0]
        · have h1 : ‖σ x‖ = 1 := by simp [σ, hxK, norm_smul, h0]
          simp only [h1, hχK hxK]
          simp [σ, hxK, real_inner_smul_right]
          field_simp
          norm_num
      · simp [σ, hxK]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hgK, ← inter_eq_right.2 hKΩ,
    ← setIntegral_indicator hK.measurableSet]
  exact le_of_tendsto' (ENNReal.tendsto_ofReal key) fun n ↦ hC (ψ n) (hψ1 n)

/-- If `∫_Ω ⟪g, ψ⟫ ≤ C` for all test functions `ψ` on `Ω` with `|ψ| ≤ 1`, then `∫_Ω |g| ≤ C`. -/
theorem lintegral_eNorm_le_of_forall_testFunction (hg : LocallyIntegrableOn g Ω μ)
    {C : ℝ≥0∞} (hC : ∀ ψ : 𝓓(Ω, H), (∀ x, ‖ψ x‖ ≤ 1) →
      ENNReal.ofReal (∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) ≤ C) :
    ∫⁻ x in Ω, ‖g x‖ₑ ∂μ ≤ C := by
  obtain ⟨K, hK, hKi, hU⟩ := exists_isCompact_exhaustion_of_isOpen Ω.isOpen
  have hmono : Monotone K := monotone_nat_of_le_succ fun m ↦ (hKi m).trans interior_subset
  rw [← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le fun m ↦ setLIntegral_eNorm_le_of_forall_testFunction hg hC (hK m)
    (hU ▸ subset_iUnion K m)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] [BorelSpace E] in
/-- `∫_Ω ⟪g, ψ⟫ ≤ ∫_Ω |g|` if `|ψ| ≤ 1`. -/
theorem ofReal_integral_inner_le_lintegral_eNorm {ψ : E → H} (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) ≤ ∫⁻ x in Ω, ‖g x‖ₑ ∂μ := by
  refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
  rw [ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  refine (eNorm_inner_le_eNorm _ _).trans (mul_le_of_le_one_right' ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 (hψ x)

/-- **The `L¹` norm as a supremum over test functions**:
`∫_Ω |g| = sup { ∫_Ω ⟪g, ψ⟫ : ψ ∈ C_c^∞(Ω; H), |ψ| ≤ 1 }` for `g` locally integrable on `Ω`. -/
theorem lintegral_eNorm_eq_iSup_testFunction (hg : LocallyIntegrableOn g Ω μ) :
    ∫⁻ x in Ω, ‖g x‖ₑ ∂μ = ⨆ (ψ : 𝓓(Ω, H)) (_ : ∀ x, ‖ψ x‖ ≤ 1),
      ENNReal.ofReal (∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) :=
  (lintegral_eNorm_le_of_forall_testFunction hg fun ψ hψ ↦ le_iSup₂_of_le ψ hψ le_rfl).antisymm
    (iSup₂_le fun _ hψ ↦ ofReal_integral_inner_le_lintegral_eNorm hψ)

end PDEResLib

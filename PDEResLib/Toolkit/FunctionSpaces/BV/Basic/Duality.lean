import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.MeyersSerrin
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The `L¹` norm as a supremum over test functions

Let `g` be locally integrable on an open set `Ω` of a finite-dimensional space, with values in a
real inner-product space `H`. Then

  `∫_Ω |g| ∂μ = sup { ∫_Ω ⟪g, ψ⟫ ∂μ : ψ ∈ C_c^∞(Ω; H), |ψ| ≤ 1 }`   (in `[0, ∞]`).

This is `PDEResLib.lintegral_eNorm_eq_iSup_testFunction`. The nontrivial inequality is
`PDEResLib.lintegral_eNorm_le_of_forall_testFunction`.

## Proof

On a compact set `K ⊆ Ω`, let `χ` be a cutoff function with `χ = 1` on `K` and `S = supp χ ⊆ Ω`.
Approximate `g 𝟙_S` in `L¹` by a smooth `h` and test against
`ψ = χ h / √(δ² + |h|²)`, which is smooth, supported in `Ω`, and satisfies `|ψ| ≤ 1` and
`⟪h, ψ⟫ ≥ χ (|h| - δ)`. Then exhaust `Ω` by compact sets.
-/

open MeasureTheory TopologicalSpace Distributions Filter Topology Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace PDEResLib

section Regularized

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `t - δ ≤ t² / √(δ² + t²)` for `t ≥ 0` and `δ > 0`. -/
private theorem sub_le_sq_div_sqrt {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    t - δ ≤ (√(δ ^ 2 + t ^ 2))⁻¹ * t ^ 2 := by
  have hr : 0 < √(δ ^ 2 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [← div_eq_inv_mul, le_div_iff₀ hr]
  rcases le_total t δ with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hr.le, sq_nonneg t]
  · have hle : √(δ ^ 2 + t ^ 2) ≤ t + δ :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 h), sq_nonneg δ]

/-- The regularized direction `h / √(δ² + |h|²)` has norm at most `1`. -/
private theorem norm_inv_sqrt_smul_le {δ : ℝ} (hδ : 0 < δ) (h : H) :
    ‖(√(δ ^ 2 + ‖h‖ ^ 2))⁻¹ • h‖ ≤ 1 := by
  have hr : 0 < √(δ ^ 2 + ‖h‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])

/-- The pointwise inequality behind the duality formula: with `ψ = χ h / √(δ² + |h|²)`,
`χ |g| ≤ ⟪g, ψ⟫ + 2 |g - h| + δ χ`. -/
private theorem mul_norm_le {δ χ : ℝ} (hδ : 0 < δ) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (g h : H) :
    χ * ‖g‖ ≤ ⟪g, χ • (√(δ ^ 2 + ‖h‖ ^ 2))⁻¹ • h⟫ + 2 * ‖g - h‖ + δ * χ := by
  set e := (√(δ ^ 2 + ‖h‖ ^ 2))⁻¹ • h with he
  have h1 : ‖h‖ - δ ≤ ⟪h, e⟫ := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact sub_le_sq_div_sqrt hδ (norm_nonneg h)
  have h2 : -‖g - h‖ ≤ ⟪g - h, e⟫ := by
    have := (abs_real_inner_le_norm (g - h) e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_inv_sqrt_smul_le hδ h))
    exact (abs_le.1 this).1
  have h3 : ‖g‖ ≤ ‖h‖ + ‖g - h‖ := by
    simpa using norm_add_le h (g - h)
  have h4 : ‖g‖ ≤ ⟪g, e⟫ + 2 * ‖g - h‖ + δ := by
    have : ⟪g, e⟫ = ⟪h, e⟫ + ⟪g - h, e⟫ := by rw [← inner_add_left]; simp
    linarith
  rw [real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left h4 hχ0,
    mul_le_mul_of_nonneg_right hχ1 (norm_nonneg (g - h))]

end Regularized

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
  set S := tsupport χ
  have hSc : IsCompact S := hχc
  have hSm : MeasurableSet S := hSc.measurableSet
  set g' := S.indicator g
  have hg' : Integrable g' μ :=
    (integrable_indicator_iff hSm).2 (hg.integrableOn_compact_subset hχs hSc)
  have hχi : Integrable χ μ := hχ.continuous.integrable_of_hasCompactSupport hχc
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set I := ∫ x, χ x ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x ↦ (hχI x).1
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  set δ : ℝ := ε / 3 / (I + 1)
  have hδ : 0 < δ := by positivity
  have hδI : δ * I ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h, hhc, hh, hhε⟩ := MemLp.exist_eLpNorm_sub_le (μ := μ) ENNReal.one_ne_top le_rfl
    (memLp_one_iff_integrable.2 hg') hε3
  have hhi : Integrable h μ := hh.continuous.integrable_of_hasCompactSupport hhc
  have hd : ∫ x, ‖g' x - h x‖ ∂μ ≤ ε / 3 := by
    have e := integral_norm_eq_lintegral_eNorm (hg'.sub hhi).aestronglyMeasurable
    simp only [Pi.sub_apply] at e
    rw [e]
    refine ENNReal.toReal_le_of_le_ofReal hε3.le ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hg'.sub hhi).aestronglyMeasurable] at hhε
    exact hhε
  -- the test function
  let ψ : 𝓓(Ω, H) := ⟨fun x ↦ χ x • (√(δ ^ 2 + ‖h x‖ ^ 2))⁻¹ • h x, by
      refine hχ.smul (ContDiff.smul (ContDiff.inv (ContDiff.sqrt
        (contDiff_const.add (hh.norm_sq ℝ)) fun x ↦ by positivity) fun x ↦ by positivity) hh),
    hχc.smul_right, (closure_mono fun x hx ↦ by
      refine Function.mem_support.2 fun h0 ↦ Function.mem_support.1 hx ?_
      rw [h0, zero_smul]).trans hχs⟩
  have hψ : ∀ x, ψ x = χ x • (√(δ ^ 2 + ‖h x‖ ^ 2))⁻¹ • h x := fun _ ↦ rfl
  have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by
    rw [hψ, norm_smul, Real.norm_of_nonneg (hχI x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχI x).2).trans (norm_inv_sqrt_smul_le hδ _)
  have hψ0 : ∀ x ∉ S, ψ x = 0 := fun x hx ↦ by
    rw [hψ, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have e1 : ∀ x, ⟪g' x, ψ x⟫ = ⟪g x, ψ x⟫ := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [show g' x = g x from indicator_of_mem hx g]
    · rw [hψ0 x hx, inner_zero_right, inner_zero_right]
  have e2 : ∫ x in Ω, ⟪g x, ψ x⟫ ∂μ = ∫ x, ⟪g' x, ψ x⟫ ∂μ := by
    simp only [e1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hψ0 x fun h ↦ hx (hχs h), inner_zero_right]
  have hi1 : Integrable (fun x ↦ ⟪g' x, ψ x⟫) μ := by
    refine (ψ.integrable_bilin (innerSL ℝ) (hg'.locallyIntegrable.locallyIntegrableOn _)).congr
      (.of_forall fun x ↦ ?_)
    exact real_inner_comm _ _
  have hi2 : Integrable (fun x ↦ 2 * ‖g' x - h x‖) μ := (hg'.sub hhi).norm.const_mul 2
  have hi3 : Integrable (fun x ↦ χ x * ‖g' x‖) μ :=
    hg'.norm.bdd_mul (c := 1) hχ.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hχI x).1]
      exact (hχI x).2)
  have key : ∫ x, χ x * ‖g' x‖ ∂μ ≤ (∫ x, ⟪g' x, ψ x⟫ ∂μ) + ε := by
    calc ∫ x, χ x * ‖g' x‖ ∂μ
        ≤ ∫ x, (⟪g' x, ψ x⟫ + 2 * ‖g' x - h x‖ + δ * χ x) ∂μ :=
          integral_mono hi3 ((hi1.add hi2).add (hχi.const_mul δ)) fun x ↦
            mul_norm_le hδ (hχI x).1 (hχI x).2 (g' x) (h x)
      _ = (∫ x, ⟪g' x, ψ x⟫ ∂μ) + 2 * (∫ x, ‖g' x - h x‖ ∂μ) + δ * I := by
          have e3 := integral_add (hi1.add hi2) (hχi.const_mul δ)
          simp only [Pi.add_apply] at e3
          rw [e3, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith
  calc ∫⁻ x in K, ‖g x‖ₑ ∂μ = ∫⁻ x in K, ENNReal.ofReal (χ x * ‖g' x‖) ∂μ := by
        refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
        have hxS : x ∈ S := subset_tsupport _ (by simp [hχK hx])
        simp only [hχK hx, Pi.one_apply, one_mul, ofReal_norm,
          show g' x = g x from indicator_of_mem hxS g]
    _ ≤ ∫⁻ x, ENNReal.ofReal (χ x * ‖g' x‖) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, χ x * ‖g' x‖ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi3 (.of_forall fun x ↦
          mul_nonneg (hχI x).1 (norm_nonneg _))).symm
    _ ≤ ENNReal.ofReal ((∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) + ε) := by
        rw [e2]
        exact ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal (∫ x in Ω, ⟪g x, ψ x⟫ ∂μ) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ C + ε := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
        exact hC ψ hψ1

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

import PDEResLib.Toolkit.PDE.LinearEvolution.Duality.BackwardEstimate
import PDEResLib.Toolkit.FunctionalAnalysis.Duality.DualityExistence

/-!
# Existence for the regularized problem by duality

For `κ > 0` and a form `r` on `V` with `r(v, v) ≥ ‖v‖²_V − C_r ‖v‖²_H`, the regularized problem

  `∂ₜ u + S u + B(t) u + κ R u = F`,   `u(0) = u₀`,

has a weak solution `u ∈ L²(0, T; V)` (`LinearEvolutionData.exists_viscous_weak_solution`,
Theorem 2 of the design note `LINEAR-EVOLUTION-FRAMEWORK.md`). The data functional
`h ↦ ⟪u₀, h(0)⟫_H + ∫₀ᵀ ⟨F, h⟩` is bounded by the norm of the adjoint image of `h` in
`L²(0, T; V')` (the backward energy estimate, `LinearEvolutionData.backward_energy_le`), and the
Hilbert form of the duality principle (`LinearMap.exists_inner_eq_of_norm_le`) represents it on
`L²(0, T; V)`.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace PDEResLib

open TimeDependent

namespace LinearEvolutionData

variable {V W H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : LinearEvolutionData V W H)

/-- `a ≤ √K g` from `a² ≤ K g²`, `a, g ≥ 0`. -/
private theorem le_sqrt_mul_of_sq_le {a g K : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h : a ^ 2 ≤ K * g ^ 2) : a ≤ √K * g := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hg, ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt h

/-- The test `h` composed with `V → W`, as an element of `L²(0, T; W)`. -/
private theorem memLp_incVW_comp {h : ℝ → V} (hc : Continuous h) :
    MemLp (fun t ↦ P.incVW (h t)) 2 P.μ :=
  memLp_of_continuousOn_Icc (P.incVW.continuous.comp hc).continuousOn

/-- The source term of the data functional is the `L²` pairing of `F` with the test. -/
theorem integral_source_eq_inner {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {h : ℝ → V}
    (hc : Continuous h) :
    ∫ t in Ioo 0 P.T, F t (P.incVW (h t)) =
      ⟪(P.memLp_incVW_comp hc).toLp _, l2Rep P.μ F⟫ := by
  rw [inner_l2Rep hF]
  refine integral_congr_ae ?_
  filter_upwards [(P.memLp_incVW_comp hc).coeFn_toLp] with t ht
  rw [ht]

/-- `‖(P.incVW ∘ h)‖²_{L²(0, T; W)} = ∫₀ᵀ ‖h‖²_W`. -/
private theorem norm_toLp_incVW_sq {h : ℝ → V} (hc : Continuous h) :
    ‖(P.memLp_incVW_comp hc).toLp _‖ ^ 2 = ∫ t in Ioo 0 P.T, ‖P.incVW (h t)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(P.memLp_incVW_comp hc).coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

/-- The source term `t ↦ ⟨F(t), h(t)⟩` is integrable for `F ∈ L²(0, T; W')`, `h` continuous. -/
theorem integrable_source {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) {h : ℝ → V}
    (hc : Continuous h) : Integrable (fun t ↦ F t (P.incVW (h t))) P.μ := by
  have hc' := P.incVW.continuous.comp hc
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc'.continuousOn (s := Icc 0 P.T))
  refine ((hF.integrable one_le_two).norm.mul_const S).mono'
    (Continuous.comp_aestronglyMeasurable₂ (g := fun (L : StrongDual ℝ W) (w : W) ↦ L w)
      (continuous_fst.clm_apply continuous_snd) hF.aestronglyMeasurable hc'.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  exact ((F t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hS t (Ioo_subset_Icc_self ht)) (norm_nonneg _))

/-- The data functional as a linear map on the tests. -/
private def dataLinear (u₀ : H) {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) :
    backwardTests V P.T →ₗ[ℝ] ℝ where
  toFun h := P.dataFunctional u₀ F h
  map_add' h₁ h₂ := by
    have hc₁ := (differentiable_of_mem_backwardTests h₁.property).continuous
    have hc₂ := (differentiable_of_mem_backwardTests h₂.property).continuous
    simp only [dataFunctional, Submodule.coe_add, Pi.add_apply, map_add, inner_add_right]
    rw [integral_add (P.integrable_source hF hc₁) (P.integrable_source hF hc₂)]
    ring
  map_smul' c h := by
    simp only [dataFunctional, Submodule.coe_smul, Pi.smul_apply, map_smul, inner_smul_right,
      RingHom.id_apply, smul_eq_mul, integral_const_mul]
    ring

/-- **Existence for the regularized problem** (Theorem 2). For `κ > 0`, a form `r` on `V` with
`r(v, v) ≥ ‖v‖²_V − C_r ‖v‖²_H` (`C_r ≥ 0`), `u₀ ∈ H` and `F ∈ L²(0, T; W')`, there is a weak
solution `u ∈ L²(0, T; V)` of `∂ₜ u + S u + B(t) u + κ R u = F`, `u(0) = u₀`, with
`‖u‖_{L²(0, T; V)} ≤ (e^{4B} / κ)^{1/2} (‖u₀‖_H + (2c)^{-1/2} ‖F‖_{L²(0, T; W')})`,
`B = backwardRate κ C_r`. -/
theorem exists_viscous_weak_solution {κ Cr : ℝ} (hκ : 0 < κ) (hCr : 0 ≤ Cr)
    (r : V →L[ℝ] V →L[ℝ] ℝ) (hr : ∀ v, ‖v‖ ^ 2 - Cr * ‖P.ι v‖ ^ 2 ≤ r v v) (u₀ : H)
    {F : ℝ → StrongDual ℝ W} (hF : MemLp F 2 P.μ) :
    ∃ u : Lp V 2 P.μ, P.IsViscousWeakSolution κ r u₀ F u ∧
      ‖u‖ ≤ √(Real.exp (4 * P.backwardRate κ Cr) / κ) *
        (‖u₀‖ + (eLpNorm F 2 P.μ).toReal / √(2 * P.gardingConst)) := by
  set K := Real.exp (4 * P.backwardRate κ Cr) / κ
  have hK : 0 ≤ K := by positivity
  have hc2 : 0 < 2 * P.gardingConst := by linarith [P.gardingConst_pos]
  set Fn := (eLpNorm F 2 P.μ).toReal
  have hFn : ‖l2Rep P.μ F‖ = Fn := norm_l2Rep hF
  obtain ⟨u, hu, hub⟩ := LinearMap.exists_inner_eq_of_norm_le (P.viscousAdjoint κ r)
    (P.dataLinear u₀ hF) (C := √K * (‖u₀‖ + Fn / √(2 * P.gardingConst))) (by positivity)
    (fun h ↦ by
      have hc := (differentiable_of_mem_backwardTests h.property).continuous
      have hB := P.backward_energy_le hκ hCr r hr h.property
      set G := P.viscousAdjoint κ r h
      have hG : ‖G‖ = ‖l2Rep P.μ (P.viscousAdjointDual κ r h)‖ := rfl
      rw [← hG] at hB
      have hX := P.norm_toLp_incVW_sq hc
      set X := (P.memLp_incVW_comp hc).toLp _
      have hN : 0 ≤ κ * ∫ t in Ioo 0 P.T, ‖(h : ℝ → V) t‖ ^ 2 :=
        mul_nonneg hκ.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
      have h0 : ‖P.ι ((h : ℝ → V) 0)‖ ≤ √K * ‖G‖ :=
        le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) hK (by nlinarith [norm_nonneg X])
      have h1 : ‖X‖ ≤ √(K / (2 * P.gardingConst)) * ‖G‖ :=
        le_sqrt_mul_of_sq_le (norm_nonneg _) (norm_nonneg _) (by positivity) (by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; nlinarith [sq_nonneg ‖P.ι ((h : ℝ → V) 0)‖])
      have hsq : √(K / (2 * P.gardingConst)) = √K / √(2 * P.gardingConst) :=
        Real.sqrt_div' K hc2.le
      change |P.dataFunctional u₀ F h| ≤ _
      rw [dataFunctional, P.integral_source_eq_inner hF hc]
      calc |⟪u₀, P.ι ((h : ℝ → V) 0)⟫ + ⟪X, l2Rep P.μ F⟫|
          ≤ ‖u₀‖ * ‖P.ι ((h : ℝ → V) 0)‖ + ‖X‖ * Fn := by
            rw [← hFn]
            exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
              (abs_real_inner_le_norm _ _))
        _ ≤ ‖u₀‖ * (√K * ‖G‖) + √(K / (2 * P.gardingConst)) * ‖G‖ * Fn := by
            gcongr
        _ = √K * (‖u₀‖ + Fn / √(2 * P.gardingConst)) * ‖G‖ := by
            rw [hsq]; ring)
  refine ⟨u, fun h hh ↦ ?_, hub⟩
  have e := hu ⟨h, hh⟩
  rw [viscousAdjoint_apply, inner_l2Rep (P.memLp_viscousAdjointDual κ r hh)] at e
  change _ = P.dataFunctional u₀ F h at e
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [viscousAdjointDual_apply]

end LinearEvolutionData

end PDEResLib

import PDEResLib.Galerkin.BasisExistence
import PDEResLib.Galerkin.Parabolic.EnergyBound
import PDEResLib.Galerkin.Parabolic.Pointwise

/-!
# Parabolic problems, integrated in time
 The solution of `u' + A(t) u = f(t)`, `u(0) = u₀` on a Gelfand triple is a continuous path `uc` in
the pivot space `H`, and the equation holds in integrated form between any two times: `⟪uc(b), ιv⟫ −
⟪uc(a), ιv⟫ + ∫_a^b a(t; u(t), v) dt = ∫_a^b f(t)(v) dt`. The source is only assumed to be weakly
measurable, with a bound `|f(t)(v)| ≤ m(t) ‖v‖`, `m ∈ L²`.

## Main results

* `ParabolicForm.exists_integrated_solution`: existence of the path with the integrated equation.
-/

open MeasureTheory Set Filter Topology PDEResLib
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace AbstractGalerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G : GelfandTriple V H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M θ γ T : ℝ}

/-- **Existence for parabolic problems, with the integrated equation**: for a weakly measurable
source `F` with values in the dual of `V` and `u₀ ∈ H`, there is `u ∈ L²(0, T; V)`, which is a
continuous path `uc` in `H` with `uc(0) = u₀`, such that
`⟪uc(c₂), ιv⟫ − ⟪uc(c₁), ιv⟫ + ∫_{c₁}^{c₂} a(t; u(t), v) dt = ∫_{c₁}^{c₂} F(t)(v) dt`. -/
theorem ParabolicForm.exists_integrated_solution [TopologicalSpace.SeparableSpace V]
    (hH : ¬ FiniteDimensional ℝ H) (ha : ParabolicForm G a M θ γ) (hT : 0 < T)
    {F : ℝ → V →L[ℝ] ℝ} (hFm : ∀ v, Measurable fun t ↦ F t v) {m : ℝ → ℝ}
    (hm : MemLp m 2 (volume.restrict (Icc 0 T)))
    (hFb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v, |F t v| ≤ m t * ‖v‖) (u₀ : H) :
    ∃ (u : ℝ → V) (uc : ℝ → H), MemLp u 2 (volume.restrict (Icc 0 T)) ∧
      ContinuousOn uc (Icc 0 T) ∧ (∀ᵐ t ∂volume.restrict (Icc 0 T), uc t = G.ι (u t)) ∧
      uc 0 = u₀ ∧ ∀ c₁ ∈ Icc 0 T, ∀ c₂ ∈ Icc 0 T, ∀ v : V,
        IntervalIntegrable (fun t ↦ F t v) volume c₁ c₂ ∧
        IntervalIntegrable (fun t ↦ a t (u t) v) volume c₁ c₂ ∧
        ⟪uc c₂, G.ι v⟫ - ⟪uc c₁, G.ι v⟫ + (∫ t in c₁..c₂, a t (u t) v) =
          ∫ t in c₁..c₂, F t v := by
  obtain ⟨Bas⟩ := exists_basis G (G.not_finiteDimensional hH)
  have hF : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    refine hm.of_le ?_ ?_
    · have h1 : StronglyMeasurable fun t ↦ (InnerProductSpace.toDual ℝ V).symm (F t) :=
        Bas.stronglyMeasurable_of_inner fun v ↦ by
          simpa only [InnerProductSpace.toDual_symm_apply] using hFm v
      have h2 := (InnerProductSpace.toDual ℝ V).continuous.comp_stronglyMeasurable h1
      simp only [LinearIsometryEquiv.apply_symm_apply] at h2
      exact h2.aestronglyMeasurable
    · filter_upwards [hFb] with t ht
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ (ht v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  rw [← restrict_Ioc_eq_restrict_Icc] at hF
  obtain ⟨⟨u, hsol⟩, -⟩ := exists_unique_pointwiseSolution G Bas ha hT hF u₀
  obtain ⟨u', hu', heq, hprim⟩ := hsol.exists_primitive hT ha hF
  obtain ⟨hu, -, uc, hc, hae, h0⟩ := hsol
  have hall : EqOn (fun t ↦ G.j (uc t)) (fun t ↦ G.j u₀ + ∫ τ in (0 : ℝ)..t, u' τ) (Icc 0 T) := by
    refine Measure.eqOn_Icc_of_ae_eq volume hT.ne ?_ (G.j.continuous.comp_continuousOn hc) ?_
    · rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [hae, hprim] with t h1 h2
      rw [h1, h2]
    · refine continuousOn_const.add ?_
      have h1 : IntegrableOn u' (uIcc 0 T) := by
        rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact hu'.integrable one_le_two
      have := intervalIntegral.continuousOn_primitive_interval h1
      rwa [uIcc_of_le hT.le] at this
  rw [restrict_Ioc_eq_restrict_Icc] at hu hu' hF hae
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  refine ⟨u, uc, hu, hc, hae, h0, fun c₁ h1T c₂ h2T v ↦ ?_⟩
  have hint {P : ℝ → StrongDual ℝ V} (hP : MemLp P 2 (volume.restrict (Icc 0 T))) {c e : ℝ}
      (hc : c ∈ Icc 0 T) (he : e ∈ Icc 0 T) : IntervalIntegrable P volume c e :=
    IntegrableOn.intervalIntegrable (IntegrableOn.mono_set (hP.integrable one_le_two)
      (uIcc_subset_Icc hc he))
  have happ {P : ℝ → StrongDual ℝ V} {c e : ℝ} (hP : IntervalIntegrable P volume c e) :
      IntervalIntegrable (fun t ↦ P t v) volume c e :=
    ⟨(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hP.1,
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hP.2⟩
  have hu'v := happ (hint hu' h1T h2T)
  have hFv := happ (hint hF h1T h2T)
  have hform : ∀ᵐ t ∂volume.restrict (uIoc c₁ c₂), F t v - u' t v = a t (u t) v := by
    have h1 := heq v
    rw [restrict_Ioc_eq_restrict_Icc] at h1
    filter_upwards [ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc h1T h2T)) le_rfl) h1] with t h2
    rw [← h2, add_sub_cancel_left]
  refine ⟨hFv, (hFv.sub hu'v).congr_ae hform, ?_⟩
  have h1 {t : ℝ} (ht : t ∈ Icc 0 T) :
      ⟪uc t, G.ι v⟫ = G.j u₀ v + ∫ τ in (0 : ℝ)..t, u' τ v := by
    refine (DFunLike.congr_fun (hall ht) v).trans ?_
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply (hint hu' h0T ht)]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (happ (hint hu' h0T h1T)) hu'v
  have h3 : (∫ t in c₁..c₂, a t (u t) v) = (∫ t in c₁..c₂, F t v) - ∫ t in c₁..c₂, u' t v := by
    rw [← intervalIntegral.integral_sub hFv hu'v]
    exact (intervalIntegral.integral_congr_ae_restrict hform).symm
  rw [h1 h1T, h1 h2T, h3]
  linarith

end AbstractGalerkin

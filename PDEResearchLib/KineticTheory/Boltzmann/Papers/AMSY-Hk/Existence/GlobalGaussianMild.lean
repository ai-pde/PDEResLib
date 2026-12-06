import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianSemigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.Semigroup.CauchyProblem.DuhamelMildSolutionTimeDependent

/-! # Volterra construction of the Gaussian part in the splitting proof -/

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The Gaussian component in (S2) is constructed from the given polynomial solution:
Picard iteration uses the bounded feedback from its own Gaussian component.
The input only needs to be time-integrable after the velocity localization. -/
theorem exists_gaussianVolterra (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (B : X →L[ℂ] X) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → X} (hF : IntegrableOn F (Icc 0 T)) :
    ∃ u : ℝ → X, ContinuousOn u (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => S (t - r) (F r - B (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (u r)) := by
  let S₀ (t : ℝ) := (S (max t 0)).restrictScalars ℝ
  have hSc : Continuous fun p : ℝ × X => S₀ p.1 p.2 := by
    refine S.continuousOn_uncurry.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd) ?_
    exact fun p => ⟨le_max_right p.1 0, mem_univ p.2⟩
  have hS₀ (t) : ‖S₀ t‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max t 0) (le_max_right t 0)
  let w (t : ℝ) := ∫ r in (0 : ℝ)..t, S₀ (t - r) (F r)
  have hw : ContinuousOn w (Icc 0 T) :=
    Duhamel.TimeDependent.continuousOn_duhamelForcing S₀ hSc hS₀ hF
  have hLip (a b : X) : ‖-B a - -B b‖ ≤ ‖B‖ * ‖a - b‖ := by
    rw [neg_sub_neg, ← map_sub, norm_sub_rev a b]
    exact B.le_opNorm _
  obtain ⟨u, hu, hInt, hEq⟩ := Duhamel.TimeDependent.exists_mildSolution_td hT S₀ hSc
    (fun _ z => -B z) ((B.continuous.comp continuous_snd).neg)
    (fun _ => hLip) w hw hS₀ (norm_nonneg B)
  refine ⟨u, hu.continuousOn, fun t ht => ?_⟩
  have hForcing := Duhamel.TimeDependent.intervalIntegrable_forcing_integrand S₀ hSc hS₀ hF ht
  have hcongr (r : ℝ) (hr : r ∈ Icc 0 t) :
      S₀ (t - r) (F r) + S₀ (t - r) (-B (u r)) = S (t - r) (F r - B (u r)) := by
    rw [← map_add]
    change S (max (t - r) 0) (F r + -B (u r)) = _
    rw [max_eq_left (sub_nonneg.mpr hr.2)]
    exact congrArg (S (t - r)) (sub_eq_add_neg _ _).symm
  have hII := hForcing.add (hInt t ht)
  refine ⟨hII.congr ?_, ?_⟩
  · intro r hr
    exact hcongr r (by simpa only [uIcc_of_le ht.1] using uIoc_subset_uIcc hr)
  · rw [hEq t ht, ← intervalIntegral.integral_add hForcing (hInt t ht)]
    exact intervalIntegral.integral_congr fun r hr => hcongr r (by simpa [uIcc_of_le ht.1] using hr)

/-- Uniqueness of the Gaussian Volterra solution in the continuous
time class, including integrable time dependence of the source. -/
theorem eqOn_gaussianVolterra (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (B : X →L[ℂ] X) {T : ℝ} {F u v : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hU : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (F r - B (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (u r)))
    (hV : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (F r - B (v r))) volume 0 t ∧
        v t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (v r))) :
    EqOn u v (Icc 0 T) := by
  let S₀ (t : ℝ) := (S (max t 0)).restrictScalars ℝ
  have hS₀ (t : ℝ) : ‖S₀ t‖ ≤ 1 := by
    simpa only [S₀, ContinuousLinearMap.norm_restrictScalars, zero_mul, Real.exp_zero, mul_one]
      using hS (max t 0) (le_max_right t 0)
  let N (r : ℝ) (z : X) := F r - B z
  have hN (r : ℝ) (a b : X) : ‖N r a - N r b‖ ≤ ‖B‖ * ‖a - b‖ := by
    change ‖(F r - B a) - (F r - B b)‖ ≤ _
    rw [show (F r - B a) - (F r - B b) = -(B a - B b) by abel, norm_neg, ← map_sub]
    exact B.le_opNorm _
  have he {z : ℝ → X} {t r : ℝ} (h : 0 ≤ t) (hr : r ∈ uIcc 0 t) :
      S (t - r) (F r - B (z r)) = S₀ (t - r) (N r (z r)) := by
    rw [uIcc_of_le h] at hr
    change _ = S (max (t - r) 0) (F r - B (z r))
    rw [max_eq_left (sub_nonneg.mpr hr.2)]
  have hLift {z : ℝ → X}
      (hz : ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun r => S (t - r) (F r - B (z r))) volume 0 t ∧
          z t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - B (z r))) :
      ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => S₀ (t - r) (N r (z r))) volume 0 t ∧
        z t = 0 + ∫ r in (0 : ℝ)..t, S₀ (t - r) (N r (z r)) := by
    intro t ht
    exact ⟨(hz t ht).1.congr fun _ hr => he ht.1 (uIoc_subset_uIcc hr),
      (hz t ht).2.trans ((intervalIntegral.integral_congr fun _ => he ht.1).trans
        (zero_add _).symm)⟩
  exact Duhamel.TimeDependent.eqOn_of_eq_add_integral (norm_nonneg B) S₀ hS₀ N hN
    (fun _ => 0) hu hv (fun t ht => (hLift hU t ht).1) (fun t ht => (hLift hV t ht).1)
    (fun t ht => (hLift hU t ht).2) (fun t ht => (hLift hV t ht).2)

/-- A continuous real-linear symmetry that commutes with the propagator
and bounded feedback preserves the Volterra solution for symmetric forcing. -/
theorem gaussianVolterra_fixed_of_commutes (S : C0Semigroup ℂ X) (hS : S.IsBound 1 0)
    (C : X →L[ℂ] X) (J : X →L[ℝ] X)
    (hS' : ∀ r ≥ 0, ∀ z, J (S r z) = S r (J z))
    (hC : ∀ z, J (C z) = C (J z)) {T : ℝ} {F u : ℝ → X}
    (hu : ContinuousOn u (Icc 0 T))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), J (F t) = F t)
    (h : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (F r - C (u r))) volume 0 t ∧
        u t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (u r))) :
    ∀ t ∈ Icc 0 T, J (u t) = u t := by
  let v (t : ℝ) := J (u t)
  have hv : ContinuousOn v (Icc 0 T) := J.continuous.comp_continuousOn hu
  have hV (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun r => S (t - r) (F r - C (v r))) volume 0 t ∧
        v t = ∫ r in (0 : ℝ)..t, S (t - r) (F r - C (v r)) := by
    let p (r : ℝ) := S (t - r) (F r - C (u r))
    let q (r : ℝ) := S (t - r) (F r - C (v r))
    have he : (fun r => J (p r)) =ᵐ[volume.restrict (Ioo 0 t)] q := by
      have hr := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hF
      filter_upwards [hr, ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr' hi
      change J (S (t - r) (F r - C (u r))) = S (t - r) (F r - C (J (u r)))
      rw [hS' _ (sub_nonneg.mpr hi.2.le), map_sub, hC, hr']
    have hI : IntervalIntegrable p volume 0 t := (h t ht).1
    have hJ : IntervalIntegrable (fun r => J (p r)) volume 0 t :=
      ⟨J.integrable_comp hI.1, J.integrable_comp hI.2⟩
    have he' : (fun r => J (p r)) =ᵐ[volume.restrict (uIoc 0 t)] q := by
      simpa only [uIoc_of_le ht.1, restrict_Ioo_eq_restrict_Ioc] using he
    refine ⟨hJ.congr_ae he', ?_⟩
    calc
      J (u t) = J (∫ r in (0 : ℝ)..t, p r) := congrArg J (h t ht).2
      _ = ∫ r in (0 : ℝ)..t, J (p r) := (J.intervalIntegral_comp_comm hI).symm
      _ = _ := intervalIntegral.integral_congr_ae_restrict he'
  exact eqOn_gaussianVolterra S hS C hv hu hV h

end KineticTheory.Boltzmann.AMSY

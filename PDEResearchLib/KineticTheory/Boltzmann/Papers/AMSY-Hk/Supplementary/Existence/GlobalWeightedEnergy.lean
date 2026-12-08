import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeTimeTrace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.WeakTimeEnergy

/-! # Exponentially weighted energy on the viscous trial space -/

open Filter MeasureTheory Set PDEResLib
open scoped Interval

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Lions–Magenes energy identity with the exponential weight of (E1).
It requires only the original dual time derivative of the solution. -/
theorem weighted_forward_energy_identity {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T lam : ℝ} (hT : 0 < T)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hu : G.MemW 0 T 2 2 u w)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let E (r : ℝ) := ‖G.continuousRep 0 T u r‖ ^ 2
    let W (r : ℝ) := Real.exp (2 * lam * r)
    W t * E t - E 0 = ∫ r in (0 : ℝ)..t, (2 * W r) * (lam * E r + w r (u r)) := by
  intro E W
  have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have hW (r : ℝ) : HasDerivAt W ((2 * lam) * W r) r := by
    have h := ((hasDerivAt_id r).const_mul (2 * lam)).exp
    change HasDerivAt W (W r * (2 * lam * 1)) r at h
    rwa [mul_one, mul_comm (W r) (2 * lam)] at h
  have hWa : AbsolutelyContinuousOnInterval W 0 t :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id) :
      ContDiff ℝ 1 W)).absolutelyContinuousOnInterval 0 t
  have hac : AbsolutelyContinuousOnInterval (fun r => W r * E r) 0 t :=
    hWa.fun_mul ((hu.absolutelyContinuousOnInterval_norm_sq hT).mono hsub)
  have hde : ∀ᵐ r ∂volume.restrict (uIoc 0 t), HasDerivAt E (2 * w r (u r)) r := by
    rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    exact (hu.ae_hasDerivAt_norm_sq hT).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have he : (∫ r in (0 : ℝ)..t, deriv (fun q => W q * E q) r) =
      ∫ r in (0 : ℝ)..t, (2 * W r) * (lam * E r + w r (u r)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hde] with r hr
    change deriv (W * E) r = _
    rw [((hW r).mul hr).deriv]
    ring
  rw [hac.integral_deriv_eq_sub] at he
  simpa only [W, mul_zero, Real.exp_zero, one_mul] using he

/-- The forward estimate (E1) once the cutoff absorbs the energy growth.
The source and dissipation are the unweighted time densities. -/
theorem weighted_forward_energy_bound {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T lam : ℝ} (hT : 0 < T)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hu : G.MemW 0 T 2 2 u w)
    {D F : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T)
    (hF : IntervalIntegrable F volume 0 T)
    (h : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      lam * ‖G.ι (u r)‖ ^ 2 + w r (u r) + D r ≤ F r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let E (r : ℝ) := ‖G.continuousRep 0 T u r‖ ^ 2
    let W (r : ℝ) := Real.exp (2 * lam * r)
    W t * E t + (∫ r in (0 : ℝ)..t, (2 * W r) * D r) ≤
      E 0 + ∫ r in (0 : ℝ)..t, (2 * W r) * F r := by
  intro E W
  have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hE : ContinuousOn E [[(0 : ℝ), t]] := by
    rw [uIcc_of_le ht.1]
    exact ((hu.continuousOn_continuousRep hT).norm.pow 2).mono (Icc_subset_Icc_right ht.2)
  have hW : ContinuousOn (fun r => 2 * W r) [[(0 : ℝ), t]] :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have ha := ((hE.const_mul lam).intervalIntegrable
    |>.add (hu.intervalIntegrable_apply h₀ ht)).continuousOn_mul hW
  have hd := (hD.mono_set hsub).continuousOn_mul hW
  have hf := (hF.mono_set hsub).continuousOn_mul hW
  have hm := intervalIntegral.integral_mono_ae_restrict ht.1 (ha.add hd) hf ?_
  · rw [intervalIntegral.integral_add ha hd, ← weighted_forward_energy_identity G hT hu ht] at hm
    linarith only [hm]
  · rw [← restrict_Ioo_eq_restrict_Icc]
    have hle : ae (volume.restrict (Ioo 0 t)) ≤ ae (volume.restrict (Ioo 0 T)) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    filter_upwards [h.filter_mono hle, (hu.continuousRep_ae_eq hT).filter_mono hle]
      with r hr he
    change (2 * W r) * (lam * E r + w r (u r)) + (2 * W r) * D r ≤ (2 * W r) * F r
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [E, he] using hr

/-- Retain the dissipative term after inserting the exponential time
weight and applying Grönwall to the square-integrable frozen background. -/
theorem weighted_forward_energy_bound_of_background {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : GelfandTriple V H) {T lam : ℝ} (hT : 0 < T)
    {u : ℝ → V} {w : ℝ → StrongDual ℝ V} (hu : G.MemW 0 T 2 2 u w)
    {D F b : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T)
    (hF : IntervalIntegrable F volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hD₀ : ∀ r ∈ Icc 0 T, 0 ≤ D r) (hF₀ : ∀ r ∈ Icc 0 T, 0 ≤ F r)
    (hb₀ : ∀ r ∈ Icc 0 T, 0 ≤ b r)
    (h : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      lam * ‖G.ι (u r)‖ ^ 2 + w r (u r) + D r ≤ b r * ‖G.ι (u r)‖ ^ 2 + F r) :
    let W (r : ℝ) := Real.exp (2 * lam * r)
    let E (r : ℝ) := W r * ‖G.continuousRep 0 T u r‖ ^ 2
    ∀ t ∈ Icc 0 T, E t + (∫ r in (0 : ℝ)..t, (2 * W r) * D r) ≤
      Real.exp (∫ r in 0..T, 2 * b r) * (E 0 + ∫ r in 0..T, (2 * W r) * F r) := by
  intro W E
  have hW : Continuous fun r => 2 * W r :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hp : ContinuousOn (fun r => ‖G.continuousRep 0 T u r‖ ^ 2) (Icc 0 T) :=
    (hu.continuousOn_continuousRep hT).norm.pow 2
  have hE : ContinuousOn E (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hp
  have hE₀ : E 0 = ‖G.continuousRep 0 T u 0‖ ^ 2 := by simp [E, W]
  have hbE := (hb.const_mul 2).mul_continuousOn (uIcc_of_le hT.le ▸ hE)
  have hd := hD.continuousOn_mul hW.continuousOn
  have hf := hF.continuousOn_mul hW.continuousOn
  have hDp : ContinuousOn (fun r => ∫ τ in 0..r, (2 * W τ) * D τ) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp hd)
  apply energy_add_integral_dissipation_le_exp_integral hT.le (hb.const_mul 2) hd hf
    (fun r hr => mul_nonneg (by norm_num) (hb₀ r hr))
    (fun r hr => mul_nonneg (by dsimp [W]; positivity) (hD₀ r hr))
    (fun r hr => mul_nonneg (by dsimp [W]; positivity) (hF₀ r hr))
    (hE₀.symm ▸ sq_nonneg _) hbE
    ((hb.const_mul 2).mul_continuousOn (uIcc_of_le hT.le ▸ hDp))
  intro t ht
  have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have hr := weighted_forward_energy_bound G (lam := lam) hT hu hD
    (hF.add (hb.mul_continuousOn (uIcc_of_le hT.le ▸ hp))) (t := t) ?_ ht
  · have heq :
        (∫ r in 0..t, (2 * W r) * (F r + b r * ‖G.continuousRep 0 T u r‖ ^ 2)) =
          (∫ r in 0..t, (2 * W r) * F r) + ∫ r in 0..t, (2 * b r) * E r := by
      rw [← intervalIntegral.integral_add (hf.mono_set hsub) (hbE.mono_set hsub)]
      exact intervalIntegral.integral_congr fun r _ => by dsimp [E]; ring
    change E t + (∫ r in 0..t, (2 * W r) * D r) ≤
      ‖G.continuousRep 0 T u 0‖ ^ 2 +
        ∫ r in 0..t, (2 * W r) * (F r + b r * ‖G.continuousRep 0 T u r‖ ^ 2) at hr
    rw [heq, ← add_assoc, ← hE₀] at hr
    exact hr
  · filter_upwards [h, hu.continuousRep_ae_eq hT] with r hr he
    rw [he, add_comm (F r)]
    exact hr

end KineticTheory.Boltzmann.AMSY

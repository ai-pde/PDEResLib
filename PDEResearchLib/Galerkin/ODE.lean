import PDEResearchLib.Galerkin.Setting
import PDEResearchLib.Toolkit.ODE.Existence.AffineCaratheodoryGlobal
import PDEResearchLib.Toolkit.ODE.AbsolutelyContinuous

/-!
# Abstract Galerkin theory, II: the Galerkin ODE

The finite-dimensional Galerkin system `y' = F(t) − A(t) y`, `y(0) = y₀`, with `A` bounded and
measurable in `t` and `F` integrable on `[0, T]`, has a continuous, absolutely continuous solution
on `[0, T]` satisfying the ODE almost everywhere (`exists_galerkin_solution`, from pde_ai's
Carathéodory solver `affine_ode_exists_global_ac`), and the energy identity
`|y(t)|² = |y(0)|² + 2 ∫₀ᵗ ⟨y, y'⟩` holds (`norm_sq_eq_add_integral`).
-/

open MeasureTheory Set Filter Topology

namespace AbstractGalerkin

/-- The finite Galerkin system with bounded measurable coefficients and integrable forcing admits
a continuous solution with the prescribed initial value. Each coordinate is absolutely continuous
and satisfies the equation almost everywhere. -/
theorem exists_galerkin_solution {m : ℕ} {T : ℝ} (hT : 0 < T) (A : ℝ → Fin m → Fin m → ℝ)
    (F : ℝ → Fin m → ℝ) (y₀ : Fin m → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hA : ∀ t k j, |A t k j| ≤ κ)
    (hAm : ∀ k j, Measurable fun t => A t k j)
    (hFm : ∀ k, AEStronglyMeasurable (fun t => F t k) (volume.restrict (Icc 0 T)))
    (hFint : IntegrableOn (fun t => ‖F t‖) (Icc 0 T)) :
    ∃ y : ℝ → Fin m → ℝ, Continuous y ∧ y 0 = y₀ ∧
      (∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k,
        HasDerivAt (fun s => y s k) (F t k - ∑ j, A t k j * y t j) t := by
  -- extend the forcing by zero outside `[0,T]` and call pde_ai's Carathéodory solver
  set Fe : ℝ → Fin m → ℝ := fun t k => (Icc (0 : ℝ) T).indicator (fun s => F s k) t with hFe
  have hFem : ∀ k, AEStronglyMeasurable (fun t => Fe t k) volume := fun k =>
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hFm k)
  have hFenorm : (fun t => ‖Fe t‖) = (Icc (0 : ℝ) T).indicator (fun t => ‖F t‖) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · simp [hFe, Set.indicator_of_mem ht]
    · simp [hFe, Set.indicator_of_notMem ht]; rfl
  have hFeint : Integrable (fun t => ‖Fe t‖) volume := by
    rw [hFenorm]; exact (integrable_indicator_iff measurableSet_Icc).mpr hFint
  have hAm' : ∀ k j, AEStronglyMeasurable (fun t => A t k j) volume := fun k j =>
    (hAm k j).aestronglyMeasurable
  obtain ⟨y, hyc, hy0, hyint, hyae⟩ :=
    affine_ode_exists_global_ac hT A Fe y₀ hκ hA hAm' hFem hFeint
  have hfieldint : IntervalIntegrable (fun s => affineField A Fe s (y s)) volume 0 T :=
    affineField_comp_intervalIntegrable hκ hA hAm' hFem hFeint hyc 0 T
  refine ⟨y, hyc, hy0, fun k => absolutelyContinuousOnInterval_of_integral_eq hT hfieldint
    hyint k, ?_⟩
  filter_upwards [hyae, ae_restrict_mem measurableSet_Icc] with t hd ht k
  have hk := hasDerivAt_pi.1 hd k
  simpa [affineField, hFe, Set.indicator_of_mem ht] using hk

/-- Energy identity for an absolutely continuous vector function. -/
theorem norm_sq_eq_add_integral {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {y y' : ℝ → Fin m → ℝ}
    (hac : ∀ k, AbsolutelyContinuousOnInterval (fun t => y t k) 0 T)
    (hd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k, HasDerivAt (fun s => y s k) (y' t k) t) :
    ∀ t ∈ Icc 0 T, ∑ k, y t k ^ 2
      = ∑ k, y 0 k ^ 2 + ∫ s in (0 : ℝ)..t, 2 * ∑ k, y s k * y' s k := by
  intro t ht
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc le_rfl ht.2
  have hac' : ∀ k, AbsolutelyContinuousOnInterval (fun s => y s k) 0 t := fun k =>
    (hac k).mono hsub
  -- a.e. on `(0,t]` the derivative of each coordinate is `y'`
  have hd' : ∀ᵐ s, s ∈ Set.uIoc (0 : ℝ) t → ∀ k, deriv (fun s => y s k) s = y' s k := by
    have := (ae_restrict_iff' measurableSet_Icc).1 hd
    filter_upwards [this] with s hs hsI k
    rw [Set.uIoc_of_le ht.1] at hsI
    exact (hs ⟨hsI.1.le, hsI.2.trans ht.2⟩ k).deriv
  have hcongr : (∫ s in (0 : ℝ)..t, 2 * ∑ k, y s k * y' s k)
      = ∫ s in (0 : ℝ)..t, ∑ k, (deriv (fun s => y s k) s * y s k
          + y s k * deriv (fun s => y s k) s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd'] with s hs hsI
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hs hsI k]; ring
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)), IntervalIntegrable
      (fun s => deriv (fun s => y s k) s * y s k + y s k * deriv (fun s => y s k) s)
      volume 0 t := fun k _ =>
    ((hac' k).intervalIntegrable_deriv.mul_continuousOn (hac' k).continuousOn).add
      ((hac' k).intervalIntegrable_deriv.continuousOn_mul (hac' k).continuousOn)
  rw [hcongr, intervalIntegral.integral_finsetSum hint]
  simp_rw [(hac' _).integral_deriv_mul_eq_sub (hac' _)]
  rw [Finset.sum_sub_distrib]
  simp [sq]

end AbstractGalerkin

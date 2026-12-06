import PDEResearchLib.Toolkit.ODE.GronwallIntegral

/-! # Integrating the short-time weighted energy inequality -/

open MeasureTheory Set PDEResLib

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Keep the integrated velocity dissipation on the left when applying Grönwall
to the differential inequality in AMSY (6.10). The energy may be absolutely
continuous and the differential inequality may hold almost everywhere. -/
theorem energy_add_integral_dissipation_le_exp {E D F : ℝ → ℝ} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hD : IntervalIntegrable D volume 0 T) (hF : IntervalIntegrable F volume 0 T)
    (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t) (hF₀ : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hE₀ : 0 ≤ E 0)
    (hdiff : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv E t + D t ≤ C * E t + F t) :
    ∀ t ∈ Icc 0 T, E t + (∫ τ in 0..t, D τ) ≤
      Real.exp (C * T) * (E 0 + ∫ τ in 0..T, F τ) := by
  let I (t : ℝ) := ∫ τ in (0 : ℝ)..t, D τ
  let A (t : ℝ) := E t + I t
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    hE.add (hD.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hI₀ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ I t :=
    intervalIntegral.integral_nonneg ht.1 (fun τ hτ => hD₀ τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  have hDderiv : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), HasDerivAt I (D t) t := by
    have he := hD.ae_hasDerivAt_integral
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [he] with t ht htI
    exact ht (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
  have hEderiv : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), DifferentiableAt ℝ E t := by
    rw [← uIcc_of_le hT]
    exact (ae_restrict_iff' measurableSet_uIcc).mpr hE.ae_differentiableAt
  have hAdiff : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), deriv A t ≤ C * A t + F t := by
    filter_upwards [hDderiv, hEderiv, hdiff, ae_restrict_mem measurableSet_Icc]
      with t htD htE ht htT
    have he : deriv A t = deriv E t + D t := (htE.hasDerivAt.add htD).deriv
    rw [he]
    exact ht.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hI₀ t htT)) hC) _)
  have hA₀ : A 0 = E 0 := by simp [A, I]
  exact hA.le_exp_mul_mul_add_integral hT hC hF hAdiff hF₀ hA₀.le hE₀

/-- Integral energy inequality with the integrable, time-dependent
coefficient of the frozen background. The dissipation stays on the
left throughout the Grönwall argument. -/
theorem energy_add_integral_dissipation_le_exp_integral {E D F β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hβ : IntervalIntegrable β volume 0 T)
    (_hD : IntervalIntegrable D volume 0 T) (hF : IntervalIntegrable F volume 0 T)
    (hβ₀ : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hD₀ : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hF₀ : ∀ t ∈ Icc 0 T, 0 ≤ F t) (hE₀ : 0 ≤ E 0)
    (hβE : IntervalIntegrable (fun t => β t * E t) volume 0 T)
    (hβD : IntervalIntegrable (fun t => β t * (∫ τ in 0..t, D τ)) volume 0 T)
    (h : ∀ t ∈ Icc 0 T, E t + (∫ τ in 0..t, D τ) ≤
      E 0 + (∫ τ in 0..t, F τ) + ∫ τ in 0..t, β τ * E τ) :
    ∀ t ∈ Icc 0 T, E t + (∫ τ in 0..t, D τ) ≤
      Real.exp (∫ τ in 0..T, β τ) * (E 0 + ∫ τ in 0..T, F τ) := by
  let P (t : ℝ) := E t + ∫ τ in 0..t, D τ
  let C := E 0 + ∫ τ in 0..T, F τ
  have hβP : IntervalIntegrable (fun t => β t * P t) volume 0 T := by
    simpa only [P, mul_add] using hβE.add hβD
  have hInt {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 T)
      (hq₀ : ∀ t ∈ Icc 0 T, 0 ≤ q t) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in 0..t, q s) ≤ ∫ s in 0..T, q s := by
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hq₀ s ⟨hs.1.le, hs.2⟩) hq
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) : P t ≤ C + ∫ τ in 0..t, β τ * P τ := by
    refine (h t ht).trans (add_le_add (add_le_add le_rfl (hInt hF hF₀ t ht)) ?_)
    have hsub : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
    refine intervalIntegral.integral_mono_on ht.1 (hβE.mono_set hsub) (hβP.mono_set hsub)
      fun s hs => ?_
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hs.1 fun r hr => hD₀ r ⟨hr.1, hr.2.trans hs'.2⟩))
      (hβ₀ s hs')
  intro t ht
  have hb := le_mul_exp_of_le_add_integral_mul_const hβ
    ((ae_restrict_mem measurableSet_Icc).mono hβ₀) hβP hI ht
  have hC : 0 ≤ C := add_nonneg hE₀ (intervalIntegral.integral_nonneg hT hF₀)
  exact hb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hInt hβ hβ₀ t ht)) hC).trans_eq
    (mul_comm _ _))

/-- Small initial energy and a short interval make the estimate of
(7.14) preserve the two bounds used in the iteration. -/
theorem exists_frozen_iteration_radius_time {C₀ C₁ D δ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ R > (0 : ℝ), R ≤ δ ∧ ∃ T > (0 : ℝ),
      ∀ E₀ r b : ℝ, 0 ≤ E₀ → 0 ≤ b →
        E₀ ≤ R / 8 → r ≤ C₀ * T + C₁ * R →
        b ≤ R / 128 + D * T * R →
        Real.exp r * (E₀ + b) ≤ R / 2 := by
  let R := min δ (Real.log 2 / (2 * (1 + C₁)))
  let T := min (Real.log 2 / (2 * (1 + C₀))) (1 / (32 * (1 + D)))
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hR : 0 < R := lt_min hδ (div_pos hlog (by positivity))
  have hT : 0 < T := lt_min (div_pos hlog (by positivity)) (by positivity)
  have hrR : C₁ * R ≤ Real.log 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left
      (min_le_right δ (Real.log (2 : ℝ) / (2 * (1 + C₁)))) (show 0 ≤ 1 + C₁ by positivity)
    change (1 + C₁) * R ≤ _ at h
    have hden : 0 < 1 + C₁ := by positivity
    rw [show (1 + C₁) * (Real.log 2 / (2 * (1 + C₁))) = Real.log 2 / 2 by
      field_simp [hden.ne']] at h
    linarith
  have hrT : C₀ * T ≤ Real.log 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left
      (Real.log (2 : ℝ) / (2 * (1 + C₀))) (1 / (32 * (1 + D))))
      (show 0 ≤ 1 + C₀ by positivity)
    change (1 + C₀) * T ≤ _ at h
    have hden : 0 < 1 + C₀ := by positivity
    rw [show (1 + C₀) * (Real.log 2 / (2 * (1 + C₀))) = Real.log 2 / 2 by
      field_simp [hden.ne']] at h
    linarith
  have hbT : D * T ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right
      (Real.log (2 : ℝ) / (2 * (1 + C₀))) (1 / (32 * (1 + D))))
      (show 0 ≤ 1 + D by positivity)
    change (1 + D) * T ≤ _ at h
    have hden : 0 < 1 + D := by positivity
    rw [show (1 + D) * (1 / (32 * (1 + D))) = 1 / 32 by
      field_simp [hden.ne']] at h
    linarith
  refine ⟨R, hR, min_le_left _ _, T, hT, fun E₀ r b hE₀ hb hE hr hb' => ?_⟩
  have hExp : Real.exp r ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num))
  have hB := hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbT hR.le))
  exact (mul_le_mul_of_nonneg_right hExp (add_nonneg hE₀ hb)).trans (by linarith)

/-- The time in the invariant-radius estimate may also satisfy an
independent small-time bound from the difference energy. -/
theorem exists_frozen_iteration_radius_time_le {C₀ C₁ D δ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hδ : 0 < δ) (hT₀ : 0 < T₀) :
    ∃ R > (0 : ℝ), R ≤ δ ∧ ∃ T > (0 : ℝ), T ≤ T₀ ∧
      ∀ E₀ r b : ℝ, 0 ≤ E₀ → 0 ≤ b →
        E₀ ≤ R / 8 → r ≤ C₀ * T + C₁ * R →
        b ≤ R / 128 + D * T * R →
        Real.exp r * (E₀ + b) ≤ R / 2 := by
  obtain ⟨R, hR, hrδ, T, hT, h⟩ := exists_frozen_iteration_radius_time hC₀ hC₁ hD hδ
  refine ⟨R, hR, hrδ, min T T₀, lt_min hT hT₀, min_le_right _ _, ?_⟩
  intro E₀ r b hE₀ hb hE hr hb'
  have ht : min T T₀ ≤ T := min_le_left _ _
  exact h E₀ r b hE₀ hb hE
    (hr.trans (add_le_add (mul_le_mul_of_nonneg_left ht hC₀) le_rfl))
    (hb'.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD) hR.le)))

end KineticTheory.Boltzmann.AMSY

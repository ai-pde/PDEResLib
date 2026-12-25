import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PDE.Background.CalculusMeasureTheory.SingularIntervalIntegral

/-!
# Fubini on a triangle

For a function `W σ s` integrable on the open triangle `{0 < s < σ < t}` (product Lebesgue
measure), the two iterated interval integrals agree:

`∫₀ᵗ (∫ₛᵗ W σ s dσ) ds = ∫₀ᵗ (∫₀^σ W σ s ds) dσ`.

This is the change of order of integration used in Duhamel-type representation formulas
(`u(t) = ∫₀ᵗ S(t-s) f(s) ds`), where the inner time integral is singular at `σ = s` and only
integrability (not continuity) on the triangle is available.

## Main declarations

* `FubiniTriangle.integral_integral_swap_triangle` — the change of order of integration;
* `FubiniTriangle.integrableOn_triangle_of_bound` — integrability on the triangle of a function
  continuous on `{s < σ}` and dominated by `C (σ − s)^{-1/2}`.
-/

open MeasureTheory Set Filter

namespace FubiniTriangle

/-- The open triangle `{(σ, s) : 0 < s < σ < t}` is measurable. -/
theorem measurableSet_triangle (t : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  have hEq : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} =
      {p : ℝ × ℝ | 0 < p.2} ∩ ({p | p.2 < p.1} ∩ {p | p.1 < t}) := by
    ext p; simp
  rw [hEq]; exact h1.inter (h2.inter h3)

/-- **Fubini on the triangle** `{(σ, s) : 0 < s < σ < t}`. -/
theorem integral_integral_swap_triangle {W : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hW : IntegrableOn (fun p : ℝ × ℝ => W p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} (volume.prod volume)) :
    ∫ s in (0:ℝ)..t, ∫ σ in s..t, W σ s = ∫ σ in (0:ℝ)..t, ∫ s in (0:ℝ)..σ, W σ s := by
  set T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} with hT_def
  have hT : MeasurableSet T := measurableSet_triangle t
  set G : ℝ × ℝ → ℝ := T.indicator (fun p => W p.1 p.2) with hG_def
  have hG : Integrable G (volume.prod volume) := hW.integrable_indicator hT
  -- Step A: the left iterated integral as a double integral of `G`.
  have hA : ∫ s in (0:ℝ)..t, ∫ σ in s..t, W σ s = ∫ s, ∫ σ, G (σ, s) := by
    rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext σ
      simp only [G, T, indicator, mem_setOf_eq, mem_Ioo]
      simp [hs.1]
    · rw [indicator_of_notMem hs]
      have h0 : ∀ σ, G (σ, s) = 0 := by
        intro σ
        simp only [G, indicator]
        rw [if_neg]
        intro h
        exact hs ⟨h.1, le_of_lt (h.2.1.trans h.2.2)⟩
      simp [h0]
  -- Step B: Fubini.
  have hB : ∫ s, ∫ σ, G (σ, s) = ∫ σ, ∫ s, G (σ, s) := by
    have hswap : Integrable (Function.uncurry fun s σ => G (σ, s)) (volume.prod volume) := hG.swap
    exact integral_integral_swap hswap
  -- Step C: the right iterated integral as a double integral of `G`.
  have hC : ∫ σ, ∫ s, G (σ, s) = ∫ σ in (0:ℝ)..t, ∫ s in (0:ℝ)..σ, W σ s := by
    rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have hne : ∀ᵐ σ : ℝ ∂volume, σ ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hne] with σ hσ
    by_cases hσ' : σ ∈ Ioc 0 t
    · have hσt : σ < t := lt_of_le_of_ne hσ'.2 hσ
      rw [indicator_of_mem hσ', intervalIntegral.integral_of_le hσ'.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      simp only [G, T, indicator, mem_setOf_eq, mem_Ioo]
      simp [hσt]
    · rw [indicator_of_notMem hσ']
      have h0 : ∀ s, G (σ, s) = 0 := by
        intro s
        simp only [G, indicator]
        rw [if_neg]
        intro h
        exact hσ' ⟨h.1.trans h.2.1, h.2.2.le⟩
      simp [h0]
  rw [hA, hB, hC]

/-- **Integrability on the triangle** of a function continuous on `{s < σ}` and dominated by
`C (σ − s)^{-1/2}`. -/
theorem integrableOn_triangle_of_bound {W : ℝ → ℝ → ℝ} {t C : ℝ} (_ht : 0 < t) (hC : 0 ≤ C)
    (hW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) {p | p.2 < p.1})
    (hbound : ∀ σ s, s < σ → |W σ s| ≤ C * (σ - s) ^ (-(1/2:ℝ))) :
    IntegrableOn (fun p : ℝ × ℝ => W p.1 p.2) {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t}
      (volume.prod volume) := by
  set T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < t} with hT_def
  have hT : MeasurableSet T := measurableSet_triangle t
  have hTsub : T ⊆ {p : ℝ × ℝ | p.2 < p.1} := fun p hp => hp.2.1
  set G : ℝ × ℝ → ℝ := T.indicator (fun p => W p.1 p.2) with hG_def
  have hGmeas : AEStronglyMeasurable G (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hT).mpr ((hW.mono hTsub).aestronglyMeasurable hT)
  rw [← integrable_indicator_iff hT, integrable_prod_iff hGmeas]
  have hslice_eq : ∀ σ ∈ Ioo 0 t, (fun s => G (σ, s)) = (Ioo 0 σ).indicator (fun s => W σ s) := by
    intro σ hσ; ext s
    simp only [G, T, indicator, mem_setOf_eq, mem_Ioo]
    simp [hσ.2]
  have hslice_zero : ∀ σ, σ ∉ Ioo 0 t → ∀ s, G (σ, s) = 0 := by
    intro σ hσ s
    simp only [G, indicator]
    rw [if_neg]
    intro h
    exact hσ ⟨h.1.trans h.2.1, h.2.2⟩
  have hbnd_int : ∀ σ ∈ Ioo 0 t,
      IntegrableOn (fun s => C * (σ - s) ^ (-(1/2:ℝ))) (Ioo 0 σ) := by
    intro σ hσ
    have h := (SingularIntervalIntegral.intervalIntegrable_sub_rpow_neg_half 0 σ).const_mul C
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.1.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at h
  have hWσ_int : ∀ σ ∈ Ioo 0 t, IntegrableOn (fun s => W σ s) (Ioo 0 σ) := by
    intro σ hσ
    have hcont : ContinuousOn (fun s => W σ s) (Ioo 0 σ) :=
      hW.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => hs.2)
    have h := SingularIntervalIntegral.intervalIntegrable_of_bound_Ioo hσ.1.le hcont
      ((SingularIntervalIntegral.intervalIntegrable_sub_rpow_neg_half 0 σ).const_mul C)
      (fun s hs => hbound σ s hs.2)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.1.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at h
  have hWσ_bound : ∀ σ ∈ Ioo 0 t, ∫ s, ‖G (σ, s)‖ ≤ 2 * C * Real.sqrt t := by
    intro σ hσ
    calc ∫ s, ‖G (σ, s)‖
        = ∫ s in Ioo 0 σ, ‖W σ s‖ := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1; ext s
          rw [congrFun (hslice_eq σ hσ) s]
          exact norm_indicator_eq_indicator_norm _ _
      _ ≤ ∫ s in Ioo 0 σ, C * (σ - s) ^ (-(1/2:ℝ)) := by
          apply setIntegral_mono_on (hWσ_int σ hσ).norm (hbnd_int σ hσ) measurableSet_Ioo
          intro s hs
          rw [Real.norm_eq_abs]; exact hbound σ s hs.2
      _ = C * (2 * Real.sqrt (σ - 0)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hσ.1.le,
            intervalIntegral.integral_const_mul,
            SingularIntervalIntegral.integral_sub_rpow_neg_half hσ.1.le]
      _ ≤ 2 * C * Real.sqrt t := by
          rw [sub_zero]
          have := Real.sqrt_le_sqrt hσ.2.le
          nlinarith [Real.sqrt_nonneg σ]
  refine ⟨Eventually.of_forall fun σ => ?_, ?_⟩
  · by_cases hσ : σ ∈ Ioo 0 t
    · rw [hslice_eq σ hσ]; exact (hWσ_int σ hσ).integrable_indicator measurableSet_Ioo
    · have h0 : (fun s => G (σ, s)) = fun _ => 0 := funext (hslice_zero σ hσ)
      rw [h0]; exact integrable_zero _ _ _
  · have hmeas : AEStronglyMeasurable (fun σ => ∫ s, ‖G (σ, s)‖) volume :=
      hGmeas.norm.integral_prod_right'
    have hdom : Integrable ((Ioo 0 t).indicator (fun _ => 2 * C * Real.sqrt t)) volume :=
      (integrableOn_const (measure_Ioo_lt_top).ne).integrable_indicator measurableSet_Ioo
    refine hdom.mono' hmeas (Eventually.of_forall fun σ => ?_)
    by_cases hσ : σ ∈ Ioo 0 t
    · rw [indicator_of_mem hσ, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun s => norm_nonneg _)]
      exact hWσ_bound σ hσ
    · rw [indicator_of_notMem hσ]
      have h0 : ∀ s, G (σ, s) = 0 := hslice_zero σ hσ
      simp only [h0, norm_zero, integral_zero, le_refl]

end FubiniTriangle

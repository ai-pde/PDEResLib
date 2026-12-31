import PDEResLib.KineticTheory.Boltzmann.MacroMicro.Interaction.TranslationSlope
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-! # Time integration by parts in the moment interaction functional -/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local notation "L" => Lp ℝ 2 μ

/-- The step sizes `ε / (n + 1)` tend to zero without being zero. -/
private theorem tendsto_signedSlopeStep (ε : ℝ) (hε : ε ≠ 0) :
    Tendsto (fun n : ℕ ↦ ε * (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  · exact Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr
      (mul_ne_zero hε (one_div_ne_zero (by positivity)))

/-- The time product rule for a pairing with one spatial derivative.
The derivative may fall on either factor in the time derivative, so
each factor needs only one spatial derivative and an L² time derivative. -/
theorem integral_momentInteraction_deriv {a b s t : ℝ} (ha : a ≤ s) (h : s ≤ t) (ht : t < b)
    {P Q p q DP DQ : ℝ → L} {v : E}
    (hp : MemLp p 2 (volume.restrict (Ioo a b))) (hq : MemLp q 2 (volume.restrict (Ioo a b)))
    (hDP : MemLp DP 2 (volume.restrict (Ioo a b))) (hDQ : MemLp DQ 2 (volume.restrict (Ioo a b)))
    (hP : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, P y - P x = ∫ τ in x..y, p τ)
    (hQ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, Q y - Q x = ∫ τ in x..y, q τ)
    (hD : ∀ᵐ x ∂volume.restrict (Ioo a b),
      HasWeakLineDeriv μ ⊤ (P x : E → ℝ) v (DP x) ∧ HasWeakLineDeriv μ ⊤ (Q x : E → ℝ) v (DQ x))
    (hsD : HasWeakLineDeriv μ ⊤ (Q s : E → ℝ) v (DQ s))
    (htD : HasWeakLineDeriv μ ⊤ (Q t : E → ℝ) v (DQ t)) :
    (∫ x in s..t, ⟪p x, DQ x⟫ - ⟪DP x, q x⟫) = ⟪P t, DQ t⟫ - ⟪P s, DQ s⟫ := by
  let μ₀ := volume.restrict (Ioo a b)
  let ν := volume.restrict (Ioc s t)
  have hνSet : Ioc s t ⊆ Ioo a b := fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_lt ht⟩
  have hν : ν ≤ μ₀ := Measure.restrict_mono hνSet le_rfl
  have hpν := hp.mono_measure hν
  have hqν := hq.mono_measure hν
  have hDPν := hDP.mono_measure hν
  have hDQν := hDQ.mono_measure hν
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝[≠] 0) := by
    simpa only [one_mul] using tendsto_signedSlopeStep 1 one_ne_zero
  have hr' : Tendsto (-r) atTop (𝓝[≠] 0) := by
    change Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0)
    simpa only [neg_one_mul] using tendsto_signedSlopeStep (-1) (by norm_num)
  let F (n : ℕ) (x : ℝ) := ⟪p x, momentSlope v (r n) (Q x)⟫ -
    ⟪momentSlope v (-r n) (P x), q x⟫
  have hDν := ae_mono hν hD
  have hab : a ≤ b := ha.trans (h.trans ht.le)
  have hpI : IntegrableOn p (Ioo a b) := hp.integrable one_le_two
  have hqI : IntegrableOn q (Ioo a b) := hq.integrable one_le_two
  have hPc := (absolutelyContinuousOnInterval_of_sub_eq_integral hab hpI hP).continuousOn
  have hQc := (absolutelyContinuousOnInterval_of_sub_eq_integral hab hqI hQ).continuousOn
  have hSub : Ioc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.trans ht.le⟩
  have hPm : AEStronglyMeasurable P ν :=
    (hPc.mono hSub).aestronglyMeasurable measurableSet_Ioc
  have hQm : AEStronglyMeasurable Q ν :=
    (hQc.mono hSub).aestronglyMeasurable measurableSet_Ioc
  have hF (n : ℕ) : AEStronglyMeasurable (F n) ν :=
    (hpν.aestronglyMeasurable.inner
      ((momentSlope v (r n)).continuous.comp_aestronglyMeasurable hQm)).sub
      (((momentSlope v (-r n)).continuous.comp_aestronglyMeasurable hPm).inner
      hqν.aestronglyMeasurable)
  have hInt : Integrable (fun x ↦ ‖p x‖ * ‖DQ x‖ + ‖DP x‖ * ‖q x‖) ν :=
    (hpν.norm.integrable_mul hDQν.norm).add (hDPν.norm.integrable_mul hqν.norm)
  have hBound (n : ℕ) : ∀ᵐ x ∂ν, ‖F n x‖ ≤ ‖p x‖ * ‖DQ x‖ + ‖DP x‖ * ‖q x‖ := by
    filter_upwards [hDν] with x hx
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_momentSlope_le hx.2 _) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_momentSlope_le hx.1 _) (norm_nonneg _))))
  have hLim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ F n x) atTop (𝓝 (⟪p x, DQ x⟫ - ⟪DP x, q x⟫)) := by
    filter_upwards [hDν] with x hx
    exact (tendsto_const_nhds.inner ((tendsto_momentSlope hx.2).comp hr)).sub
      (((tendsto_momentSlope hx.1).comp hr').inner tendsto_const_nhds)
  have hL := tendsto_integral_of_dominated_convergence _ hF hInt hBound hLim
  let B (n : ℕ) : L →L[ℝ] L →L[ℝ] ℝ := ((innerSL ℝ).flip.comp (momentSlope v (r n))).flip
  have hB (n : ℕ) (f g : L) : B n f g = ⟪f, momentSlope v (r n) g⟫ := rfl
  have hEq (n : ℕ) : (∫ x, F n x ∂ν) =
      ⟪P t, momentSlope v (r n) (Q t)⟫ - ⟪P s, momentSlope v (r n) (Q s)⟫ := by
    have h₀ : s ∈ Icc a b := ⟨ha, h.trans ht.le⟩
    have h₁ : t ∈ Icc a b := ⟨ha.trans h, ht.le⟩
    have he := integral_eq_sub_of_bilinear (B n) hpI hqI hP hQ h₀ h₁
    simp only [hB, intervalIntegral.integral_of_le h] at he
    convert he using 1
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      simp only [F, inner_momentSlope v (r n) (P x) (q x), sub_eq_add_neg]
  have hR : Tendsto (fun n ↦ ⟪P t, momentSlope v (r n) (Q t)⟫ -
      ⟪P s, momentSlope v (r n) (Q s)⟫) atTop (𝓝 (⟪P t, DQ t⟫ - ⟪P s, DQ s⟫)) :=
    (tendsto_const_nhds.inner ((tendsto_momentSlope htD).comp hr)).sub
      (tendsto_const_nhds.inner ((tendsto_momentSlope hsD).comp hr))
  rw [intervalIntegral.integral_of_le h]
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hEq n).symm)

end KineticTheory.Boltzmann

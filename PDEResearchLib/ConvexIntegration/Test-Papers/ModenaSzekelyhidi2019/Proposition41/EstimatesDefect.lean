import PDEResearchLib.ConvexIntegration.«Test-Papers».ModenaSzekelyhidi2019.Proposition41.EstimatesDefectInt

/-!
# The estimates of the new defect field (Sections 6.2–6.4)

`StepData.exists_R₁_bound` (Lemmas 6.1–6.7): for `t ∈ [0, 1]` and admissible parameters,

  `‖R₁(t)‖_{L¹} ≤ δ/4 + K (1/λ' + 1/λ'' + μ'^{−n} + μ''^{−n} + λ' K_int(μ')/λ'')`,

with `K` depending only on the step data and `K_int(μ) = Σⱼ (‖DΘʲ_μ‖_∞ + ‖D pipeⱼ‖_∞)`. The six
pieces: `R_ψ` (Lemma 6.3, `≤ δ/4`), `R_quadr` (Lemma 6.4) and `R_transport` (Lemma 6.5) by the
improved antidivergence (`≲ 1/λ`), `R_Nash` (Lemma 6.6, `≲ μ^{−n}`), `R_corr` (Lemma 6.7, the mean
value of fast oscillations), and the interactions `R_int` (Lemma 6.1, the improved Hölder
inequality with a diffeomorphism, `SDiff.eLpNorm_mul_comp_nsmul_le`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration.NonRenormalized.StepData

variable {n : ℕ} (D : StepData n)

/-- **Lemmas 6.1–6.7.** -/
theorem exists_R₁_bound : ∃ K, 0 ≤ K ∧ ∀ (l : Fin 2 → ℕ) (m : Fin 2 → ℝ),
    (∀ i, 2 * ((n + 1 : ℕ) : ℝ) < m i) → (∀ i, l i ≠ 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (D.R₁ l m t) 1 (vol (Fin (n + 1)))).toReal
        ≤ D.δ / 4 + K * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹ + m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ))
          + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ)) := by
  obtain ⟨K1, hK10, h1⟩ := D.exists_Rquadr_bound
  obtain ⟨K2, hK20, h2⟩ := D.exists_Rint_bound
  obtain ⟨K3, hK30, h3⟩ := D.exists_Rtr_bound
  obtain ⟨K4, hK40, h4⟩ := D.exists_RNash_bound
  obtain ⟨K5, hK50, h5⟩ := D.exists_Rcorr_bound
  refine ⟨K1 + K2 + K3 + K4 + K5, by positivity, fun l m hm hl t ht => ?_⟩
  have hm0 := m_pos hm 0
  have hm1 := m_pos hm 1
  have hr0 := Real.rpow_nonneg hm0.le (-(n : ℝ))
  have hr1 := Real.rpow_nonneg hm1.le (-(n : ℝ))
  have hKi := Kint_nonneg D.P (n := n) (m 0)
  have hi0 : 0 ≤ (l 0 : ℝ)⁻¹ := by positivity
  have hi1 : 0 ≤ (l 1 : ℝ)⁻¹ := by positivity
  have hfr : 0 ≤ (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ) := by positivity
  have hδ := D.δ_pos
  -- the triangle inequality over the six pieces
  have hc : ∀ {F : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}, IsSmoothPeriodic F →
      AEStronglyMeasurable (F t) (vol (Fin (n + 1))) := fun hF =>
    (hF.continuous_slice t).aestronglyMeasurable
  have e : D.R₁ l m t = -(D.Rquadr l m t + D.Rint l m t + D.Rψ t + D.Rtr l m t + D.RNash l m t
      + D.Rcorr l m t) := rfl
  have htri : eLpNorm (D.R₁ l m t) 1 (vol (Fin (n + 1)))
      ≤ eLpNorm (D.Rquadr l m t) 1 (vol (Fin (n + 1))) + eLpNorm (D.Rint l m t) 1 (vol (Fin (n + 1)))
        + eLpNorm (D.Rψ t) 1 (vol (Fin (n + 1))) + eLpNorm (D.Rtr l m t) 1 (vol (Fin (n + 1)))
        + eLpNorm (D.RNash l m t) 1 (vol (Fin (n + 1)))
        + eLpNorm (D.Rcorr l m t) 1 (vol (Fin (n + 1))) := by
    rw [e, eLpNorm_neg]
    have a1 := hc (D.Rquadr_smooth (l := l) hm)
    have a2 := hc (D.Rint_smooth (l := l) hm)
    have a3 := hc D.Rψ_smooth
    have a4 := hc (D.Rtr_smooth (l := l) hm)
    have a5 := hc (D.RNash_smooth (l := l) hm)
    have a6 := hc (D.Rcorr_smooth (l := l) hm)
    refine (eLpNorm_add_le ((((a1.add a2).add a3).add a4).add a5) a6 le_rfl).trans ?_
    gcongr
    refine (eLpNorm_add_le (((a1.add a2).add a3).add a4) a5 le_rfl).trans ?_
    gcongr
    refine (eLpNorm_add_le ((a1.add a2).add a3) a4 le_rfl).trans ?_
    gcongr
    refine (eLpNorm_add_le (a1.add a2) a3 le_rfl).trans ?_
    gcongr
    exact eLpNorm_add_le a1 a2 le_rfl
  have hsum : eLpNorm (D.R₁ l m t) 1 (vol (Fin (n + 1)))
      ≤ ENNReal.ofReal (K1 * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)
        + K2 * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)) + (l 0 : ℝ) * Kint D.P n (m 0) / (l 1 : ℝ))
        + D.δ / 4 + K3 * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹) + K4 * (m 0 ^ (-(n : ℝ)) + m 1 ^ (-(n : ℝ)))
        + K5 * ((l 0 : ℝ)⁻¹ + (l 1 : ℝ)⁻¹)) := by
    refine htri.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    · exact h1 l m hm hl t ht
    · exact h2 l m hm hl t ht
    · exact D.eLpNorm_Rψ_le ht
    · exact h3 l m hm hl t ht
    · exact h4 l m hm hl t ht
    · exact h5 l m hm hl t ht
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hsum).trans ?_
  nlinarith [mul_nonneg hK10 hi0, mul_nonneg hK10 hi1, mul_nonneg hK10 hr0, mul_nonneg hK10 hr1,
    mul_nonneg hK10 hfr, mul_nonneg hK20 hi0, mul_nonneg hK20 hi1, mul_nonneg hK30 hr0,
    mul_nonneg hK30 hr1, mul_nonneg hK30 hfr, mul_nonneg hK40 hi0, mul_nonneg hK40 hi1,
    mul_nonneg hK40 hfr, mul_nonneg hK50 hr0, mul_nonneg hK50 hr1, mul_nonneg hK50 hfr]

end ConvexIntegration.NonRenormalized.StepData

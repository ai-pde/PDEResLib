import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground

/-! # The Maxwell-molecule estimate in AMSY Appendix B -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- AMSY Lemma B.1, inequality (B.1). The nonnegative background is used
in its (L^1) moment form. The test is on the Fourier-invertible core. -/
theorem exists_collisionDifferenceEnergyWith_le_maxwellian_add_sq
    {d : ℕ} {K : CollisionKernel d} {s a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hs₀ : 0 < s) (hs : s < 1) (hfwd : NonCutoff.IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F g : Vel d → ℝ}, Measurable F → Integrable F →
      (∀ v, 0 ≤ F v) → Continuous g → Integrable g → Integrable (fun v => g v ^ 2) →
      Integrable (𝓕 (fun v => (g v : ℂ))) →
      collisionDifferenceEnergyWith K F g ≤
        D * (∫⁻ v, ENNReal.ofReal (bracket v ^ (2 * s) * F v)) *
          (collisionDifferenceEnergy K g + ∫⁻ v, ENNReal.ofReal (g v ^ 2)) := by
  obtain ⟨D, hD, hbound⟩ :=
    h.exists_collisionDifferenceEnergyWith_sq_le hd hs₀ hs hfwd hk ha haπ hc hlow
  refine ⟨D, hD, fun {F g} hF hFi hF₀ hgc hg hg₂ hgF => ?_⟩
  have he (v : Vel d) : Real.sqrt (F v) ^ 2 = F v := Real.sq_sqrt (hF₀ v)
  have hi : Integrable (fun v => Real.sqrt (F v) ^ 2) := by simpa only [he] using hFi
  have hm : Measurable (fun v => Real.sqrt (F v)) :=
    Real.continuous_sqrt.measurable.comp hF
  simpa only [he] using hbound hm hi hgc hg hg₂ hgF

end KineticTheory.Boltzmann.AMSY

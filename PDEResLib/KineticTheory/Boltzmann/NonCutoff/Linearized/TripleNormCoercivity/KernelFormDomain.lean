import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.FormDomain
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection

/-! # Microscopic coercivity on the non-isotropic form domain for power-law kernels -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- AMUXY JFA 2012, Theorem 1.1 for measurable, square-integrable inputs on the
non-isotropic form domain, for every exponent in (1.2). -/
theorem IsPowerLawNonCutoff.exists_microscopic_energy_bounds_on_formDomain
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g → MemLp g 2 volume →
      nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨A, _, hA, hA', _, _, h⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_memLp K
      hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb₀ hK.forward_supported
      hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb
  obtain ⟨C, hC, hW⟩ := hK.exists_weightedVelocityEnergy_le
  refine ⟨A, hA, hA', fun g hg hg₂ hE => ⟨?_,
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular hg⟩⟩
  have hWg := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hE) (hW hg)
  let β := (γ + 2 * s) / 2
  rw [weightedVelocityEnergy_eq_eLpNorm_sq _ hg.aestronglyMeasurable] at hWg
  have hLg : MemLp (fun v => bracket v ^ β * g v) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 
      (lt_top_iff_ne_top.mpr fun he => hWg (by simp only [β] at he; simp [he]))
  let P : 𝓢(Vel 3, ℝ) := ∑ i, (∫ w, g w * macroBasis 0 1 i w) • macroBasisSchwartz i
  have hP (v : Vel 3) : P v = macroProj 0 1 g v := by
    simp [P, macroProj, smul_eq_mul]
  have hw : (fun v : Vel 3 => bracket v ^ β).HasTemperateGrowth := by
    simp_rw [bracket_rpow_eq]
    fun_prop
  have hLP : MemLp (fun v => bracket v ^ β * macroProj 0 1 g v) 2 volume := by
    let G := SchwartzMap.smulLeftCLM ℝ (fun v : Vel 3 => bracket v ^ β) P
    have he (v : Vel 3) : G v = bracket v ^ β * macroProj 0 1 g v := by
      dsimp only [G]
      rw [SchwartzMap.smulLeftCLM_apply_apply hw, hP, smul_eq_mul]
    exact MemLp.ae_eq (Eventually.of_forall he) (G.memLp 2 two_ne_zero volume)
  have hLgP : MemLp (fun v => bracket v ^ β * (g v - macroProj 0 1 g v)) 2 volume :=
    MemLp.ae_eq (Eventually.of_forall fun v => by simp only [Pi.sub_apply, mul_sub])
      (hLg.sub hLP)
  exact (h g hg hg₂ hLgP).1

end KineticTheory.Boltzmann.NonCutoff

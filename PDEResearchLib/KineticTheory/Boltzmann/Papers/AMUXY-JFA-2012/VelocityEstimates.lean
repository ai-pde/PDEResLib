import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.BackgroundWidth
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.MixedExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.ParticleCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.FormDomain
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Main
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.PerturbativeExtension

/-! # Velocity estimates for AMUXY JFA (2012), §§2–3 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Theorem 1.1 on real Schwartz inputs, in its full kernel range. The
linearized Dirichlet form controls the non-isotropic energy of `(I - P)g`. -/
theorem exists_microscopic_energy_bounds_on_schwartz {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy K (subMacroProjSchwartz g) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨A, _, hA, hA', _, _, h⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_weightedSobolev_bounds K
      hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hb₀ hK.forward_supported
      hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb
  exact ⟨A, hA, hA', fun g => ⟨(h g).1,
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular g.continuous.measurable⟩⟩

/-- Theorem 1.1 on measurable square-integrable inputs in the soft range.
Here no additional polynomial moment of the microscopic datum is needed. -/
theorem exists_microscopic_energy_bounds_of_softPotential {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) (hsoft : SoftPotential s γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel 3 → ℝ, Measurable g → MemLp g 2 volume →
      nonIsotropicEnergy K (fun v => g v - macroProj 0 1 g v) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K g := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  obtain ⟨A, _, hA, hA', _, _, h⟩ :=
    exists_microscopic_nonIsotropicEnergy_and_velocityEnergy_bounds_of_nonpos K
      hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma hsoft hb₀ hK.forward_supported
      hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb
  exact ⟨A, hA, hA', fun g hg hL => ⟨(h g hg hL).1,
    linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow
      hK.kinetic_power hK.measurable_angular hg⟩⟩

/-- Theorem 1.1 for measurable, square-integrable inputs on the
non-isotropic form domain, for every exponent in (1.2). -/
theorem exists_microscopic_energy_bounds_on_formDomain {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) :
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
  rw [weightedVelocityEnergy_eq_eLpNorm_sq] at hWg
  have hLg : MemLp (fun v => bracket v ^ β * g v) 2 volume :=
    ⟨((continuous_bracket_rpow _).measurable.mul hg).aestronglyMeasurable,
      lt_top_iff_ne_top.mpr fun he => hWg (by simp [β, he])⟩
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
    exact MemLp.ae_eq (Eventually.of_forall he) (G.memLp 2 volume)
  have hLgP : MemLp (fun v => bracket v ^ β * (g v - macroProj 0 1 g v)) 2 volume :=
    MemLp.ae_eq (Eventually.of_forall fun v => by simp only [Pi.sub_apply, mul_sub])
      (hLg.sub hLP)
  exact (h g hg hg₂ hLgP).1

/-- Theorem 1.2 on the natural finite-energy domain. The collision pairing
is determined by all Schwartz energy approximations, and its bound
retains the minimum of the two mixed weighted/unweighted terms. -/
theorem exists_trilinear_energy_pairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : JFAKernel K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
    let N (f : Vel 3 → ℝ) := eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume
    let J (f : Vel 3 → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g u : Vel 3 → ℝ}, Measurable f → Measurable g → Measurable u →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ →
      nonIsotropicEnergy K u ≠ ⊤ →
      min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume) ≠ ⊤ →
      ∃! p : ℝ, ‖p‖ₑ ≤ D * (N f * J g + N g * J f +
          min (eLpNorm f 2 volume * N g) (N f * eLpNorm g 2 volume)) * J u ∧
        ∀ {F G U : ℕ → 𝓢(Vel 3, ℝ)}, IsSchwartzEnergyApproximation K f F →
          IsSchwartzEnergyApproximation K g G → IsSchwartzEnergyApproximation K u U →
          ∀ pSeq : ℕ → ℝ, (∀ n, Tendsto
            (fun ε => symmetricPerturbationPairing (K.angularTruncation ε) (F n) (G n) (U n))
            (𝓝[>] (0 : ℝ)) (𝓝 (pSeq n))) → Tendsto pSeq atTop (𝓝 p) := by
  obtain ⟨b₀, hb₀, hb⟩ := hK.grazing_asymptotic
  exact exists_energyPerturbationPairing_and_enorm_le_of_kineticPower K
    hK.s_pos hK.s_lt_one hK.neg_three_lt_gamma (trilinear_range_iff.mp hγ).2 hb₀
    hK.forward_supported hK.measurable_angular hK.angular_mass_finite hK.kinetic_power hb

end KineticTheory.Boltzmann.AMUXY.JFA

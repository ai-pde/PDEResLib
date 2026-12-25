import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.FormDomain
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Main
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.PerturbativeExtension
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.PowerLaw
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CompactSupportEnergy
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange

/-! # Velocity estimates for AMUXY JFA (2012), §§2–3 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Theorem 1.2 on the natural finite-energy domain. The collision pairing
is determined by all Schwartz energy approximations, and its bound
retains the minimum of the two mixed weighted/unweighted terms. -/
theorem exists_trilinear_energy_pairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ) :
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

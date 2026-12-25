import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Coercivity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.LowerBound

/-! # Non-cutoff microscopic coercivity in three dimensions -/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- AMUXY JFA (2012), Theorem 1.1 and the lower bound of Proposition 2.2
on the real Schwartz core. The dissipation is equivalent to the
non-isotropic energy of the microscopic part and controls its weighted
Sobolev and velocity norms. -/
theorem exists_microscopic_nonIsotropicEnergy_and_weightedSobolev_bounds
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀)) :
    ∃ A B : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ 0 < B ∧ B ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy K (subMacroProjSchwartz g) ≤ A * linearizedDirichletForm K g ∧
      linearizedDirichletForm K g ≤ 2 * nonIsotropicEnergy K (subMacroProjSchwartz g) ∧
      ‖(WeightedBesselPotentialSpace.ofSchwartz
          ((subMacroProjSchwartz g).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ₑ ^ 2 +
        weightedVelocityEnergy (γ + 2 * s) (subMacroProjSchwartz g) ≤
          B * linearizedDirichletForm K g := by
  obtain ⟨D, hD, hdefect⟩ :=
    exists_nonIsotropicEnergy_le_dirichletForm_add_weightedVelocityEnergy
      K hs hs' hγ hb₀ hfwd hb hmass hk hasymp
  obtain ⟨C, hC, a, ha, haπ, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨A, hA, hlo⟩ := exists_microscopicNonIsotropicEnergy_le_dirichletForm_of_defect
    hγ hs.le ha haπ hc hk (by simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hlow)
    (by norm_num) hD fun g => hdefect g g.continuous.measurable
  obtain ⟨B, hB, hSob⟩ :=
    exists_microscopicWeightedSobolev_add_velocityEnergy_le_dirichletForm_of_defect
      K hs hs' hγ hb₀ hfwd hb hmass hk hasymp (by norm_num) hD
      fun g => hdefect g g.continuous.measurable
  have hpos (C : ℝ≥0∞) : 0 < C + 1 := zero_lt_one.trans_le (le_add_left le_rfl)
  refine ⟨A + 1, B + 1, hpos A, by finiteness, hpos B, by finiteness, fun g => ?_⟩
  refine ⟨(hlo g).trans (mul_le_mul_left (le_add_right le_rfl) _), ?_,
    (hSob g).trans (mul_le_mul_left (le_add_right le_rfl) _)⟩
  have hu : (subMacroProjSchwartz g : Vel 3 → ℝ) = fun v => g v - macroProj 0 1 g v :=
    funext (subMacroProjSchwartz_apply g)
  have hup := linearizedDirichletForm_le_two_mul_nonIsotropicEnergy_of_kin_rpow hk hb
    (subMacroProjSchwartz g).continuous.measurable
  rw [hu, linearizedDirichletForm_sub_macroProj] at hup
  rwa [hu]

end KineticTheory.Boltzmann.NonCutoff

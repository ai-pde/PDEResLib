import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.Absorption
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.SchwartzProjection

/-! # Defect absorption and Sobolev control on the microscopic Schwartz core -/

open MeasureTheory Set Filter PDEResLib
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- B2 absorbs a lower-order defect evaluated at the microscopic
projection. All weighted domain premises of B2 follow from the
Schwartz-input hypothesis. -/
theorem exists_microscopicNonIsotropicEnergy_le_dirichletForm_of_defect
    {K : CollisionKernel 3} {γ s a c : ℝ} (hγ : -3 < γ) (hs : 0 ≤ s)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ * K.ang (Real.cos θ))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hdefect : ∀ g : 𝓢(Vel 3, ℝ), nonIsotropicEnergy K g ≤
      A * linearizedDirichletForm K g + B * weightedVelocityEnergy (γ + 2 * s) g) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      nonIsotropicEnergy K (subMacroProjSchwartz g) ≤ D * linearizedDirichletForm K g := by
  obtain ⟨C, hC, hweight⟩ := exists_weightedVelocityEnergy_sub_macroProj_le_dirichletForm
    hγ hs ha haπ hc hk hlow
  refine ⟨A + B * C, by finiteness, fun g => ?_⟩
  have hW := hweight g.continuous.measurable (g.memLp 2 volume)
    (memLp_bracket_rpow_mul_sub_macroProj ((γ + 2 * s) / 2) g)
  have he : (subMacroProjSchwartz g : Vel 3 → ℝ) =
      fun v => g v - macroProj 0 1 g v := funext (subMacroProjSchwartz_apply g)
  have h := hdefect (subMacroProjSchwartz g)
  rw [he, linearizedDirichletForm_sub_macroProj] at h
  rw [he]
  exact le_mul_of_le_mul_add_mul_of_le_mul h hW

/-- Combine microscopic non-isotropic coercivity with the lower bound of
AMUXY JFA (2012), Proposition 2.2. -/
theorem exists_microscopicWeightedSobolev_add_velocityEnergy_le_dirichletForm_of_defect
    (K : CollisionKernel 3) {s γ b₀ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hγ : -3 < γ) (hb₀ : 0 < b₀) (hfwd : IsForwardSupported K) (hb : Measurable K.ang)
    (hmass : ∀ ε > 0, (∫⁻ θ in Ioc ε Real.pi, ENNReal.ofReal
      (Real.sin θ * K.ang (Real.cos θ))) ≠ ⊤)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hasymp : Tendsto (fun θ : ℝ => θ ^ (2 + 2 * s) * K.ang (Real.cos θ))
      (𝓝[>] 0) (𝓝 b₀))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hdefect : ∀ g : 𝓢(Vel 3, ℝ), nonIsotropicEnergy K g ≤
      A * linearizedDirichletForm K g + B * weightedVelocityEnergy (γ + 2 * s) g) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : 𝓢(Vel 3, ℝ),
      ‖(WeightedBesselPotentialSpace.ofSchwartz
          ((subMacroProjSchwartz g).postcompCLM Complex.ofRealCLM) :
        WeightedBesselPotentialSpace (Vel 3) ℂ s (γ / 2) 2)‖ₑ ^ 2 +
        weightedVelocityEnergy (γ + 2 * s) (subMacroProjSchwartz g) ≤
          D * linearizedDirichletForm K g := by
  obtain ⟨C, hC, hSob⟩ := exists_weightedSobolev_add_velocityEnergy_le_nonIsotropicEnergy
    K hs hs' hγ hb₀ hfwd hb hmass hk hasymp
  obtain ⟨U, hU, a, ha, haπ, c, hc, hlow⟩ :=
    exists_hasAngularTailBound_and_local_lower_of_tendsto K hs hb₀ hb hmass hasymp
  obtain ⟨L, hL, hmic⟩ := exists_microscopicNonIsotropicEnergy_le_dirichletForm_of_defect
    hγ hs.le ha haπ hc hk (by simpa only [show (3 - 2 : ℕ) = 1 by decide, pow_one] using hlow)
    hA hB hdefect
  refine ⟨C * L, by finiteness, fun g => (hSob (subMacroProjSchwartz g)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_right (hmic g) C

end KineticTheory.Boltzmann.NonCutoff

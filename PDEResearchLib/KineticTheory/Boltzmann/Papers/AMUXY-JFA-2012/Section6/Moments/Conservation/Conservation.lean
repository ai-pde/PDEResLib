import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.ContinuousForm
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.VelocitySpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalNorms
import PDEResearchLib.KineticTheory.Boltzmann.MacroMicro.MacroProjection

/-!
# The hydrodynamic tests annihilate the nonlinear collision pairing

The collision invariants `1, v, |v|²` give `(Q(f, f), φ) = 0`, hence `(Γ(g, g), ψ) = 0` for every
`ψ = P q` in the null space `N` of the linearized operator. This is used in (6.11) to replace the
test `∂^α g` by `∂^α g₂`, and in the macroscopic equations (6.3). This file proves it on Schwartz
inputs by exchange of particle labels, and extends it to the global collision form domain.

## Main results

* `IsPowerLawNonCutoff.symmetricSelfPairing_macroProj_eq_zero`: the symmetric self-pairing.
* `IsPowerLawNonCutoff.collisionForm_self_eq_zero_of_macroProj`: on Schwartz inputs.
* `IsPowerLawNonCutoff.collisionForm_self_eq_zero_on_graph`: on the form domain.
* `IsPowerLawNonCutoff.globalCollisionForm_symmetric_eq_zero_of_macroProj`: the polarized form,
  covering the sum of the two linearized pairings.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- Testing a symmetric self-collision against any hydrodynamic projection
vanishes by exchange of particle labels and conservation at each collision. -/
theorem NonCutoff.IsPowerLawNonCutoff.symmetricSelfPairing_macroProj_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f q : V → ℝ) :
    symmetricPerturbationPairing K f f (macroProj 0 1 q) = 0 := by
  obtain ⟨J, hJ, hk, _, hμ⟩ := hK.exists_measurable_kinetic_representative
  let e : Z ≃ᵐ Z := exchangeParticleLabels
  let h := macroProj 0 1 q
  let F (x : Z) :=
    perturbationInputDifference f f (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)
  have he : MeasurePreserving e J.collisionMeasure J.collisionMeasure := by
    apply measurePreserving_exchangeParticleLabels_withDensity
    · exact (J.measurable_B_comp hk hJ.measurable_angular (by fun_prop)
        (by fun_prop)).ennreal_ofReal
    · rintro ⟨⟨v, w⟩, σ⟩
      change ENNReal.ofReal (J.B (w - v) (-(σ : V))) = ENNReal.ofReal (J.B (v - w) σ)
      rw [show w - v = -(v - w) by abel]
      simp only [CollisionKernel.B, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hF : F ∘ e = -F := by
    funext x
    change F (exchangeParticleLabels x) = -F x
    unfold F
    rw [collisionPair_exchangeParticleLabels]
    have hCons := linearizedDifference_macroProj_eq_zero q x
    change perturbationTest h (collisionPair x).2 + perturbationTest h (collisionPair x).2.swap -
      (perturbationTest h (collisionPair x).1 + perturbationTest h (collisionPair x).1.swap) = 0
      at hCons
    have hx : perturbationTest h (collisionPair x).1.swap -
        perturbationTest h (collisionPair x).2.swap =
        -(perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2) := by
      linarith only [hCons]
    rw [hx]
    simp only [perturbationInputDifference, Prod.fst_swap, Prod.snd_swap]
    ring
  have hI : (∫ x, (F ∘ e) x ∂J.collisionMeasure) = ∫ x, F x ∂J.collisionMeasure :=
    he.integral_comp' F
  rw [hF] at hI
  simp only [Pi.neg_apply, integral_neg] at hI
  change (1 / 2 : ℝ) * (∫ x, F x ∂K.collisionMeasure) = 0
  rw [hμ]
  linarith only [hI]

/-- The paper's collision form annihilates macroscopic tests on Schwartz
velocity inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_self_eq_zero_of_macroProj
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f h : 𝓢(V, ℝ)) {q : V → ℝ}
    (hh : (h : V → ℝ) = macroProj 0 1 q) :
    collisionForm K f f h = 0 := by
  rw [hK.collisionForm_eq_symmetricPairing, hh]
  exact hK.symmetricSelfPairing_macroProj_eq_zero f q

/-- `(Γ(f, f), P q) = 0` on the whole global collision form domain: the self-collision has zero
moments against the collision invariants. The proof approximates `f` by Schwartz functions with the
test held fixed, so that the Schwartz identity passes to the limit. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_self_eq_zero_on_graph
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    {f : V → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hfD : nonIsotropicEnergy K f ≠ ⊤) (h : 𝓢(V, ℝ)) {q : V → ℝ}
    (hh : (h : V → ℝ) = macroProj 0 1 q) :
    collisionForm K f f h = 0 := by
  obtain ⟨_, _, hForm⟩ := hK.exists_collisionForm_le hγ
  obtain ⟨B, hB, hN⟩ := hK.exists_weightedL2_le_collisionRoot
  have hfN : eLpNorm (fun v => bracket v ^ (s + γ / 2) * f v) 2 volume ≠ ⊤ := by
    have h := hN hf
    change eLpNorm (fun v => bracket v ^ ((γ + 2 * s) / 2) * f v) 2 volume ≤ _ at h
    rw [show (γ + 2 * s) / 2 = s + γ / 2 by ring] at h
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hB _) h
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfD
  have hH := hK.const_energy_approximation h
  obtain ⟨F, hF⟩ := hK.exists_energy_approximation hf hfD
  have hp := (hForm hf hf h.continuous.measurable hfD hfD (hH.finite_energy 0)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hf₂.eLpNorm_ne_top hfN)
      (min_le_left _ _))).1.tendsto_approximation hF hF hH
  have hz (n : ℕ) : smoothCollisionPairing K (F n) (F n) h = 0 := by
    rw [← hK.collisionForm_eq_smoothCollisionPairing _ _ _
      (hK.tendsto_symmetricPairing_schwartz _ _ _)]
    exact hK.collisionForm_self_eq_zero_of_macroProj (F n) h hh
  simp_rw [hz] at hp
  exact tendsto_nhds_unique hp tendsto_const_nhds

/-- Polarization of the self-collision identity gives zero invariant
moments of the symmetrized bilinear form, in particular of the sum
of the two linearized pairings. -/
theorem NonCutoff.IsPowerLawNonCutoff.globalCollisionForm_symmetric_eq_zero_of_macroProj
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : max (-3) (-3 / 2 - 2 * s) < γ)
    (u v : VelocityDissipationSpace K) (h : 𝓢(V, ℝ)) {q : V → ℝ}
    (hh : (h : V → ℝ) = macroProj 0 1 q) :
    let B := hK.globalCollisionForm hγ
    let ψ := hK.schwartzToVelocityDissipation h
    B ![u, v, ψ] + B ![v, u, ψ] = 0 := by
  intro B ψ
  have hd (f : VelocityDissipationSpace K) : B ![f, f, ψ] = 0 := by
    rw [hK.globalCollisionForm_eq_of_ae hγ ![f, f, ψ]
      (f := ![f.toL2, f.toL2, h])
      (fun i => by fin_cases i <;> first | exact f.measurable_toL2 |
        exact h.continuous.measurable)
      (fun i => by fin_cases i <;> first | exact EventuallyEq.rfl |
        exact h.coeFn_toLp 2)]
    exact hK.collisionForm_self_eq_zero_on_graph hγ f.measurable_toL2 (Lp.memLp f.toL2)
      f.finite_dissipation h hh
  have hRow (f g k : VelocityDissipationSpace K) : B ![f + g, k, ψ] =
      B ![f, k, ψ] + B ![g, k, ψ] := by
    have he (z : VelocityDissipationSpace K) :
        Function.update (![f, k, ψ] : Fin 3 → VelocityDissipationSpace K) 0 z = ![z, k, ψ] := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using B.map_update_add ![f, k, ψ] 0 f g
  have hCol (f g k : VelocityDissipationSpace K) : B ![k, f + g, ψ] =
      B ![k, f, ψ] + B ![k, g, ψ] := by
    have he (z : VelocityDissipationSpace K) :
        Function.update (![k, f, ψ] : Fin 3 → VelocityDissipationSpace K) 1 z = ![k, z, ψ] := by
      funext i
      fin_cases i <;> rfl
    simpa only [he] using B.map_update_add ![k, f, ψ] 1 f g
  have hz := hd (u + v)
  rw [hRow, hCol, hCol, hd u, hd v, zero_add, add_zero] at hz
  exact hz

end KineticTheory.Boltzmann

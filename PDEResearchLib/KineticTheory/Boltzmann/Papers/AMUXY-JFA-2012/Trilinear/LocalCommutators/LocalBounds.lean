import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorFar
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorAngularCancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.WeightCommutator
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
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorGaussianDifference
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorMoment
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorTestDifference
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Trilinear.LocalCommutators.LocalCommutator

/-! # AMUXY JFA 2012, assembly of the weight commutator estimates

This file assembles Corollary 3.15 of [AMUXY12], estimate (3.8), for the weight commutator
`(W^ℓ Γ(f, g) - Γ(f, W^ℓ g), h)` with `ℓ ≥ 0`, on Schwartz functions. With `β = γ + 2s`,
`a = 2(ℓ - s)` and `L b u = ‖⟨v⟩^{b/2} u‖_{L²}`, the far-velocity part gives

  `L β f · L (a + β) g + min(L 0 f · L (a + β) g, L β f · L a g)`,

i.e. `‖f‖_{L²_{s+γ/2}} ‖W^{ℓ-s} g‖_{L²_{s+γ/2}}` and the minimum term of (3.8), and the
near-velocity
part gives one of the two local alternatives with `U = μ^{1/40}`.

## Main results

* `IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_of_H1`: the local term
  `‖U f‖_{L²} (‖∇(U g)‖_{L²} + ‖U g‖_{L²})`.
* `IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_of_Linfty`: the local term
  `‖U f‖_{L^∞} ‖U g‖_{H^s}`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "U" => gaussianLocalized (1 / 40) (by norm_num)
local notation "N₂" => fun (f : V → ℝ) => eLpNorm f 2 volume

/-- AMUXY JFA 2012, Corollary 3.15, the (L^2 × H^1) branch.
The local input norm here uses the sum of the (L^2) and gradient norms. The far part comes from
`exists_enorm_far_cutoff_weightCommutator_le`, the near part from
`exists_enorm_near_cutoff_weightCommutator_le`, both uniformly in the cutoff. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_of_H1
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ₑ ≤ D *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g) +
          N₂ (U f : V → ℝ) * (eLpNorm (fderiv ℝ (U g)) 2 volume + N₂ (U g : V → ℝ))) *
        nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨A, hA, hfar⟩ := hK.exists_enorm_far_cutoff_weightCommutator_le ℓ hℓ
  obtain ⟨B, hB, hnear⟩ := hK.exists_enorm_near_cutoff_weightCommutator_le ℓ hℓ
  obtain ⟨C, hC, hG⟩ := hK.exists_L2_gaussianLocalized_le
  obtain ⟨E, hE, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let D := A + B * C
  refine ⟨D, by unfold D; finiteness, fun f g h => ?_⟩
  have hhE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let F := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  let G := N₂ (U f : V → ℝ) * (eLpNorm (fderiv ℝ (U g)) 2 volume + N₂ (U g : V → ℝ))
  let S₀ : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const (by fun_prop)
  have hcompl : S₀ᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [S₀]
  let W (x : Z) := f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, W x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ D * (F + G) * H := by
    let m := (K.angularTruncation ε).collisionMeasure
    have hW : Integrable W m := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
    have h₁ : ‖∫ x in S₀, W x ∂m‖ₑ ≤ A * F * H := hfar hε f g h hhE
    have h₂ : ‖∫ x in S₀ᶜ, W x ∂m‖ₑ ≤ B * G * N₂ (U h : V → ℝ) := by
      rw [hcompl]
      simpa only [G, W, m, mul_assoc] using hnear hε f g h
    rw [← integral_add_compl hS₀ hW]
    refine (enorm_add_le _ _).trans
      ((add_le_add h₁ (h₂.trans (mul_le_mul' le_rfl (hG h)))).trans ?_)
    have h₁' : A * F * H ≤ D * F * H := mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl
    have h₂' : B * G * (C * H) ≤ D * G * H := by
      rw [show B * G * (C * H) = (B * C) * G * H by ac_rfl]
      exact mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl
    exact (add_le_add h₁' h₂').trans_eq (by simp only [mul_add, add_mul])
  have ht := continuous_enorm.continuousAt.tendsto.comp (hK.tendsto_cutoff_weightCommutator ℓ f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht (hε.mono hcut)

/-- AMUXY JFA 2012, Corollary 3.15, the bounded-background alternative
for the full commutator: the local term is `‖μ^{1/40} f‖_{L^∞} ‖μ^{1/40} g‖_{H^s}`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_enorm_collisionWeightCommutator_le_of_Linfty
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    let β := γ + 2 * s
    let a := 2 * (ℓ - s)
    let L (b : ℝ) (f : V → ℝ) := weightedVelocityEnergy b f ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f g h : S,
      ‖collisionWeightCommutator K ℓ f g h‖ₑ ≤ D *
        (L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g) +
          eLpNorm (U f : V → ℝ) ⊤ volume *
            ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
              BesselPotentialSpace V ℂ s 2)‖ₑ) * nonIsotropicEnergy K h ^ (1 / 2 : ℝ) := by
  intro β a L
  obtain ⟨A, hA, hfar⟩ := hK.exists_enorm_far_cutoff_weightCommutator_le ℓ hℓ
  obtain ⟨B, hB, hnear⟩ := hK.exists_enorm_near_cutoff_weightCommutator_le_of_Linfty ℓ hℓ
  obtain ⟨P, hP, hP'⟩ := hK.exists_L2_gaussianLocalized_le
  obtain ⟨E, hE, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let D := A + B * P
  refine ⟨D, by unfold D; finiteness, fun f g h => ?_⟩
  have hhE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let H := nonIsotropicEnergy K h ^ (1 / 2 : ℝ)
  let F := L β f * L (a + β) g + min (L 0 f * L (a + β) g) (L β f * L a g)
  let G := eLpNorm (U f : V → ℝ) ⊤ volume *
    ‖(BesselPotentialSpace.ofSchwartz ((U g).postcompCLM Complex.ofRealCLM) :
      BesselPotentialSpace V ℂ s 2)‖ₑ
  let N : Set Z := {x | 1 < ‖x.1.1 - x.1.2‖}
  have hN : MeasurableSet N := measurableSet_lt measurable_const (by fun_prop)
  have hNc : Nᶜ = {x : Z | ‖x.1.1 - x.1.2‖ ≤ 1} := by ext x; simp [N]
  let X (x : Z) := f x.1.2 * g x.1.1 * perturbationTest h (collisionPair x).2 *
    (bracket (collisionPair x).2.1 ^ ℓ - bracket x.1.1 ^ ℓ)
  have hcut (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, X x ∂(K.angularTruncation ε).collisionMeasure‖ₑ ≤ D * (F + G) * H := by
    let m := (K.angularTruncation ε).collisionMeasure
    have hX : Integrable X m := (hK.integrable_and_eq_cutoff_weightCommutator hε ℓ f g h).1
    have hf : ‖∫ x in N, X x ∂m‖ₑ ≤ A * F * H := hfar hε f g h hhE
    have hn : ‖∫ x in Nᶜ, X x ∂m‖ₑ ≤ B * G * N₂ (U h : V → ℝ) := by
      rw [hNc]
      simpa only [X, m, G, mul_assoc] using hnear hε f g h
    rw [← integral_add_compl hN hX]
    refine (enorm_add_le _ _).trans ((add_le_add hf
      (hn.trans (mul_le_mul_right (hP' h) (B * G)))).trans ?_)
    have hf' : A * F * H ≤ D * F * H := mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl
    have hg' : B * G * (P * H) ≤ D * G * H := by
      rw [show B * G * (P * H) = (B * P) * G * H by ac_rfl]
      exact mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl
    exact (add_le_add hf' hg').trans_eq (by simp only [mul_add, add_mul])
  have ht := continuous_enorm.continuousAt.tendsto.comp (hK.tendsto_cutoff_weightCommutator ℓ f g h)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto ht (hε.mono hcut)

end KineticTheory.Boltzmann

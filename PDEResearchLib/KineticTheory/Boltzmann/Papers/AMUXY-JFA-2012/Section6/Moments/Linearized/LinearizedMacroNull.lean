import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.Conservation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.DirichletForm

/-!
# The macroscopic component vanishes in the linearized collision term

The null space of `L` is `N = span{μ^{1/2}, vᵢ μ^{1/2}, |v|² μ^{1/2}}` (p. 920), so `L g = L g₂`
with `g₂ = (I − P) g`. This is used in (6.4), where `l = −(v·∇_x g₂ + L g₂, e*)`. This file proves
that the sum of the two linearized velocity pairings vanishes on macroscopic inputs, for every test,
first in the velocity form and then for the collision form used on each spatial slice.

## Main results

* `IsPowerLawNonCutoff.symmetricPairing_linearized_macro_eq_zero`: the velocity identity.
* `IsPowerLawNonCutoff.collisionForm_linearized_macro_eq_zero`: the slice form version.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "M" => fun v : V => Real.sqrt (stdMaxwellian 3 v)

/-- The sum of the linearized velocity pairings vanishes when the input
is a macroscopic projection. Finite particle energy justifies adding the
two integrals before using the pointwise collision invariant. -/
theorem NonCutoff.IsPowerLawNonCutoff.symmetricPairing_linearized_macro_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (q h : V → ℝ)
    (hq : Measurable (macroProj 0 1 q)) (hh : Measurable h)
    (hqD : nonIsotropicEnergy K (macroProj 0 1 q) ≠ ⊤)
    (hhD : nonIsotropicEnergy K h ≠ ⊤) :
    symmetricPerturbationPairing K M (macroProj 0 1 q) h +
      symmetricPerturbationPairing K (macroProj 0 1 q) M h = 0 := by
  obtain ⟨J, hJ, hk, _, hμ⟩ := hK.exists_measurable_kinetic_representative
  let g := macroProj 0 1 q
  let A (x : Z) := particleTestDifference g (collisionPair x)
  let B (x : Z) := particleTestDifference g ((collisionPair x).1.swap, (collisionPair x).2.swap)
  let U (x : Z) := -particleTestDifference h (collisionPair x)
  have hPart {f : V → ℝ} (hf : Measurable f) (hD : nonIsotropicEnergy K f ≠ ⊤) :
      MemLp (fun x : Z => particleTestDifference f (collisionPair x)) 2 J.collisionMeasure := by
    refine memLp_particleTestDifference J hf (ne_top_of_le_ne_top ?_
      (particleDirichletForm_le_nonIsotropicEnergy
      J hk hJ.measurable_angular hf))
    rw [nonIsotropicEnergy, ← hμ, ← nonIsotropicEnergy]
    exact hD
  have hA : MemLp A 2 J.collisionMeasure := hPart hq hqD
  have hU : MemLp U 2 J.collisionMeasure := (hPart hh hhD).neg
  have hzero (x : Z) : A x + B x = 0 :=
    (linearizedDifference_eq_add_particleTestDifference g x).symm.trans
      (linearizedDifference_macroProj_eq_zero q x)
  have hB : MemLp B 2 J.collisionMeasure := hA.neg.ae_eq (ae_of_all _ fun x => by
    exact (eq_neg_of_add_eq_zero_right (hzero x)).symm)
  have hA_eq (x : Z) : perturbationInputDifference M g (collisionPair x) = A x := rfl
  have hB_eq (x : Z) : perturbationInputDifference g M (collisionPair x) = B x := by
    simp only [B, perturbationInputDifference, particleTestDifference, perturbationTest,
      Prod.fst_swap, Prod.snd_swap]
    ring
  have hU_eq (x : Z) :
      perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2 = U x := by
    simp [U, particleTestDifference]
  unfold symmetricPerturbationPairing
  change (1 / 2 : ℝ) * (∫ x, perturbationInputDifference M g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)
        ∂K.collisionMeasure) +
    (1 / 2 : ℝ) * (∫ x, perturbationInputDifference g M (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)
        ∂K.collisionMeasure) = 0
  simp_rw [hμ, hA_eq, hB_eq, hU_eq]
  have iA : Integrable (fun x : Z => A x * U x) J.collisionMeasure := hA.integrable_mul hU
  have iB : Integrable (fun x : Z => B x * U x) J.collisionMeasure := hB.integrable_mul hU
  rw [← mul_add, ← integral_add iA iB]
  simp only [← add_mul, hzero, zero_mul, integral_zero, mul_zero]

/-- The form used on each spatial slice inherits the macroscopic null space. -/
theorem NonCutoff.IsPowerLawNonCutoff.collisionForm_linearized_macro_eq_zero
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (g h : 𝓢(V, ℝ))
    {q : V → ℝ} (hg : (g : V → ℝ) = macroProj 0 1 q) :
    collisionForm K M g h + collisionForm K g M h = 0 := by
  let m := macroMomentSchwartz MacroMomentIdx.constant
  have hm : (m : V → ℝ) = M := by
    funext v
    dsimp only [m]
    rw [macroMomentSchwartz_apply, Real.sqrt_eq_rpow]
    simp [MacroMomentIdx.constant, macroMomentPolynomial]
  obtain ⟨C, hC, hD⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  have hF (f : 𝓢(V, ℝ)) : nonIsotropicEnergy K f ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (hD f)
  rw [← hm, hK.collisionForm_eq_symmetricPairing m g h, hK.collisionForm_eq_symmetricPairing g m h,
    hm, hg]
  exact hK.symmetricPairing_linearized_macro_eq_zero q h (hg ▸ g.continuous.measurable)
    h.continuous.measurable (hg ▸ hF g) (hF h)

end KineticTheory.Boltzmann

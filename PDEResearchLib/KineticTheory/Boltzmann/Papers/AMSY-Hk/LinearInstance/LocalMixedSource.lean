import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedSourceTime
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SolutionProfiles

/-! # Physical mixed force for the local solution -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal SchwartzMap ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace ForwardFormInstances ForwardProfileInstances

/-- The real weighted jet space `WeightedJet.realSubmodule s m w`. -/
local notation "Y[" s "," m "," w "]" => WeightedJet.realSubmodule s m w
/-- The forward trial space `ForwardTrialSpace m k`. -/
local notation "V[" m "," k "]" => ForwardTrialSpace m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "H[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Put the physical mixed collision in the local forward record's dual.
The unweighted background dissipation appears in the second term. -/
theorem exists_local_physical_mixed_force {K : CollisionKernel 3}
    {s γ k e l C₀ T δ N : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hs₁ : s ≤ 1) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (C : FrameworkProfileConstants) (hC₀ : 0 ≤ C₀)
    (Q : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] V[m₀, k] →L[ℝ] ℝ)
    (S : Y[s, m₀, k + γ / 2] →L[ℝ] Y[s, m₀, e] →L[ℝ] StrongDual ℝ Y[s, m₀, k + γ / 2])
    (I : Y[s, m₀, e] →L[ℝ] Y[s, m₀, k + γ / 2]) (R : Y[s, m₀, e] →L[ℝ] Y[0, m₀, l])
    (f₀ : J[m₀, k]) (f q : ℝ → J[m₀, k]) (g : ℝ → Y[s, m₀, e])
    (hδ : 0 ≤ δ) (hLoc : IsLocalSolution K s γ T δ f₀ f)
    (hg : MemLp g 2 ν[T]) (hQg : ForwardPhysicalLift hs hγ T (fun t => I (g t)) q)
    (hN : ∀ᵐ t ∂ν[T], ‖R (g t)‖ ≤ N)
    (P : ForwardEvolutionData s γ k m₀) (z : H[m₀, k])
    (hRecord : PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀
      C.cutoffRadius C.cutoffStrength P z) :
    let L := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
    let J := forwardTrialToDissipation m₀ k hs₁ hγ₁
    (∀ a b v, S a b (J v) = Q a b v) →
    (∀ a b, ‖S a b‖ ≤ C₀ * (‖L a‖ * ‖b‖ + ‖a‖ * ‖R b‖)) →
    MixedFormPhysicalIdentity K Q L I →
    ∃ (F : ℝ → StrongDual ℝ Y[s, m₀, k + γ / 2]) (u : ℝ → Y[s, m₀, k + γ / 2]),
      MemLp F 2 ν[T] ∧ WeightedProfileMemLp ν[T] C.rate F ∧
      WeightedProfileMemLp P.μ C.rate F ∧ ForwardMixedForceAgreement (K := K) (T := T) P f q F ∧
      MemLp u 2 ν[T] ∧ (∫ t in Ioo 0 T, ‖u t‖ ^ 2) ≤ δ ^ 2 ∧
      ∀ᵐ t ∂ν[T], ‖F t‖ ≤ C₀ * (δ * ‖g t‖ + ‖R (g t)‖ * ‖u t‖) := by
  intro L J hEval hBound hPhys
  let bg := @IsLocalSolution.exists_forwardBackground K s γ k T δ δ m₀
    hs hγ hδ le_rfl f f₀
  obtain ⟨u, hu, hUL, hSmallBg, hBgDiss⟩ := bg hLoc
  have hPT : P.T = T := hRecord.1
  obtain ⟨_, _, _, _, _, _, _, _, hForms⟩ := hRecord
  obtain ⟨hs₁', hγ₁', _, _, _, _, _, hJ, _, _⟩ := hForms
  let lp := @exists_timed_physical_mixed_force K s γ k e l T C.rate C₀ δ N m₀
    hs hγ hs₁ hγ₁ P Q S I R u g f q hC₀ hu hg
  let force := lp hJ hEval hBound hPhys hUL hQg (hSmallBg.mono fun _ ht => ht.2) hN
  obtain ⟨F, hF, hFW, hFA, hForceNorm⟩ := force
  have hμ : P.μ = ν[T] := congrArg (fun t : ℝ => ν[t]) hPT
  have hFW' : WeightedProfileMemLp P.μ C.rate F := by
    rw [hμ]
    exact hFW
  refine ⟨F, u, hF, hFW, hFW', hFA, hu, hBgDiss.le, ?_⟩
  filter_upwards [hSmallBg] with t ht
  have h1 := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (g t))
  have h2 : ‖u t‖ * ‖R (g t)‖ = ‖R (g t)‖ * ‖u t‖ := mul_comm _ _
  exact (hForceNorm t).trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2.le) hC₀)

end KineticTheory.Boltzmann.AMSY

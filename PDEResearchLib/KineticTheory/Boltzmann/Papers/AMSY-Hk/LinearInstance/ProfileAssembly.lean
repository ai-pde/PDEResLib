import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileEnergy

/-! # Assembly of the finite-horizon profiles in AMSY Theorem 1.2 -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace ForwardFormInstances
  KineticTheory.Boltzmann.AMSY.ForwardProfileInstances

/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- Lebesgue measure on the open time interval `Ioo 0 T`. -/
local notation "ν[" T "]" => Measure.restrict (volume : Measure ℝ) (Ioo 0 T)
/-- The real weighted jet space `WeightedJet.realSubmodule s m (k + γ / 2)`. -/
local notation "W[" s "," γ "," m "," k "]" => WeightedJet.realSubmodule s m (k + γ / 2)
/-- The forward energy subspace `forwardEnergySubmodule 0 m k`. -/
local notation "H[" m "," k "]" => forwardEnergySubmodule 0 m k
/-- The weighted jet space `WeightedJet 0 m k`. -/
local notation "J[" m "," k "]" => WeightedJet 0 m k
/-- The space of square-integrable functions `Lp (WeightedBesselPotentialSpace.realSubmodule (Vel
3) s w) 2 μ`. -/
local notation "V₋[" s "," w "]" => Lp (WeightedBesselPotentialSpace.realSubmodule (Vel 3) s w) 2 μ
/-- The space of square-integrable functions `Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ`. -/
local notation "H₋" => Lp (Lp ℝ 2 (volume : Measure (Vel 3))) 2 μ

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option synthInstance.maxHeartbeats 150000

set_option maxHeartbeats 975000 in
/-- Assume `0 ≤ s`, `0 ≤ γ`, and `WeightedProfileMemLp A.μ C.rate F`. Then there exists `u : ℝ →
W[s, γ, m₀, k]` such that `ForwardPhysicalLift hs hγ T u p` and `u` belongs to $L^2$ with respect
to `ν[T]` and `WeightedProfileMemLp ν[T] C.rate u` and `FrameworkProfileEnergyBounds T C f₀ p u₀ F
u`. -/
private theorem profile_energy_of_identified {K : CollisionKernel 3} {s γ k T : ℝ}
    {m₀ : ℝ≥0} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants)
    (f p : ℝ → J[m₀, k]) (f₀ : J[m₀, k]) (R : ℕ) (M : ℝ)
    (A : ForwardEvolutionData s γ k m₀) (u₀ : H[m₀, k])
    (F : ℝ → StrongDual ℝ W[s, γ, m₀, k])
    (hA : PhysicalForwardRecord (K := K) (T := T) hs hγ C f f₀ R M A u₀)
    (hF : WeightedProfileMemLp A.μ C.rate F)
    (hId : IdentifiedForwardProfile (T := T) hs hγ C.rate A u₀ p F) :
    ∃ u : ℝ → W[s, γ, m₀, k], ForwardPhysicalLift hs hγ T u p ∧
      MemLp u 2 ν[T] ∧ WeightedProfileMemLp ν[T] C.rate u ∧
      FrameworkProfileEnergyBounds T C f₀ p u₀ F u := by
  obtain ⟨w, B, D, u, hDense, hRep, hPhysical, hu, hWeighted, hWeak⟩ := hId
  have hAT : A.T = T := hA.1
  have hμ : A.μ = ν[T] := congrArg (fun t : ℝ => ν[t]) hAT
  have hWeighted' : WeightedProfileMemLp ν[T] C.rate u := hμ ▸ hWeighted
  let energy := @frameworkProfileEnergy_of_record K s γ k T m₀ hs hγ C
  let energyData := energy f p f₀ R M A u₀ F u (w := w) B (D := D)
  let energyTests := energyData hDense hRep
  let energyRecord := energyTests hA
  let energyForce := energyRecord hF
  let energySolution := energyForce hWeighted hWeak
  exact ⟨u, hPhysical, hu, hWeighted', energySolution hPhysical⟩

set_option maxHeartbeats 975000 in
/-- The positive framework supplies velocity dissipation bounds for the two solution profiles at
every threshold above the corresponding energy bound. -/
private theorem positive_framework_profiles {K : CollisionKernel 3} {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants)
    (ha : FrameworkMixedSource K (k := k) (m₀ := m₀) hs hγ C)
    (hb : FrameworkForwardRecord K (k := k) (m₀ := m₀) hs hγ C)
    (hc : FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs hγ C)
    {T δ : ℝ} {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]}
    (hT : 0 < T) (hδ : 0 < δ) (hρ : δ ≤ C.radius) (hz : f₀.HasZeroHydroMoments)
    (hf : IsLocalSolution K s γ T δ f₀ f) :
    ∃ (p q : ℝ → J[m₀, k]) (E D G : ℝ),
      f =ᵐ[ν[T]] (fun t => p t + q t) ∧ 0 ≤ E ∧ 0 ≤ D ∧ G ≤ C.gaussianEnergy * D ∧
      E ≤ C.datum * ‖f₀‖ ^ 2 + C.small * (G + E) ∧
      C.coercivity * D ≤ C.datum * ‖f₀‖ ^ 2 + C.small * (G + E) ∧
      WeightedProfileBound T C.rate E p ∧
      (∀ S ≥ 0, (∀ᵐ t ∂ν[T], ‖p t‖ ≤ Real.exp (-C.rate * t) * S) →
        ∀ᵐ t ∂ν[T], ‖q t‖ ≤ C.gaussianSup * (Real.exp (-C.rate * t) * S)) ∧
      (∀ R > D, HasVelocityDissipation s γ T p R) ∧
      (∀ R > C.gaussianDissipation * G, HasVelocityDissipation s γ T q R) := by
  let R := C.cutoffRadius
  let M := C.cutoffStrength
  obtain ⟨A, u₀, hA⟩ := @hb T δ f₀ f hT hδ hρ hz hf
  obtain ⟨q, F, hEq, hReal, hFinite, hF, hFWeighted, hForce, hCompare, hBudget⟩ :=
    @ha T δ f₀ f hT hδ hρ hz hf A u₀ hA
  let p (t : ℝ) := f t - q t
  have hId := @hc T δ f₀ f hT hδ hρ hz hf A u₀ hA q F hEq hReal hFinite hF hForce
  let energy := @profile_energy_of_identified K s γ k T m₀ hs hγ C f p f₀ R M A u₀ F
  obtain ⟨u, hPhysical, hu, hWeighted', hE⟩ := energy hA hFWeighted hId
  obtain ⟨G, hG, hQD, hSource⟩ := hBudget u hPhysical hWeighted'
  let J := forwardProfileDissipation T C.rate F
  let E := C.pivot * ((‖u₀‖ ^ 2 + J / C.coercivity) * C.growth)
  let D := forwardProfileDissipation T C.rate u
  change 0 ≤ E ∧ WeightedProfileBound T C.rate E p ∧ C.coercivity * D ≤ E ∧
    E ≤ C.datum * ‖f₀‖ ^ 2 + C.pivot * (J / C.coercivity * C.growth) at hE
  obtain ⟨hE₀, hSup, hDiss, hBound⟩ := hE
  have hE' := hBound.trans (add_le_add_right (hSource E hSup) _)
  have hD₀ : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  refine ⟨p, q, E, D, G, ae_of_all _ (fun t => (sub_add_cancel (f t) (q t)).symm),
    hE₀, hD₀, hG, hE', hDiss.trans hE', hSup, hCompare, ?_, hQD⟩
  intro R' hR'
  exact weightedProfileDissipation_of_lift hs hγ C.rate_pos.le u p hu hWeighted'
    hPhysical hR'

set_option maxHeartbeats 825000 in
/-- Assemble the finite-horizon profiles from the mixed force, record and identification. -/
theorem frameworkSplittingProfiles_of_hypotheses
    {K : CollisionKernel 3} {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (C : FrameworkProfileConstants)
    (ha : FrameworkMixedSource K (k := k) (m₀ := m₀) hs hγ C)
    (hb : FrameworkForwardRecord K (k := k) (m₀ := m₀) hs hγ C)
    (hc : FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs hγ C) :
    FrameworkSplittingProfiles K s γ m₀ k C.radius C.rate C.small C.gaussianEnergy
      C.coercivity C.datum 1 C.gaussianDissipation C.gaussianSup := by
  intro T δ f₀ f hT hδ hz hf
  by_cases hδ' : 0 < δ
  · simpa only [one_mul, WeightedProfileBound] using
      positive_framework_profiles hs hγ C ha hb hc hT hδ' hδ hz hf
  · exact exists_framework_zero_profiles (le_of_not_gt hδ') C.datum_pos.le
      C.gaussianSup_nonneg hf

end KineticTheory.Boltzmann.AMSY

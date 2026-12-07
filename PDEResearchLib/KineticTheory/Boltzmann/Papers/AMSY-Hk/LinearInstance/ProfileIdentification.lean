import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ForwardPhysicalEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.MixedSourceTime

/-! # Identification of the polynomial profile in the forward framework -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped ProjectedSpace ForwardProfileInstances

set_option maxHeartbeats 870000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A physical trajectory represented by a real forward lift inherits its
square integrability after forgetting the extra velocity regularity. -/
theorem ForwardPhysicalLift.memLp {s γ k T : ℝ} {m₀ : ℝ≥0}
    {hs : 0 ≤ s} {hγ : 0 ≤ γ}
    {u : ℝ → WeightedJet.realSubmodule s m₀ (k + γ / 2)}
    {p : ℝ → WeightedJet 0 m₀ k}
    (he : ForwardPhysicalLift hs hγ T u p)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    MemLp p 2 (volume.restrict (Ioo 0 T)) := by
  let I := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let L := (WeightedJet.realSubmodule 0 m₀ k).subtypeL
  let J := L.comp I
  exact MemLp.ae_eq he (J.comp_memLp' hu)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The real forward lift stays square integrable after the time conjugation. -/
theorem weightedProfileMemLp_of_memLp {s k T rate : ℝ} {m₀ : ℝ≥0}
    {u : ℝ → WeightedJet.realSubmodule s m₀ k}
    (h : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    WeightedProfileMemLp (volume.restrict (Ioo 0 T)) rate u :=
  h.smul (memLp_exp_time (rate := rate))

open NonCutoff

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

open scoped ForwardFormInstances PDEResLib.TorusSobolev

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 980000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical difference has a real lift, and its weak equation upgrades
to the framework once the lower triple and test representation are supplied. -/
theorem frameworkProfileIdentification_of_lower_tests {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (C : FrameworkProfileConstants)
    (hLower : ∀ {T δ : ℝ} {f₀ : J[m₀, k]} {f : ℝ → J[m₀, k]},
      0 < T → 0 < δ → δ ≤ C.radius → IsLocalSolution K s γ T δ f₀ f →
      ∀ (P : ForwardEvolutionData s γ k m₀) (z : H[m₀, k]),
        PhysicalForwardRecord (K := K) (T := T) hs₀ hγ C f f₀
          C.cutoffRadius C.cutoffStrength P z →
        ∃ (w : ℝ) (L : WeakerTriple W[s, γ, m₀, k] V₋[s, w] H₋ P.T) (D : Set V₋[s, w]),
          Dense (Submodule.span ℝ D : Set V₋[s, w]) ∧ ForwardWeakerTestRepresentation P L D) :
    FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs₀ hγ C := by
  intro T δ f₀ f hT hδ hρ _ hLoc P z hRecord q F p hEq hReal hDiss hF hForce
  have hTime : P.T = T := hRecord.1
  subst T
  obtain ⟨w, L, D, hD, hRep⟩ := hLower hT hδ hρ hLoc P z hRecord
  obtain ⟨bq, hB⟩ := hDiss
  let difference := @exists_forwardRealDifferenceLift s γ k P.T (δ ^ 2) bq m₀
    hs₀ hγ f q hLoc.dissipative hB hLoc.weak.2.1 hReal
  obtain ⟨u, hu, hLift⟩ := difference
  have hLift' : ForwardPhysicalLift hs₀ hγ P.T u p := hLift
  have hU : WeightedProfileMemLp P.μ C.rate u := weightedProfileMemLp_of_memLp hu
  have hFW : WeightedProfileMemLp P.μ C.rate F := forward_mixed_memLp_weighted F hF
  haveI : IsFiniteMeasure P.μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hf := hLoc.weak.1.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  have hp := hLift'.memLp hu
  let qLift := @HasVelocityDissipation.exists_forwardRealLift s γ k P.T bq m₀ hs₀ hγ q hB
  obtain ⟨qW, hqW, hqEq, _⟩ := qLift hReal
  have hqEq' : ForwardPhysicalLift hs₀ hγ P.T qW q := hqEq
  have hq := hqEq'.memLp hqW
  let solve := @forwardWeightedEquation_of_physical_record K s γ k C.cutoffStrength B m₀
    C.cutoffRadius hK hk hs₀ hs hγ hγ₁ hkin hw C P z F u f p q f₀
  let hWeak := solve hRecord hEq hf hp hq hLift' hForce hU hFW
  exact ⟨w, L, D, u, hD, hRep, hLift', hu, hU, hWeak⟩

open scoped InnerProductSpace RealInnerProductSpace

end KineticTheory.Boltzmann.AMSY

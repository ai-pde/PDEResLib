import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedRegular

/-! # Retaining dissipation when the weighted cutoff pairing diverges -/

open MeasureTheory Metric Filter Set PDEResLib
open scoped ENNReal NNReal Topology SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume

/-- The extended real weighted diagonal pairing on the Lebesgue domain of
(3.14). Infinite collision-difference energy gives the value minus infinity. -/
def extendedWeightedSelfCollision (K : CollisionKernel 3) (γ k : ℝ) (F f : V → ℝ) : EReal :=
  if collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) = ⊤ then ⊥
  else (weightedSelfCollision K γ k F f : EReal)

/-- The extended pairing depends only on the Lebesgue equivalence classes
of the two inputs, including when the cutoff limit is minus infinity. -/
theorem extendedWeightedSelfCollision_congr_ae (K : CollisionKernel 3) (γ k : ℝ)
    {F F' f f' : V → ℝ} (hF : F =ᵐ[volume] F') (hf : f =ᵐ[volume] f') :
    extendedWeightedSelfCollision K γ k F f = extendedWeightedSelfCollision K γ k F' f' := by
  have hE : collisionDifferenceEnergyWith K F (fun v => bracket v ^ k * f v) =
      collisionDifferenceEnergyWith K F' (fun v => bracket v ^ k * f' v) := by
    unfold collisionDifferenceEnergyWith
    apply lintegral_congr_ae
    filter_upwards [ae_collisionMeasure_of_ae K hF, ae_collisionMeasure_of_ae K hf] with x hFx hfx
    simp only [hFx.2.1, hfx.1, hfx.2.2.1]
  rw [extendedWeightedSelfCollision, extendedWeightedSelfCollision, hE,
    weightedSelfCollision_congr_ae K γ k hF hf]

/-- A nonnegative Maxwellian perturbation has a nonnegative measurable
representative. -/
theorem exists_ae_eq_nonnegative_maxwellian_add {g : V → ℝ} (hg : Measurable g)
    (hF : ∀ᵐ v ∂volume, 0 ≤ stdMaxwellian 3 v + g v) :
    ∃ g' : V → ℝ, Measurable g' ∧ g' =ᵐ[volume] g ∧ ∀ v, 0 ≤ stdMaxwellian 3 v + g' v := by
  let g' (v : V) := max (stdMaxwellian 3 v + g v) 0 - stdMaxwellian 3 v
  refine ⟨g', ((continuous_maxwellian.measurable.add hg).max measurable_const).sub
    continuous_maxwellian.measurable, ?_, ?_⟩
  · filter_upwards [hF] with v hv
    dsimp only [g']
    rw [max_eq_left hv, add_comm, add_sub_cancel_right]
  · intro v
    dsimp only [g']
    linarith only [le_max_right (stdMaxwellian 3 v + g v) 0]

/-- On the Schwartz velocity core the extended pairing agrees with the
original weak collision pairing. -/
theorem extendedWeightedSelfCollision_eq_weakCollision_on_schwartz {K : CollisionKernel 3}
    {s γ k : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hk₁ : 9 / 2 ≤ k) (F f : 𝓢(V, ℝ))
    (hF : ∀ v, 0 ≤ F v) (hE : collisionDifferenceEnergyWith K F (weightedSchwartzCLM k f) ≠ ⊤) :
    extendedWeightedSelfCollision K γ k F f =
      Real.toEReal (weakCollision K F f (weightedSchwartzCLM k (weightedSchwartzCLM k f))) := by
  have hE' := hE
  rw [show (weightedSchwartzCLM k f : V → ℝ) = _ from
    funext (weightedSchwartzCLM_apply k f)] at hE'
  rw [extendedWeightedSelfCollision, if_neg hE',
    weightedSelfCollision_eq_weakCollision_on_schwartz hK hfwd hk hkin hγ hγ₁ hs₀ hs hk₁ F f hF hE]

end KineticTheory.Boltzmann.AMSY

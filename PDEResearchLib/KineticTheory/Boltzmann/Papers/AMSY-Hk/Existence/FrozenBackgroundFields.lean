import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FullDensityWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyComponents

/-! # The lower-weight representative of the full frozen background -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Volume measure on the position space. -/
local notation "μ" => (volume : Measure Position)
/-- The linear embedding of real Schwartz functions into the weighted velocity Sobolev space. -/
local notation "J" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restoring the Maxwellian background gives a nonnegative velocity representative almost
everywhere in position and velocity under the lower-background assumptions. -/
theorem lowerBackground_full_fields {m₀ : ℝ≥0} {k d : ℝ}
    (hd : d ≤ k - 2 * (m₀ : ℝ)) {g : WeightedJet 0 m₀ k} (hg : g.IsReal)
    (hpos : g.HasNonnegativeDensity) :
    let G := lowerBackgroundComponent (s := 0) hd
    let M := J 0 d (stdMaxwellianPowerRealSchwartz 3 1 one_pos)
    (∀ᵐ x : Position ∂volume, G (g + maxwellianState 0 m₀ k) x = M + G g x) ∧
      ∀ᵐ x : Position ∂volume, ∀ᵐ v : V ∂volume,
        0 ≤ velocitySignPivot 0 d le_rfl (G (g + maxwellianState 0 m₀ k) x) v := by
  intro G M
  let F := g + maxwellianState 0 m₀ k
  have hF := maxwellianState_add_isReal hg
  have hp : ∀ᵐ x ∂μ, (F.component none x).toDistribution =
      (g.component none x).toDistribution + M.val.toDistribution := by
    have he := ae_toDistribution_add_maxwellianPhaseAt (g.component none)
    have hM : M.val.toDistribution =
        ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM : 𝓢'(V, ℂ)) :=
      WeightedBesselPotentialSpace.toDistribution_ofSchwartz _
    rw [hM]
    simp only [F, map_add, maxwellianState_component_none]
    exact he
  constructor
  · filter_upwards [hp, ae_lowerBackgroundComponent hd hF, ae_lowerBackgroundComponent hd hg]
      with x hp' hF' hg'
    change G F x = M + G g x
    apply Subtype.ext
    apply WeightedBesselPotentialSpace.toDistribution_injective
    change (G F x).val.toDistribution = (M.val + (G g x).val).toDistribution
    rw [hF', hp', WeightedBesselPotentialSpace.toDistribution_add, hg']
    exact add_comm _ _
  · filter_upwards [ae_lowerBackgroundComponent hd hF, g.ae_perturbation_add_maxwellianState, hpos]
      with x hx hvel hn
    let P := velocitySignPivot 0 d le_rfl
    have hdist : (WeightedBesselPotentialSpace.inclusion ℂ (show (0 : ℝ) ≤ 0 from le_rfl)
        (G F x).val).toDistribution = (F.component none x).toDistribution := by
      rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
      exact hx
    have hp' := velocityRepresentative_congr _ _ hdist
    filter_upwards [ae_velocitySignPivot_eq_weighted_velocityRepresentative le_rfl (G F x),
      hp', hvel, hn] with v hv he h' hnonneg
    change 0 ≤ P (G F x) v
    rw [hv, he, show (velocityRepresentative (F.component none x) v).re = _ from h']
    exact mul_nonneg (bracket_rpow_nonneg _ _) hnonneg


end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # AMSY (3.14) on the weighted Sobolev domain -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted Lebesgue seminorm `eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume`. -/
local notation "N[" p "," q "," f "]" =>
  eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume
/-- The weighted Lebesgue seminorm `ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f
v) q volume)`. -/
local notation "n[" p "," q "," f "]" =>
  ENNReal.toReal (eLpNorm (fun v : V => bracket v ^ (p : ℝ) * f v) q volume)

set_option maxHeartbeats 800000 in
/-- AMSY (3.14) in the equivalent Gagliardo seminorm of the weighted test.
The angular-cutoff limit is interpreted in the extended reals. -/
theorem exists_extendedWeightedSelfCollision_coercive_fracDiff
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ : ℝ≥0∞, ∃ α β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ {g f : V → ℝ}, Measurable g → Measurable f → N[3 + γ + 2 * s,1,g] ≤ δ →
        N[k + γ / 2,2,g] ≠ ⊤ → N[k + γ / 2,2,f] ≠ ⊤ →
        let F (v : V) := stdMaxwellian 3 v + g v
        (∀ v, 0 ≤ F v) →
        let w (v : V) := bracket v ^ (k + γ / 2) * f v
        fracDiffENorm volume univ 2 s w ≠ ⊤ →
        extendedWeightedSelfCollision K γ k F f ≤ Real.toEReal
          ((partnerAngularMoment K γ k).toReal * n[γ,1,f] *
            n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
          D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) -
          α * n[k + γ / 2,2,f] ^ 2 - β * (fracDiffENorm volume univ 2 s w).toReal ^ 2) := by
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, _, hbound⟩ :=
    exists_extendedWeightedSelfCollision_coercive_fracDiff_quantitative
      hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  exact ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hbound⟩

/-- Proposition 3.2, equation (3.14), for measurable velocity inputs in
the paper's weighted Lebesgue and Sobolev spaces. The non-cutoff pairing
is the extended real limit of the angular-cutoff pairings. -/
theorem exists_extendedWeightedSelfCollision_coercive
    {K : CollisionKernel 3} {s γ k a c C : ℝ} {B : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hs₀ : 0 < s) (hs : s < 1)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 9 / 2 + γ / 2 + 2 * s < k) :
    ∃ δ : ℝ≥0∞, ∃ α β D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ {g f : V → ℝ}, Measurable g → Measurable f → N[3 + γ + 2 * s,1,g] ≤ δ →
        N[k + γ / 2,2,g] ≠ ⊤ → N[k + γ / 2,2,f] ≠ ⊤ →
        let F (v : V) := stdMaxwellian 3 v + g v
        (∀ᵐ v ∂volume, 0 ≤ F v) →
        ∀ H : WeightedBesselPotentialSpace V ℂ s (γ / 2) 2,
          (BesselPotentialSpace.toL2 ℂ hs₀.le H.toBessel : V → ℂ) =ᵐ[volume]
            (fun v => (bracket v ^ (k + γ / 2) * f v : ℝ)) →
          extendedWeightedSelfCollision K γ k F f ≤ Real.toEReal
            ((partnerAngularMoment K γ k).toReal * n[γ,1,f] *
              n[k + γ / 2,2,g] * n[k + γ / 2,2,f] +
            D * (n[k,2,f] ^ 2 + n[1 + γ,1,f] * n[k,2,g] * n[k,2,f]) -
            α * n[k + γ / 2,2,f] ^ 2 - β * ‖H‖ ^ 2) := by
  obtain ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, _, hbound⟩ :=
    exists_extendedWeightedSelfCollision_coercive_quantitative
      hK hs₀ hs hfwd hk hkin hγ hγ₁ ha hc hC hang hk₁
  exact ⟨δ, α, β, D, hδ, hδ₁, hα, hβ, hD, hbound⟩

end KineticTheory.Boltzmann.AMSY

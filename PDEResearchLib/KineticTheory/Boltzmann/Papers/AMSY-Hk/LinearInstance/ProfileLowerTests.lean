import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.ProfileIdentification
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerProfile
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerTestGarding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerTimeWeight
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyTests

/-! # The lower test representation for the actual forward records -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped ProjectedSpace ForwardProfileInstances ForwardFormInstances PDEResLib.TorusSobolev
open scoped InnerProductSpace RealInnerProductSpace

attribute [local instance 4000] WeightedJet.realSubmoduleInnerProductSpace
  WeightedJet.realSubmoduleCompleteSpace

set_option maxHeartbeats 990000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- (c) The lifted weak equation and the lower test representation hold for every
local solution whose radius lies below the lower uniqueness radius. -/
theorem exists_frameworkProfileIdentification_radius {K : CollisionKernel 3}
    {s γ k a c C : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : 0 < s) (hs₁ : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ha : a ∈ Ioc 0 (Real.pi / 2)) (hc : 0 < c) (hC : 0 < C)
    (hang : ∀ θ ∈ Ioc 0 a, c * θ ^ (-2 - 2 * s) ≤ K.ang (Real.cos θ) ∧
      K.ang (Real.cos θ) ≤ C * θ ^ (-2 - 2 * s))
    (hk₁ : 34 + 2 * (m₀ : ℝ) ≤ k) :
    ∃ δ > (0 : ℝ), ∀ P : FrameworkProfileConstants, P.radius ≤ δ →
      FrameworkProfileIdentification K (k := k) (m₀ := m₀) hs.le hγ.le P := by
  let lower := @exists_amsy_lower_triple_of_local K s γ k a c C B m₀
    hK hfwd hk hkin hs hs₁ hγ hγ₁ ha hc hC hang hk₁
  obtain ⟨δ, Q₀, hδ, hLower⟩ := lower
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hw : 9 / 2 < derivativeWeight m₀ k none :=
    lt_of_lt_of_le (by linarith) (commonWeight_le m₀ k none)
  apply frameworkProfileIdentification_of_lower_tests hK hk hs.le hs₁ hγ.le hγ₁ hkin hw P
  intro T ρ f₀ f hT hρ hρP hLoc A z hRecord
  obtain ⟨hAT, _, _, hWH, _, _, _, _, hForms⟩ := hRecord
  obtain ⟨_, hγ₀, hm, hk₀, Qf, G, hG, hVW, hSkew, hGard⟩ := hForms
  let triple := hLower P.cutoffRadius P.cutoffStrength_pos.le hρ.le (hρP.trans hP) hLoc
  obtain ⟨L, hincW, hinc, hskew, hgard⟩ := triple
  subst hAT
  refine ⟨30 + γ / 2, forwardWeightedLowerTriple L P.rate P.rate_pos.le,
    Set.range fun a : (Fin 3 → ℤ) × ℂ × 𝓢(Vel 3, ℝ) =>
      phaseEnergyTest s (30 + γ / 2) a.1 a.2.1 a.2.2,
    dense_span_phaseEnergyTest s (30 + γ / 2), ?_⟩
  rintro _ ⟨⟨n, c, φ⟩, rfl⟩
  have hd : (30 : ℝ) + γ / 2 ≤ k - 2 * (m₀ : ℝ) := by linarith
  have he : (30 : ℝ) + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none :=
    (show (30 : ℝ) + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ) by linarith).trans
      (commonWeight_le m₀ (k + γ / 2) none)
  have hw' : (30 : ℝ) ≤ derivativeWeight m₀ k none :=
    (show (30 : ℝ) ≤ k - 2 * (m₀ : ℝ) by linarith).trans (commonWeight_le m₀ k none)
  have htr (i : Fin 3) : (30 : ℝ) + 1 ≤ derivativeWeight m₀ k (some (.inl i)) :=
    (show (30 : ℝ) + 1 ≤ k - 2 * m₀ by linarith).trans (commonWeight_le m₀ k _)
  let agree := @exists_forward_test_lift_agreements K s γ k 30 P.cutoffStrength P.rate B m₀
    hK hk hs.le hs₁ hγ.le hγ₁ hγ₀ hm hkin (by norm_num) Qf Q₀ hd he hw' hk₀ htr
    P.cutoffRadius n c φ
  obtain ⟨v, hPivot, hTransport, hGa⟩ := agree
  refine ⟨v, fun u => ?_, fun u => ?_, ?_⟩
  · simp only [LinearEvolutionData.ι_apply, hVW, hWH, forwardWeightedLowerTriple_incW,
      forwardWeightedLowerTriple_inc, hincW, hinc]
    exact hPivot u
  · simp only [hWH, hSkew, forwardWeightedLowerTriple_skewForm, hskew]
    exact hTransport u
  · filter_upwards [hGard, hG] with t ht htG
    intro u
    simp only [forwardWeightedLowerTriple_gardingForm, hgard, hincW, hinc, ht]
    refine (hGa (G t) u).trans ?_
    have hc := congrArg (fun x => forwardLowerCollision hs.le hγ.le Q₀ hd he hw' hk₀
      P.cutoffRadius P.cutoffStrength x u (phaseEnergyTest s (30 + γ / 2) n c φ)) htG
    exact congrArg (· - _) hc

end KineticTheory.Boltzmann.AMSY

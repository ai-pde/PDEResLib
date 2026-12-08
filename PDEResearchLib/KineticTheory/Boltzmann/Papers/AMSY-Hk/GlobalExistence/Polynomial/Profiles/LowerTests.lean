import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Profiles.Identification
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Forward.LowerProfile
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Forward.LowerTestGarding
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Forward.LowerTimeWeight
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.TestCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel

/-! # The lower test representation for the actual forward records -/

open Filter MeasureTheory PDEResLib Set
open scoped NNReal ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PDEResLib.TorusSobolev
open scoped InnerProductSpace RealInnerProductSpace

/-- (c) The lifted weak equation and the lower test representation hold for every
local solution whose radius lies below the lower uniqueness radius. -/
theorem exists_frameworkProfileIdentification_radius {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ : ℝ≥0} (hK : AMSYKernel K s γ)
    (hk₁ : 34 + 2 * (m₀ : ℝ) ≤ k) :
    ∃ δ > (0 : ℝ), ∀ P : FrameworkProfileConstants, P.radius ≤ δ →
      FrameworkProfileIdentification K (k := k) (m₀ := m₀) hK.s_pos.le hK.γ_pos.le P := by
  obtain ⟨⟨B, hKt⟩, _, hk, hkin, hs, hs₁, hγ, hγ₁, ⟨a, c, C, ha, hc, hC, hang⟩⟩ := id hK
  let lower := @exists_amsy_lower_triple_of_local K s γ k a c C B m₀
    hKt hK.forward hK.measurable_kin hK.kin_eq hK.s_pos hK.s_lt_one hK.γ_pos hK.γ_le_one
    ha hc hC hang hk₁
  obtain ⟨δ, Q₀, hδ, hLower⟩ := lower
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hw : 9 / 2 < derivativeWeight m₀ k none :=
    lt_of_lt_of_le (by linarith only [hk₁]) (commonWeight_le m₀ k none)
  apply frameworkProfileIdentification_of_lower_tests hKt hk hs.le hs₁ hγ.le hγ₁ hkin hw P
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
  have hd : (30 : ℝ) + γ / 2 ≤ k - 2 * (m₀ : ℝ) := by linarith only [hk₁, hγ₁]
  have he : (30 : ℝ) + γ / 2 + 2 * s ≤ derivativeWeight m₀ (k + γ / 2) none :=
    (show (30 : ℝ) + γ / 2 + 2 * s ≤ k + γ / 2 - 2 * (m₀ : ℝ) by linarith only [hk₁, hs₁]).trans
      (commonWeight_le m₀ (k + γ / 2) none)
  have hw' : (30 : ℝ) ≤ derivativeWeight m₀ k none :=
    (show (30 : ℝ) ≤ k - 2 * (m₀ : ℝ) by linarith only [hk₁]).trans (commonWeight_le m₀ k none)
  have htr (i : Fin 3) : (30 : ℝ) + 1 ≤ derivativeWeight m₀ k (some (.inl i)) :=
    (show (30 : ℝ) + 1 ≤ k - 2 * m₀ by linarith only [hk₁]).trans (commonWeight_le m₀ k _)
  let agree := @exists_forward_test_lift_agreements K s γ k 30 P.cutoffStrength P.rate B m₀
    hKt hk hs.le hs₁ hγ.le hγ₁ hγ₀ hm hkin (by norm_num) Qf Q₀ hd he hw' hk₀ htr
    P.cutoffRadius n c φ
  obtain ⟨v, hPivot, hTransport, hGa⟩ := agree
  refine ⟨v, fun u => ?_, fun u => ?_, ?_⟩
  · exact ((congrArg₂ (fun a b => ⟪a, b⟫_ℝ) (hWH u)
      ((congrArg A.incWH (hVW v)).trans (hWH _))).trans (hPivot u)).trans
      (congrArg₂ (fun a b => ⟪a, b⟫_ℝ)
        ((congrArg L.inc (DFunLike.congr_fun hincW u)).trans (DFunLike.congr_fun hinc _))
        (DFunLike.congr_fun hinc _)).symm
  · exact ((congrArg (A.skewForm v) (hWH u)).trans (hSkew v _)).trans
      ((hTransport u).trans (DFunLike.congr_fun (DFunLike.congr_fun hskew _) u).symm)
  · filter_upwards [hGard, hG] with t ht htG
    intro u
    have hc := congrArg (fun x => forwardLowerCollision hs.le hγ.le Q₀ hd he hw' hk₀
      P.cutoffRadius P.cutoffStrength x u (phaseEnergyTest s (30 + γ / 2) n c φ)) htG
    refine (ht u v).trans ((hGa (G t) u).trans ((congrArg (· - _) hc).trans ?_))
    refine Eq.trans ?_ (forwardWeightedLowerTriple_gardingForm L _ _ t u _).symm
    exact congrArg₂ (fun a b => a - P.rate * b)
      (DFunLike.congr_fun (DFunLike.congr_fun (congrFun hgard t) u) _).symm
      (congrArg₂ (fun a b => ⟪a, b⟫_ℝ)
        ((congrArg L.inc (DFunLike.congr_fun hincW u)).trans (DFunLike.congr_fun hinc _))
        (DFunLike.congr_fun hinc _)).symm

end KineticTheory.Boltzmann.AMSY

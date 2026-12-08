import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.Transport
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Instance.SeparatedTests
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.Forward.LowerForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.LowerWeight.EnergyMoments

/-! # Representation of the lower-pivot tests for polynomial uniqueness -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- A single lift of the lower test works for all complex-linear physical
moments satisfying the Fourier conjugation symmetry. -/
theorem exists_lowerTest_lift_for_moments (m₀ : ℝ≥0) (k w : ℝ)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    ∃ (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ)),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ ∧
      (∀ j ∉ D, ψ j = 0) ∧
      ∀ L : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ,
        (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
        (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
          (star c * L n χ).re := by
  intro χ
  obtain ⟨v, D, ψ, hψ, hD, hM⟩ :=
    exists_forwardTrial_represents_separated_moments m₀ k n ((star c / 2) • χ)
  refine ⟨v, D, ψ, hψ, hD, ?_⟩
  intro L hL
  have h := hM (fun j => (L j).restrictScalars ℝ) hL
  change _ = 2 * (L n ((star c / 2) • χ)).re at h
  refine h.trans ?_
  rw [map_smul, smul_eq_mul, show (star c / 2) * L n χ = (1 / 2 : ℝ) * (star c * L n χ) by
    push_cast
    ring, Complex.re_ofReal_mul]
  ring

/-- The pivot identity holds on the same lift that represents the operator moments. -/
theorem forwardEnergy_inner_eq_lowerPivot_of_lift {s γ k w r : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hwr : w ≤ r) (hw : w ≤ derivativeWeight m₀ k none)
    (hr : r ≤ derivativeWeight m₀ (k + γ / 2) none)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ) (hD : ∀ j ∉ D, ψ j = 0)
    (hM : ∀ L : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ,
      (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re)
    (u : RealPhaseSobolev s m₀ (k + γ / 2)) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let H := phaseSignGelfandBetween (volume : Measure Position) hs hwr
    ⟪L u, L (I v)⟫_ℝ =
      ⟪H.ι (forwardLowerInclusion hr u), H.ι (phaseEnergyTest s r n c φ)⟫_ℝ := by
  intro L I H
  let J := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let f := (J u).toComplex
  let P j := (separatedMomentOnTest f j).toLinearMap
  have hP (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : P j z = f.moment j z := rfl
  have hconj (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) :
      P (-j) (SchwartzMap.conjCLM z) = star (P j z) :=
    PhaseSobolev.moment_neg_conj (J u).isReal_toComplex j z
  have h := hM P hconj
  simp only [hP, Complex.re_sum] at h
  have hSame : f.SameFunction u.toComplex := fun j =>
    PhaseSobolev.toDistribution_coeff_inclusion hs (show k ≤ k + γ / 2 by linarith) u.toComplex
        none j
  have hLow : H.ι (forwardLowerInclusion hr u) = lowerRealPhasePivot hw f :=
    phaseSignGelfand_lowerPhaseEnergyComponent hs hwr hw hr (J u).isReal_toComplex
        u.isReal_toComplex hSame
  exact (forwardEnergy_inner_eq_moments hs hs₁ hγ hγ₁ u v D ψ hψ hD).trans (h.trans
    ((lowerRealPhasePivot_inner_test hs hwr hw f (J u).isReal_toComplex n c φ).symm.trans
      (congrArg (fun z => ⟪z, H.ι (phaseEnergyTest s r n c φ)⟫_ℝ) hLow.symm)))

/-- The forward and lower transport agree on a lifted separated test. -/
theorem forwardTransportForm_eq_lowerSkew_of_lift {s γ k w : ℝ} {m₀ : ℝ≥0}
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).toComplex ψ) (hD : ∀ j ∉ D, ψ j = 0)
    (hM : ∀ L : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ,
      (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re)
    (u : RealPhaseSobolev s m₀ (k + γ / 2)) :
    forwardTransportForm hm v (forwardDissipationToEnergy m₀ k hs hγ u) =
      forwardLowerSkew hs hγ htr (phaseEnergyTest s (w + γ / 2) n c φ) u := by
  let f := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith) u
  let L j := (separatedMomentOnTest f.toComplex j).toLinearMap.comp
    (transportTestOnSchwartz j).toLinearMap
  have hL (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : L j z = f.toComplex.moment j (transportTest j z) := by
    change f.toComplex.moment j (transportTestOnSchwartz j z) = _
    rw [transportTestOnSchwartz_apply]
  have hconj (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : L (-j) (SchwartzMap.conjCLM z) =
      star (L j z) := by
    simp only [hL, transportTest_neg_conj, PhaseSobolev.moment_neg_conj f.isReal_toComplex,
        Complex.star_def]
  have h := hM L hconj
  simp only [hL, Complex.re_sum] at h
  exact (forwardTransportForm_eq_moments hm hs hγ u v D ψ hψ hD).trans
    (h.trans (forwardLowerSkew_eq_moment hs hγ htr u n c φ).symm)

end KineticTheory.Boltzmann.AMSY

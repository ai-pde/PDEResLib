import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.Transport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointResidualSum
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.SeparatedTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LinearInstance.LowerForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.PhaseEnergyMoments

/-! # Representation of the lower-pivot tests for polynomial uniqueness -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

set_option maxHeartbeats 925000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A lower separated test lifts into the forward trial space with the same pivot pairing. -/
theorem exists_lowerTest_lift_pivot {s γ k w r : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hwr : w ≤ r) (hw : w ≤ derivativeWeight m₀ k none)
    (hr : r ≤ derivativeWeight m₀ (k + γ / 2) none)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let H := phaseSignGelfandBetween (volume : Measure Position) hs hwr
    ∃ v : ForwardTrialSpace m₀ k, ∀ u : WeightedJet.realSubmodule s m₀ (k + γ / 2),
      ⟪L u, L (I v)⟫_ℝ =
        ⟪H.ι (forwardLowerInclusion hr u), H.ι (phaseEnergyTest s r n c φ)⟫_ℝ := by
  intro L I H
  let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
  have hV := @exists_forwardTrial_inner_eq_two_moment s γ k m₀
    hs hs₁ hγ hγ₁ n ((star c / 2) • χ)
  dsimp only at hV
  let v := Classical.choose hV
  have hv := Classical.choose_spec hV
  refine ⟨v, fun u => ?_⟩
  let J := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let f := (J u).val
  have hSame : f.SameTopCoeffs u.val := fun j =>
    WeightedJet.toDistribution_coeff_inclusion hs (show k ≤ k + γ / 2 by linarith) u.val none j
  have hP : H.ι (forwardLowerInclusion hr u) = lowerRealPhasePivot hw f :=
    phaseSignGelfand_lowerPhaseEnergyComponent hs hwr hw hr (J u).property u.property hSame
  have hf := lowerRealPhasePivot_inner_test hs hwr hw f (J u).property n c φ
  let D := (phaseFourierCoeff 0 (derivativeWeight m₀ k none) n (f.component none)).toDistribution
  have hχ : f.moment n ((star c / 2) • χ) = (1 / 2 : ℝ) * (star c * f.moment n χ) := by
    change D ((star c / 2) • χ) = (1 / 2 : ℝ) * (star c * D χ)
    rw [map_smul, smul_eq_mul]
    push_cast
    ring
  calc
    _ = 2 * (f.moment n ((star c / 2) • χ)).re := hv u
    _ = ((star c) * f.moment n χ).re := by
      rw [hχ, Complex.re_ofReal_mul]
      ring
    _ = _ := hf.symm.trans (congrArg (fun z => ⟪z, H.ι (phaseEnergyTest s r n c φ)⟫_ℝ) hP.symm)

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A single lift of the lower test works for all complex-linear physical
moments satisfying the Fourier conjugation symmetry. -/
theorem exists_lowerTest_lift_for_moments (m₀ : ℝ≥0) (k w : ℝ)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ)) :
    let χ := (weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM Complex.ofRealCLM
    ∃ (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ)),
      HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ ∧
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

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The pivot identity holds on the same lift that represents the operator moments. -/
theorem forwardEnergy_inner_eq_lowerPivot_of_lift {s γ k w r : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hγ : 0 ≤ γ) (hγ₁ : γ / 2 ≤ 3 * (m₀ : ℝ))
    (hwr : w ≤ r) (hw : w ≤ derivativeWeight m₀ k none)
    (hr : r ≤ derivativeWeight m₀ (k + γ / 2) none)
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ) (hD : ∀ j ∉ D, ψ j = 0)
    (hM : ∀ L : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ,
      (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re)
    (u : WeightedJet.realSubmodule s m₀ (k + γ / 2)) :
    let L := forwardDissipationToEnergy m₀ k hs hγ
    let I := forwardTrialToDissipation m₀ k hs₁ hγ₁
    let H := phaseSignGelfandBetween (volume : Measure Position) hs hwr
    ⟪L u, L (I v)⟫_ℝ =
      ⟪H.ι (forwardLowerInclusion hr u), H.ι (phaseEnergyTest s r n c φ)⟫_ℝ := by
  intro L I H
  let J := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith)
  let f := (J u).val
  let P j := (separatedMomentOnTest f j).toLinearMap
  have hP (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : P j z = f.moment j z := rfl
  have hconj (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) :
      P (-j) (SchwartzMap.conjCLM z) = star (P j z) :=
    WeightedJet.moment_neg_conj (J u).property j z
  have h := hM P hconj
  simp only [hP, Complex.re_sum] at h
  have hSame : f.SameTopCoeffs u.val := fun j =>
    WeightedJet.toDistribution_coeff_inclusion hs (show k ≤ k + γ / 2 by linarith) u.val none j
  have hLow : H.ι (forwardLowerInclusion hr u) = lowerRealPhasePivot hw f :=
    phaseSignGelfand_lowerPhaseEnergyComponent hs hwr hw hr (J u).property u.property hSame
  exact (forwardEnergy_inner_eq_moments hs hs₁ hγ hγ₁ u v D ψ hψ hD).trans (h.trans
    ((lowerRealPhasePivot_inner_test hs hwr hw f (J u).property n c φ).symm.trans
      (congrArg (fun z => ⟪z, H.ι (phaseEnergyTest s r n c φ)⟫_ℝ) hLow.symm)))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward and lower transport agree on a lifted separated test. -/
theorem forwardTransportForm_eq_lowerSkew_of_lift {s γ k w : ℝ} {m₀ : ℝ≥0}
    (hm : 1 ≤ 2 * (m₀ : ℝ)) (hs : 0 ≤ s) (hγ : 0 ≤ γ)
    (htr : ∀ i : Fin 3, w + 1 ≤ derivativeWeight m₀ k (some (.inl i)))
    (n : Fin 3 → ℤ) (c : ℂ) (φ : 𝓢(Vel 3, ℝ))
    (v : ForwardTrialSpace m₀ k) (D : Finset (Fin 3 → ℤ)) (ψ : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ))
    (hψ : HasSchwartzTopCoeffs (forwardTrialToViscous m₀ k v).val ψ) (hD : ∀ j ∉ D, ψ j = 0)
    (hM : ∀ L : (Fin 3 → ℤ) → 𝓢(Vel 3, ℂ) →ₗ[ℂ] ℂ,
      (∀ j z, L (-j) (SchwartzMap.conjCLM z) = star (L j z)) →
      (∑ j ∈ D, L j (weightedAdjointModeTest m₀ k j (ψ j))).re =
      (star c * L n ((weightedSchwartzCLM w (weightedSchwartzCLM w φ)).postcompCLM
        Complex.ofRealCLM)).re)
    (u : WeightedJet.realSubmodule s m₀ (k + γ / 2)) :
    forwardTransportForm hm v (forwardDissipationToEnergy m₀ k hs hγ u) =
      forwardLowerSkew hs hγ htr (phaseEnergyTest s (w + γ / 2) n c φ) u := by
  let f := forwardRealInclusion (m₀ := m₀) hs (show k ≤ k + γ / 2 by linarith) u
  let L j := (separatedMomentOnTest f.val j).toLinearMap.comp
    (transportTestOnSchwartz j).toLinearMap
  have hL (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : L j z = f.val.moment j (transportTest j z) := by
    change f.val.moment j (transportTestOnSchwartz j z) = _
    rw [transportTestOnSchwartz_apply]
  have hconj (j : Fin 3 → ℤ) (z : 𝓢(Vel 3, ℂ)) : L (-j) (SchwartzMap.conjCLM z) =
      star (L j z) := by
    simp only [hL, transportTest_neg_conj, WeightedJet.moment_neg_conj f.property, Complex.star_def]
  have h := hM L hconj
  simp only [hL, Complex.re_sum] at h
  exact (forwardTransportForm_eq_moments hm hs hγ u v D ψ hψ hD).trans
    (h.trans (forwardLowerSkew_eq_moment hs hγ htr u n c φ).symm)

end KineticTheory.Boltzmann.AMSY

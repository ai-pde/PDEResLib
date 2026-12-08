import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroCoefficientTime

/-! # Time primitive of a weighted macroscopic component in (6.12)

Below the top pure spatial order, a weighted macroscopic component `⟨v⟩^{p(a)} ∂^α_β (P g)(t)` is a
time primitive in `L²(ℝ⁶)`. Its derivative is obtained by placing each conserved flux in its own
weighted, differentiated velocity profile. This is the time part of the material derivative of
`P g`, which the formalization subtracts to obtain the microscopic equation (6.12).

## Main definitions and results

* `weightedMacroTimeSource`: the time source.
* `SpatialMomentPrimitives.ae_eq_weightedMacroComponent_primitive`: the primitive identity.

## Implementation notes

This uses the moment primitives `SpatialMomentPrimitives` of Section 6.1, which are only available
for spatial order `< N`. At the top spatial order the selected energy component is the full
component, and no macroscopic primitive is needed.
-/

open Filter MeasureTheory PDEResLib Set
open scoped SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)

/-- The time source of a weighted macroscopic derivative, obtained by placing each conserved flux in
its own velocity profile. -/
def weightedMacroTimeSource {K : CollisionKernel 3} {N M : ℕ}
    (p : ℝ) (a : Ix (derivativeOrders N M))
    (ha : (∑ i, spatialPartIndex a.val i) < N) : W K N 0 (fun _ => 0) →L[ℝ] H :=
  ∑ i : HydroIdx 3, (phaseTensorL2 (weightedMacroVelocityProfile p a.val i)).comp
    (-spatialFluxDivergenceCLM (macroBasisSchwartz i) ha)

/-- Below the top pure spatial order, the weighted macroscopic component is the time primitive of
its conserved fluxes. The velocity differentiation and weight act on the profile. By
`weightedMacroEnergy_component_eq_sum`, the component is a finite sum of tensors of the orthonormal
coefficients with fixed profiles. Each coefficient is a time primitive by
`ae_eq_macroProfileCoefficient_primitive`, and the tensor map is linear and continuous. -/
theorem SpatialMomentPrimitives.ae_eq_weightedMacroComponent_primitive
    {K : CollisionKernel 3} {s γ : ℝ} {hK : IsPowerLawNonCutoff K s γ} {hsoft : SoftPotential s γ}
    {hγ : max (-3) (-3 / 2 - 2 * s) < γ} {N M : ℕ} {hN : 3 ≤ N} {T : ℝ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) {u₀ : U N M p}
    {u : ℝ → W K N M p} (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hMom : SpatialMomentPrimitives hK hsoft hγ hN T (spatialEnergyRestriction hp u₀)
      (fun t => spatialDissipationRestriction hK hp (u t)))
    (a : Ix (derivativeOrders N M)) (ha : (∑ i, spatialPartIndex a.val i) < N) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (weightedMacroEnergy hK hp (u t).toEnergy).components a =
      (weightedMacroEnergy hK hp u₀).components a +
        ∫ r in 0..t, weightedMacroTimeSource (p a.val) a ha
          (spatialDissipationRestriction hK hp (u r)) := by
  let R := spatialDissipationRestriction hK hp (M := M)
  let L (i : HydroIdx 3) := phaseTensorL2 (weightedMacroVelocityProfile (p a.val) a.val i)
  let G (i : HydroIdx 3) := -(spatialFluxDivergenceCLM (K := K) (macroBasisSchwartz i) ha)
  have h₁ (i : HydroIdx 3) := hMom.ae_eq_macroProfileCoefficient_primitive hT
    (R.comp_memLp' hu) a ha i
  filter_upwards [ae_all_iff.2 h₁, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hi (i : HydroIdx 3) : IntervalIntegrable (fun r => G i (R (u r))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2
      (IntegrableOn.mono_set (((G i).comp_memLp' (R.comp_memLp' hu)).integrable one_le_two)
        (Ioc_subset_Ioo_right htI.2))
  have he (i : HydroIdx 3) :
      L i (macroProfileCoefficient (spatialEnergyRestriction hp (u t).toEnergy) a i) =
        L i (macroProfileCoefficient (spatialEnergyRestriction hp u₀) a i) +
          ∫ r in 0..t, L i (G i (R (u r))) := by
    have hG : (∫ r in 0..t, G i (R (u r))) =
        -(∫ r in 0..t, spatialFluxDivergenceCLM (macroBasisSchwartz i) ha (R (u r))) :=
      intervalIntegral.integral_neg
    have h' : macroProfileCoefficient (R (u t)).toEnergy a i =
        macroProfileCoefficient (spatialEnergyRestriction hp u₀) a i +
          ∫ r in 0..t, G i (R (u r)) := by
      rw [hG, ← sub_eq_add_neg]
      exact ht i
    rw [← spatialDissipationRestriction_toEnergy hK hp (u t), h', map_add,
      ← (L i).intervalIntegral_comp_comm (hi i)]
  rw [weightedMacroEnergy_component_eq_sum hK hp (u t).toEnergy a,
    weightedMacroEnergy_component_eq_sum hK hp u₀ a]
  simp only [weightedMacroTimeSource, sum_apply, ContinuousLinearMap.comp_apply]
  have hLi (i : HydroIdx 3) :
      IntervalIntegrable (fun r => L i (G i (R (u r)))) volume 0 t :=
    ⟨(L i).integrable_comp (hi i).1, (L i).integrable_comp (hi i).2⟩
  rw [intervalIntegral.integral_finsetSum (fun i _ => hLi i),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => he i

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentPrimitive
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentTransport
import PDEResearchLib.Toolkit.FunctionSpaces.TimeDependent.Calculus

/-! # Removing the macroscopic component from the differentiated equation

This file proves the weak time equation for a weighted macroscopic component `(P g)_a` with
`|α| < N`, tested with `η(t) φ(z)`. Its source is the time source of `MacroComponentPrimitive.lean`
plus the transport field of `MacroComponentTransport.lean`. Subtracting this from the equation for
the full component (`Components/TestEquation.lean`) gives the equation for the microscopic
component, as in `Energy/Balance/MicroscopicComponentEnergy.lean`.

## Main result

* `weightedMacroComponent_test`.

## Implementation notes

The time source and the transport field are bounded maps of the unweighted spatial energy and
dissipation. So the macroscopic equation needs nothing beyond the moment primitives of Section 6.1.
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)
local notation "J" => plainFieldL2

/-- A scalar time primitive `q(t) = q₀ + ∫₀ᵗ d` satisfies the weak equation
`-∫ q η' = η(0) q₀ + ∫ d η` for every `C¹` cutoff with `η(T) = 0`. -/
private theorem tested_scalar_primitive {T : ℝ} (hT : 0 < T) {q d : ℝ → ℝ} {q₀ : ℝ}
    (hd : IntegrableOn d (Ioo 0 T))
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), q t = q₀ + ∫ r in 0..t, d r)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    -(∫ t in Ioo 0 T, q t * deriv η t) = η 0 * q₀ + ∫ t in Ioo 0 T, d t * η t := by
  let Q (t : ℝ) := q₀ + ∫ r in 0..t, d r
  have hi : IntervalIntegrable d volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hd
  have hQ (r : ℝ) (hr : r ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Q t - Q r = ∫ x in r..t, d x := by
    dsimp only [Q]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hi.mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht))
      (hi.mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hr))]
  have hηd := contDiff_one_iff_deriv.1 hη
  have hη' (r : ℝ) (_ : r ∈ Icc 0 T) (t : ℝ) (_ : t ∈ Icc 0 T) :
      η t - η r = ∫ x in r..t, deriv η x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hηd.1 x).hasDerivAt)
      (hηd.2.intervalIntegrable _ _)).symm
  have hDeriv := (hηd.2.intervalIntegrable (μ := volume) 0 T).1
  have hi₁ := intervalIntegrable_bilinear_of_sub_eq_integral hT.le
    (ContinuousLinearMap.lsmul ℝ ℝ) hd
    (IntegrableOn.mono_set hDeriv Ioo_subset_Ioc_self) hη'
  change IntervalIntegrable (fun t => d t * η t) volume 0 T at hi₁
  have hi₂ := intervalIntegrable_bilinear_of_sub_eq_integral hT.le
    (ContinuousLinearMap.lsmul ℝ ℝ) (IntegrableOn.mono_set hDeriv Ioo_subset_Ioc_self) hd hQ
  have hMul := integral_eq_sub_of_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hd
    (IntegrableOn.mono_set hDeriv Ioo_subset_Ioc_self) hQ hη'
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  change (∫ t in 0..T, d t * η t + Q t * deriv η t) = Q T * η T - Q 0 * η 0 at hMul
  have hi₂' : IntervalIntegrable (fun t => Q t * deriv η t) volume 0 T := by
    refine hi₂.congr_ae ?_
    exact ae_of_all _ fun _ => mul_comm _ _
  rw [intervalIntegral.integral_add hi₁ hi₂', intervalIntegral_eq_setIntegral_Ioo hT.le,
    intervalIntegral_eq_setIntegral_Ioo hT.le, hηT, mul_zero, zero_sub] at hMul
  have hQ₀ : Q 0 = q₀ := by simp [Q]
  rw [hQ₀] at hMul
  rw [integral_congr_ae (h.mono fun t ht => congrArg (· * deriv η t) ht), mul_comm (η 0)]
  linarith only [hMul]

/-- Test the macroscopic time and transport terms together. The weak source in the material
derivative is the sum of the conserved time source and the transport of the macroscopic velocity
profiles. The proof combines the time primitive of `ae_eq_weightedMacroComponent_primitive`, turned
into a weak equation by `tested_scalar_primitive`, with the transport identity
`weightedMacroEnergy_component_transport`. -/
theorem weightedMacroComponent_test
    {K : CollisionKernel 3} {s γ : ℝ} {hK : IsPowerLawNonCutoff K s γ} {hsoft : SoftPotential s γ}
    {hγ : max (-3) (-3 / 2 - 2 * s) < γ} {N M : ℕ} {hN : 3 ≤ N} {T : ℝ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    {u₀ : U N M p} {u : ℝ → W K N M p} (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hMom : SpatialMomentPrimitives hK hsoft hγ hN T (spatialEnergyRestriction hp u₀)
      (fun t => spatialDissipationRestriction hK hp (u t)))
    (a : Ix (derivativeOrders N M)) (ha : (∑ i, spatialPartIndex a.val i) < N)
    (φ : X) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηT : η T = 0) :
    let L := hK.smoothGraphLinear 0 0 0
    let P (v : U N M p) := (weightedMacroEnergy hK hp v).components a;
    -(∫ t in Ioo 0 T, ⟪P (u t).toEnergy, J K (L φ)⟫ * deriv η t) =
      η 0 * ⟪P u₀, J K (L φ)⟫ + ∫ t in Ioo 0 T,
        (⟪weightedMacroTimeSource (p a.val) a ha (spatialDissipationRestriction hK hp (u t)) +
          weightedMacroTransportField (p a.val) a ha (spatialEnergyRestriction hp (u t).toEnergy),
          J K (L φ)⟫ + ⟪P (u t).toEnergy, J K (L (phaseTransportCore φ))⟫) * η t := by
  intro L P
  let F := (weightedMacroTimeSource (p a.val) a ha).comp
    (spatialDissipationRestriction hK hp (M := M))
  let test := (innerSL ℝ).flip (J K (L φ))
  have hF := (test.comp F).comp_memLp' hu
  have h := hMom.ae_eq_weightedMacroComponent_primitive hp hT hu a ha
  have h' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), test (P (u t).toEnergy) =
      test (P u₀) + ∫ r in 0..t, test (F (u r)) := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hI : IntervalIntegrable (fun r => F (u r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).2
        (IntegrableOn.mono_set ((F.comp_memLp' hu).integrable one_le_two)
          (Ioc_subset_Ioo_right htI.2))
    change P (u t).toEnergy = P u₀ + ∫ r in 0..t, F (u r) at ht
    exact (congrArg test ht).trans (by rw [map_add, ← test.intervalIntegral_comp_comm hI])
  have he := tested_scalar_primitive hT (hF.integrable one_le_two) h' hη hηT
  rw [show (∫ t in Ioo 0 T,
      (⟪weightedMacroTimeSource (p a.val) a ha (spatialDissipationRestriction hK hp (u t)) +
        weightedMacroTransportField (p a.val) a ha (spatialEnergyRestriction hp (u t).toEnergy),
        J K (L φ)⟫ + ⟪P (u t).toEnergy, J K (L (phaseTransportCore φ))⟫) * η t) =
      ∫ t in Ioo 0 T, test (F (u t)) * η t from integral_congr_ae (ae_of_all _ fun t => by
        dsimp only
        have hT' := weightedMacroEnergy_component_transport hK hp (u t).toEnergy a ha φ
        change ⟪P (u t).toEnergy, J K (L (phaseTransportCore φ))⟫ = _ at hT'
        rw [inner_add_left, hT', add_neg_cancel_right]
        rfl)]
  exact he

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.MacroComponentTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Tests.ComponentEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.MicroscopicComponentEnergy
/-! # Hard-potential macroscopic projection in the component equation -/
open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace
noncomputable section
open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)
local notation "J" => plainFieldL2
/-- Two scalar weak time equations with the same test `η` subtract to a weak equation for the
difference. -/
private theorem tested_scalar_sub {T : ℝ} {φ₀ ψ₀ : ℝ} {q₁ q₂ f₁ f₂ : ℝ → ℝ}
    {η : ℝ → ℝ}
    (hq₁ : IntegrableOn (fun t => q₁ t * deriv η t) (Ioo 0 T))
    (hq₂ : IntegrableOn (fun t => q₂ t * deriv η t) (Ioo 0 T))
    (hf₁ : IntegrableOn (fun t => f₁ t * η t) (Ioo 0 T))
    (hf₂ : IntegrableOn (fun t => f₂ t * η t) (Ioo 0 T))
    (h₁ : -(∫ t in Ioo 0 T, q₁ t * deriv η t) =
      η 0 * φ₀ + ∫ t in Ioo 0 T, f₁ t * η t)
    (h₂ : -(∫ t in Ioo 0 T, q₂ t * deriv η t) =
      η 0 * ψ₀ + ∫ t in Ioo 0 T, f₂ t * η t) :
    -(∫ t in Ioo 0 T, (q₁ t - q₂ t) * deriv η t) =
      η 0 * (φ₀ - ψ₀) + ∫ t in Ioo 0 T, (f₁ t - f₂ t) * η t := by
  simp_rw [sub_mul]
  rw [integral_sub hq₁ hq₂, integral_sub hf₁ hf₂, mul_sub]
  linarith only [h₁, h₂]
/-- Subtract the macroscopic equation on compact tests from the component equation, and apply the
transport energy balance to the microscopic component. The result is the integrated form of (6.12)
for one microscopic component of spatial order below `N`. The weak equation of the microscopic
component is the difference, by `tested_scalar_sub`, of `hEq` and `weightedMacroComponent_test`. Its
source is `F - (material source)`, and `componentEnergy_eq` turns it into the energy identity. -/
theorem hardMicroscopicComponentEnergy_eq
    {K : CollisionKernel 3} {s γ : ℝ} {hK : IsPowerLawNonCutoff K s γ} {hhard : HardPotential s γ}
    {N M : ℕ} {hN : 3 ≤ N} {T : ℝ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) {u₀ : U N M p}
    {u : ℝ → W K N M p} (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hMom : HardSpatialMomentPrimitives hK hhard hN T (spatialEnergyRestriction hp u₀)
      (fun t => spatialDissipationRestriction hK hp (u t)))
    (a : Ix (derivativeOrders N M)) (ha : (∑ i, spatialPartIndex a.val i) < N)
    {F : ℝ → StrongDual ℝ (P K)} (hF : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (hEq : ∀ φ : X, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → (∀ t, T ≤ t → η t = 0) →
      let L := hK.smoothGraphLinear 0 0 0;
      -(∫ t in Ioo 0 T, ⟪(u t).toEnergy.components a, J K (L φ)⟫ * deriv η t) =
        η 0 * ⟪u₀.components a, J K (L φ)⟫ + ∫ t in Ioo 0 T,
          (F t (L φ) + ⟪(u t).toEnergy.components a, J K (L (phaseTransportCore φ))⟫) * η t) :
    let uₘ (t : ℝ) := (weightedMicroPart hK hp (u t)).plainComponent a
    let v₀ := u₀.components a - (weightedMacroEnergy hK hp u₀).components a
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖J K (uₘ t)‖ ^ 2 =
      ‖v₀‖ ^ 2 + 2 * ∫ r in 0..t,
        F r (uₘ r) - ⟪weightedMacroMaterialSource hK hp a ha (u r), J K (uₘ r)⟫ := by
  intro uₘ v₀
  let component : W K N M p →L[ℝ] P K := PhaseDissipationSpace.plainComponentCLM a
  let G := plainCollisionTriple hK
  let Q := weightedMacroMaterialSource hK hp a ha
  let Fₘ (t : ℝ) := F t - G.j (Q (u t))
  have huₘ : MemLp uₘ 2 (volume.restrict (Ioo 0 T)) :=
    (component.comp (weightedMicroPart hK hp)).comp_memLp' hu
  have hFₘ : MemLp Fₘ 2 (volume.restrict (Ioo 0 T)) := hF.sub ((G.j.comp Q).comp_memLp' hu)
  have hmicro (t : ℝ) : J K (uₘ t) =
      (u t).toEnergy.components a - (weightedMacroEnergy hK hp (u t).toEnergy).components a := by
    change (phaseComponentCLM a) (weightedMicroPart hK hp (u t)).toEnergy = _
    rw [weightedMacroEnergy_toEnergy]
    change (phaseComponentCLM a)
      (PhaseDissipationSpace.toEnergy (u t - weightedMacroPart hK hp (u t))) = _
    rw [map_sub, map_sub]
    rfl
  have h := hardComponentEnergy_eq hK hT v₀ huₘ hFₘ
  refine h (fun φ η hη hEnd => ?_)
  dsimp only
  let L := hK.smoothGraphLinear 0 0 0
  let ψ := L φ
  let ψT := L (phaseTransportCore φ)
  let Z := (phaseComponentCLM a).comp
    (PhaseDissipationSpace.toEnergy : W K N M p →L[ℝ] U N M p)
  let ZP := (phaseComponentCLM a).comp
    ((weightedMacroEnergy hK hp).comp
      (PhaseDissipationSpace.toEnergy : W K N M p →L[ℝ] U N M p))
  have hPair (R : W K N M p →L[ℝ] PhaseL2 3 3) (v : P K) :
      MemLp (fun t => ⟪R (u t), J K v⟫) 2 (volume.restrict (Ioo 0 T)) :=
    (((innerSL ℝ).flip (J K v)).comp R).comp_memLp' hu
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hηd := (contDiff_one_iff_deriv.1 hη₁).2
  have hI (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (g : ℝ → ℝ)
      (hg : Continuous g) : IntegrableOn (fun t => f t * g t) (Ioo 0 T) :=
    IntegrableOn.mul_continuousOn_of_subset (hf.integrable one_le_two) hg.continuousOn
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have he₁ := hEq φ η hη hEnd
  have he₂ := weightedMacroComponent_test hp hT hu hMom a ha φ hη₁ (hEnd T le_rfl)
  have he := tested_scalar_sub (hI _ (hPair Z ψ) _ hηd) (hI _ (hPair ZP ψ) _ hηd)
    (hI _ (((ContinuousLinearMap.apply ℝ ℝ ψ).comp_memLp' hF).add
      (hPair Z ψT)) _ hη.continuous)
    (hI _ ((hPair Q ψ).add (hPair ZP ψT)) _ hη.continuous) he₁ he₂
  simp_rw [hmicro, inner_sub_left]
  change _ = η 0 * _ + ∫ t in Ioo 0 T,
    ((F t ψ - ⟪Q (u t), J K ψ⟫) + (⟪Z (u t), J K ψT⟫ - ⟪ZP (u t), J K ψT⟫)) * η t
  refine he.trans ?_
  dsimp only [v₀]
  rw [inner_sub_left]
  apply congrArg (η 0 * (⟪u₀.components a, J K ψ⟫ -
    ⟪(weightedMacroEnergy hK hp u₀).components a, J K ψ⟫) + ·)
  exact integral_congr_ae (ae_of_all _ fun t => by
    change (F t ψ + ⟪Z (u t), J K ψT⟫ - (⟪Q (u t), J K ψ⟫ + ⟪ZP (u t), J K ψT⟫)) * η t = _
    ring)
end KineticTheory.Boltzmann.AMUXY.AA

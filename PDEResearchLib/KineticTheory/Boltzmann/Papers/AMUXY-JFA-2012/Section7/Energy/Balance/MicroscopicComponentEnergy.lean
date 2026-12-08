import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.ComponentEnergy

/-! # Integrated energy identity for the weighted microscopic components

The paper applies `W̃^{ℓ-|β|} ∂^α_β (I - P)` to (6.1) and pairs with `W̃^{ℓ-|β|} ∂^α_β g₂` to get
(6.12) (p. 1001). In the formalization the microscopic component is obtained by subtracting the
macroscopic equation from the equation for the full component `W̃^{ℓ-|β|} ∂^α_β g`. The macroscopic
part `P g` evolves by the moment equations of Section 6.1. Its time derivative and transport form a
"material" source, which is bounded in `L²` as long as the spatial order `|α|` is below `N`.

## Main definitions and results

* `weightedMacroMaterialSource`: the material derivative `(∂ₜ + v·∇ₓ)` of the macroscopic component
  `a`, as a bounded map into `L²(ℝ⁶)`, for `|α| < N`.
* `microscopicComponentEnergy_eq`: the integrated energy identity
  `‖(g₂)_a(t)‖² = ‖(g₂)_a(0)‖² + 2 ∫₀ᵗ (F - ⟨material source, (g₂)_a⟩)`.

## Implementation notes

The paper applies `(I - P)` to the equation (p. 1001). Here the macroscopic equation, given by the
moment primitives of Section 6.1, is subtracted from the tested equation of the full component. This
produces the material source, whose pairing with the microscopic component is estimated in
`Energy/Projection/MacroComponentSourceBound.lean` (the term `K₃`).
-/

open Filter MeasureTheory PDEResLib Set TimeDependent
open scoped ContDiff RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "P" => PlainCollisionGraph
local notation "X" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "W" => fun K N M p => PhaseDissipationSpace K (derivativeOrders N M) (wt ∘ p)
local notation "J" => plainFieldL2

/-- The material derivative of a macroscopic component is a bounded source into the phase pivot
whenever its spatial order is below `N`. It uses the macroscopic time primitives of Section 6.1. -/
def weightedMacroMaterialSource
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (a : Ix (derivativeOrders N M)) (ha : (∑ i, spatialPartIndex a.val i) < N) :
    W K N M p →L[ℝ] PhaseL2 3 3 :=
  (weightedMacroTimeSource (p a.val) a ha).comp (spatialDissipationRestriction hK hp) +
    (weightedMacroTransportField (p a.val) a ha).comp
      ((spatialEnergyRestriction hp).comp PhaseDissipationSpace.toEnergy)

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
theorem microscopicComponentEnergy_eq
    {K : CollisionKernel 3} {s γ : ℝ} {hK : IsPowerLawNonCutoff K s γ} {hsoft : SoftPotential s γ}
    {hγ : max (-3) (-3 / 2 - 2 * s) < γ} {N M : ℕ} {hN : 3 ≤ N} {T : ℝ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) {u₀ : U N M p}
    {u : ℝ → W K N M p} (hT : 0 < T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hMom : SpatialMomentPrimitives hK hsoft hγ hN T (spatialEnergyRestriction hp u₀)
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
  have h := componentEnergy_eq hK hsoft hT v₀ huₘ hFₘ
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

end KineticTheory.Boltzmann.AMUXY.JFA

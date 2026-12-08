import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.WeightedMacroProjection
import PDEResearchLib.Toolkit.PDE.WeakSolutions.Transfer

/-! # Tensor representation of weighted macroscopic components

A weighted macroscopic component `⟨v⟩^{p(a)} ∂^α_β (P g)` is a finite sum
`∑ᵢ (∂^α cᵢ)(x) · ⟨v⟩^{p(a)} ∂^β ψᵢ(v)` of spatial coefficients times fixed Gaussian velocity
profiles. Here `cᵢ` are the coordinates of `P g` in the orthonormal basis `ψᵢ` of `𝒩`. So each
component is a bounded function of the unweighted spatial energy alone.

## Main definitions and results

* `phaseTensorL2`: `q ↦ q ⊗ ψ` from `L²(ℝ³ₓ)` to `L²(ℝ⁶)` for a fixed profile `ψ`.
* `weightedMacroEnergy_component_eq_sum`: the tensor expansion of a component.
* `spatialMacroComponentLift`: the component as a bounded map of the spatial energy.

## Implementation notes

The coefficients `macroProfileCoefficient` are the `L²(ℝ³ₓ)` classes of the spatial derivatives of
the macroscopic coefficients of the spatial restriction. So everything in this file depends only on
the unweighted spatial energy, as in the paper, where `P` and its derivatives are controlled by
`‖A‖_{H^N}`.
-/

open Filter MeasureTheory MeasureTheory.Measure PDEResLib TimeDependent
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "H" => PhaseL2 3 3
local notation "S" => 𝓢(V, ℝ)
local notation "I" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)

/-! ### Tensors with a fixed velocity profile -/

/-- The Hilbert-space tensor `q ↦ q(x) ψ(v)` with one fixed velocity profile `ψ`. -/
def phaseTensorL2 (ψ : S) : Z →L[ℝ] H :=
  tensorL2 volume (ψ.toLp 2 volume)

/-- `phaseTensorL2 ψ q` is a.e. `z ↦ q(x) ψ(v)`. -/
theorem phaseTensorL2_apply_ae (ψ : S) (q : Z) :
    (phaseTensorL2 ψ q : Phase → ℝ) =ᵐ[volume] fun z => q z.1 * ψ z.2 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (ψ.toLp 2 (volume : Measure V))
  let f := L.compLp q
  change ⇑(lpUncurry2 (volume : Measure V) (volume : Measure V) f) =ᵐ[volume.prod volume] _
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    (((Lp.stronglyMeasurable q).measurable.comp measurable_fst).mul
      (ψ.continuous.measurable.comp measurable_snd)))).2
  have h₁ := lpUncurry_apply_ae ℝ ENNReal.ofNat_ne_top f
  filter_upwards [h₁, ContinuousLinearMap.coeFn_compLp L q] with x hx hq
  have hy : (f x : V → ℝ) =ᵐ[volume] fun y => q x * ψ y := by
    change f x = L (q x) at hq
    rw [hq, ContinuousLinearMap.toSpanSingleton_apply]
    exact (Lp.coeFn_smul (q x) _).trans
      (EventuallyEq.rfl.mul (ψ.coeFn_toLp 2 volume))
  exact hx.trans hy

/-- `⟨q ⊗ ψ, u⟩ = ∫ q(x) ψ(v) u(x, v)`. -/
theorem inner_phaseTensorL2 (ψ : S) (q : Z) (u : H) :
    ⟪phaseTensorL2 ψ q, u⟫ = ∫ z : Phase, q z.1 * ψ z.2 * u z := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact (phaseTensorL2_apply_ae ψ q).mono fun z hz => by
    change ⟪phaseTensorL2 ψ q z, u z⟫ = q z.1 * ψ z.2 * u z
    rw [Real.inner_apply, hz, mul_comm]

/-! ### Tensor form of the macroscopic components -/

/-- The component `a` of `P u` is a.e. `⟨v⟩^{p(a)}` times the corresponding derivative of the
macroscopic profile of the spatial restriction. -/
theorem weightedMacroEnergy_component_ae
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : U N M p)
    (a : I (derivativeOrders N M)) :
    ((weightedMacroEnergy hK hp u).components a : Phase → ℝ) =ᵐ[volume]
      fun z => bracket z.2 ^ p a.val * macroProfileDerivative (M := M)
        (spatialEnergyRestriction hp u) a.val z := by
  let R := spatialEnergyRestriction hp (M := M)
  obtain ⟨v, hv, hv'⟩ := hK.exists_weightedMacroProfile p (R u)
  have he : weightedMacroEnergy hK hp u = v.toEnergy := by
    apply PhaseSobolevSpace.ext_ae
    have hRep := weightedMacroEnergy_representative hK hp u
    exact hRep.trans hv.symm
  rw [he]
  exact hv' a

/-- The macroscopic part of a weighted component is a sum of fixed velocity tensors with the spatial
projection coefficients. The component is `⟨v⟩^{p(a)} ∂^α_β (∑ᵢ cᵢ ψᵢ)`. The spatial derivative
falls on the coefficients and the velocity derivative on the profiles, which gives the tensor sum
(`weightedMacroEnergy_component_ae`). -/
theorem weightedMacroEnergy_component_eq_sum
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : U N M p)
    (a : I (derivativeOrders N M)) :
    (weightedMacroEnergy hK hp u).components a = ∑ i : HydroIdx 3,
      phaseTensorL2 (weightedMacroVelocityProfile (p a.val) a.val i)
        (macroProfileCoefficient (spatialEnergyRestriction hp u) a i) := by
  apply Lp.ext
  have h₀ := weightedMacroEnergy_component_ae hK hp u a
  rw [macroProfileDerivative_eq_sum] at h₀
  let v (i : HydroIdx 3) := phaseTensorL2 (weightedMacroVelocityProfile (p a.val) a.val i)
    (macroProfileCoefficient (spatialEnergyRestriction hp u) a i)
  have h₁ (i : HydroIdx 3) := phaseTensorL2_apply_ae
    (weightedMacroVelocityProfile (p a.val) a.val i)
    (macroProfileCoefficient (spatialEnergyRestriction hp u) a i)
  filter_upwards [h₀, ae_all_iff.2 h₁, Lp.coeFn_finsetSum Finset.univ v] with z hz hz' hz''
  change _ = (∑ i, v i : H) z
  rw [hz, hz'', Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz' i, weightedMacroVelocityProfile_apply]
  ring

/-- A single weighted macroscopic component is a bounded map of the unweighted spatial energy alone.
-/
def spatialMacroComponentLift {N M : ℕ} (p : ℝ) (a : I (derivativeOrders N M)) :
    U N 0 (fun _ => 0) →L[ℝ] H :=
  ∑ i : HydroIdx 3, (phaseTensorL2 (weightedMacroVelocityProfile p a.val i)).comp
    (spatialEnergyMomentCLM (macroBasisSchwartz i) ⟨momentSpatialIndex (spatialPartIndex a.val),
      momentSpatialIndex_mem (spatialPart_order_le a.property)⟩)

/-- The component `a` of `P u` is `spatialMacroComponentLift` applied to the spatial restriction of
`u`. -/
theorem weightedMacroEnergy_component_eq_lift
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : U N M p)
    (a : I (derivativeOrders N M)) :
    (weightedMacroEnergy hK hp u).components a =
      spatialMacroComponentLift (p a.val) a (spatialEnergyRestriction hp u) := by
  rw [weightedMacroEnergy_component_eq_sum hK hp u a]
  unfold spatialMacroComponentLift
  rw [_root_.sum_apply]
  rfl

end KineticTheory.Boltzmann.AMUXY.JFA

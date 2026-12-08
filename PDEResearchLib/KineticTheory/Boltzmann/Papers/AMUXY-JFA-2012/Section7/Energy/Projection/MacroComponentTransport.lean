import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroTensor
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.ComponentPairings
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Time.TestIdentity

/-! # Free transport of the weighted macroscopic components

This file computes the transport part of the material derivative of `P g`. For a component
`cᵢ(x) ψᵢ(v)` of `P g`, the term `v·∇ₓ` puts one more spatial derivative on the coefficient and
multiplies the profile by `vⱼ`. Tested on compact functions, this moves the derivative from the test
onto the coefficient. This needs `|α| < N`, so that `∂ₓⱼ ∂^α cᵢ` is still a stored spatial
coordinate. That is why the top pure spatial order keeps the full solution.

## Main definitions and results

* `macroTransportIndex`: the stored spatial index `α + eⱼ`.
* `weightedMacroTransportField`: `∑ⱼ ∂ₓⱼ ∂^α cᵢ ⊗ vⱼ ⟨v⟩^p ∂^β ψᵢ`.
* `weightedMacroEnergy_component_transport`: the tested transport identity.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "H" => PhaseL2 3 3
local notation "Z" => Lp ℝ 2 (volume : Measure V)
local notation "S" => 𝓢(V, ℝ)
local notation "X" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "wt" => ContinuousWeight.bracketRpow V
local notation "U" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)
local notation "U₀" => fun N => U N 0 (fun _ => 0)

/-! ### The transport field of a macroscopic component -/

/-- The stored spatial coordinate `α + eᵢ` used after one more spatial derivative. -/
def macroTransportIndex {N M : ℕ} (a : Ix (derivativeOrders N M))
    (ha : (∑ j, spatialPartIndex a.val j) < N) (i : Fin 3) : Ix (derivativeOrders N 0) :=
  ⟨momentSpatialIndex (spatialPartIndex a.val + Pi.single i 1),
    momentSpatialIndex_mem (by
      change MultiIndex.order (spatialPartIndex a.val + Pi.single i 1) ≤ N
      rw [MultiIndex.order_add_single]
      exact ha)⟩

/-- Differentiate the spatial coefficient in `xⱼ` and multiply its velocity profile by the transport
coordinate `vⱼ`, summed over `j`. -/
def weightedMacroTransportField {N M : ℕ} (p : ℝ) (a : Ix (derivativeOrders N M))
    (ha : (∑ j, spatialPartIndex a.val j) < N) : U₀ N →L[ℝ] H :=
  ∑ m : HydroIdx 3, ∑ i : Fin 3,
    (phaseTensorL2 (velocityCoordinateTest i (weightedMacroVelocityProfile p a.val m))).comp
      (spatialEnergyMomentCLM (macroBasisSchwartz m) (macroTransportIndex a ha i))

/-! ### Integration by parts on tensor terms -/

/-- Integration by parts in `xᵢ` for one tensor term: the derivative of the test moves onto the
weakly differentiable coefficient. -/
private theorem phaseTensor_transportPart {q q' : Z} (i : Fin 3)
    (hq : HasWeakLineDeriv volume ⊤ q (EuclideanSpace.single i 1) q')
    (ψ : S) (φ : X) :
    (∫ z : Phase, q z.1 * ψ z.2 * (z.2 i *
        smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z)) =
      -(∫ z : Phase, q' z.1 * velocityCoordinateTest i ψ z.2 * φ.val z) := by
  let ζ := velocityCoordinateTest i ψ
  have he := hq.velocityTensor (Lp.memLp q) (Lp.memLp q') (ζ.memLp 2 volume)
  have h := he.integral_fderiv_smul_eq_neg_of_hasCompactSupport φ.property.1 φ.property.2
  have hd (z : Phase) := fderiv_smoothPhaseDerivatives φ.property.1 0 (.inl i) z
  have hd' (z : Phase) :
      fderiv ℝ φ.val z (EuclideanSpace.single i 1, 0) =
        smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z := by
    simpa only [smoothPhaseDerivatives_zero, zero_add, phaseDirection, Sum.elim_inl] using hd z
  change (∫ z : Phase, fderiv ℝ φ.val z (EuclideanSpace.single i 1, 0) *
    (q z.1 * ζ z.2)) = -(∫ z : Phase, φ.val z * (q' z.1 * ζ z.2)) at h
  simp_rw [hd', ζ, velocityCoordinateTest_apply] at h ⊢
  calc
    _ = ∫ z : Phase, smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z *
        (q z.1 * (z.2 i * ψ z.2)) := integral_congr_ae (ae_of_all _ fun z => by ring)
    _ = _ := h.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => by ring)))

/-- The transport pairing of one tensor term of a macroscopic component with a compact test. -/
private theorem inner_macroTransport_term {N M : ℕ} (u : U₀ N) (p : ℝ)
    (a : Ix (derivativeOrders N M)) (ha : (∑ j, spatialPartIndex a.val j) < N)
    (m : HydroIdx 3) (φ : X) :
    ⟪phaseTensorL2 (weightedMacroVelocityProfile p a.val m) (macroProfileCoefficient u a m),
      (compactCoreSchwartz (phaseTransportCore φ)).toLp 2 volume⟫ =
      -∑ i : Fin 3, ⟪phaseTensorL2
        (velocityCoordinateTest i (weightedMacroVelocityProfile p a.val m))
        (spatialEnergyMomentCLM (macroBasisSchwartz m) (macroTransportIndex a ha i) u),
        (compactCoreSchwartz φ).toLp 2 volume⟫ := by
  let ψ := weightedMacroVelocityProfile p a.val m
  let q := macroProfileCoefficient u a m
  let q' (i : Fin 3) :=
    spatialEnergyMomentCLM (macroBasisSchwartz m) (macroTransportIndex a ha i) u
  have hq (i : Fin 3) :
      HasWeakLineDeriv volume ⊤ q (EuclideanSpace.single i 1) (q' i) :=
    hasWeakLineDeriv_spatialEnergyMomentCLM u (macroBasisSchwartz m) ha.le i
      (by
        change MultiIndex.order (spatialPartIndex a.val + Pi.single i 1) ≤ N
        rw [MultiIndex.order_add_single]
        exact ha)
  have hI (i : Fin 3) : Integrable (fun z : Phase => q z.1 * ψ z.2 * (z.2 i *
      smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z)) volume := by
    have hqψ := (Lp.memLp q).mul_prod (by norm_num) ((velocityCoordinateTest i ψ).memLp 2 volume)
    have hD : MemLp (smoothPhaseDerivatives φ (Pi.single (.inl i) 1)) 2 volume :=
      (contDiff_smoothPhaseDerivatives φ.property.1 _).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_smoothPhaseDerivatives φ.property.2 _)
    have hi := hqψ.integrable_mul hD
    refine hi.congr (ae_of_all _ fun z => ?_)
    change q z.1 * velocityCoordinateTest i ψ z.2 *
      smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z = _
    rw [velocityCoordinateTest_apply]
    ring
  rw [inner_phaseTensorL2]
  calc
    _ = ∫ z : Phase, ∑ i : Fin 3, q z.1 * ψ z.2 * (z.2 i *
        smoothPhaseDerivatives φ (Pi.single (.inl i) 1) z) := by
      apply integral_congr_ae
      filter_upwards [(compactCoreSchwartz (phaseTransportCore φ)).coeFn_toLp 2 volume]
        with z hz
      rw [hz]
      change q z.1 * ψ z.2 * (phaseTransportCore φ).val z = _
      rw [phaseTransportCore_apply, Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ => hI i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => (phaseTensor_transportPart i (hq i) ψ φ).trans ?_
      rw [inner_phaseTensorL2]
      apply congrArg Neg.neg
      exact integral_congr_ae ((compactCoreSchwartz φ).coeFn_toLp 2 volume |>.symm |>.mono
        fun z hz => by
          change φ.val z = (compactCoreSchwartz φ).toLp 2 volume z at hz
          change q' i z.1 * velocityCoordinateTest i ψ z.2 * φ.val z =
            q' i z.1 * velocityCoordinateTest i ψ z.2 * (compactCoreSchwartz φ).toLp 2 volume z
          rw [hz])

/-- The transport term of a macroscopic component on compact tests, with the derivative placed on
its spatial coefficients. For each tensor term, `inner_macroTransport_term` moves the spatial
derivative from the test to the coefficient by `phaseTensor_transportPart`. The velocity factor `vⱼ`
goes into the profile. -/
theorem weightedMacroEnergy_component_transport
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {N M : ℕ} {p : A → ℝ}
    (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a) (u : U N M p)
    (a : Ix (derivativeOrders N M)) (ha : (∑ j, spatialPartIndex a.val j) < N) (φ : X) :
    ⟪(weightedMacroEnergy hK hp u).components a,
      plainFieldL2 K (hK.smoothGraphLinear 0 0 0 (phaseTransportCore φ))⟫ =
      -⟪weightedMacroTransportField (p a.val) a ha (spatialEnergyRestriction hp u),
        plainFieldL2 K (hK.smoothGraphLinear 0 0 0 φ)⟫ := by
  rw [weightedMacroEnergy_component_eq_sum hK hp u a,
    plainFieldL2_smoothGraphLinear_zero, plainFieldL2_smoothGraphLinear_zero]
  simp only [weightedMacroTransportField, sum_apply, ContinuousLinearMap.comp_apply,
    sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simpa only [← Finset.sum_neg_distrib] using
    inner_macroTransport_term (spatialEnergyRestriction hp u) (p a.val) a ha m φ

end KineticTheory.Boltzmann.AMUXY.JFA

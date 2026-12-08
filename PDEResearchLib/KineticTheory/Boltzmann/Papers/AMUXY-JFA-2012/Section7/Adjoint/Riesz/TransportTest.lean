import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Riesz.WeightedRieszLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Physical.SpatialTransportLift
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.WeakTests.Adjoint.CoreAdjoint

/-! # The free transport pairing of the weighted physical test

The frozen solver of Section 5 tests the transport term through a skew form `σ` determined by
`-σ(v, u) = ⟨v·∇ₓ u, v⟩` on the regularized test space. This file computes `σ` on the weighted Riesz
lift `v` of a compact test `φ`: it is the physical transport pairing `∫ u (v·∇ₓφ)`. The transport
`v·∇ₓ` acts only in position, so it commutes with the velocity weights and with the lift. The sign
comes from `∫ (v·∇ₓf) h = -∫ f (v·∇ₓh)`.

## Main results

* `phaseTransportCore`: `v·∇ₓ` on the compact test core.
* `weightedRieszLift_transport_eq`: `σ(v, u) = ∫ u (v·∇ₓφ)` for every `u` in the full weighted
  energy.

## Implementation notes

The skew form `σ` of the frozen solver is only characterized through the hypothesis `hσ` on the
regularized test space. The identity is first checked on the energy images of compact tests and then
extended by continuity in `u`.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff LineDeriv SchwartzMap RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "S" => smoothCollisionCore
local notation "X" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "V" => RegularizedTestSpace
local notation "e" => fun i : Fin 3 => (phaseDirection (Sum.inl i) : Phase)

/-- The term `vᵢ ∂_{xᵢ} φ` of free transport, as an element of the compact test core. -/
private def coreTransportTerm (φ : S) (i : Fin 3) : S := by
  let a : A := Pi.single (Sum.inl i) 1
  let d : Phase → ℝ := smoothPhaseDerivatives (φ : Phase → ℝ) a
  let c : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hd : ContDiff ℝ ∞ d := contDiff_smoothPhaseDerivatives φ.property.1 a
  have hc : HasCompactSupport d := hasCompactSupport_smoothPhaseDerivatives φ.property.2 a
  exact ⟨(c : Phase → ℝ) * d, c.contDiff.mul hd, hc.mul_left⟩

/-- The free transport differential `v·∇ₓφ` preserves the compact physical test core. -/
def phaseTransportCore (φ : S) : S := ∑ i : Fin 3, coreTransportTerm φ i

/-- On Schwartz representatives, `phaseTransportCore` is `schwartzPhaseTransport`. -/
@[simp] theorem compactCoreSchwartz_phaseTransportCore (φ : S) :
    compactCoreSchwartz (phaseTransportCore φ) = schwartzPhaseTransport (compactCoreSchwartz φ) :=
      by
  ext z
  change (phaseTransportCore φ : Phase → ℝ) z = _
  simp only [phaseTransportCore, Submodule.coe_sum, Finset.sum_apply, schwartzPhaseTransport_apply]
  rfl

/-- Free transport is skew-adjoint on compact tests: `∫ (v·∇ₓf) h = -∫ f (v·∇ₓh)`. -/
private theorem integral_coreTransport_mul (f h : S) :
    (∫ z, (phaseTransportCore f : Phase → ℝ) z * (h : Phase → ℝ) z) =
      -(∫ z, (f : Phase → ℝ) z * (phaseTransportCore h : Phase → ℝ) z) := by
  let F := compactCoreSchwartz f
  let G := compactCoreSchwartz h
  have he : ∀ i : Fin 3, (∂_{e i} (schwartzVelocityCoordinate i G) : 𝓢(Phase, ℝ)) =
      schwartzVelocityCoordinate i (∂_{e i} G) := by
    intro i
    ext z
    let L : Phase →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    have he : (schwartzVelocityCoordinate i G : Phase → ℝ) = L * (G : Phase → ℝ) :=
      funext (schwartzVelocityCoordinate_apply i G)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he, fderiv_mul L.differentiableAt
      G.differentiable.differentiableAt, schwartzVelocityCoordinate_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, L.fderiv]
    simp [L, phaseDirection, ContinuousLinearMap.comp_apply]
  have hS (f g : 𝓢(Phase, ℝ)) :
      (∫ z, schwartzPhaseTransport f z * g z) = ∑ i : Fin 3,
        ∫ z, (∂_{e i} f : 𝓢(Phase, ℝ)) z * schwartzVelocityCoordinate i g z := by
    rw [← integral_finsetSum Finset.univ fun i _ =>
      (memLp_one_iff_integrable.mp
        ((schwartzVelocityCoordinate i g).memLp 2 volume |>.mul'
          ((∂_{e i} f : 𝓢(Phase, ℝ)).memLp 2 volume)))]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [schwartzPhaseTransport_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := fderiv_smoothPhaseDerivatives (f.smooth ⊤) 0 (Sum.inl i) z
      rw [smoothPhaseDerivatives_zero, zero_add] at h
      rw [schwartzVelocityCoordinate_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, h]
      ring
  change (∫ z, compactCoreSchwartz (phaseTransportCore f) z * G z) =
    -(∫ z, F z * compactCoreSchwartz (phaseTransportCore h) z)
  simp only [compactCoreSchwartz_phaseTransportCore]
  have hComm : (∫ z, F z * schwartzPhaseTransport G z) =
      ∫ z, schwartzPhaseTransport G z * F z := by simp only [mul_comm]
  rw [hS, hComm, hS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) F (schwartzVelocityCoordinate i G) (e i)
  rw [he i] at h
  simp only [schwartzVelocityCoordinate_apply] at h ⊢
  have he' : (∫ z, F z * (z.2 i * (∂_{e i} G : 𝓢(Phase, ℝ)) z)) =
      ∫ z, (∂_{e i} G : 𝓢(Phase, ℝ)) z * (z.2 i * F z) :=
    integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [he'] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm

/-- The transport test supplied by the frozen solver agrees with the physical transport differential
on compact tests lifted by the weighted Riesz map. The agreement holds on the full weighted energy.
On the core, `σ(v, u)` equals `-⟨v·∇ₓ u, v⟩_H`. The lift identity turns this into `-∫ (v·∇ₓ u) φ`,
and the skew-adjointness `integral_coreTransport_mul` gives `∫ u (v·∇ₓφ)`. Both sides are continuous
in `u`, so the identity extends from the dense core. -/
theorem weightedRieszLift_transport_eq {N M : ℕ} {p : A → ℝ} (hp : Antitone p)
    (ht : IsTransportWeight p)
    (σ : V N M p →L[ℝ] X N M p →L[ℝ] ℝ)
    (hσ : ∀ v u, -σ v (regularizedToEnergy N M p u) =
      ⟪regularizedTransport ht u, regularizedToEnergy N M p v⟫)
    (φ : S) (v : V N M p)
    (hφ : ∀ u, ⟪regularizedToEnergy N M p v, u⟫ = phasePhysicalTestDual φ u)
    (u : X N M p) :
    σ v u = phasePhysicalTestDual (phaseTransportCore φ) u := by
  refine (denseRange_smoothEnergyLinear (derivativeOrders N M) hp).induction_on u
    (isClosed_eq (σ v).continuous (phasePhysicalTestDual (phaseTransportCore φ)).continuous) ?_
  intro f
  let F := compactCoreSchwartz f
  let u' : V N M p := schwartzPhaseEnergy (derivativeOrders (N + 1) (M + 1)) (fun a => p a + 1) F
  have hU : regularizedToEnergy N M p u' = smoothEnergyLinear (derivativeOrders N M) p f := by
    rw [regularizedToEnergy_schwartzPhaseEnergy]
    apply PhaseSobolevSpace.ext_ae
    exact (schwartzPhaseEnergy_representative _ _ F).trans (smoothEnergyLinear_spec _ _ _).1.symm
  have hT : regularizedTransport ht u' =
      smoothEnergyLinear (derivativeOrders N M) p (phaseTransportCore f) := by
    rw [regularizedTransport_schwartzPhaseEnergy]
    apply PhaseSobolevSpace.ext_ae
    rw [← show compactCoreSchwartz (phaseTransportCore f) = schwartzPhaseTransport F from
      compactCoreSchwartz_phaseTransportCore f]
    exact (schwartzPhaseEnergy_representative _ _ (compactCoreSchwartz (phaseTransportCore
      f))).trans
      (smoothEnergyLinear_spec _ _ (phaseTransportCore f)).1.symm
  have h : -σ v (smoothEnergyLinear (derivativeOrders N M) p f) =
      phasePhysicalTestDual φ (smoothEnergyLinear (derivativeOrders N M) p (phaseTransportCore f))
        := by
    rw [← hU, hσ, real_inner_comm, hφ, hT]
  rw [phasePhysicalTestDual_apply] at h ⊢
  have h₁ : (∫ z, (φ : Phase → ℝ) z *
      (smoothEnergyLinear (derivativeOrders N M) p (phaseTransportCore f)).representative z) =
      ∫ z, (phaseTransportCore f : Phase → ℝ) z * (φ : Phase → ℝ) z := by
    apply integral_congr_ae
    exact ((smoothEnergyLinear_spec _ _ _).1).mono fun z hz => by dsimp only; rw [hz, mul_comm]
  have h₂ : (∫ z, (phaseTransportCore φ : Phase → ℝ) z *
      (smoothEnergyLinear (derivativeOrders N M) p f).representative z) =
      ∫ z, (f : Phase → ℝ) z * (phaseTransportCore φ : Phase → ℝ) z := by
    apply integral_congr_ae
    exact ((smoothEnergyLinear_spec _ _ _).1).mono fun z hz => by dsimp only; rw [hz, mul_comm]
  rw [h₁, integral_coreTransport_mul] at h
  rw [h₂]
  exact neg_injective h

end KineticTheory.Boltzmann.AMUXY.JFA

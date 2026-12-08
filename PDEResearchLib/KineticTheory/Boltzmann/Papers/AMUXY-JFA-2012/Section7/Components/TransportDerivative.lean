import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.PhysicalDerivativeForms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.TransportCommutator

/-! # Free transport differentiated against compact physical tests

Formulas on the compact test core for commuting `v·∇ₓ` with derivatives and velocity weights. They
are the test-side form of the commutator `[v·∇ₓ, W̃^{ℓ-|β|} ∂^α_β]` in (6.12).

## Main results

* `phaseTransportCore_apply`: `(v·∇ₓ φ)(z) = ∑ᵢ vᵢ ∂_{xᵢ} φ(z)`.
* `smoothPhaseDerivatives_phaseTransportCore`:
  `∂^a(v·∇ₓφ) = ∑ᵢ (vᵢ ∂^{a+e_{xᵢ}} φ + βᵢ ∂^{a-e_{vᵢ}+e_{xᵢ}} φ)`.
* `phaseTransportCore_weight`: transport commutes with a velocity weight `⟨v⟩^p`.
* `weightedDerivativePhysicalCore_transport`: the same commutator formula for the weighted test
  `∂^a(⟨v⟩^p φ)`.

## Implementation notes

The weight `⟨v⟩^p` and the transport coefficient `vᵢ` depend only on `v`. So transport commutes with
the weight, and only the velocity derivatives in `∂^a` produce commutator terms.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "eₓ" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
local notation "eᵥ" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
local notation "D" => smoothPhaseDerivatives

/-! ### Transport and derivatives -/

/-- Pointwise formula for free transport on the test core: `(v·∇ₓφ)(x, v) = ∑ᵢ vᵢ ∂_{xᵢ} φ(x, v)`.
-/
theorem phaseTransportCore_apply (φ : X) (z : Phase) :
    (phaseTransportCore φ : Phase → ℝ) z = ∑ i : Fin 3, z.2 i * D φ (eₓ i) z := by
  have he := congrFun (congrArg DFunLike.coe (compactCoreSchwartz_phaseTransportCore φ)) z
  exact he.trans (schwartzPhaseTransport_apply (compactCoreSchwartz φ) z)

/-- Commuting a velocity derivative with transport exchanges it for one spatial derivative:
`∂^a(v·∇ₓφ) = ∑ᵢ (vᵢ ∂^{a+e_{xᵢ}} φ + βᵢ ∂^{a-e_{vᵢ}+e_{xᵢ}} φ)`. This formula is on the compact
test core. -/
theorem smoothPhaseDerivatives_phaseTransportCore {n m : ℕ} (φ : X)
    (a : Ix (derivativeOrders n m)) (z : Phase) :
    D (phaseTransportCore φ) a.val z =
      ∑ i : Fin 3, (z.2 i * D φ (a.val + eₓ i) z +
        (a.val (.inr i) : ℝ) * D φ (a.val - eᵥ i + eₓ i) z) := by
  have h₁ := smoothPhaseDerivatives_hasWeakDerivatives (I := derivativeOrders n m)
    (phaseTransportCore φ).property.1
  have h₂ := hasPhaseWeakDerivatives_transport
    (smoothPhaseDerivatives_hasWeakDerivatives (I := derivativeOrders (n + 1) m) φ.property.1)
  have h₀ : D (phaseTransportCore φ) 0 = transportDerivatives (D φ) 0 := by
    funext z
    rw [smoothPhaseDerivatives_zero, transportDerivatives_zero]
    exact phaseTransportCore_apply φ z
  have he := h₁.ae_eq h₂ (EventuallyEq.of_eq h₀) a.val a.property
  have hc : Continuous (transportDerivatives (D φ) a.val) := by
    apply continuous_finsetSum _ fun i _ => ?_
    exact ((EuclideanSpace.proj i).continuous.comp continuous_snd |>.mul
      (contDiff_smoothPhaseDerivatives φ.property.1 _).continuous).add
      (continuous_const.mul (contDiff_smoothPhaseDerivatives φ.property.1 _).continuous)
  exact congrFun (Measure.eq_of_ae_eq he
    (contDiff_smoothPhaseDerivatives (phaseTransportCore φ).property.1 _).continuous hc) z

/-! ### Transport and velocity weights -/

/-- Position differentiation commutes with multiplication by the smooth velocity weight, so
`v·∇ₓ(⟨v⟩^p φ) = ⟨v⟩^p v·∇ₓφ`. The weight depends only on `v`, and the transport only differentiates
in `x`. -/
theorem phaseTransportCore_weight (p : ℝ) (φ : X) :
    phaseTransportCore (smoothCollisionCoreWeight p φ) =
      smoothCollisionCoreWeight p (phaseTransportCore φ) := by
  apply Subtype.ext
  funext z
  rw [← smoothPhaseDerivatives_zero
    (f := (phaseTransportCore (smoothCollisionCoreWeight p φ) : Phase → ℝ)),
    smoothPhaseDerivatives_phaseTransportCore (a := ⟨0, (derivativeOrders 0 0).zero_mem⟩)]
  change _ = bracket z.2 ^ p * (phaseTransportCore φ : Phase → ℝ) z
  rw [← smoothPhaseDerivatives_zero (f := (phaseTransportCore φ : Phase → ℝ)),
    smoothPhaseDerivatives_phaseTransportCore (a := ⟨0, (derivativeOrders 0 0).zero_mem⟩)]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, add_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := fderiv_smoothPhaseDerivatives
    (smoothCollisionCoreWeight p φ).property.1 0 (Sum.inl i) z
  have he' := fderiv_smoothPhaseDerivatives φ.property.1 0 (Sum.inl i) z
  rw [smoothPhaseDerivatives_zero, zero_add] at he he'
  rw [← he, ← he']
  let q (z : Phase) := bracket z.2 ^ p
  have hq : Differentiable ℝ q :=
    ((contDiff_bracket_rpow p).comp contDiff_snd).differentiable (by simp)
  have hdx : fderiv ℝ q z (phaseDirection (.inl i)) = 0 := by
    change fderiv ℝ ((fun v : Vel 3 => bracket v ^ p) ∘ Prod.snd) z
      (phaseDirection (.inl i)) = 0
    rw [fderiv_comp _ ((contDiff_bracket_rpow p).differentiable (by simp)).differentiableAt
      differentiableAt_snd]
    simp [fderiv_snd, phaseDirection]
  change z.2 i * fderiv ℝ (q * (φ : Phase → ℝ)) z (phaseDirection (.inl i)) = _
  rw [fderiv_mul hq.differentiableAt (φ.property.1.differentiable (by simp)).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul, hdx, mul_zero, add_zero]
  dsimp only [q]
  ring

/-- In the compact adjoint test, commuting transport through the weighted derivative `∂^a(⟨v⟩^p ·)`
leaves the same weight on the commutator terms `βᵢ ∂^{a-e_{vᵢ}+e_{xᵢ}}(⟨v⟩^p φ)`. -/
theorem weightedDerivativePhysicalCore_transport {n : ℕ} (a : Ix (derivativeOrders n n))
    (p : ℝ) (φ : X) (z : Phase) :
    (weightedDerivativePhysicalCore a p (phaseTransportCore φ) : Phase → ℝ) z =
      (phaseTransportCore (weightedDerivativePhysicalCore a p φ) : Phase → ℝ) z +
        ∑ i : Fin 3, (a.val (.inr i) : ℝ) * D (phaseBracketMul p φ) (a.val - eᵥ i + eₓ i) z := by
  let h := smoothCollisionCoreWeight p φ
  let ψ := weightedDerivativePhysicalCore a p φ
  have hEq : smoothCollisionCoreWeight p (phaseTransportCore φ) = phaseTransportCore h :=
    (phaseTransportCore_weight p φ).symm
  change D (smoothCollisionCoreWeight p (phaseTransportCore φ)) a.val z =
    (phaseTransportCore ψ : Phase → ℝ) z + _
  rw [hEq, smoothPhaseDerivatives_phaseTransportCore h a, phaseTransportCore_apply,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (z.2 i * ·) ?_
  have hψ := fderiv_smoothPhaseDerivatives ψ.property.1 0 (Sum.inl i) z
  rw [smoothPhaseDerivatives_zero, zero_add] at hψ
  have hd := fderiv_smoothPhaseDerivatives h.property.1 a.val (Sum.inl i) z
  exact hd.symm.trans hψ

end KineticTheory.Boltzmann.AMUXY.JFA

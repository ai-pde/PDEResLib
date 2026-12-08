import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.TransportDerivative

/-! # Testing each modified Sobolev component

The energy method of §6.2 works with one weighted derivative `W̃^{ℓ-|β|} ∂^α_β g` at a time (p.
1001). In the graph `B̃^N_ℓ` this is the stored component with index `a = (α, β)`. This file
rewrites the pairing of that component with a compact test in terms of the physical representative,
and computes how free transport acts on it.

## Main results

* `modifiedComponentPairing_eq`: `(W̃^{ℓ-|β|} ∂^α_β u, φ) = (-1)^{|a|} ∫ u ∂^α_β(W̃^{ℓ-|β|} φ)`.
* `transportComponentIndex`: for a velocity direction `i` with `βᵢ ≠ 0`, the index
  `(α + eᵢ, β - eᵢ)` produced by the commutator `[∂_{vᵢ}, v·∇ₓ] = ∂_{xᵢ}`.
* `componentTransportCommutator`: the continuous form
  `∑ᵢ βᵢ (⟨v⟩^{-|2s+γ|} W̃^{ℓ-|β|+1} ∂^{α+eᵢ}_{β-eᵢ} u, h)`. This is the term `K₂` of (6.12) on p.
  1003, before the Cauchy–Schwarz step.
* `modifiedComponentTransport_eq`: free transport on the differentiated physical test equals the
  transport pairing of the component minus this commutator.

## Implementation notes

The sign `(-1)^{|a|}` comes from moving `∂^a` onto the test by integration by parts. All identities
are stated on the physical representative of the energy part, so they apply to every graph element
and not only to smooth ones.
-/

open Filter MeasureTheory PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "X" => smoothCollisionCore
local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun n p => PhaseSobolevSpace (derivativeOrders n n) (w ∘ p)
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph
local notation "pw" => modifiedWeightExponent
local notation "eₓ" => fun i : Fin 3 => (Pi.single (Sum.inl i) 1 : A)
local notation "eᵥ" => fun i : Fin 3 => (Pi.single (Sum.inr i) 1 : A)
local notation "D" => smoothPhaseDerivatives

/-! ### Pairing a component with a compact test -/

/-- Pair one weighted coordinate `W̃^{ℓ-|β|} ∂^α_β u` with a compact test `φ`, using the paper's
integration-by-parts convention: the result is `(-1)^{|a|} ∫ u ∂^α_β(W̃^{ℓ-|β|} φ)`. -/
theorem modifiedComponentPairing_eq {n : ℕ} {s γ ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (u : H n (pw s γ ℓ)) (a : Ix (derivativeOrders n n)) (φ : X) :
    ⟪u.components a, (compactCoreSchwartz φ).toLp 2 volume⟫ =
      (-1 : ℝ) ^ (∑ i, a.val i) * ∫ z, u.representative z *
        (weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ : Phase → ℝ) z :=
  inner_phaseComponent_eq_integral
    (fun b hb => weightBudget_nonneg (abs_nonneg (2 * s + γ)) hℓ ⟨b, hb⟩)
    u a (compactCoreSchwartz φ)

/-- The plain collision-graph coordinate `u.plainComponent a` has exactly the same `L²` value as the
corresponding energy coordinate of `u`. -/
theorem plainFieldL2_plainComponent {K : CollisionKernel 3} {n : ℕ} {ρ ℓ : ℝ}
    (u : W K n ρ ℓ) (a : Ix (derivativeOrders n n)) :
    plainFieldL2 K (u.plainComponent a) = u.toEnergy.components a := rfl

/-- The `L²` coordinate of a compact smooth test, lifted to the order-zero collision graph, is the
test itself as an element of `L²(ℝ⁶)`. -/
theorem plainFieldL2_smoothGraphLinear_zero {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (φ : X) :
    plainFieldL2 K (hK.smoothGraphLinear 0 0 0 φ) =
      (compactCoreSchwartz φ).toLp 2 volume := by
  apply Lp.ext
  rw [plainFieldL2_representative]
  exact ((hK.smoothGraphLinear_spec 0 0 0 φ).1).trans
    ((compactCoreSchwartz φ).coeFn_toLp 2 volume).symm

/-! ### The transport commutator `K₂` -/

/-- The derivative index appearing in the transport commutator. If `a = (α, β)` has `βᵢ ≠ 0`, it is
`(α + eᵢ, β - eᵢ)`, the index `(α', β')` of K₂ on p. 1003. Otherwise it is `a` itself; that case
carries the coefficient `βᵢ = 0`. -/
def transportComponentIndex {n : ℕ} (a : Ix (derivativeOrders n n)) (i : Fin 3) :
    Ix (derivativeOrders n n) :=
  if h : a.val (.inr i) ≠ 0 then
    ⟨a.val - eᵥ i + eₓ i, transport_commutator_mem_derivativeOrders a.property h⟩
  else a

/-- When `βᵢ ≠ 0`, the commutator index is `a - e_{vᵢ} + e_{xᵢ}`. -/
theorem transportComponentIndex_val {n : ℕ} (a : Ix (derivativeOrders n n))
    (i : Fin 3) (h : a.val (.inr i) ≠ 0) :
    (transportComponentIndex a i).val = a.val - eᵥ i + eₓ i := by
  rw [transportComponentIndex, dif_pos h]

/-- The commutator index has the same total order `|α| + |β|` as `a`. So it stays in the derivative
family `|α| + |β| ≤ N`. -/
theorem transportComponentIndex_order {n : ℕ} (a : Ix (derivativeOrders n n))
    (i : Fin 3) :
    (∑ j, (transportComponentIndex a i).val j) = ∑ j, a.val j := by
  by_cases h : a.val (.inr i) = 0
  · rw [transportComponentIndex, dif_neg (not_not.mpr h)]
  rw [transportComponentIndex_val a i h]
  have he : a.val - eᵥ i + eᵥ i = a.val := by
    funext j
    by_cases hj : Sum.inr i = j
    · subst j
      simp [Pi.add_apply, Pi.sub_apply, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    · simp [Pi.add_apply, Pi.sub_apply, hj]
  conv_rhs => rw [← he]
  simp [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']

/-- The term obtained by moving one velocity derivative past free transport:
`h ↦ ∑ᵢ βᵢ (⟨v⟩^{-|2s+γ|} u_{(α+eᵢ, β-eᵢ)}, h)`. The multiplier `⟨v⟩^{-|2s+γ|}` reduces the
predecessor's velocity exponent `|2s+γ|(ℓ - |β| + 1)` to that of the output component. This is the
transport commutator `K₂` of (6.12) (p. 1003). -/
def componentTransportCommutator {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (a : Ix (derivativeOrders n n)) :
    W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ := by
  let k := (plainFieldL2 K).comp
    (plainGraphBracketMul hK (-|2 * s + γ|) (neg_nonpos.mpr (abs_nonneg _)))
  let form := ContinuousLinearMap.precompR (P K) (innerSL ℝ) |>.flip (plainFieldL2 K)
  exact ∑ i : Fin 3, (a.val (.inr i) : ℝ) •
    (form.comp (k.comp (PhaseDissipationSpace.plainComponentCLM (transportComponentIndex a i))))

/-- Unfolding `componentTransportCommutator` as an explicit sum of weighted phase integrals. -/
theorem componentTransportCommutator_apply {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ)
    (a : Ix (derivativeOrders n n)) (u : W K n |2 * s + γ| ℓ) (v : P K) :
    componentTransportCommutator hK a u v =
      ∑ i : Fin 3, (a.val (.inr i) : ℝ) *
        ∫ z, bracket z.2 ^ (-|2 * s + γ|) * u.toEnergy.components (transportComponentIndex a i) z *
          v.toEnergy.representative z := by
  simp only [componentTransportCommutator, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg ((_ : ℝ) * ·) ?_
  let y := u.plainComponent (transportComponentIndex a i)
  let M := plainGraphBracketMul hK (-|2 * s + γ|) (neg_nonpos.mpr (abs_nonneg _))
  change ⟪plainFieldL2 K (M y), plainFieldL2 K v⟫ = _
  rw [MeasureTheory.L2.inner_def]
  have he := plainGraphBracketMul_representative hK (-|2 * s + γ|) (neg_nonpos.mpr (abs_nonneg _)) y
  rw [← plainFieldL2_representative (M y)] at he
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [Real.inner_apply, hz, ← plainFieldL2_representative y, ← plainFieldL2_representative v,
    plainFieldL2_plainComponent]

/-- The commutator coefficient tested against the weighted component equals the corresponding term
of the differentiated physical test. The extra factor `⟨v⟩^{-|2s+γ|}` exactly converts the
predecessor weight into the weight of `a`. -/
private theorem modifiedComponent_predecessorPairing {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (_hK : IsPowerLawNonCutoff K s γ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n))
    (u : W K n |2 * s + γ| ℓ) (φ : X) (i : Fin 3) (hi : a.val (.inr i) ≠ 0) :
    let b := transportComponentIndex a i
    (∫ z, bracket z.2 ^ (-|2 * s + γ|) * u.toEnergy.components b z * φ.val z) =
      (-1 : ℝ) ^ (∑ j, a.val j) * ∫ z, u.toEnergy.representative z *
        D (phaseBracketMul (pw s γ ℓ a.val) φ) b.val z := by
  intro b
  let ρ := |2 * s + γ|
  let θ := smoothCollisionCoreWeight (-ρ) φ
  have h := modifiedComponentPairing_eq hℓ u.toEnergy b θ
  have hWeight : pw s γ ℓ b.val = pw s γ ℓ a.val + ρ := by
    change pw s γ ℓ (transportComponentIndex a i).val = _
    rw [transportComponentIndex_val a i hi]
    exact modifiedWeightExponent_transport_commutator a.val i (Nat.pos_of_ne_zero hi)
  have hMul : phaseBracketMul (pw s γ ℓ b.val) θ = phaseBracketMul (pw s γ ℓ a.val) φ := by
    funext z
    change bracket z.2 ^ pw s γ ℓ b.val * (bracket z.2 ^ (-ρ) * φ.val z) =
      bracket z.2 ^ pw s γ ℓ a.val * φ.val z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), hWeight, add_neg_cancel_right]
  have hEq :
      (weightedDerivativePhysicalCore b (pw s γ ℓ b.val) θ : Phase → ℝ) =
        D (phaseBracketMul (pw s γ ℓ a.val) φ) b.val := by
    change D (phaseBracketMul (pw s γ ℓ b.val) θ) b.val = _
    rw [hMul]
  rw [transportComponentIndex_order a i, hEq, MeasureTheory.L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [(compactCoreSchwartz θ).coeFn_toLp 2 volume] with z hz
  change _ = ⟪u.toEnergy.components b z, (compactCoreSchwartz θ).toLp 2 volume z⟫
  rw [Real.inner_apply, hz]
  change _ = u.toEnergy.components b z * (bracket z.2 ^ (-ρ) * φ.val z)
  ring

/-- Free transport on a differentiated compact test is the component transport pairing with the
explicit commutator `componentTransportCommutator` subtracted. This is `[v·∇ₓ, W̃^{ℓ-|β|} ∂^α_β]`
from (6.12) written on compact tests. The proof applies `weightedDerivativePhysicalCore_transport`
to move transport through the weighted derivative, then identifies each commutator term with
`modifiedComponent_predecessorPairing`. -/
theorem modifiedComponentTransport_eq {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n))
    (u : W K n |2 * s + γ| ℓ) (φ : X) :
    let ψ := weightedDerivativePhysicalCore a (pw s γ ℓ a.val) φ
    (-1 : ℝ) ^ (∑ i, a.val i) *
        (∫ z, u.toEnergy.representative z * (phaseTransportCore ψ : Phase → ℝ) z) =
      ⟪u.toEnergy.components a, (compactCoreSchwartz (phaseTransportCore φ)).toLp 2 volume⟫ -
        componentTransportCommutator hK a u (hK.smoothGraphLinear 0 0 0 φ) := by
  intro ψ
  let c := (-1 : ℝ) ^ (∑ j, a.val j)
  let weight := pw s γ ℓ a.val
  let h := smoothCollisionCoreWeight weight φ
  let f := u.toEnergy.representative
  let R := spatialDissipationRestriction hK (M := n)
    (modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ)
  have hH : MemLp f 2 volume := by
    have hu := (rawSpatialField_finite (R u)).1
    rw [rawSpatialField_eq_representative] at hu
    exact (memLp_congr_ae (dissipationRestriction_representative hK _ _ u)).1 hu
  have hMem (i : Fin 3) : Integrable (fun z => f z *
      ((a.val (.inr i) : ℝ) * D h (a.val - eᵥ i + eₓ i) z)) volume := by
    let F : X := (a.val (.inr i) : ℝ) • smoothCollisionCoreDerivative (a.val - eᵥ i + eₓ i) h
    exact hH.integrable_mul ((compactCoreSchwartz F).memLp 2 volume)
  have hFree : Integrable (fun z => f z * (phaseTransportCore ψ).val z) volume :=
    hH.integrable_mul ((compactCoreSchwartz (phaseTransportCore ψ)).memLp 2 volume)
  have hSplit :
      (∫ z, f z * (weightedDerivativePhysicalCore a weight (phaseTransportCore φ) :
        Phase → ℝ) z) =
      (∫ z, f z * (phaseTransportCore ψ : Phase → ℝ) z) +
        ∑ i : Fin 3, (a.val (.inr i) : ℝ) * ∫ z, f z * D h (a.val - eᵥ i + eₓ i) z := by
    simp_rw [weightedDerivativePhysicalCore_transport a weight φ, mul_add, Finset.mul_sum]
    have hi (i : Fin 3) : Integrable (fun z =>
        f z * ((a.val (.inr i) : ℝ) * D h (a.val - eᵥ i + eₓ i) z)) volume := hMem i
    change (∫ z, (f z * (phaseTransportCore ψ).val z +
        ∑ i : Fin 3, f z * ((a.val (.inr i) : ℝ) * D h (a.val - eᵥ i + eₓ i) z))) = _
    rw [integral_add hFree (integrable_finsetSum _ (fun i _ => hi i)),
      integral_finsetSum Finset.univ fun i _ => hi i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hC : componentTransportCommutator hK a u (hK.smoothGraphLinear 0 0 0 φ) =
      c * ∑ i : Fin 3, (a.val (.inr i) : ℝ) * ∫ z, f z * D h (a.val - eᵥ i + eₓ i) z := by
    rw [componentTransportCommutator_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a.val (.inr i) = 0
    · simp only [hi, Nat.cast_zero, zero_mul, mul_zero]
    have hp := modifiedComponent_predecessorPairing hK hℓ a u φ i hi
    dsimp only at hp
    rw [transportComponentIndex_val a i hi] at hp
    have hRep := (hK.smoothGraphLinear_spec 0 0 0 φ).1
    rw [integral_congr_ae (hRep.mono fun z hz => by rw [hz]), hp]
    change _ = c * ((a.val (.inr i) : ℝ) *
      ∫ z, f z * D (phaseBracketMul weight φ) (a.val - eᵥ i + eₓ i) z)
    exact mul_left_comm _ _ _
  have hT := modifiedComponentPairing_eq hℓ u.toEnergy a (phaseTransportCore φ)
  change _ = ⟪u.toEnergy.components a,
    (compactCoreSchwartz (phaseTransportCore φ)).toLp 2 volume⟫ -
      componentTransportCommutator hK a u (hK.smoothGraphLinear 0 0 0 φ)
  calc
    _ = c * (∫ z, f z * (weightedDerivativePhysicalCore a weight
        (phaseTransportCore φ)).val z) -
        componentTransportCommutator hK a u (hK.smoothGraphLinear 0 0 0 φ) := by
      rw [hSplit, hC]
      ring
    _ = _ := congrArg (· -
      componentTransportCommutator hK a u (hK.smoothGraphLinear 0 0 0 φ)) hT.symm

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.SelectedDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.ComponentTransportBound

/-! # The transport commutator loses one velocity derivative

The commutator `K₂` of (6.12) involves the component `(α + eᵢ, β - eᵢ)`, which has one more spatial
derivative and one fewer velocity derivative. It therefore lies strictly lower in the velocity
hierarchy, and it has positive spatial order. The selected energy uses the microscopic part at that
index. Its full component differs from the selected one by a macroscopic part with at least one
spatial derivative, which is controlled by the spatial dissipation. So `K₂` is charged to the lower
velocity ranks of (6.16) plus `D_N`.

## Main definitions and results

* `transportComponentIndex_orders`: the commutator index has positive spatial order and lower
  velocity order.
* `selectedLowerCollisionNorm`: `∑_{|β_b| < |β_a|} |||selected component b|||`.
* `IsPowerLawNonCutoff.exists_selectedTransportBound`: the bound for `K₂`.

## Implementation notes

The commutator index lies strictly lower in the velocity hierarchy, so in the summation of (6.16)
`K₂` is absorbed by the triangular weights of `Energy/Balance/DissipationHierarchy.lean`. The paper
instead absorbs it using the dissipation of the component `(α', β')`, which is the same mechanism.
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "I" => PhaseDerivativeIndex
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "p₀" => modifiedWeightExponent

/-- The differentiated factor in `K₂` has one extra spatial derivative and one fewer velocity
derivative. It is a computation with `transportComponentIndex_val`. -/
theorem transportComponentIndex_orders {n : ℕ} (a : I (derivativeOrders n n)) (i : Fin 3)
    (hi : a.val (.inr i) ≠ 0) :
    spatialPartIndex (transportComponentIndex a i).val ≠ 0 ∧
      velocityOrder (transportComponentIndex a i).val < velocityOrder a.val := by
  rw [transportComponentIndex_val a i hi]
  constructor
  · intro he
    have h := congrFun he i
    simp [spatialPartIndex, Pi.add_apply, Pi.sub_apply] at h
  · classical
    unfold velocityOrder
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j : Fin 3 => a.val (.inr j)) (Finset.mem_univ i)]
    have he : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
        (a.val - Pi.single (Sum.inr (α := Fin 3) i) 1 +
          Pi.single (Sum.inl (β := Fin 3) i) 1 : PhaseMultiIndex 3 3) (Sum.inr j)) =
        ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, a.val (.inr j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji := (Finset.mem_erase.mp hj).1
      simp [Pi.add_apply, Pi.sub_apply, Ne.symm hji]
    rw [he]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_apply, Sum.inr_ne_inl,
      ↓reduceIte, add_zero]
    omega

/-- The lower velocity ranks in the weighted energy hierarchy: the sum of the collision norms of the
selected components whose velocity order is below that of `a`. -/
def selectedLowerCollisionNorm {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ)
    (a : I (derivativeOrders n n)) (u : W K n |2 * s + γ| ℓ) : ℝ :=
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  ∑ b : I (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
    D (weightedCollisionComponent hK hp b u) else 0

/-- The transport commutator uses only the lower velocity ranks and the spatial dissipation, also
when the input under the commutator is the full field. Each term of `K₂` is bounded by
`exists_componentTransportCommutator_le` by the collision norm of the full component
`(α + eᵢ, β - eᵢ)`. By `exists_fullComponentCollisionNorm_le_selected` that norm is the selected
norm plus the spatial dissipation. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_selectedTransportBound
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : I (derivativeOrders n n)) (u : W K n |2 * s + γ| ℓ)
      (v : PlainCollisionGraph K),
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      ‖componentTransportCommutator hK a u v‖ ≤ B *
        (selectedLowerCollisionNorm hK hℓ a u +
          spatialDissipationSum hK (spatialDissipationRestriction hK hp u)) * D v := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  obtain ⟨A, hA, hT⟩ := hK.exists_componentTransportCommutator_le hsoft (n := n) (ℓ := ℓ)
  choose C hC hB using fun b : {b : I (derivativeOrders n n) // spatialPartIndex b.val ≠ 0} =>
    hK.exists_fullComponentCollisionNorm_le_selected hp b.val b.property
  let B := 1 + ∑ b, C b
  have hB₀ : 0 ≤ B := add_nonneg zero_le_one (Finset.sum_nonneg fun b _ => hC b)
  refine ⟨A * (3 * n * B), by positivity, fun a u v => ?_⟩
  dsimp only
  let r := spatialDissipationRestriction hK hp u
  let S := spatialDissipationSum hK r
  let L := selectedLowerCollisionNorm hK hℓ a u
  have hS : 0 ≤ S := spatialDissipationSum_nonneg hK r
  have hL : 0 ≤ L := by
    unfold L selectedLowerCollisionNorm
    exact Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hC b)
  have hOne (i : Fin 3) :
      (a.val (.inr i) : ℝ) * D (u.plainComponent (transportComponentIndex a i)) ≤
        n * B * (L + S) := by
    by_cases hi : a.val (.inr i) = 0
    · rw [hi, Nat.cast_zero, zero_mul]
      positivity
    obtain ⟨hpos, hrank⟩ := transportComponentIndex_orders a i hi
    let b : {b : I (derivativeOrders n n) // spatialPartIndex b.val ≠ 0} :=
      ⟨transportComponentIndex a i, hpos⟩
    have h₁ : D (weightedCollisionComponent hK hp b.val u) ≤ L := by
      unfold L selectedLowerCollisionNorm
      refine (le_of_eq ?_).trans (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ b.val))
      · rw [if_pos hrank]
      · split_ifs
        · exact norm_nonneg _
        · exact le_rfl
    have h₂ : C b ≤ B :=
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ b)).trans
        (le_add_of_nonneg_left zero_le_one)
    have h₃ : (a.val (.inr i) : ℝ) ≤ n := by
      exact_mod_cast (Finset.single_le_sum (f := fun j : Fin 3 => a.val (.inr j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans a.property.2
    have h₄ := (hB b u).trans (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ hS))
    have h₅ : L + B * S ≤ B * (L + S) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hL hB₁) le_rfl
    calc
      _ ≤ n * (B * (L + S)) := mul_le_mul h₃ (h₄.trans h₅) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  change _ ≤ A * (3 * n * B) * (L + S) * D v
  refine (hT a u v).trans ?_
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hOne i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA) (norm_nonneg _)).trans_eq
    (by simp only [phaseCollisionNorm]; ring)

end KineticTheory.Boltzmann.AMUXY.JFA

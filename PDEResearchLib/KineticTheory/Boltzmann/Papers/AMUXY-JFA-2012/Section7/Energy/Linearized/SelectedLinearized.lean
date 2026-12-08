import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.SelectedTransport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentVelocityAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.MacroLinearizedCancellation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.MixedComponentBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentYoung

/-! # Linearized dissipation on the selected weighted components

This file proves the combined linearized estimate for one selected component `v`: the dissipation
`D` of (6.12) together with `K₄` and `K₅` (pp. 1001–1006). For the two differentiated linearized
forms `A` (for `L₁`) and `B` (for `L₂`), `(1/20) |||v|||² ≤ A(u, v) + B(u, v) + C (l² + S²)`. Here
`l` is the selected lower-rank collision norm and `S` the spatial dissipation.

## Proof outline

1. The linearized input is the full field at the top pure spatial order and the microscopic field
   elsewhere (`weightedLinearizedInput`). The difference is macroscopic, and the forms cancel on it
   (`MacroLinearizedCancellation.lean`).
2. Coercivity of the first form with the remainders of (6.15) (`ParticleComponentCoercivity.lean`).
3. Lemma 6.6 for the second form (`MixedComponentBound.lean`).
4. Absorption of the `L²_{γ/2}` remainder (`ComponentVelocityAbsorption.lean`), and the order of
   constants of `component_linearized_young`.
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "I" => PhaseDerivativeIndex
local notation "X" => smoothCollisionCore
local notation "P" => PlainCollisionGraph
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "pw" => modifiedWeightExponent

/-! ### The linearized input -/

/-- The input used in the linearized diagonal: the full field at the top pure spatial order, and the
microscopic field elsewhere. -/
def AMUXY.JFA.weightedLinearizedInput {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) (a : I (derivativeOrders n n)) :
    W K n |2 * s + γ| ℓ →L[ℝ] W K n |2 * s + γ| ℓ :=
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  if (∑ i, spatialPartIndex a.val i) < n then weightedMicroPart hK hp else
    ContinuousLinearMap.id ℝ _

/-- The `a`-th plain component of `weightedLinearizedInput` is the selected collision component. -/
theorem AMUXY.JFA.weightedLinearizedInput_component {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) (a : I (derivativeOrders n n))
    (u : W K n |2 * s + γ| ℓ) :
    let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
    (weightedLinearizedInput hK hℓ a u).plainComponent a =
      weightedCollisionComponent hK hp a u := by
  intro hp
  unfold weightedLinearizedInput weightedCollisionComponent
  split_ifs <;> rfl

/-- An index of top spatial order `|α| = N` has no velocity derivatives. -/
private theorem AMUXY.JFA.topSpatial_velocityOrder_zero {n : ℕ} (a : I (derivativeOrders n n))
    (ha : ¬ (∑ i, spatialPartIndex a.val i) < n) : velocityOrder a.val = 0 := by
  have h := a.property.1
  rw [Fintype.sum_sum_type] at h
  change (∑ i, spatialPartIndex a.val i) + velocityOrder a.val ≤ n at h
  omega

/-! ### Lower-order errors and weight absorption -/

/-- Error terms with a lower velocity rank on the linearized input are bounded by the selected lower
ranks and the spatial dissipation. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_linearized_lowerNorm_le
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (hn : 0 < n)
    (hℓ : (n : ℝ) ≤ ℓ) (a : I (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n |2 * s + γ| ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      lowerComponentCollisionNorm (velocityOrder a.val) (weightedLinearizedInput hK hℓ a u) ≤
        selectedLowerCollisionNorm hK hℓ a u +
          C * spatialDissipationSum hK (spatialDissipationRestriction hK hp u) := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  by_cases ha : (∑ i, spatialPartIndex a.val i) < n
  · choose C hC hB using fun b : I (derivativeOrders n n) =>
      hK.exists_microComponentCollisionNorm_le_selected hn hp b
    refine ⟨∑ b, C b, Finset.sum_nonneg (fun b _ => hC b), fun u => ?_⟩
    dsimp only
    rw [weightedLinearizedInput, if_pos ha, lowerComponentCollisionNorm,
      selectedLowerCollisionNorm, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · exact hB b u
    · exact add_nonneg le_rfl (mul_nonneg (hC b) (spatialDissipationSum_nonneg hK _))
  · refine ⟨0, le_rfl, fun u => ?_⟩
    simp [lowerComponentCollisionNorm, selectedLowerCollisionNorm,
      topSpatial_velocityOrder_zero a ha]

/-- The lower velocity weight of the selected diagonal is absorbed as in (6.15), using either a
preceding velocity derivative or the spatial energy. There are three cases: `|β| ≥ 1` (absorb into
the predecessor, which is a lower rank); `β = 0` below the top spatial order (the input is
microscopic, and its spatial restriction is the spatial microscopic part); and the top spatial order
(the spatial component is bounded by the spatial dissipation). -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_selectedLinearizedWeight_absorb
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} (hn : 0 < n) (hℓ : (n : ℝ) ≤ ℓ) (hγ : γ ≤ 0)
    (a : I (derivativeOrders n n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n |2 * s + γ| ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      let v := weightedCollisionComponent hK hp a u
      let l := selectedLowerCollisionNorm hK hℓ a u
      let S := spatialDissipationSum hK (spatialDissipationRestriction hK hp u)
      plainVelocityNormSq hK γ hγ v ≤ δ * D v ^ 2 + C * (l ^ 2 + S ^ 2) := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  by_cases hβ : 0 < velocityOrder a.val
  · obtain ⟨b, i, hab, hr⟩ := exists_velocityPredecessor a hβ
    obtain ⟨B, hB, hLower⟩ := hK.exists_linearized_lowerNorm_le hn hℓ a
    obtain ⟨C, hC, hAbs⟩ := hK.exists_componentVelocityNorm_absorb_predecessor
      hsoft (abs_nonneg _) hγ a b i hab hr.le hδ
    refine ⟨2 * C * (1 + B ^ 2), by positivity, fun u => ?_⟩
    intro _ v l S
    let y := weightedLinearizedInput hK hℓ a u
    have hDiag : y.plainComponent a = v := weightedLinearizedInput_component hK hℓ a u
    have h := hAbs y
    rw [hDiag] at h
    have h₁ : D (y.plainComponent b) ≤ l + B * S := by
      refine le_trans ?_ (hLower u)
      unfold lowerComponentCollisionNorm
      let t (j : I (derivativeOrders n n)) :=
        if velocityOrder j.val < velocityOrder a.val then D (y.plainComponent j) else 0
      have hEq : t b = D (y.plainComponent b) := if_pos hr
      exact hEq.symm.le.trans (Finset.single_le_sum (f := t) (fun j _ => by
        unfold t
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl) (Finset.mem_univ b))
    have h₂ : D (y.plainComponent b) ^ 2 ≤ (l + B * S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₃ : (l + B * S) ^ 2 ≤ 2 * (1 + B ^ 2) * (l ^ 2 + S ^ 2) := by
      nlinarith only [sq_nonneg (l - B * S), sq_nonneg S, mul_nonneg (sq_nonneg B) (sq_nonneg l)]
    nlinarith only [h, mul_le_mul_of_nonneg_left (h₂.trans h₃) hC]
  have hvel : velocityOrder a.val = 0 := Nat.eq_zero_of_not_pos hβ
  let b : I (derivativeOrders n 0) := ⟨a.val, ⟨a.property.1, hvel.le⟩⟩
  obtain ⟨C, hC, hAbs⟩ := hK.exists_componentVelocityNorm_absorb_spatialComponent hsoft
    (abs_nonneg _) hℓ hγ hp a hvel hδ
  by_cases ha : (∑ i, spatialPartIndex a.val i) < n
  · refine ⟨C, hC, fun u => ?_⟩
    intro _ v l S
    let y := weightedMicroPart hK hp u
    let R := spatialDissipationRestriction hK hp (M := n)
    let r := R u
    have hy : weightedLinearizedInput hK hℓ a u = y := by
      rw [weightedLinearizedInput, if_pos ha]
      rfl
    have hDiag : y.plainComponent a = v := hy ▸ weightedLinearizedInput_component hK hℓ a u
    have he : R y = spatialMicroPart hK r := spatialDissipationRestriction_weightedMicroPart hK hp u
    have h₁ : D ((R y).plainComponent b) ≤ S := by
      rw [he]
      refine ((phaseCollisionNorm_plainComponent _ b).le.trans
        (PiLp.norm_apply_le _ b)).trans ?_
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    have h := hAbs y
    change plainVelocityNormSq hK γ hγ (y.plainComponent a) ≤
      C * D ((R y).plainComponent b) ^ 2 + δ * D (y.plainComponent a) ^ 2 at h
    rw [hDiag] at h
    have h₂ : D ((R y).plainComponent b) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    nlinarith only [h, mul_le_mul_of_nonneg_left h₂ hC, mul_nonneg hC (sq_nonneg l)]
  have hb : spatialPartIndex b.val ≠ 0 := by
    intro h
    change spatialPartIndex a.val = 0 at h
    exact ha (by simpa only [h, Pi.zero_apply, Finset.sum_const_zero] using hn)
  obtain ⟨B, hB, hS⟩ := hK.exists_spatialComponentCollisionNorm_le b hb
  refine ⟨C * B ^ 2, by positivity, fun u => ?_⟩
  intro _ v l S
  let R := spatialDissipationRestriction hK hp (M := n)
  have hDiag : u.plainComponent a = v := by
    change _ = weightedCollisionComponent hK hp a u
    rw [weightedCollisionComponent, if_neg ha]
    rfl
  have h := hAbs u
  change _ ≤ C * D ((R u).plainComponent b) ^ 2 + δ * D (u.plainComponent a) ^ 2 at h
  rw [hDiag] at h
  have h₁ : D ((R u).plainComponent b) ^ 2 ≤ (B * S) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hS (R u)) 2
  nlinarith only [h, mul_le_mul_of_nonneg_left h₁ hC,
    mul_nonneg (mul_nonneg hC (sq_nonneg B)) (sq_nonneg l)]

/-! ### The coercive estimate -/

/-- The two linearized terms dissipate the selected weighted coordinate. Their errors are all
charged to (6.10) and to the lower ranks of (6.16). The proof combines
`exists_particleComponent_coercive`, `exists_mixedComponent_le_lowerVelocity` and
`component_linearized_young` for the input `weightedLinearizedInput`, and then removes the
macroscopic difference with `modifiedLinearizedDerivative_macro_eq_zero`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_selectedLinearized_coercive
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 0 < n) (hℓ : (n : ℝ) ≤ ℓ)
    (a : I (derivativeOrders n n)) (A B : W K n |2 * s + γ| ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hA : ∀ f h : X, A (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.first.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h)
    (hB : ∀ f h : X, B (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
      (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.second.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n |2 * s + γ| ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      let v := weightedCollisionComponent hK hp a u
      let l := selectedLowerCollisionNorm hK hℓ a u
      let S := spatialDissipationSum hK (spatialDissipationRestriction hK hp u)
      (1 / 20 : ℝ) * D v ^ 2 ≤ A u v + B u v + C * (l ^ 2 + S ^ 2) := by
  have hγ₀ : γ ≤ 0 := by linarith [show γ + 2 * s ≤ 0 from hsoft, hK.s_pos]
  obtain ⟨C, R, hC, hR, hPart⟩ :=
    hK.exists_particleComponent_coercive hsoft (abs_nonneg _) hℓ hγ₀ a A hA
  obtain ⟨C₁, hC₁, hMix⟩ :=
    hK.exists_mixedComponent_le_lowerVelocity hsoft (abs_nonneg _) hγ₀ a B hB
  obtain ⟨δ, M, hδ, hM, hY⟩ := component_linearized_young (c := 1 / 10) (R := R)
    (by norm_num) hC hC₁
  obtain ⟨T, hT, hAbs⟩ := hK.exists_selectedLinearizedWeight_absorb hsoft hn hℓ hγ₀ a hδ
  obtain ⟨L, hL, hLower⟩ := hK.exists_linearized_lowerNorm_le hn hℓ a
  refine ⟨M * (2 * (1 + L ^ 2) + T), by positivity, fun u => ?_⟩
  intro hp v l S
  let y := weightedLinearizedInput hK hℓ a u
  let q : W K n |2 * s + γ| ℓ := weightedMacroPart hK hp u
  let lo := lowerComponentCollisionNorm (velocityOrder a.val) y
  let e := plainVelocityNormSq hK γ hγ₀ v
  have hPos : 0 ≤ e := sq_nonneg _
  have hDiag : y.plainComponent a = v := weightedLinearizedInput_component hK hℓ a u
  have h₁ := hPart y
  rw [hDiag] at h₁
  have h₂ := hMix y v
  rw [hDiag] at h₂
  have h₃ := hY (F := A y v) (G := B y v) (d := D v) (l := lo) (v := Real.sqrt e)
    (r := T * (l ^ 2 + S ^ 2)) (by positivity)
    (by rw [Real.sq_sqrt hPos]; exact h₁) h₂
    (by rw [Real.sq_sqrt hPos]; exact hAbs u)
  have hLo : 0 ≤ lo := Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have h₄ := pow_le_pow_left₀ hLo (hLower u) 2
  have h₅ : lo ^ 2 ≤ 2 * (1 + L ^ 2) * (l ^ 2 + S ^ 2) := h₄.trans (by
    nlinarith only [sq_nonneg (l - L * S), sq_nonneg S, mul_nonneg (sq_nonneg L) (sq_nonneg l)])
  have hOp : A y v + B y v = A u v + B u v := by
    by_cases ha : (∑ i, spatialPartIndex a.val i) < n
    · let F (side : FixedCollisionInput) := match side with | .first => A | .second => B
      have hF (side : FixedCollisionInput) (f h : X) :
          F side (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
            (hK.smoothGraphLinear 0 0 0 h) =
            side.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h := by
        cases side
        · exact hA f h
        · exact hB f h
      have hz := hK.modifiedLinearizedDerivative_macro_eq_zero hsoft hγ hℓ a F hF u v
      change A q v + B q v = 0 at hz
      change A (weightedLinearizedInput hK hℓ a u) v +
        B (weightedLinearizedInput hK hℓ a u) v = _
      rw [weightedLinearizedInput, if_pos ha]
      change A (u - q) v + B (u - q) v = _
      simp only [map_sub, sub_apply]
      linarith only [hz]
    · change A (weightedLinearizedInput hK hℓ a u) v +
        B (weightedLinearizedInput hK hℓ a u) v = _
      rw [weightedLinearizedInput, if_neg ha]
      rfl
  rw [← hOp]
  nlinarith only [h₃, mul_le_mul_of_nonneg_left h₅ hM]

end KineticTheory.Boltzmann

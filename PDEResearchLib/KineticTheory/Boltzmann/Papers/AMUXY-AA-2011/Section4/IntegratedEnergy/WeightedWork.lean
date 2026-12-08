import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.IntegratedEnergy.PhysicalBalances
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.MacroLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section4.Energy.WeightedLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedComponentWork
/-! # The fixed-weight estimates for the signed component work -/
open Finset MeasureTheory PDEResLib
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "W" => FixedDissipation
local notation "P" => PlainCollisionGraph
local notation "I" => derivativeOrders
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
local notation "J" => plainFieldL2
local notation "R" => fun hK hℓ => spatialDissipationRestriction hK (fun _ _ => hℓ)
local notation "S" => fun hK hℓ u => spatialDissipationSum hK (R hK hℓ u)
local notation "v" => fun hK hℓ a => weightedCollisionComponent hK (fun _ _ => hℓ) a
/-- The squared selected collision norms, component by component. -/
def fixedSelectedDissipation {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) (u : W K n ℓ) : ℝ :=
  D (v hK hℓ a u) ^ 2
/-- The selected weighted components and the spatial dissipation control the full weighted
microscopic norm, including the top spatial derivatives tested against the full field. -/
theorem exists_fixedMicroCollisionNorm_sq_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : W K n ℓ,
      D (weightedMicroPart hK (fun _ _ => hℓ) u) ^ 2 ≤
        2 * (∑ b, fixedSelectedDissipation hK hℓ b u) + A * S hK hℓ u ^ 2 := by
  choose C hC hD using fun b : Ix (I n n) =>
    hK.exists_microComponentCollisionNorm_le_selected hn (fun _ _ => hℓ) b
  let A := ∑ b, 2 * C b ^ 2
  refine ⟨A, sum_nonneg (fun _ _ => by positivity), fun u => ?_⟩
  rw [phaseCollisionNorm_sq_eq_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hD b u) 2
  exact h.trans (by
    change _ ≤ 2 * D (v hK hℓ b u) ^ 2 + 2 * C b ^ 2 * S hK hℓ u ^ 2
    nlinarith only [sq_nonneg (D (v hK hℓ b u) - C b * S hK hℓ u)])

/-- The nonlinear estimates use one factor of the full fixed-weight energy and two factors from
the selected collision norms and the spatial dissipation. -/
theorem exists_fixedNonlinearWork_le {K : CollisionKernel 3} {s γ ℓ r : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n) {a : Ix (I n n)}
    (F : FixedComponentForms hK ℓ r a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ, ∀ z : P K,
      ‖F.Q u u z‖ ≤ C * ‖u.toEnergy‖ *
        (D z ^ 2 + S hK hℓ u ^ 2 + ∑ b, fixedSelectedDissipation hK hℓ b u) := by
  obtain ⟨B, hB, hN⟩ := F.diagonal_bound hℓ
  obtain ⟨A, hA, hMicro⟩ := exists_fixedMicroCollisionNorm_sq_le hK hℓ hn
  refine ⟨B * (4 + A), by positivity, fun u z => ?_⟩
  let m : W K n ℓ := weightedMicroPart hK (fun _ _ => hℓ) u
  let G := (spatialMacroCoefficientGradient (R hK hℓ u)).toReal
  let H := S hK hℓ u
  let E := ∑ b, fixedSelectedDissipation hK hℓ b u
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hm : D m ^ 2 ≤ 2 * E + A * H ^ 2 := hMicro u
  have hG : G ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg
    (le_add_of_nonneg_right (norm_nonneg _)) _
  have h : (D m + G) * D z ≤ (4 + A) * (D z ^ 2 + H ^ 2 + E) := by
    nlinarith only [hm, hG, hE, mul_nonneg hA (sq_nonneg (D z)), sq_nonneg ((D m + G) - D z),
      sq_nonneg (D m - G), mul_nonneg hA hE, sq_nonneg H]
  calc
    _ ≤ B * ‖u.toEnergy‖ * (D m + G) * D z := hN u z
    _ = (B * ‖u.toEnergy‖) * ((D m + G) * D z) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg hB (norm_nonneg _))).trans_eq (by ring)
private theorem exists_fixedTransportWork_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : W K n ℓ) (z : P K),
      ‖fixedTransportCommutator a u z‖ ≤ C *
        ((∑ b : Ix (I n n), if velocityOrder b.val < velocityOrder a.val then
          D (v hK hℓ b u) else 0) + S hK hℓ u) * D z := by
  obtain ⟨A, hA, hLp⟩ := exists_hardEnergyNorm_le_collisionNorm hK hhard
  have hJ (z : P K) : ‖J K z‖ ≤ A * D z :=
    (PiLp.norm_apply_le _ plainZeroIndex).trans (hLp z)
  choose C hC hD using fun i : {i : Fin 3 // a.val (.inr i) ≠ 0} =>
    hK.exists_fullComponentCollisionNorm_le_selected (fun _ _ => hℓ)
      (transportComponentIndex a i) (transportComponentIndex_orders a i i.property).1
  let M := ∑ i, C i
  have hM : 0 ≤ M := sum_nonneg fun i _ => hC i
  refine ⟨(∑ i : Fin 3, (a.val (.inr i) : ℝ)) * A ^ 2 * (1 + M), by positivity, fun u z => ?_⟩
  let l := ∑ b : Ix (I n n), if velocityOrder b.val < velocityOrder a.val then
    D (v hK hℓ b u) else 0
  let H := S hK hℓ u
  have hl : 0 ≤ l := sum_nonneg fun _ _ => by
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  have hH := spatialDissipationSum_nonneg hK (R hK hℓ u)
  have h (i : Fin 3) (hi : a.val (.inr i) ≠ 0) :
      D (u.plainComponent (transportComponentIndex a i)) ≤ (1 + M) * (l + H) := by
    have hr := (transportComponentIndex_orders a i hi).2
    have hy := single_le_sum (f := fun b : Ix (I n n) =>
      if velocityOrder b.val < velocityOrder a.val then D (v hK hℓ b u) else 0)
      (fun _ _ => by
        split_ifs <;> first | exact norm_nonneg _ | exact le_rfl)
      (mem_univ (transportComponentIndex a i))
    rw [if_pos hr] at hy
    have hc := single_le_sum (f := C) (fun j _ => hC j) (mem_univ ⟨i,hi⟩)
    have e := (hD ⟨i,hi⟩ u).trans (add_le_add hy (mul_le_mul_of_nonneg_right hc hH))
    nlinarith only [e, mul_nonneg hM hl, hH]
  simp only [fixedTransportCommutator, _root_.sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.flip_apply]
  change ‖∑ i : Fin 3, (a.val (.inr i) : ℝ) *
      ⟪J K (u.plainComponent (transportComponentIndex a i)), J K z⟫‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 3, (a.val (.inr i) : ℝ) * (A ^ 2 * (1 + M) * (l + H) * D z) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : a.val (.inr i) = 0
      · simp [hi]
      have H₁ := (hJ (u.plainComponent (transportComponentIndex a i))).trans
        (mul_le_mul_of_nonneg_left (h i hi) hA)
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul H₁ (hJ z) (norm_nonneg _) (by positivity)).trans_eq (by ring))) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring
private def selectedMaterial {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n)) (u : W K n ℓ) : ℝ :=
  if ha : (∑ i, spatialPartIndex a.val i) < n then
    ⟪weightedMacroMaterialSource hK (fun _ _ => hℓ) a ha u, J K (v hK hℓ a u)⟫ else 0
/-- The physical source work and the macroscopic transport correction in (4.8). -/
def fixedSelectedWork {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (F : FixedComponentForms hK ℓ ℓ a) (u : W K n ℓ) : ℝ :=
  F.source le_rfl u (v hK hℓ a u) - selectedMaterial hK hℓ a u
/-- The selected work is the component source pairing with the macroscopic material
derivative subtracted when the selected test is microscopic. -/
theorem fixedSelectedWork_eq {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (a : Ix (I n n))
    (F : FixedComponentForms hK ℓ ℓ a) (u : W K n ℓ) :
    fixedSelectedWork hK hℓ a F u = F.source le_rfl u (v hK hℓ a u) -
      if ha : (∑ i, spatialPartIndex a.val i) < n then
        ⟪weightedMacroMaterialSource hK (fun _ _ => hℓ) a ha u, J K (v hK hℓ a u)⟫ else 0 :=
  rfl
/-- Coercivity on the selected weighted component, with only lower velocity ranks and
spatial dissipation as remainders. -/
private theorem exists_fixedSelectedLinearized_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (a : Ix (I n n)) (F : FixedComponentForms hK ℓ ℓ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let z := v hK hℓ a u
      let d (b : Ix (I n n)) := fixedSelectedDissipation hK hℓ b u
      (1 / 20 : ℝ) * d a ≤ F.L .first u z + F.L .second u z +
        C * ((∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0) +
        S hK hℓ u ^ 2) := by
  obtain ⟨A, hA, hL⟩ := exists_fixedLinearizedComponent_coercive hK hℓ a
    (F.L .first) (F.L .second) (F.linear_core .first) (F.linear_core .second)
  let k := (Fintype.card (Ix (I n n)) : ℝ)
  let below := (∑ i, spatialPartIndex a.val i) < n
  let m (u : W K n ℓ) : W K n ℓ := weightedMicroPart hK (fun _ _ => hℓ) u
  let y (u : W K n ℓ) : W K n ℓ := if below then m u else u
  have hy (u : W K n ℓ) : (y u).plainComponent a = v hK hℓ a u := by
    change (y u).plainComponent a = weightedCollisionComponent hK (fun _ _ => hℓ) a u
    unfold y weightedCollisionComponent below
    split_ifs <;> rfl
  have hOrder : ¬ below → velocityOrder a.val = 0 := fun h => by
    have he := a.property.1
    rw [Fintype.sum_sum_type] at he
    change (∑ i, spatialPartIndex a.val i) + velocityOrder a.val ≤ n at he
    dsimp [below] at h
    omega
  choose E hE hLower using fun b : Ix (I n n) =>
    hK.exists_microComponentCollisionNorm_le_selected hn (fun _ _ => hℓ) b
  let U := ∑ b, E b
  have hU : 0 ≤ U := sum_nonneg fun b _ => hE b
  have hSpatial : ∃ N : ℝ, 0 ≤ N ∧ ∀ u : W K n ℓ,
      (if velocityOrder a.val = 0 then
        D ((restrictFixedDissipation hK hℓ (y u)).plainComponent a) else 0) ≤ N * S hK hℓ u := by
    by_cases h₀ : velocityOrder a.val = 0
    · let b : Ix (I n 0) := ⟨a.val, a.property.1, h₀.le⟩
      have hb : spatialInclusion b = a := Subtype.ext rfl
      by_cases ha : below
      · refine ⟨1, zero_le_one, fun u => ?_⟩
        rw [if_pos h₀, show y u = m u by simp [y, ha], ← hb,
          spatialRestriction_plainComponent hK hℓ, one_mul]
        change D ((R hK hℓ (m u)).plainComponent b) ≤ _
        rw [spatialDissipationRestriction_weightedMicroPart]
        exact ((phaseCollisionNorm_plainComponent _ b).le.trans
          (PiLp.norm_apply_le _ b)).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      · have hb₀ : spatialPartIndex b.val ≠ 0 := fun e =>
          ha (by simpa only [below, b, e, Pi.zero_apply, sum_const_zero] using hn)
        obtain ⟨N, hN, he⟩ := hK.exists_spatialComponentCollisionNorm_le b hb₀
        refine ⟨N, hN, fun u => ?_⟩
        rw [if_pos h₀, show y u = u by simp [y, ha], ← hb,
          spatialRestriction_plainComponent hK hℓ]
        exact he (R hK hℓ u)
    · exact ⟨0, le_rfl, fun u => by simp [h₀]⟩
  obtain ⟨N, hN, hNS⟩ := hSpatial
  refine ⟨2 * A * (k + U ^ 2 + N ^ 2), by positivity, fun u => ?_⟩
  intro z₀ d
  let H := S hK hℓ u
  let l := ∑ b : Ix (I n n),
    if velocityOrder b.val < velocityOrder a.val then D (v hK hℓ b u) else 0
  let L := ∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0
  let z := v hK hℓ a u
  let q := D z
  have hl : 0 ≤ l := sum_nonneg fun _ _ => by
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  have hL₀ : 0 ≤ L := sum_nonneg fun _ _ => by
    split_ifs with h <;> first | exact (sq_nonneg _) | exact le_rfl
  have hlL : l ^ 2 ≤ k * L :=
    sq_sum_lowerComponents_le (fun b : Ix (I n n) => velocityOrder b.val) (velocityOrder a.val)
      (fun b => D (v hK hℓ b u))
  have hH := spatialDissipationSum_nonneg hK (R hK hℓ u)
  have hLy : fixedLowerCollisionNorm (velocityOrder a.val) (y u) ≤ l + U * H := by
    by_cases ha : below
    · rw [show y u = m u by simp [y, ha], fixedLowerCollisionNorm]
      simp only [l, U, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      split_ifs
      · exact hLower b u
      · exact add_nonneg le_rfl (mul_nonneg (hE b) hH)
    · simp only [fixedLowerCollisionNorm, l, hOrder ha, Nat.not_lt_zero, if_false,
        Finset.sum_const_zero, zero_add]
      exact mul_nonneg hU hH
  have hsumL : F.L .first (y u) z + F.L .second (y u) z =
      F.L .first u z + F.L .second u z := by
    by_cases ha : below
    · rw [show y u = m u by simp [y, ha]]
      have e := fixedLinearizedDerivative_macro_eq_zero hK (hhard.trilinear_range hK) hℓ
        a F.L F.linear_core u z
      simp only [m, weightedMicroPart, sub_apply,
        ContinuousLinearMap.id_apply, map_sub] at ⊢
      linarith only [e]
    · simp [y, ha]
  have hLin := hL (y u)
  dsimp only at hLin
  rw [hy, hsumL] at hLin
  have leL : fixedLowerCollisionNorm (velocityOrder a.val) (y u) ^ 2 ≤
      2 * (k * L + U ^ 2 * H ^ 2) :=
    (pow_le_pow_left₀ (sum_nonneg fun b _ => by
      split_ifs <;> first | exact norm_nonneg _ | exact le_rfl) hLy 2).trans (by
      nlinarith only [hlL, sq_nonneg (l - U * H)])
  have leR := pow_le_pow_left₀ (show 0 ≤ (if velocityOrder a.val = 0 then
    D ((restrictFixedDissipation hK hℓ (y u)).plainComponent a) else 0) by
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl) (hNS u) 2
  change (1 / 20 : ℝ) * q ^ 2 ≤ _ + _ + 2 * A * (k + U ^ 2 + N ^ 2) * (L + H ^ 2)
  nlinarith only [hLin, mul_le_mul_of_nonneg_left (add_le_add leL leR) hA,
    mul_nonneg (show 0 ≤ 2 * A * (U ^ 2 + N ^ 2) by positivity) hL₀,
    mul_nonneg (show 0 ≤ A * k by positivity) (sq_nonneg H),
    mul_nonneg (show 0 ≤ A * N ^ 2 by positivity) (sq_nonneg H)]
private theorem selected_work_combine {A B C h q e n L₁ L₂ t m : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hLin : (1 / 20 : ℝ) * q ^ 2 ≤ L₁ + L₂ + A * h)
    (hNL : n ≤ C * e) (hTr : -t - m ≤ (1 / 40 : ℝ) * q ^ 2 + B * h) :
    n - L₁ - L₂ - t - m + (1 / 40 : ℝ) * q ^ 2 ≤ (A + B + C) * (h + e) := by
  nlinarith only [hLin, hNL, hTr, mul_nonneg hA he, mul_nonneg hB he,
    mul_nonneg hC hh]
private theorem exists_fixedSelectedTransport_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ)
    (a : Ix (I n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let d (b : Ix (I n n)) := fixedSelectedDissipation hK hℓ b u;
      -fixedTransportCommutator a u (v hK hℓ a u) - selectedMaterial hK hℓ a u ≤
        (1 / 40 : ℝ) * d a + C *
          ((∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0) +
            S hK hℓ u ^ 2) := by
  obtain ⟨B, hB, hT⟩ := exists_fixedTransportWork_le hK hhard hℓ a
  let k := (Fintype.card (Ix (I n n)) : ℝ)
  let below := (∑ i, spatialPartIndex a.val i) < n
  have hMaterial : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : W K n ℓ,
      ‖selectedMaterial hK hℓ a u‖ ≤ M * S hK hℓ u * D (v hK hℓ a u) := by
    by_cases ha : below
    · obtain ⟨M, hM, h⟩ := hK.exists_weightedMacroMaterialSource_le (fun _ _ => hℓ) a ha
      exact ⟨M, hM, fun u => by unfold selectedMaterial; rw [dif_pos ha]; exact h u _⟩
    · exact ⟨0, le_rfl, fun u => by simp [selectedMaterial, ha, below]⟩
  obtain ⟨M, hM, hMS⟩ := hMaterial
  refine ⟨20 * (B + M) ^ 2 * (k + 1), by positivity, fun u => ?_⟩
  intro d
  let H := S hK hℓ u
  let l := ∑ b : Ix (I n n),
    if velocityOrder b.val < velocityOrder a.val then D (v hK hℓ b u) else 0
  let L := ∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0
  let z := v hK hℓ a u
  let q := D z
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hl : 0 ≤ l := sum_nonneg fun _ _ => by
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  have hL₀ : 0 ≤ L := sum_nonneg fun _ _ => by
    split_ifs with h <;> first | exact (sq_nonneg _) | exact le_rfl
  have hlL : l ^ 2 ≤ k * L :=
    sq_sum_lowerComponents_le (fun b : Ix (I n n) => velocityOrder b.val) (velocityOrder a.val)
      (fun b => D (v hK hℓ b u))
  have hT' : -fixedTransportCommutator a u z ≤ B * (l + H) * q :=
    (neg_le_abs _).trans (hT u z)
  have hM' : -selectedMaterial hK hℓ a u ≤ M * H * q :=
    (neg_le_abs _).trans (hMS u)
  have hYoung := component_young (x := (B + M) * (l + H)) (y := q)
    (ε := 1 / 40) (by norm_num)
  have hY' : (B + M) * (l + H) * q ≤ (1 / 40 : ℝ) * q ^ 2 +
      20 * (B + M) ^ 2 * (k + 1) * (L + H ^ 2) := by
    have e : (l + H) ^ 2 ≤ 2 * (k + 1) * (L + H ^ 2) := by
      nlinarith only [hlL, sq_nonneg (l - H), hL₀, mul_nonneg (show 0 ≤ k from Nat.cast_nonneg _)
        (sq_nonneg H)]
    norm_num at hYoung
    nlinarith only [hYoung, mul_le_mul_of_nonneg_left e
      (show 0 ≤ 10 * (B + M) ^ 2 by positivity)]
  exact ((add_le_add hT' hM').trans (by
    nlinarith only [mul_nonneg (mul_nonneg hM hl) (show 0 ≤ D z from norm_nonneg _)])).trans hY'
private theorem selected_nonlinear_le {N A e q h : ℝ}
    (hA : 0 ≤ A) (he : 0 ≤ e) (hq : q ≤ h) (hN : |N| ≤ A * e * (q + h)) :
    N ≤ (2 * A) * (e * h) := by
  calc
    _ ≤ |N| := le_abs_self _
    _ ≤ A * e * (q + h) := hN
    _ ≤ A * e * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq]) (mul_nonneg hA he)
    _ = _ := by ring

private theorem exists_fixedSelectedNonlinear_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (a : Ix (I n n)) (F : FixedComponentForms hK ℓ ℓ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      F.Q u u (v hK hℓ a u) ≤ C * (‖u.toEnergy‖ *
        (S hK hℓ u ^ 2 + ∑ b, fixedSelectedDissipation hK hℓ b u)) := by
  obtain ⟨C, hC, hQ⟩ := exists_fixedNonlinearWork_le hK hℓ hn F
  refine ⟨2 * C, mul_nonneg zero_le_two hC, fun u => ?_⟩
  let z := v hK hℓ a u
  let q := D z ^ 2
  let H := S hK hℓ u ^ 2
  let d (b : Ix (I n n)) := fixedSelectedDissipation hK hℓ b u
  have hz : q ≤ ∑ b, d b := single_le_sum (f := d) (fun b _ => sq_nonneg _) (mem_univ a)
  have hh : q ≤ H + ∑ b, d b := hz.trans (le_add_of_nonneg_left (sq_nonneg _))
  have h : |F.Q u u z| ≤ C * ‖u.toEnergy‖ * (q + (H + ∑ b, d b)) := by
    rw [← add_assoc, ← Real.norm_eq_abs]
    exact hQ u z
  exact selected_nonlinear_le hC (norm_nonneg _) hh h

/-- The linearized, transport, and nonlinear estimates for a selected weighted component.
The triangular loss involves strictly fewer velocity derivatives. -/
theorem exists_fixedSelectedWork_le {K : CollisionKernel 3} {s γ ℓ : ℝ} {n : ℕ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (a : Ix (I n n)) (F : FixedComponentForms hK ℓ ℓ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n ℓ,
      let d (b : Ix (I n n)) := fixedSelectedDissipation hK hℓ b u
      fixedSelectedWork hK hℓ a F u + (1 / 40 : ℝ) * d a ≤ C *
        ((∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0) +
          S hK hℓ u ^ 2 + ‖u.toEnergy‖ * (S hK hℓ u ^ 2 + ∑ b, d b)) := by
  obtain ⟨A, hA, hL⟩ := exists_fixedSelectedLinearized_le hK hhard hℓ hn a F
  obtain ⟨B, hB, hT⟩ := exists_fixedSelectedTransport_le hK hhard hℓ a
  obtain ⟨C, hC, hQ⟩ := exists_fixedSelectedNonlinear_le hK hℓ hn a F
  refine ⟨A + B + C, by positivity, fun u => ?_⟩
  intro d
  let H := S hK hℓ u
  let L := ∑ b, if velocityOrder b.val < velocityOrder a.val then d b else 0
  let z := v hK hℓ a u
  let q := D z
  have hL₀ : 0 ≤ L := sum_nonneg fun _ _ => by
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hLin := hL u
  change (1 / 20 : ℝ) * q ^ 2 ≤ F.L .first u z + F.L .second u z + A * (L + H ^ 2) at hLin
  have hER : 0 ≤ ‖u.toEnergy‖ * (H ^ 2 + ∑ b, d b) := by
    exact mul_nonneg (norm_nonneg _) (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  have hr : restrictFixedDissipation hK (n := n) (r := ℓ) le_rfl u = u :=
    PhaseDissipationSpace.toEnergy_injective (PhaseSobolevSpace.ext_ae
      (dissipationRestriction_representative hK _ _ u))
  have he := selected_work_combine hA hB hC
    (add_nonneg hL₀ (sq_nonneg H)) hER hLin (hQ u) (hT u)
  change fixedSelectedWork hK hℓ a F u + (1 / 40 : ℝ) * q ^ 2 ≤
    (A + B + C) * (L + H ^ 2 + ‖u.toEnergy‖ * (H ^ 2 + ∑ b, d b))
  simpa only [fixedSelectedWork, FixedComponentForms.source, hr, sub_apply, z] using he
end KineticTheory.Boltzmann.AMUXY.AA

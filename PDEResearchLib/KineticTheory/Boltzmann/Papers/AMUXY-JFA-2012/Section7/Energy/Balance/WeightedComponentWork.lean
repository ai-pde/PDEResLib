import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.SelectedLinearized
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.ProjectedTrilinearMixed
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Nonlinear.MacroTrilinear
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Projection.MacroComponentSourceBound
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.SolutionEnergy

/-! # Bounds for the signed component energy work in (6.12)

This file proves the pointwise estimate behind (6.16) (p. 1006) for one selected component `v`. The
work is the right-hand side of the energy identity:
`Γ(u, u, v) - L₁-part - L₂-part - K₂ - (material source, v)`. The paper's terms correspond as
follows.

* `K₁` (nonlinear, (6.13)): `exists_weightedComponentNonlinear_le`, from the mixed bounds of
  Proposition 4.7 (`Energy/Nonlinear/`).
* `K₂` (transport commutator) and the macroscopic material source (part of `K₃`):
  `exists_weightedTransportWork_le`.
* `K₄`, `K₅` (linearized, (6.15) and Lemma 6.6) and the coercive dissipation `D`:
  `Energy/Linearized/SelectedLinearized.lean`.

## Main definitions and results

* `ModifiedComponentForms`: the three continuous differentiated collision forms for one component,
  with the sharp bound of Proposition 4.7.
* `ModifiedComponentForms.work`: the work.
* `IsPowerLawNonCutoff.exists_weightedComponentWork_bound`:
  `work + (1/40) |||v|||² ≤ C (l² + S² + ‖u‖_{H̃} (d + S²))`. Here `l` is the lower-rank collision
  norm, `S` the spatial dissipation and `d` the sum of all selected dissipations.
-/

open PDEResLib
open scoped RealInnerProductSpace

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "P" => PlainCollisionGraph
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "J" => plainFieldL2
local notation "D" => phaseCollisionNorm
local notation "X" => smoothCollisionCore
local notation "pw" => modifiedWeightExponent

/-! ### The component forms and the work -/

/-- The component forms of the physical linearized and nonlinear collision operators for one index
`a`, defined on the smooth core by the differentiated pairings, together with the sharp nonlinear
bound of Proposition 4.7. -/
structure AMUXY.JFA.ModifiedComponentForms {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} (ℓ : ℝ) (a : Ix (derivativeOrders n n)) where
  /-- Differentiated linear collision form with the Maxwellian factor in the first slot. -/
  first : W K n s γ ℓ →L[ℝ] P K →L[ℝ] ℝ
  /-- Differentiated linear collision form with the Maxwellian factor in the second slot. -/
  second : W K n s γ ℓ →L[ℝ] P K →L[ℝ] ℝ
  /-- Differentiated quadratic collision form for this weighted component. -/
  nonlinear : W K n s γ ℓ →L[ℝ] W K n s γ ℓ →L[ℝ] P K →L[ℝ] ℝ
  /-- On the smooth core, `first` is the differentiated pairing with `√μ` in the first slot. -/
  first_core : ∀ f h : X, first (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
    (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.first.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h
  /-- On the smooth core, `second` is the differentiated pairing with `√μ` in the second slot. -/
  second_core : ∀ f h : X, second (hK.smoothGraphLinear n |2 * s + γ| ℓ f)
    (hK.smoothGraphLinear 0 0 0 h) =
      FixedCollisionInput.second.derivativeComponentCore hK a.val (pw s γ ℓ a.val) f h
  /-- On the smooth core, `nonlinear` is the differentiated background pairing, with the weight and
  the derivative moved onto the test. -/
  nonlinear_core : ∀ f g h : X, let lift := hK.smoothGraphLinear n |2 * s + γ| ℓ
    nonlinear (lift f) (lift g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
      phaseBackgroundPairing K (maxwellianDerivative []) f g
        (smoothPhaseDerivatives (phaseBracketMul (pw s γ ℓ a.val) h) a.val)
  /-- The bound of Proposition 4.7: `C (‖u‖_{H̃} ‖v‖_{B̃} + ‖u‖_{B̃} ‖v‖_{H̃}) ‖z‖_{B⁰}`. -/
  nonlinear_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v z,
    ‖nonlinear u v z‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D z

/-- Construct all the continuous component pairings, by the forms of Propositions 4.5, 4.7 and 4.8.
-/
theorem NonCutoff.IsPowerLawNonCutoff.nonempty_modifiedComponentForms
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} (hn : 4 ≤ n) {ℓ : ℝ} (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) : Nonempty (ModifiedComponentForms hK ℓ a) := by
  obtain ⟨A, hA⟩ := hK.exists_particleDerivativeForm hsoft (abs_nonneg _) hℓ a
  obtain ⟨B, hB⟩ := hK.exists_mixedDerivativeForm hsoft (abs_nonneg _) hℓ a
  obtain ⟨C, hC, Γ, hΓ, hΓ₀⟩ := hK.exists_weightedCollisionDerivativeForm_global
    hsoft hβ hn (abs_nonneg _) hℓ a
  exact ⟨⟨A, B, Γ, hA, hB, hΓ₀, C, hC, hΓ⟩⟩

/-- The macroscopic material contribution `weightedMacroMaterialSource` at index `a`. It occurs
strictly below the top spatial order and is zero at `|α| = N`. -/
def AMUXY.JFA.weightedComponentMaterial
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    W K n s γ ℓ →L[ℝ] PhaseL2 3 3 :=
  if ha : (∑ i, spatialPartIndex a.val i) < n then
    weightedMacroMaterialSource hK (modifiedWeight_nonneg_of_spatialIndex hℓ) a ha
  else 0

/-- The right-hand side of the squared component energy identity before integration in time and the
factor of two: `Γ(u, u, v) - L₁(u, v) - L₂(u, v) - K₂(u, v) - (material source, v)` for the selected
component `v`. -/
def AMUXY.JFA.ModifiedComponentForms.work {K : CollisionKernel 3} {s γ ℓ : ℝ}
    {hK : IsPowerLawNonCutoff K s γ} {n : ℕ} {a : Ix (derivativeOrders n n)}
    (B : ModifiedComponentForms hK ℓ a) (hℓ : (n : ℝ) ≤ ℓ) (u : W K n s γ ℓ) : ℝ :=
  let v := weightedCollisionComponent hK (modifiedWeight_nonneg_of_spatialIndex hℓ) a u
  B.nonlinear u u v - B.first u v - B.second u v - componentTransportCommutator hK a u v -
    ⟪weightedComponentMaterial hK hℓ a u, J K v⟫

/-! ### Bounds for the parts of the work -/

/-- The material source paired with a collision test is bounded by the spatial dissipation sum times
the collision norm of the test. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedComponentMaterial_le
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : W K n s γ ℓ) (v : P K),
      let hp := modifiedWeight_nonneg_of_spatialIndex hℓ
      ‖⟪weightedComponentMaterial hK hℓ a u, J K v⟫‖ ≤
        B * spatialDissipationSum hK (spatialDissipationRestriction hK hp u) * D v := by
  unfold weightedComponentMaterial
  split_ifs with ha
  · exact hK.exists_weightedMacroMaterialSource_le (modifiedWeight_nonneg_of_spatialIndex hℓ) a ha
  · exact ⟨0, le_rfl, fun u v => by simp⟩

/-- The full microscopic collision norm is controlled by the sum of the selected weighted diagonals
and the spatial dissipation. It sums `exists_microComponentCollisionNorm_le_selected` over the
components, using `phaseCollisionNorm_sq_eq_sum` and `(x + y)² ≤ 2x² + 2y²`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedMicroCollisionNorm_sq_le_selected
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} (hn : 0 < n) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : W K n s γ ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex hℓ
      let S := spatialDissipationSum hK (spatialDissipationRestriction hK hp u)
      D (weightedMicroPart hK hp u) ^ 2 ≤
        2 * (∑ a, D (weightedCollisionComponent hK hp a u) ^ 2) + B * S ^ 2 := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  choose C hC hB using fun a : Ix (derivativeOrders n n) =>
    hK.exists_microComponentCollisionNorm_le_selected hn hp a
  refine ⟨∑ a, 2 * C a ^ 2, Finset.sum_nonneg (fun a _ => by positivity), fun u => ?_⟩
  intro _ S
  rw [phaseCollisionNorm_sq_eq_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let d := D (weightedCollisionComponent hK hp a u)
  have h := pow_le_pow_left₀ (norm_nonneg _) (hB a u) 2
  change D ((weightedMicroPart hK hp u).plainComponent a) ^ 2 ≤ (d + C a * S) ^ 2 at h
  nlinarith only [h, sq_nonneg (d - C a * S)]

/-- The two macroscopic and microscopic bounds in (6.13) give a nonlinear work bound with a small
full energy factor: `Γ(u, u, v) ≤ C ‖u‖_{H̃} (d + S²)`. Writing `u = P u + (I - P) u`, the
macro–macro part is bounded by `exists_projectedTrilinearMacro_le` (the term `K₁₁₁`) and the rest by
`exists_projectedTrilinearMixed_le` (`K₁₁₂`, `K₁₂₁`, `K₁₂₂`). The microscopic collision norm is then
bounded by `exists_weightedMicroCollisionNorm_sq_le_selected`. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedComponentNonlinear_le
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} (hn : 4 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) (F : ModifiedComponentForms hK ℓ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n s γ ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      let r := spatialDissipationRestriction hK hp u
      let v := weightedCollisionComponent hK hp a u
      let S := spatialDissipationSum hK r
      let d := ∑ b, D (weightedCollisionComponent hK hp b u) ^ 2
      F.nonlinear u u v ≤ C * ‖u.toEnergy‖ * (d + S ^ 2) := by
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  obtain ⟨A, hA, hP⟩ := hK.exists_projectedTrilinearMacro_le hsoft hβ
    (by omega) (abs_nonneg _) hℓ hp a F.nonlinear F.nonlinear_core
  obtain ⟨b, hb, hb'⟩ := F.nonlinear_bound
  obtain ⟨B, hB, hQ⟩ := hK.exists_projectedTrilinearMixed_le hsoft hβ hn
    (abs_nonneg _) hℓ hp a F.nonlinear hb hb' F.nonlinear_core
  obtain ⟨C, hC, hD⟩ := hK.exists_weightedMicroCollisionNorm_sq_le_selected (by omega) hℓ
  let R := spatialEnergyRestriction hp (M := n)
  refine ⟨(A * ‖R‖ + B) * (3 + C), by positivity, fun u => ?_⟩
  intro _ r v S d
  let m := weightedMacroPart hK hp u
  let y := weightedMicroPart hK hp u
  have hd : D v ^ 2 ≤ d := Finset.single_le_sum (f := fun b =>
    D (weightedCollisionComponent hK hp b u) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hnD : 0 ≤ d := (sq_nonneg _).trans hd
  have hS₀ : 0 ≤ S := spatialDissipationSum_nonneg hK r
  have hG : (spatialMacroCoefficientGradient r).toReal ≤ S :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hE : ‖r.toEnergy‖ ≤ ‖R‖ * ‖u.toEnergy‖ :=
    (congrArg norm (spatialDissipationRestriction_toEnergy hK hp u)).le.trans (R.le_opNorm _)
  have hN : ‖F.nonlinear m m v‖ ≤ A * (‖R‖ * ‖u.toEnergy‖) * S * D v :=
    (hP u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hE hA) hG ENNReal.toReal_nonneg
        (by positivity)) (norm_nonneg _))
  have hMix : ‖F.nonlinear u u v - F.nonlinear m m v‖ ≤
      B * ‖u.toEnergy‖ * D y * D v := hQ u v
  have h1 : S * D v ≤ d + S ^ 2 := by
    nlinarith only [sq_nonneg (S - D v), hd, sq_nonneg S, sq_nonneg (D v)]
  have h2 : D y * D v ≤ (3 + C) * (d + S ^ 2) := by
    have h := hD u
    change D y ^ 2 ≤ 2 * d + C * S ^ 2 at h
    nlinarith only [h, hd, sq_nonneg (D y - D v), hnD, sq_nonneg S, mul_nonneg hC hnD,
      mul_nonneg hC (sq_nonneg S)]
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ A * ‖R‖ * ‖u.toEnergy‖ by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ B * ‖u.toEnergy‖ by positivity)
  have h5 := mul_nonneg (show 0 ≤ A * ‖R‖ * ‖u.toEnergy‖ * (2 + C) by positivity)
    (add_nonneg hnD (sq_nonneg S))
  nlinarith only [(le_abs_self _).trans hN, (le_abs_self _).trans hMix, h3, h4, h5]

/-- The two transport errors (`K₂` and the material source) consume an arbitrarily small part
`(1/40) |||v|||²` of the selected diagonal, plus a fixed lower-rank and spatial error. `K₂` is
bounded by `exists_selectedTransportBound` and the material source by
`exists_weightedComponentMaterial_le`. `component_young` then splits the products. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedTransportWork_le
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n s γ ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      let r := spatialDissipationRestriction hK hp u
      let v := weightedCollisionComponent hK hp a u
      let l := selectedLowerCollisionNorm hK hℓ a u
      let S := spatialDissipationSum hK r
      (-componentTransportCommutator hK a u v -
        ⟪weightedComponentMaterial hK hℓ a u, J K v⟫) ≤
        (1 / 40 : ℝ) * D v ^ 2 + C * (l ^ 2 + S ^ 2) := by
  obtain ⟨A, hA, hT⟩ := hK.exists_selectedTransportBound hsoft hℓ
  obtain ⟨B, hB, hM⟩ := hK.exists_weightedComponentMaterial_le hℓ a
  refine ⟨80 * (A + B) ^ 2, by positivity, fun u => ?_⟩
  intro _ r v l S
  have hT' : -componentTransportCommutator hK a u v ≤ A * (l + S) * D v :=
    (neg_le_abs _).trans (hT a u v)
  have hM' : -⟪weightedComponentMaterial hK hℓ a u, J K v⟫ ≤ B * S * D v :=
    (neg_le_abs _).trans (hM u v)
  have hl : 0 ≤ l := Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hd : 0 ≤ D v := norm_nonneg _
  have hY := component_young (x := (A + B) * (l + S)) (y := D v)
    (ε := 1 / 40) (by norm_num)
  norm_num at hY
  have hSq := mul_le_mul_of_nonneg_left (sq_nonneg (l - S)) (sq_nonneg (A + B))
  nlinarith only [hT', hM', hY, hSq, mul_nonneg (mul_nonneg hB hl) hd]

/-- Pointwise (6.12), with the triangular lower-rank errors of (6.16) and with the nonlinear term
carrying a small energy factor. The nonlinear part comes from
`exists_weightedComponentNonlinear_le`, the transport part from `exists_weightedTransportWork_le`,
and the linearized part from `exists_selectedLinearized_coercive` (which gives `(1/20) |||v|||²`).
The two forms act on the selected component because they cancel on the macroscopic part. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedComponentWork_bound
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) (F : ModifiedComponentForms hK ℓ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W K n s γ ℓ,
      let hp := modifiedWeight_nonneg_of_spatialIndex hℓ
      let r := spatialDissipationRestriction hK hp u
      let v := weightedCollisionComponent hK hp a u
      let l := selectedLowerCollisionNorm hK hℓ a u
      let S := spatialDissipationSum hK r
      let d := ∑ b, D (weightedCollisionComponent hK hp b u) ^ 2
      F.work hℓ u + (1 / 40 : ℝ) * D v ^ 2 ≤
        C * (l ^ 2 + S ^ 2 + ‖u.toEnergy‖ * (d + S ^ 2)) := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by
    linarith [(le_max_right (-3 : ℝ) (-3 / 2 - 2 * s)).trans_lt hγ]
  obtain ⟨A, hA, hL⟩ := hK.exists_selectedLinearized_coercive hsoft hγ (by omega) hℓ a
    F.first F.second F.first_core F.second_core
  obtain ⟨B, hB, hT⟩ := hK.exists_weightedTransportWork_le hsoft hℓ a
  obtain ⟨C, hC, hN⟩ := hK.exists_weightedComponentNonlinear_le hsoft hβ hn hℓ a F
  refine ⟨A + B + C, by positivity, fun u => ?_⟩
  intro hp r v l S d
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : _ ≤ F.first u v + F.second u v + A * (l ^ 2 + S ^ 2) := hL u
  have h₂ : _ ≤ (1 / 40 : ℝ) * D v ^ 2 + B * (l ^ 2 + S ^ 2) := hT u
  have h₃ : F.nonlinear u u v ≤ C * ‖u.toEnergy‖ * (d + S ^ 2) := hN u
  have he : 0 ≤ ‖u.toEnergy‖ * (d + S ^ 2) := by positivity
  change F.nonlinear u u v - F.first u v - F.second u v - componentTransportCommutator hK a u v -
    ⟪weightedComponentMaterial hK hℓ a u, J K v⟫ + _ ≤ _
  nlinarith only [h₁, h₂, h₃, mul_nonneg hC (add_nonneg (sq_nonneg l) (sq_nonneg S)),
    mul_nonneg (add_nonneg hA hB) he]

end KineticTheory.Boltzmann

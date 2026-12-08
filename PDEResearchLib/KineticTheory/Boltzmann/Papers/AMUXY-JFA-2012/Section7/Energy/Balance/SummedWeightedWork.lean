import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedComponentWork

/-! # Summing (6.16) with positive coefficients

This file carries out the combination step after (6.16) on p. 1006. `WeightedComponentWork.lean`
bounds the work of one selected component by its own dissipation with a favorable sign, plus
lower-rank dissipation, spatial dissipation and a nonlinear term with a small energy factor. Summing
with the triangular weights of `DissipationHierarchy.lean` absorbs the lower-rank terms. A small cap
on `‖u‖_{H̃}` absorbs the nonlinear term. What remains is a multiple of the spatial macro–micro
dissipation `D_N` of Section 6.1, which the unweighted energy inequality pays for.

## Main result

* `IsPowerLawNonCutoff.exists_summedWeightedComponentWork_le`: `∑ₐ ηₐ workₐ(u) ≤ B D_N(u)` when
  `‖u‖_{H̃} ≤ cap`.

## Implementation notes

The constants are chosen in the order: first the component bounds `C_a`, then the triangular weights
`η`, and finally the cap `1/(80 (1 + a))`, where `a` collects `C_a` and `η`.
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "Ix" => PhaseDerivativeIndex
local notation "W" => fun K n s γ ℓ => MixedDerivativeGraph K n |2 * s + γ| ℓ
local notation "D" => phaseCollisionNorm

/-- The small-data cap `1/(80(1 + a))` is at most one and bounds the nonlinear contribution
`a · cap ≤ 1/80` to absorption. -/
private theorem AMUXY.JFA.weightedWork_cap_le {a : ℝ} (ha : 0 ≤ a) :
    let cap := 1 / (80 * (1 + a))
    cap ≤ 1 ∧ a * cap ≤ 1 / 80 := by
  intro cap
  constructor
  · dsimp only [cap]
    exact (div_le_one (by positivity)).2 (by linarith)
  · dsimp only [cap]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 80 * (1 + a))).2
    ring_nf
    linarith

/-- Arithmetic step: keep the coefficient bound outside the component energy estimate while using
the small energy cap on the quadratic term. -/
private theorem AMUXY.JFA.weightedWork_component_rhs_le
    {C A N L S p u cap dTotal : ℝ} (hA : 0 ≤ A) (hCa : C ≤ A)
    (h₁ : p ^ 2 ≤ N * L) (hun : 0 ≤ u) (hu : u ≤ cap) (hD : 0 ≤ dTotal) (hcap : cap ≤ 1)
    {B : ℝ} (h₄ : S ^ 2 ≤ 2 * B) :
    C * (p ^ 2 + S ^ 2 + u * (dTotal + S ^ 2)) ≤
      A * (N * L + 4 * B + cap * dTotal) := by
  have h₂ := mul_le_mul_of_nonneg_right hu (add_nonneg hD (sq_nonneg S))
  have h₃ := mul_le_mul_of_nonneg_right hcap (sq_nonneg S)
  refine mul_le_mul hCa ?_ (by positivity) hA
  nlinarith only [h₁, h₂, h₃, h₄]

/-- A positive combination of the weighted energy work is bounded by the spatial dissipation when
the full modified Sobolev norm is small. The proof applies `exists_weightedComponentWork_bound` to
every index. It sums with the weights of `exists_positive_dissipationWeights`, which absorb the
lower ranks `l²` into the diagonals `(1/40) |||v|||²`, and takes the cap so small that the nonlinear
terms are absorbed too. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_summedWeightedComponentWork_le
    {K : CollisionKernel 3} {s γ ℓ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hγ : max (-3) (-3 / 2 - 2 * s) < γ) {n : ℕ} (hn : 4 ≤ n) (hℓ : (n : ℝ) ≤ ℓ)
    (F : (a : Ix (derivativeOrders n n)) → ModifiedComponentForms hK ℓ a) :
    ∃ (η : Ix (derivativeOrders n n) → ℝ) (cap B : ℝ),
      (∀ a, 0 < η a) ∧ 0 < cap ∧ 0 ≤ B ∧ ∀ u : W K n s γ ℓ,
      ‖u.toEnergy‖ ≤ cap →
      let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
      ∑ a, η a * (F a).work hℓ u ≤
        B * spatialMacroMicroDissipation (spatialDissipationRestriction hK hp u) := by
  let I := Ix (derivativeOrders n n)
  let rank (a : I) := velocityOrder a.val
  let hp := modifiedWeight_nonneg_of_spatialIndex (s := s) (γ := γ) hℓ
  choose C hC hBound using fun a : I => hK.exists_weightedComponentWork_bound hsoft hγ hn hℓ a (F a)
  let A := ∑ a, C a
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => hC a
  let R := A * (Fintype.card I : ℝ)
  have hR : 0 ≤ R := by positivity
  obtain ⟨η, hη, hAbs⟩ :=
    exists_positive_dissipationWeights rank (c := 1 / 40) (by norm_num) hR
  let e := ∑ a, η a
  let c := ∑ a, (η a)⁻¹
  have he : 0 ≤ e := Finset.sum_nonneg fun a _ => (hη a).le
  have hc : 0 ≤ c := Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hη a).le
  let cap := 1 / (80 * (1 + A * e * c))
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨hcap₁, hcap₂⟩ := weightedWork_cap_le (mul_nonneg (mul_nonneg hA he) hc)
  refine ⟨η, cap, 4 * A * e, hη, hcap, by positivity, fun u hu => ?_⟩
  let r := spatialDissipationRestriction hK hp u
  let S := spatialDissipationSum hK r
  let d (a : I) := D (weightedCollisionComponent hK hp a u) ^ 2
  let H := ∑ a, η a * d a
  let L (a : I) := ∑ b, if rank b < rank a then d b else 0
  have hd (a : I) : 0 ≤ d a := sq_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun a _ => mul_nonneg (hη a).le (hd a)
  have hL (a : I) : 0 ≤ L a := Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact hd b
    · exact le_rfl
  have hD : (∑ a, d a) ≤ c * H := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have ha : η a * d a ≤ H :=
      Finset.single_le_sum (f := fun b => η b * d b)
        (fun b _ => mul_nonneg (hη b).le (hd b)) (Finset.mem_univ a)
    exact (le_inv_mul_iff₀ (hη a)).2 (by simpa only [mul_comm (d a)] using ha)
  have hOne (a : I) : (F a).work hℓ u + (1 / 40 : ℝ) * d a ≤
      R * L a + 4 * A * spatialMacroMicroDissipation r + A * cap * ∑ b, d b := by
    have h := hBound a u
    change _ + (1 / 40 : ℝ) * d a ≤ C a *
      (selectedLowerCollisionNorm hK hℓ a u ^ 2 + S ^ 2 +
        ‖u.toEnergy‖ * ((∑ b, d b) + S ^ 2)) at h
    have hCa : C a ≤ A := Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ a)
    have h₁ : selectedLowerCollisionNorm hK hℓ a u ^ 2 ≤ (Fintype.card I : ℝ) * L a :=
      sq_sum_lowerComponents_le rank (rank a) (fun b => D (weightedCollisionComponent hK hp b u))
    have h₅ := weightedWork_component_rhs_le hA hCa h₁ (norm_nonneg u.toEnergy) hu
      (Finset.sum_nonneg (s := (Finset.univ : Finset I)) fun a _ => hd a) hcap₁
      (spatialDissipationSum_sq_le hK r)
    refine h.trans (h₅.trans_eq ?_)
    dsimp only [R]
    ring
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (hOne a) (hη a).le
  have hS₀ := hAbs d hd
  change (∑ a, η a * (R * L a)) ≤ (1 / 40 / 2 : ℝ) * H at hS₀
  have hSumL : (∑ a, η a * ((F a).work hℓ u + (1 / 40 : ℝ) * d a)) =
      (∑ a, η a * (F a).work hℓ u) + (1 / 40 : ℝ) * H := by
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (η _), ← Finset.mul_sum, H]
  have hSumR : (∑ a, η a * (R * L a + 4 * A * spatialMacroMicroDissipation r +
      A * cap * ∑ b, d b)) = (∑ a, η a * (R * L a)) +
        e * (4 * A * spatialMacroMicroDissipation r) + e * (A * cap * ∑ b, d b) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, e]
  rw [hSumL, hSumR] at hs
  have hErr : e * (A * cap * ∑ b, d b) ≤ (1 / 80 : ℝ) * H := by
    calc
      _ ≤ e * (A * cap * (c * H)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hD (by positivity)) he
      _ = (A * e * c * cap) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcap₂ hH
  change _ ≤ 4 * A * e * spatialMacroMicroDissipation r
  nlinarith only [hs, hS₀, hErr]

end KineticTheory.Boltzmann

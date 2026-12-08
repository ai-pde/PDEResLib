import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Balance.WeightedEnergyComponents

/-! # The selected energy is equivalent to the modified Sobolev norm

The combined energy `E₀(R₀ u) + ∑ₐ ηₐ ‖selected component a‖²` is equivalent to `‖u‖²_{H̃^N_ℓ}`, as
claimed for `ℰ_{N,ℓ}` on p. 1006. The upper bound is immediate. For the lower bound, each full
component is the selected component plus a macroscopic part. The macroscopic part is controlled by
the spatial energy `E₀`, since `P` is a finite-rank projection onto Gaussian profiles
(`norm_component_le_weightedEnergyComponent`).

## Main result

* `exists_weightedEnergy_compare`.
-/

open PDEResLib

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "wt" => ContinuousWeight.bracketRpow (Vel 3)
local notation "H" => fun N M p => PhaseSobolevSpace (derivativeOrders N M) (wt ∘ p)

/-- A positive combination of the selected components plus the spatial energy is bounded above and
below by the full modified Sobolev energy. The lower bound uses
`‖u_a‖² ≤ 2 ‖E_a u‖² + 2 L_a² ‖R u‖²` from `norm_component_le_weightedEnergyComponent`, with
`‖R u‖² ≤ E(R u)/m`. The upper bound uses the operator norms of the restriction and of the selected
components. -/
theorem exists_weightedEnergy_compare
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N M : ℕ} {p : A → ℝ} (hp : ∀ a ∈ (derivativeOrders N 0).indices, 0 ≤ p a)
    (η : Ix (derivativeOrders N M) → ℝ) (hη : ∀ a, 0 < η a)
    (E : H N 0 (fun _ => 0) → ℝ) {m M₀ : ℝ} (hm : 0 < m)
    (hE : ∀ u, m * ‖u‖ ^ 2 ≤ E u ∧ E u ≤ M₀ * ‖u‖ ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : H N M p,
      let total := E (spatialEnergyRestriction hp u) +
        ∑ a, η a * ‖weightedEnergyComponent hK hp a u‖ ^ 2
      c * ‖u‖ ^ 2 ≤ total ∧ total ≤ C * ‖u‖ ^ 2 := by
  let I := Ix (derivativeOrders N M)
  let R := spatialEnergyRestriction hp (M := M)
  let F (a : I) := weightedEnergyComponent hK hp a
  let L (a : I) := ‖spatialMacroComponentLift (p a.val) a‖
  let b : ℝ := 1 + ∑ a : I, (2 / η a + 2 * L a ^ 2 / m)
  let B : ℝ := 1 + |M₀| * ‖R‖ ^ 2 + ∑ a : I, η a * ‖F a‖ ^ 2
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by norm_num) <|
    Finset.sum_nonneg fun a _ =>
      add_nonneg (div_nonneg (by norm_num) (hη a).le) (by positivity)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (by dsimp only [B]; positivity) <|
    Finset.sum_nonneg fun a _ => mul_nonneg (hη a).le (sq_nonneg _)
  refine ⟨b⁻¹, B, inv_pos.mpr hb, hB, fun u => ?_⟩
  intro total
  let Q : ℝ := ∑ a : I, η a * ‖F a u‖ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun a _ => mul_nonneg (hη a).le (sq_nonneg _)
  have hEu : 0 ≤ E (R u) := (by positivity : 0 ≤ m * ‖R u‖ ^ 2).trans (hE _).1
  have hLower (a : I) : ‖u.components a‖ ^ 2 ≤ (2 / η a + 2 * L a ^ 2 / m) * total := by
    have hComp := norm_component_le_weightedEnergyComponent hK hp a u
    change ‖u.components a‖ ≤ ‖F a u‖ + L a * ‖R u‖ at hComp
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hComp 2
    have hTerm : η a * ‖F a u‖ ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun i : I => η i * ‖F i u‖ ^ 2)
        (fun i _ => mul_nonneg (hη i).le (sq_nonneg _)) (Finset.mem_univ a)
    have h₁ : ‖F a u‖ ^ 2 ≤ Q / η a :=
      (le_div_iff₀ (hη a)).mpr (by linarith only [hTerm])
    have h₂ : ‖R u‖ ^ 2 ≤ E (R u) / m :=
      (le_div_iff₀ hm).mpr (by linarith only [(hE (R u)).1])
    change _ ≤ _ * (E (R u) + Q)
    rw [div_eq_mul_inv] at h₁ h₂
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith only [hSq, sq_nonneg (‖F a u‖ - L a * ‖R u‖), h₁,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (L a)),
      mul_nonneg hEu (inv_nonneg.mpr (hη a).le),
      mul_nonneg hQ (mul_nonneg (sq_nonneg (L a)) (inv_nonneg.mpr hm.le))]
  constructor
  · apply (inv_mul_le_iff₀ hb).2
    rw [u.norm_sq]
    calc
      _ ≤ ∑ a : I, (2 / η a + 2 * L a ^ 2 / m) * total :=
        Finset.sum_le_sum fun a _ => hLower a
      _ = (b - 1) * total := by rw [← Finset.sum_mul]; congr 1; simp only [b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hEu hQ)
  · have h₁ : E (R u) ≤ |M₀| * ‖R‖ ^ 2 * ‖u‖ ^ 2 := calc
      _ ≤ M₀ * ‖R u‖ ^ 2 := (hE _).2
      _ ≤ |M₀| * ‖R u‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc, ← mul_pow]; gcongr; exact R.le_opNorm u
    have h₂ : Q ≤ (∑ a : I, η a * ‖F a‖ ^ 2) * ‖u‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((F a).le_opNorm u) 2) (hη a).le
    change E (R u) + Q ≤ _
    dsimp only [B]
    nlinarith only [h₁, h₂, sq_nonneg ‖u‖]

end KineticTheory.Boltzmann.AMUXY.JFA

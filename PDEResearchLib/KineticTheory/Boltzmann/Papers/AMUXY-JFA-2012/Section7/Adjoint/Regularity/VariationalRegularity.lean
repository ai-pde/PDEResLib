import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.VariationalDifferences
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.DifferenceTests
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Regularity.WeakDerivativeExtension

/-! # Regularity of the weighted variational solution

This file applies Nirenberg's difference-quotient method to the weighted phase energy. A coercive
variational equation whose form and source have first-order translation defects has a solution with
one more derivative in every phase direction. The solution lies in the graph with one more total
order and one more velocity order, `derivativeOrders (N + 1) (M + 1)`, with an explicit norm bound.

## Main result

* `exists_phaseEnergyVariationalSolution_enlargedOrders`.

## Proof outline

Lax–Milgram gives `u` with `‖u‖ ≤ ‖F‖ / c`. `VariationalDifferences.lean` bounds the difference
quotients in each direction `eᵢ` by `(C ‖u‖ + D) / c`. `DifferenceTests.lean` turns them into weak
derivatives in the energy. `WeakDerivativeExtension.lean` assembles these into an element of the
enlarged graph.

This is how the weighted Riesz lift of a compact test acquires the extra derivative required by the
regularized test space (`Adjoint/Riesz/WeightedRieszLift.lean`).
-/

open Filter MeasureTheory PDEResLib Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "J" => (Fin 3 ⊕ Fin 3)
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)

variable {N M : ℕ} {p : A → ℝ}

local notation "X" => PhaseSobolevSpace (derivativeOrders N M) (w ∘ p)
local notation "X'" => PhaseSobolevSpace (derivativeOrders (N + 1) (M + 1)) (w ∘ p)

/-- Each phase coordinate direction has norm at most one. -/
private theorem norm_phaseDirection_le_one (i : J) : ‖(phaseDirection i : Phase)‖ ≤ 1 := by
  cases i <;> simp [phaseDirection, PiLp.norm_single]

/-- A coercive variational equation with first-order translation bounds on its form and source has a
solution `u` with one additional weak derivative in every phase direction. Its lift `U` to the
enlarged graph has norm at most `√(#indices) · max (‖F‖/c, (C ‖F‖/c + D)/c)`. The solution comes
from Lax–Milgram. In each direction `eᵢ` and for `t → 0`, the quotients `t⁻¹ (τ_{t eᵢ} u - u)` are
bounded by `norm_phaseTranslate_sub_le_of_variational`. Then
`exists_phaseEnergyWeakDerivative_of_bounded_differences` and
`exists_phaseEnergy_enlargedOrders_of_weakDerivatives` give `U`. -/
theorem exists_phaseEnergyVariationalSolution_enlargedOrders (hp : Antitone p)
    {B : X →L[ℝ] X →L[ℝ] ℝ} {F : StrongDual ℝ X}
    {c C D : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCoercive : ∀ v : X, c * ‖v‖ ^ 2 ≤ B v v)
    (hB : ∀ (u v : X) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) (hneg : ‖(-d).2‖ ≤ 1 / 2),
      |B (phaseEnergyTranslate d hd u) v - B u (phaseEnergyTranslate (-d) hneg v)| ≤
        C * ‖d‖ * ‖u‖ * ‖v‖)
    (hF : ∀ (v : X) (d : Phase) (hneg : ‖(-d).2‖ ≤ 1 / 2), ‖d‖ ≤ 1 / 2 →
      |F (phaseEnergyTranslate (-d) hneg v) - F v| ≤ D * ‖d‖ * ‖v‖) :
    ∃ (u : X) (U : X'), (∀ v, B u v = F v) ∧
      U.representative =ᵐ[volume] u.representative ∧
      ‖U‖ ≤ Real.sqrt (Fintype.card (PhaseDerivativeIndex (derivativeOrders (N + 1) (M + 1)))) *
        max (‖F‖ / c) ((C * (‖F‖ / c) + D) / c) := by
  have h : IsCoercive B := ⟨c, hc, fun u => by simpa only [pow_two, mul_assoc] using hCoercive u⟩
  let u := h.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ X).symm F)
  have hu (v : X) : B u v = F v := by
    rw [← h.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  have huNorm : ‖u‖ ≤ ‖F‖ / c := by
    by_cases hz : ‖u‖ = 0
    · rw [hz]
      positivity
    have hB := (hCoercive u).trans_eq (hu u)
    have hF' := (le_abs_self (F u)).trans (F.le_opNorm u)
    have hm : (‖u‖ * c) * ‖u‖ ≤ ‖F‖ * ‖u‖ := by
      calc
        _ = c * ‖u‖ ^ 2 := by ring
        _ ≤ _ := hB.trans hF'
    exact (le_div_iff₀ hc).2 (le_of_mul_le_mul_right hm
      (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz)))
  let t (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) * (1 / 2)
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have ht' (n : ℕ) : t n ≤ 1 / 2 := by
    refine mul_le_of_le_one_left (by norm_num) ?_
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hT : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [t, zero_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1 / 2 : ℝ),
      Eventually.of_forall fun n => (ht n).ne'⟩
  have hDiff (i : J) :
      ∃ v : X, ‖v‖ ≤ (C * ‖u‖ + D) / c ∧
        ∀ a : PhaseDerivativeIndex (derivativeOrders N M),
        HasWeakLineDeriv volume ⊤ (phaseComponentRepresentative (w ∘ p) u.components a.val)
          (phaseDirection i) (phaseComponentRepresentative (w ∘ p) v.components a.val) := by
    let d : Phase := phaseDirection i
    have hd : ‖d‖ ≤ 1 := norm_phaseDirection_le_one i
    have htne (n : ℕ) : ‖(t n • d).2‖ ≤ 1 / 2 := by
      refine (norm_snd_le (t n • d)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (ht n).le]
      exact (mul_le_of_le_one_right (ht n).le hd).trans (ht' n)
    have hBound (n : ℕ) :
        ‖(t n)⁻¹ • (phaseEnergyTranslate (t n • d) (htne n) u - u)‖ ≤ (C * ‖u‖ + D) / c := by
      have hneg : ‖(-(t n • d)).2‖ ≤ 1 / 2 := by simpa only [Prod.snd_neg, norm_neg] using htne n
      have hsmall : ‖t n • d‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (ht n).le]
        exact (mul_le_of_le_one_right (ht n).le hd).trans (ht' n)
      have h0 := norm_phaseTranslate_sub_le_of_variational hu hc hC hD hCoercive
        (t n • d) (htne n) hneg (fun v => hB u v (t n • d) (htne n) hneg)
        (fun v => hF v (t n • d) hneg hsmall)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht n).le)]
      refine (mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr (ht n).le)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (ht n).le]
      rw [show (t n)⁻¹ * (((C * ‖u‖ + D) / c) * (t n * ‖d‖)) =
        ((t n)⁻¹ * t n) * (((C * ‖u‖ + D) / c) * ‖d‖) by ring,
        inv_mul_cancel₀ (ht n).ne', one_mul]
      exact mul_le_of_le_one_right (by positivity) hd
    exact exists_phaseEnergyWeakDerivative_of_bounded_differences u d hT htne hBound
  choose v hNorm hWeak using hDiff
  let R := max (‖F‖ / c) ((C * (‖F‖ / c) + D) / c)
  have hR (i : J) : ‖v i‖ ≤ R := (hNorm i).trans
    ((div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left huNorm hC) D) hc.le).trans (le_max_right _ _))
  obtain ⟨U, hRep, hNorm'⟩ :=
    exists_phaseEnergy_enlargedOrders_of_weakDerivatives hp u v hWeak
      (huNorm.trans (le_max_left _ _)) hR
  exact ⟨u, U, hu, hRep, hNorm'⟩

end KineticTheory.Boltzmann.AMUXY.JFA

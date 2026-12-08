import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightedForm.WeightedCollisionExtension

/-!
# The differentiated weighted form of Proposition 4.6

Proposition 4.6 of the paper (p. 978): for `N ≥ 6`, `ℓ ≥ N` and `|α| + |β| ≤ N`, `|(W^{ℓ−|β|} ∂^α_β
Γ(f, g), h)| ≲ (‖f‖_{H^N_ℓ} ‖g‖_{B^N_ℓ} + ‖g‖_{H^N_ℓ} ‖f‖_{B^N_ℓ}) ‖h‖_{B⁰₀}`. The proof applies the
Leibniz rule (4.4) and splits each term into a weight commutator, handled by Corollary 3.15, and a
term with the weight on `g`, handled by Propositions 3.1 and 3.3 in the cases `|α₁ + β₁| ≤ 1`,
`2 ≤ |α₁ + β₁| ≤ 3` and `|α₁ + β₁| ≥ 4` (pp. 978–980).

This file assembles the full weighted derivative from a family of continuously extended Leibniz
terms, one per index and test weight.

## Main results

* `WeightedTermFormFamily`: the family of extended weighted Leibniz terms.
* `IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm_of_terms`: assembly of the sum.
* `IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm`: Proposition 4.6 as a continuous form
  on the soft-potential energy graph.
-/

open MeasureTheory PDEResLib
open scoped ContDiff BigOperators

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "D" => phaseCollisionNorm

/-- A supply of continuously extended weighted Leibniz terms for each
index and tested weight within the energy budget. -/
def AMUXY.JFA.WeightedTermFormFamily
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (n : ℕ) (ρ ℓ : ℝ) : Prop :=
  ∀ {a b : A} {p : ℝ}, (∑ i, a i) + ∑ i, b i ≤ n →
    0 ≤ p → p ≤ ρ * polynomialWeightExponent ℓ b → ∀ E : List V,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
          (smoothPhaseDerivatives g b) (phaseBracketMul p h) 

/-- Assemble the full weighted derivative from its continuously extended Leibniz terms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm_of_terms
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (hTerms : WeightedTermFormFamily hK n ρ ℓ) (a : PhaseDerivativeIndex (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        (-1 : ℝ) ^ (∑ i, a.val i) *
          phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val) := by
  classical
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  have hlen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  let q := phaseLeibnizTerms w ⟨0, 0, []⟩
  let p := ρ * polynomialWeightExponent ℓ a.val
  have hp : 0 ≤ p := by
    have h : (velocityOrder a.val : ℝ) ≤ n := by exact_mod_cast a.property.2
    exact mul_nonneg hρ (sub_nonneg.mpr (h.trans hℓ))
  have hOrder (j : Fin q.length) :
      (∑ i, (q.get j).first i) + ∑ i, (q.get j).second i ≤ n := by
    have h := phaseLeibnizTerm_order_le w ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at h
    exact h.trans (hlen ▸ a.property.1)
  have hWeight (j : Fin q.length) : p ≤ ρ * polynomialWeightExponent ℓ (q.get j).second := by
    have h := phaseLeibnizTerm_second_velocityOrder_le w ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [velocityOrder, Pi.zero_apply, Finset.sum_const_zero, zero_add, hw] at h
    have hv : (velocityOrder (q.get j).second : ℝ) ≤ velocityOrder a.val := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hv ℓ) hρ
  choose C hC F hF hOnCore using fun j : Fin q.length =>
    hTerms (hOrder j) hp (hWeight j) (q.get j).maxwellian
  letI : IsBoundedSMul ℝ (PlainCollisionGraph K →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := PlainCollisionGraph K →L[ℝ] ℝ)
  letI : SeminormedAddCommGroup (PlainCollisionGraph K →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI : SeminormedAddCommGroup
      (MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ∑ j, F j, ?_, ?_⟩
  · intro u v z
    simp only [sum_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hF j u v z).trans_eq
      (by rw [Finset.sum_mul, Finset.sum_mul]))
  · intro f g h
    let H := smoothCollisionCoreWeight p h
    simp only [sum_apply, hOnCore, hlen]
    have he := hK.phaseLeibnizTerms_eq_tested w f.property.1 g.property.1 H.property.1
      f.property.2 g.property.2 H.property.2
    rw [hw] at he
    exact (Fin.sum_univ_fun_getElem (l := q) (f := fun t =>
      phaseBackgroundPairing K (maxwellianDerivative t.maxwellian)
        (smoothPhaseDerivatives f t.first) (smoothPhaseDerivatives g t.second)
        (phaseBracketMul p h))).trans he

/-- Proposition 4.6 (p. 978) for one weighted derivative `W^{ℓ−|β|} ∂^α_β`, with `N ≥ 6` and
`ℓ ≥ N`: the full Leibniz expansion extends to a continuous trilinear form `F` on the soft-potential
energy graph with `|F(f, g, h)| ≤ C (‖f‖_{H^N_ℓ} ‖g‖_{B^N_ℓ} + ‖f‖_{B^N_ℓ} ‖g‖_{H^N_ℓ}) ‖h‖_{B⁰₀}`,
and `F` agrees with the tested derivative of the collision form on the smooth core. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedCollisionDerivativeForm
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ : ℝ} (hn : 6 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : PhaseDerivativeIndex (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ F : MixedDerivativeGraph K n ρ ℓ →L[ℝ]
        MixedDerivativeGraph K n ρ ℓ →L[ℝ] PlainCollisionGraph K →L[ℝ] ℝ,
      (∀ u v w, ‖F u v w‖ ≤ C * (‖u.toEnergy‖ * D v + D u * ‖v.toEnergy‖) * D w) ∧
      ∀ f g h : S, F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear n ρ ℓ g)
        (hK.smoothGraphLinear 0 0 0 h) =
        (-1 : ℝ) ^ (∑ i, a.val i) *
          phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val) :=
  hK.exists_weightedCollisionDerivativeForm_of_terms hρ hℓ
    (fun hab hp₀ hp E => hK.exists_weightedTermForm hsoft hn hρ hℓ hab hp₀ hp E) a

end KineticTheory.Boltzmann

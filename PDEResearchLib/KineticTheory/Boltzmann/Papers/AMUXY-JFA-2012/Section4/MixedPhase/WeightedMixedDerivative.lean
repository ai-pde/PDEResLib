import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.FixedPhaseLeibniz

/-!
# The full phase estimate in Proposition 4.5

Proposition 4.5 of the paper (p. 977): for `l ≥ 0` and all `α, β`,
`|(W^l ∂^α_β L₂ f, h)_{L²(ℝ⁶)}| ≤ ‖μ^{1/104} f‖_{H^{|α|+|β|}(ℝ⁶)} ‖μ^{1/104} h‖_{L²(ℝ⁶)}`. The paper
reduces it, through the Leibniz rule (4.4), to the velocity estimate (4.6) for
`T(f, ∂_{β₁}μ^{1/2}, ∂_{β₂}μ^{1/2})`, which is proved as Lemma 2.15. Here the Leibniz expansion of
`FixedPhaseLeibniz` is combined with the background estimates of Lemma 2.15 for each term.

## Main results

* `phaseIntegerNorm_mono`: monotonicity of the integer Sobolev norm in the derivative budget.
* `IsPowerLawNonCutoff.exists_weightedMixedDerivativePairing_le`: Proposition 4.5 on the smooth
  compactly supported phase core.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal BigOperators

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "I" => PhaseDerivativeIndex
local notation "b₀" => (1 / 104 : ℝ)

/-- Enlarging the derivative index budget enlarges the integer norm. -/
theorem AMUXY.JFA.phaseIntegerNorm_mono {m n : ℕ} (hm : m ≤ n) (f : Phase → ℝ) :
    phaseIntegerNorm m f ≤ phaseIntegerNorm n f := by
  classical
  let j (a : I (derivativeOrders m m)) : I (derivativeOrders n n) :=
    ⟨a.val, a.property.1.trans hm, a.property.2.trans hm⟩
  have hi : Function.Injective j := fun a b h =>
    Subtype.ext (congrArg (fun q : I (derivativeOrders n n) => q.val) h)
  let F (a : I (derivativeOrders n n)) := eLpNorm (smoothPhaseDerivatives f a.val) 2 volume
  change (∑ a, F (j a)) ≤ ∑ a, F a
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every finite list of Leibniz terms of `∂^α_β L₂` of total field order at most `n` is bounded,
after pairing with the weighted test `W^ℓ h`, by `C ‖μ^{1/104} f‖_{Hⁿ} ‖μ^{1/104} h‖_{L²}`. This is
(4.6) summed over the Leibniz terms. -/
private theorem AMUXY.JFA.exists_mixedTerms_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (ℓ : ℝ) (n : ℕ) (L : List FixedCollisionInput.Term)
    (hL : ∀ q ∈ L, (∑ i, q.field i) ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖(L.map fun q => phaseMixedBackgroundPairing K q.fixed q.background
          (smoothPhaseDerivatives f q.field) (phaseBracketMul ℓ h)).sum‖ₑ ≤
        C * phaseIntegerNorm n (gaussianPhaseMul b₀ f) *
          eLpNorm (gaussianPhaseMul b₀ h) 2 volume := by
  induction L with
  | nil => exact ⟨0, by simp, fun _ _ _ _ => by simp⟩
  | cons q L ih =>
    obtain ⟨A, hA, hA'⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨B, hB, hB'⟩ := hK.exists_weightedPhaseMixedDerivative_le ℓ q.fixed q.background q.field
    refine ⟨B + A, by finiteness, fun {f h} hf hh hfc hhc => ?_⟩
    let H := eLpNorm (gaussianPhaseMul b₀ h) 2 volume
    let F := phaseIntegerNorm n (gaussianPhaseMul b₀ f)
    have hq := (hB' hf hh hfc hhc).trans
      (mul_le_mul' (mul_le_mul' le_rfl
        (phaseIntegerNorm_mono (hL q List.mem_cons_self) (gaussianPhaseMul b₀ f))) le_rfl)
    simp only [List.map_cons, List.sum_cons]
    exact (enorm_add_le _ _).trans ((add_le_add hq (hA' hf hh hfc hhc)).trans_eq (by
      change B * F * H + A * F * H = (B + A) * F * H
      rw [add_mul, add_mul]))

/-- Proposition 4.5 (p. 977) on the smooth compactly supported phase core:
`|(W^ℓ ∂^α_β L₂ f, h)| ≤ C ‖μ^{1/104} f‖_{H^{|α|+|β|}} ‖μ^{1/104} h‖_{L²}`, written with the mixed
derivative moved to the test by integration by parts. The integer Sobolev norm is the sum of the
`L²` norms of the derivatives. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedMixedDerivativePairing_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (a : PhaseMultiIndex 3 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖phaseMixedBackgroundPairing K [] [] f
          (smoothPhaseDerivatives (phaseBracketMul ℓ h) a)‖ₑ ≤
        C * phaseIntegerNorm (∑ i, a i) (gaussianPhaseMul b₀ f) *
          eLpNorm (gaussianPhaseMul b₀ h) 2 volume := by
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a
  let t : FixedCollisionInput.Term := ⟨0, [], []⟩
  let L := FixedCollisionInput.terms w t
  have hn : (∑ i, a i) = w.length := hw ▸ phaseOrder_wordIndex w
  have hL (q : FixedCollisionInput.Term) (hq : q ∈ L) : (∑ i, q.field i) ≤ ∑ i, a i := by
    rw [hn]
    simpa only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add] using
      FixedCollisionInput.term_fieldOrder_le w t hq
  obtain ⟨C, hC, hBound⟩ := exists_mixedTerms_le hK ℓ (∑ i, a i) L hL
  refine ⟨C, hC, fun {f h} hf hh hfc hhc => ?_⟩
  have he := FixedCollisionInput.leibnizPairing_eq_tested hK .second w t hf
    (contDiff_phaseBracketMul ℓ hh) hfc (hasCompactSupport_phaseBracketMul ℓ hhc)
  rw [hw] at he
  simp only [t, smoothPhaseDerivatives_zero] at he
  have hb := hBound hf hh hfc hhc
  change ‖FixedCollisionInput.leibnizPairing .second K w t f (phaseBracketMul ℓ h)‖ₑ ≤ _ at hb
  rw [he, enorm_mul, enorm_pow, enorm_neg, enorm_one, one_pow, one_mul] at hb
  exact hb

end KineticTheory.Boltzmann

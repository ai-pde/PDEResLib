import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.WeightedMixedDerivative
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Transport.Forms.TransportCommutator

/-! # Gaussian smoothing for the second linearized term in (6.12)

This file proves the phase-space form of Lemma 6.6 (p. 1005) with the lower derivatives kept.
Expanding `∂^a(⟨v⟩^ℓ h)` in the `L₂` pairing by the Leibniz formula (4.4) produces terms in which
the Maxwellian `μ^{1/2}` carries velocity derivatives. Each term is bounded by Gaussian-weighted
`L²` norms (Proposition 4.5, p. 977). These involve `∂^b f` with `b = a` or with strictly lower
velocity order, which the paper's statement of Lemma 6.6 suppresses. A fixed Gaussian absorbs any
polynomial weight, so each Gaussian norm is bounded by the collision norm at any weight.

## Main results

* `IsPowerLawNonCutoff.exists_gaussianPhaseNorm_le_collisionRoot`:
  `‖μ^τ f‖_{L²} ≤ C (∫ₓ |||⟨v⟩^p f|||²)^{1/2}`.
* `IsPowerLawNonCutoff.exists_mixedDerivativePairing_le_gaussianComponents`: the bound for the
  differentiated `L₂` pairing.

## Implementation notes

The small Gaussian powers `1/103` on the input and `1/104` on the test correspond to the Gaussian
factors in (4.6) and in Proposition 4.5 (p. 977). Only their positivity matters.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA.FixedCollisionInput
open AMUXY.JFA NonCutoff

local notation "A" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex
local notation "a₀" => (1 / 103 : ℝ)
local notation "b₀" => (1 / 104 : ℝ)

/-- A fixed Gaussian absorbs any difference of the polynomial weights in the phase collision
estimate: `‖μ^τ f‖_{L²} ≤ C (∫ₓ |||⟨v⟩^p f|||²)^{1/2}` for every `p`. The multiplier
`μ^τ ⟨v⟩^{-p-(s+γ/2)}` is bounded, and `exists_phaseVelocityNorm_le_collisionRoot` bounds the
`L²_{s+γ/2}` norm of `⟨v⟩^p f`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_gaussianPhaseNorm_le_collisionRoot
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {τ : ℝ} (hτ : 0 < τ) (p : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      eLpNorm (gaussianPhaseMul τ f) 2 volume ≤
        C * (sliceDissipation K (phaseBracketMul p f)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hD⟩ := hK.exists_phaseVelocityNorm_le_collisionRoot
  let q := p + (s + γ / 2)
  obtain ⟨B, hB, hW⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le 3 (-q) hτ
  refine ⟨ENNReal.ofReal B * C, by finiteness, fun {f} hf => ?_⟩
  let F := phaseBracketMul p f
  let G := phaseBracketMul (s + γ / 2) F
  have hF : Measurable F := ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hf
  have hG : Measurable G := ((continuous_bracket_rpow _).measurable.comp measurable_snd).mul hF
  have he : ∀ z : Phase, (gaussianPhaseMul τ f) z =
      (bracket z.2 ^ (-q) * stdMaxwellian 3 z.2 ^ τ) * G z := by
    intro z
    have h : bracket z.2 ^ (-q) * bracket z.2 ^ (p + (s + γ / 2)) = 1 := by
      rw [← Real.rpow_add (bracket_pos _), show -q + (p + (s + γ / 2)) = 0 by dsimp only [q]; ring,
        Real.rpow_zero]
    change _ = _ * (bracket z.2 ^ (s + γ / 2) * (bracket z.2 ^ p * f z))
    rw [← mul_assoc (bracket z.2 ^ (s + γ / 2)), ← Real.rpow_add (bracket_pos _),
      add_comm (s + γ / 2) p]
    change stdMaxwellian 3 z.2 ^ τ * f z = _
    linear_combination -(stdMaxwellian 3 z.2 ^ τ * f z) * h
  have hNorm : eLpNorm (gaussianPhaseMul τ f) 2 volume ≤ ENNReal.ofReal B * eLpNorm G 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hG.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [he, enorm_mul, ← ofReal_norm, Real.norm_of_nonneg
        (mul_nonneg (bracket_rpow_nonneg _ _) (Real.rpow_nonneg (stdMaxwellian_pos _).le _))]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
        simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hW 0 z.2)) _
  refine hNorm.trans ?_
  exact (mul_le_mul_right (hD hF) (ENNReal.ofReal B)).trans_eq (mul_assoc _ _ _).symm

/-- A finite list of Leibniz terms of the `L₂` pairing, whose input derivatives satisfy a predicate
`P`, is bounded by the Gaussian norms `‖μ^{1/103} ∂^b f‖` with `P b`, times `‖μ^{1/104} h‖`. -/
private theorem AMUXY.JFA.exists_mixedTerms_le_gaussianComponents {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (L : List Term) (I : PhaseDerivativeSet 3 3)
    (P : A → Prop) [DecidablePred P]
    (hL : ∀ q ∈ L, q.field ∈ I.indices ∧ P q.field) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖(L.map fun q => phaseMixedBackgroundPairing K q.fixed q.background
        (smoothPhaseDerivatives f q.field) (phaseBracketMul ℓ h)).sum‖ₑ ≤
        C * (∑ b : Ix I, if P b.val then
          eLpNorm (gaussianPhaseMul a₀ (smoothPhaseDerivatives f b.val)) 2 volume else 0) *
          eLpNorm (gaussianPhaseMul b₀ h) 2 volume := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons q L ih =>
    obtain ⟨B, hB, hB'⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨C, hC, hC'⟩ := hK.exists_weightedPhaseMixedPairing_le ℓ q.fixed q.background
    refine ⟨C + B, ENNReal.add_ne_top.mpr ⟨hC, hB⟩, fun {f h} hf hh hfc hhc => ?_⟩
    obtain ⟨hq, hp⟩ := hL q List.mem_cons_self
    let b : Ix I := ⟨q.field, hq⟩
    have h₀ : eLpNorm (gaussianPhaseMul a₀ (smoothPhaseDerivatives f q.field)) 2 volume ≤
        ∑ a : Ix I, if P a.val then
          eLpNorm (gaussianPhaseMul a₀ (smoothPhaseDerivatives f a.val)) 2 volume else 0 := by
      have h := Finset.single_le_sum
        (f := fun a : Ix I => if P a.val then
          eLpNorm (gaussianPhaseMul a₀ (smoothPhaseDerivatives f a.val)) 2 volume else 0)
        (fun _ _ => bot_le) (Finset.mem_univ b)
      simpa only [b, if_pos hp] using h
    have hq' := (hC' (contDiff_smoothPhaseDerivatives hf _) hh
      (hasCompactSupport_smoothPhaseDerivatives hfc _) hhc).trans (mul_le_mul' (mul_le_mul' le_rfl
        h₀) le_rfl)
    simp only [List.map_cons, List.sum_cons]
    exact (enorm_add_le _ _).trans
      ((add_le_add hq' (hB' hf hh hfc hhc)).trans_eq (by rw [add_mul, add_mul]))

/-- In the differentiated `L₂` pairing the Gaussian coefficient controls the original derivative and
terms of strictly lower velocity order. This version retains the lower field derivatives in the
proof of Lemma 6.6. The proof expands the derivative of the test by the Leibniz formula and applies
`exists_mixedTerms_le_gaussianComponents` to the resulting list of terms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedDerivativePairing_le_gaussianComponents
    {K : CollisionKernel 3} {s γ
  : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) {N M : ℕ} (a : Ix (derivativeOrders N M)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      ‖phaseMixedBackgroundPairing K [] [] f
        (smoothPhaseDerivatives (phaseBracketMul ℓ h) a.val)‖ₑ ≤
        C * (∑ b : Ix (derivativeOrders N M),
          if b = a ∨ velocityOrder b.val < velocityOrder a.val then
            eLpNorm (gaussianPhaseMul a₀ (smoothPhaseDerivatives f b.val)) 2 volume else 0) *
          eLpNorm (gaussianPhaseMul b₀ h) 2 volume := by
  classical
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  let t : Term := ⟨0, [], []⟩
  let L := terms w t
  let P (b : A) : Prop := b = a.val ∨ velocityOrder b < velocityOrder a.val
  have hn : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  have hL (q : Term) (hq : q ∈ L) : q.field ∈ (derivativeOrders N M).indices ∧ P q.field := by
    change q ∈ terms w t at hq
    rw [terms_eq_cons_lowerTerms, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simpa only [t, zero_add, hw, P, eq_self_iff_true, true_or, and_true] using a.property
    · have h := lowerTerms_order_lt w t hq
      simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, ← hn, hw,
        show velocityOrder (0 : A) = 0 by simp [velocityOrder]] at h
      exact ⟨⟨h.1.le.trans a.property.1, h.2.le.trans a.property.2⟩, Or.inr h.2⟩
  obtain ⟨C, hC, hBound⟩ := exists_mixedTerms_le_gaussianComponents hK ℓ L
    (derivativeOrders N M) P hL
  refine ⟨C, hC, fun {f h} hf hh hfc hhc => ?_⟩
  have he := FixedCollisionInput.leibnizPairing_eq_tested hK .second w t hf
    (contDiff_phaseBracketMul ℓ hh) hfc (hasCompactSupport_phaseBracketMul ℓ hhc)
  rw [hw] at he
  simp only [t, smoothPhaseDerivatives_zero] at he
  have hb := hBound hf hh hfc hhc
  change ‖FixedCollisionInput.leibnizPairing .second K w t f (phaseBracketMul ℓ h)‖ₑ ≤ _ at hb
  rw [he, enorm_mul, enorm_pow, enorm_neg, enorm_one, one_pow, one_mul] at hb
  simpa only [P, Subtype.coe_inj, FixedCollisionInput.pairing, FixedCollisionInput.left,
    FixedCollisionInput.right, phaseBackgroundPairing, phaseMixedBackgroundPairing,
      velocityOnly] using hb

end KineticTheory.Boltzmann

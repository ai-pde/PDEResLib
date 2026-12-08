import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticlePhase
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.WeightedLowerDissipation

/-!
# Differentiated weighted coercivity in phase space

This file integrates the differentiated coercivity of Proposition 4.8 (p. 983) over position for the
mixed derivatives `∂^α_β` used in the local existence energy (5.3). The leading term
`(W^{ℓ−|β|} L₁ ∂^α_β g, W^{ℓ−|β|} ∂^α_β g)` is handled by the integrated weighted coercivity; the
lower-order Leibniz terms, which carry fewer velocity derivatives, are bounded by the ordinary
energy `‖g‖_{H^N_ℓ}` times the dissipation of the test function. This is the phase version of the
commutator estimate (5.2).

## Main results

* `IsPowerLawNonCutoff.exists_phaseParticleDerivative_coercive`: differentiated phase coercivity for
  `L₁` with an ordinary energy error at the same derivative budget.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

open AMUXY.JFA.FixedCollisionInput

local notation "Idx" => PhaseMultiIndex 3 3
local notation "Ix" => PhaseDerivativeIndex

/-- Adding a velocity coordinate raises the velocity order by one. -/
private theorem AMUXY.JFA.velocityOrder_add_coordinate (a : Idx) (j : Fin 3) :
    velocityOrder (a + Pi.single (Sum.inr j) 1) = velocityOrder a + 1 := by
  simp only [velocityOrder, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Sum.inr.injEq]
  simp

/-- Adding any coordinate raises the total phase order by one. -/
private theorem AMUXY.JFA.phaseOrder_add_coordinate (a : Idx) (i : Fin 3 ⊕ Fin 3) :
    (∑ j, (a + Pi.single i 1 : Idx) j) = (∑ j, a j) + 1 := by
  rw [phaseOrder_add]
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true]

/-- The polynomial weight exponent `ℓ − |β|` decreases with the velocity order, so a field
coordinate with fewer velocity derivatives carries at least the weight of the tested one. -/
private theorem AMUXY.JFA.weight_order_le {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) {a b : Idx}
    (ha : velocityOrder a ≤ velocityOrder b) :
    ρ * polynomialWeightExponent ℓ b ≤ ρ * polynomialWeightExponent ℓ a := by
  have h : (velocityOrder a : ℝ) ≤ velocityOrder b := by exact_mod_cast ha
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h ℓ) hρ

/-- A lower-order Leibniz term of the differentiated particle form, with strictly fewer total and
velocity derivatives on the field, is bounded by `C ‖g‖_{H^N_ℓ} ‖h‖_{X⁰}`. This uses the soft
potential condition `γ + 2s ≤ 0` to absorb the weight. -/
private theorem AMUXY.JFA.exists_lowerParticleTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) (q : Term)
    (hOrder : (∑ i, q.field i) < ∑ i, a.val i) (hVelo : velocityOrder q.field < velocityOrder
      a.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      IsSmoothGraphRepresentative u f →
      ‖FixedCollisionInput.first.pairing K q.fixed q.background (smoothPhaseDerivatives f q.field)
        (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)‖ ≤
        C * ‖u.toEnergy‖ * (sliceDissipation K h ^ (1 / 2 : ℝ)).toReal := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  have hp : 0 ≤ p := by
    have h : (velocityOrder a.val : ℝ) ≤ n := by exact_mod_cast a.property.2
    exact mul_nonneg hρ (sub_nonneg.mpr (h.trans hℓ))
  let a₀ : Ix (derivativeOrders n n) :=
    ⟨q.field, hOrder.le.trans a.property.1, hVelo.le.trans a.property.2⟩
  let a₁ (j : Fin 3) : Ix (derivativeOrders n n) :=
    ⟨q.field + Pi.single (Sum.inr j) 1,
      by rw [phaseOrder_add_coordinate]; exact hOrder.trans_le a.property.1,
      by rw [velocityOrder_add_coordinate]; exact hVelo.trans_le a.property.2⟩
  obtain ⟨A, hA, hT⟩ := hK.exists_phaseParticlePairing_le p hp q.fixed q.background
  obtain ⟨B, hB, hE⟩ := hK.exists_lowerDerivativeDissipation_le hsoft a₀ rfl a₁
    (fun _ => rfl) (weight_order_le hρ hVelo.le)
    (fun j => weight_order_le hρ (by
      change velocityOrder (q.field + Pi.single (Sum.inr j) 1) ≤ velocityOrder a.val
      rw [velocityOrder_add_coordinate]
      exact hVelo))
  let Br := B ^ (1 / 2 : ℝ)
  refine ⟨A.toReal * Br.toReal, by positivity, fun u {f h} hf hh hfc hhc he => ?_⟩
  have hR := ENNReal.rpow_le_rpow (hE u hf hfc he) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hR
  norm_num at hR
  have hb := (hT (contDiff_smoothPhaseDerivatives hf q.field) hh
    (hasCompactSupport_smoothPhaseDerivatives hfc q.field) hhc).trans
      ((mul_le_mul' (mul_le_mul' le_rfl hR) le_rfl).trans_eq
        (show A * (Br * ‖u.toEnergy‖ₑ) * sliceDissipation K h ^ (1 / 2 : ℝ) =
          A * Br * ‖u.toEnergy‖ₑ * sliceDissipation K h ^ (1 / 2 : ℝ) by ac_rfl))
  have hD := (hK.exists_smoothSliceEnergy_le (hh.of_le (by simp)) hhc).1
  have hfin : A * Br * ‖u.toEnergy‖ₑ * sliceDissipation K h ^ (1 / 2 : ℝ) ≠ ⊤ := by
    unfold Br
    finiteness
  simpa only [ENNReal.toReal_mul, toReal_enorm] using ENNReal.toReal_mono hfin hb

/-- Summed version of `exists_lowerParticleTerm_le` over a list of lower-order Leibniz terms. -/
private theorem AMUXY.JFA.exists_lowerParticleSum_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n))
    (L : List Term)
    (hL : ∀ q ∈ L, (∑ i, q.field i) < ∑ i, a.val i ∧ velocityOrder q.field < velocityOrder a.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ h → HasCompactSupport f → HasCompactSupport h →
      IsSmoothGraphRepresentative u f →
      ‖(L.map fun q => FixedCollisionInput.first.pairing K q.fixed q.background
        (smoothPhaseDerivatives f q.field) (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val)
          h)).sum‖ ≤
        C * ‖u.toEnergy‖ * (sliceDissipation K h ^ (1 / 2 : ℝ)).toReal := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons q L ih =>
    obtain ⟨A, hA, hA'⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨B, hB, hB'⟩ := exists_lowerParticleTerm_le hK hsoft hρ hℓ a q
      (hL q List.mem_cons_self).1 (hL q List.mem_cons_self).2
    refine ⟨B + A, add_nonneg hB hA, fun u {f h} hf hh hfc hhc he => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans ((add_le_add (hB' u hf hh hfc hhc he)
      (hA' u hf hh hfc hhc he)).trans_eq (by rw [add_mul, add_mul]))

/-- Differentiated phase coercivity for the first linearized operator
with an ordinary energy error at the same derivative budget. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseParticleDerivative_coercive
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : MixedDerivativeGraph K n ρ ℓ) {f : Phase → ℝ},
      ContDiff ℝ ∞ f → HasCompactSupport f → IsSmoothGraphRepresentative u f →
      let p := ρ * polynomialWeightExponent ℓ a.val
      let F := phaseBracketMul p (smoothPhaseDerivatives f a.val)
      (1 / 20 : ℝ) * (sliceDissipation K F).toReal - C * ‖u.toEnergy‖ ^ 2 ≤
        -((-1 : ℝ) ^ (∑ i, a.val i) * FixedCollisionInput.first.pairing K [] [] f
          (smoothPhaseDerivatives (phaseBracketMul p F) a.val)) := by
  let p := ρ * polynomialWeightExponent ℓ a.val
  obtain ⟨w, hw⟩ := exists_phaseWordIndex_eq a.val
  have hLen : (∑ i, a.val i) = w.length := hw ▸ phaseOrder_wordIndex w
  let t : Term := ⟨0, [], []⟩
  let L := lowerTerms w t
  have hL (q : Term) (hq : q ∈ L) :
      (∑ i, q.field i) < ∑ i, a.val i ∧ velocityOrder q.field < velocityOrder a.val := by
    simpa only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hLen, hw,
      show velocityOrder (0 : Idx) = 0 by simp [velocityOrder]] using
      lowerTerms_order_lt w t hq
  obtain ⟨A, hA, h₁⟩ := hK.exists_phaseParticlePairing_diagonal hsoft p
  obtain ⟨B, hB, h₂⟩ := exists_lowerParticleSum_le hK hsoft hρ hℓ a L hL
  refine ⟨A + 5 * B ^ 2, by positivity, fun u {f} hf hfc he => ?_⟩
  intro _ F
  let G := smoothPhaseDerivatives f a.val
  have hG := contDiff_smoothPhaseDerivatives hf a.val
  have hGc := hasCompactSupport_smoothPhaseDerivatives hfc a.val
  have hF : ContDiff ℝ ∞ F := contDiff_phaseBracketMul p hG
  have hFc : HasCompactSupport F := hasCompactSupport_phaseBracketMul p hGc
  have hW : phaseBracketMul p F = phaseBracketMul (2 * p) G := by
    funext z
    change bracket z.2 ^ p * (bracket z.2 ^ p * G z) =
      bracket z.2 ^ (2 * p) * G z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos z.2), two_mul]
  have hNorm : (eLpNorm F 2 volume).toReal ≤ ‖u.toEnergy‖ := by
    have h' := enorm_phaseBracketMul_smoothPhaseDerivatives_le u f a (he a p) le_rfl
    simpa only [toReal_enorm] using ENNReal.toReal_mono enorm_ne_top h'
  have hMain := (h₁ hG hGc)
  have hErr := h₂ u hf hF hfc hFc he
  have hTested := FixedCollisionInput.leibnizPairing_eq_tested hK .first w t hf
    (contDiff_phaseBracketMul p hF) hfc (hasCompactSupport_phaseBracketMul p hFc)
  rw [← hLen, hw] at hTested
  simp only [t, smoothPhaseDerivatives_zero, leibnizPairing, terms_eq_cons_lowerTerms,
    zero_add, hw, List.map_cons, List.sum_cons, hW] at hTested
  have hd : (sliceDissipation K F ^ (1 / 2 : ℝ)).toReal ^ 2 = (sliceDissipation K F).toReal := by
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  change (1 / 20 : ℝ) * (sliceDissipation K F).toReal - (A + 5 * B ^ 2) * ‖u.toEnergy‖ ^ 2 ≤
    -((-1 : ℝ) ^ (∑ i, a.val i) * FixedCollisionInput.first.pairing K [] [] f
      (smoothPhaseDerivatives (phaseBracketMul p F) a.val))
  rw [hW, ← hTested]
  have hE := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hErr)).2
  have hWgt := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hNorm 2) hA
  have hYoung := sq_nonneg ((sliceDissipation K F ^ (1 / 2 : ℝ)).toReal - 10 * B * ‖u.toEnergy‖)
  change
    (1 / 10 : ℝ) * (sliceDissipation K F).toReal - A * (eLpNorm F 2 volume).toReal ^ 2 ≤
      -(FixedCollisionInput.first).pairing K [] [] G (phaseBracketMul (2 * p) G) at hMain
  rw [← hW] at hMain
  rw [← hW]
  nlinarith only [hMain, hE, hWgt, hd, hYoung]

end KineticTheory.Boltzmann

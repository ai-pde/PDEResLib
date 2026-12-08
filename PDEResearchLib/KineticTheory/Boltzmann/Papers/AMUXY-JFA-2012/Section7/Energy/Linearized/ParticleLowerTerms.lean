import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Linearized.ComponentCollisionNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Components.LinearizedCore
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section5.Frozen.Forms.WeightedCollisionForm

/-! # Lower-velocity derivative terms of the first linearized pairing

By the Leibniz formula (4.4), `W̃^{ℓ-|β|} ∂^α_β L₁ g` is `L₁(W̃^{ℓ-|β|} ∂^α_β g)` plus terms in
which at least one velocity derivative falls on `μ^{1/2}`. These are the commutator `[∂_β, L₁]` of
the term `II` in Proposition 4.8 and of `K₄₂` on p. 1005. Those terms involve `∂^α_{β₁} g` with
`|β₁| < |β|`, and are bounded by the collision norms of the components of lower velocity rank.

## Main results

* `IsPowerLawNonCutoff.exists_smoothComponentCollisionRoot_le`: a weighted derivative with a lower
  weight is controlled by the collision norm of its own component.
* `IsPowerLawNonCutoff.exists_particleDerivativeRemainder_le`: the differentiated first linearized
  form minus its principal part is at most `C (∑_{|β_b| < |β|} |||u_b|||) |||w|||`.

## Proof outline

`exists_particleDerivativeRemainder_le` expands `derivativeComponentCore` by the Leibniz formula.
The term with all derivatives on the input is the principal pairing. Every other term has an input
derivative of lower velocity order, and is bounded by `exists_particleLowerTerms_le`. That lemma
uses the Section 4 particle form estimates and `exists_smoothComponentCollisionRoot_le`.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

open AMUXY.JFA.FixedCollisionInput

local notation "S" => smoothCollisionCore
local notation "W" => MixedDerivativeGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3

/-! ### Lower-order Leibniz terms -/

/-- A single weighted smooth derivative retains the collision norm of its own component when the
weight is lowered. Multiplication by `⟨v⟩^{p - q}` with `p - q ≤ 0` is a bounded multiplier for the
non-isotropic norm. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_smoothComponentCollisionRoot_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (b : Ix (derivativeOrders n n))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ b.val) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : S,
      (sliceDissipation K (phaseBracketMul p (smoothPhaseDerivatives f b.val))) ^ (1 / 2 : ℝ) ≤
        C * ‖((hK.smoothGraphLinear n ρ ℓ f).plainComponent b).coordinates.snd‖ₑ := by
  let q := ρ * polynomialWeightExponent ℓ b.val
  obtain ⟨C, hC, h⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le (p - q) (sub_nonpos.mpr hp)
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC, fun f => ?_⟩
  let f' := smoothPhaseDerivatives f b.val
  let F := phaseBracketMul q f'
  let φ := smoothCollisionCoreWeight q (smoothCollisionCoreDerivative b.val f)
  let u := hK.smoothGraphLinear n ρ ℓ f
  have he : (fun z => bracket z.2 ^ (p - q) * F z) = phaseBracketMul p f' := by
    funext z
    change bracket z.2 ^ (p - q) * (bracket z.2 ^ q * f' z) = bracket z.2 ^ p * f' z
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]
  have hF : Measurable F := (contDiff_phaseBracketMul q
    (contDiff_smoothPhaseDerivatives f.property.1 _)).continuous.measurable
  have hd := ENNReal.rpow_le_rpow (h hF) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hd
  have hRep : (u.plainComponent b).toEnergy.representative =ᵐ[volume] F := by
    rw [plainComponent_smoothGraphLinear hK f b]
    exact (hK.smoothGraphLinear_spec 0 0 0 φ).1
  rw [← plainCollisionGraph_norm_eq _ hF hRep] at hd
  exact hd

/-- A finite list of Leibniz terms whose input derivatives all have velocity order below `rank` is
bounded by the lower collision norms of the input times the collision norm of the test. -/
private theorem AMUXY.JFA.exists_particleLowerTerms_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hp₀ : 0 ≤ p) (rank : ℕ) (terms : List Term)
    (hTerms : ∀ q ∈ terms, q.field ∈ (derivativeOrders n n).indices ∧
      velocityOrder q.field < rank ∧ p ≤ ρ * polynomialWeightExponent ℓ q.field) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f h : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      let w := hK.smoothGraphLinear 0 0 0 h
      ‖(terms.map fun q => FixedCollisionInput.first.pairing K q.fixed q.background
        (smoothPhaseDerivatives f q.field) (phaseBracketMul p h)).sum‖ₑ ≤
        C * (∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < rank then
          ‖(u.plainComponent b).coordinates.snd‖ₑ else 0) * ‖w.coordinates.snd‖ₑ := by
  induction terms with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons q terms ih =>
    obtain ⟨C, hC, h⟩ := ih fun b hb => hTerms b (List.mem_cons_of_mem q hb)
    obtain ⟨hq, hRank, hp⟩ := hTerms q List.mem_cons_self
    let b : Ix (derivativeOrders n n) := ⟨q.field, hq⟩
    obtain ⟨R, hR, hRoot⟩ := hK.exists_smoothComponentCollisionRoot_le b hp
    obtain ⟨B, hB, hPair⟩ := hK.exists_phaseParticlePairing_le p hp₀ q.fixed q.background
    refine ⟨B * R + C, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hB hR, hC⟩, fun f r => ?_⟩
    intro u w
    let E := ∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < rank then
      ‖(u.plainComponent b).coordinates.snd‖ₑ else 0
    have hE : ‖(u.plainComponent b).coordinates.snd‖ₑ ≤ E := by
      have he := Finset.single_le_sum
        (f := fun b : Ix (derivativeOrders n n) => if velocityOrder b.val < rank then
          ‖(u.plainComponent b).coordinates.snd‖ₑ else 0)
        (fun _ _ => bot_le) (Finset.mem_univ b)
      simpa only [b, if_pos hRank, E] using he
    have hw := plainCollisionGraph_norm_eq w r.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec 0 0 0 r).1
    have he := hPair (contDiff_smoothPhaseDerivatives f.property.1 q.field) r.property.1
      (hasCompactSupport_smoothPhaseDerivatives f.property.2 q.field) r.property.2
    rw [← hw] at he
    have he' := he.trans (mul_le_mul' (mul_le_mul' le_rfl
      ((hRoot f).trans (mul_le_mul' le_rfl hE))) le_rfl)
    simp only [List.map_cons, List.sum_cons]
    exact (enorm_add_le _ _).trans ((add_le_add he' (h f r)).trans_eq (by
      rw [add_mul, add_mul, mul_assoc B R]))

/-! ### The remainder of the differentiated form -/

/-- The first linearized component differs from its principal weighted pairing by a sum controlled
by strictly lower velocity orders. This is the bound for the term `II` of Proposition 4.8 and for
`K₄₂`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_particleDerivativeRemainder_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f h : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      let w := hK.smoothGraphLinear 0 0 0 h
      let p := ρ * polynomialWeightExponent ℓ a.val
      ‖FixedCollisionInput.first.derivativeComponentCore hK a.val p f h +
        FixedCollisionInput.first.pairing K [] [] (smoothPhaseDerivatives f a.val)
          (phaseBracketMul p h)‖ₑ ≤
        C * (∑ b : Ix (derivativeOrders n n), if velocityOrder b.val < velocityOrder a.val then
          ‖(u.plainComponent b).coordinates.snd‖ₑ else 0) * ‖w.coordinates.snd‖ₑ := by
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a.val
  have hLen : (∑ i, a.val i) = l.length := hl ▸ phaseOrder_wordIndex l
  let t : Term := ⟨0, [], []⟩
  let p := ρ * polynomialWeightExponent ℓ a.val
  let L := lowerTerms l t
  have hL (q : Term) (hq : q ∈ L) :
      q.field ∈ (derivativeOrders n n).indices ∧ velocityOrder q.field < velocityOrder a.val ∧
        p ≤ ρ * polynomialWeightExponent ℓ q.field := by
    have ht := lowerTerms_order_lt l t hq
    simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hl,
      show velocityOrder (0 : A) = 0 by simp [velocityOrder]] at ht
    have hV : (velocityOrder q.field : ℝ) ≤ velocityOrder a.val := by exact_mod_cast ht.2.le
    exact ⟨⟨ht.1.le.trans (hLen ▸ a.property.1), ht.2.le.trans a.property.2⟩, ht.2,
      mul_le_mul_of_nonneg_left (sub_le_sub_left hV ℓ) hρ⟩
  obtain ⟨C, hC, hBound⟩ := exists_particleLowerTerms_le hK
    (weightBudget_nonneg hρ hℓ a) (velocityOrder a.val) L hL
  refine ⟨C, hC, fun f h => ?_⟩
  intro u w p'
  let H := smoothCollisionCoreWeight p h
  have ht := FixedCollisionInput.leibnizPairing_eq_tested hK .first l t f.property.1 H.property.1
    f.property.2 H.property.2
  rw [← hLen, hl] at ht
  simp only [t, smoothPhaseDerivatives_zero, leibnizPairing, terms_eq_cons_lowerTerms,
    zero_add, hl, List.map_cons, List.sum_cons] at ht
  change _ = (-1 : ℝ) ^ (∑ i, a.val i) * FixedCollisionInput.first.pairing K [] [] f
    (smoothPhaseDerivatives (phaseBracketMul p h) a.val) at ht
  change ‖FixedCollisionInput.first.derivativeComponentCore hK a.val p f h + _‖ₑ ≤ _
  rw [FixedCollisionInput.derivativeComponentCore_apply, ← ht]
  let J := FixedCollisionInput.first.pairing K [] [] (smoothPhaseDerivatives f a.val)
    (phaseBracketMul p h)
  let E := (L.map fun q => FixedCollisionInput.first.pairing K q.fixed q.background
    (smoothPhaseDerivatives f q.field) (phaseBracketMul p h)).sum
  change ‖-(J + E) + J‖ₑ ≤ _
  rw [show -(J + E) + J = -E by ring, enorm_neg]
  exact hBound f h

end KineticTheory.Boltzmann

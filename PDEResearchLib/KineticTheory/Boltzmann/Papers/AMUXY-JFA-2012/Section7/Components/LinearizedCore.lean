import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.ParticleForm.ParticleFormExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.MixedPhase.MixedFormExtension

/-! # Differentiated linearized pairings with an independent test

In the component equation for `W̃^{ℓ-|β|} ∂^α_β g` the linearized operator appears as
`(W̃^{ℓ-|β|} ∂^α_β L₁ g, h)` with an independent test `h` in the order-zero collision graph (terms
`K₄` and `K₅`, pp. 1004–1006). On the smooth core all derivatives and weights are moved onto the
test, which gives `derivativeComponentCore`. This file proves that the form for `L₁ = -Γ(√μ, ·)`
extends continuously to the weighted graph times the order-zero graph.

## Main results

* `FixedCollisionInput.derivativeComponentCore`: the core form
  `(f, h) ↦ -(-1)^{|a|} ⟨Γ-side pairing of f, ∂^a(⟨v⟩^p h)⟩`.
* `IsPowerLawNonCutoff.exists_particleDerivativeForm`: the continuous extension for the first input
  side.

The proof expands `∂^a` of the pairing by the Leibniz formula (4.4). Each term puts some derivatives
on the input and the rest on the fixed Maxwellian. The weight `⟨v⟩^p` is transferred to the input
derivative, which carries a weight at least as large because the exponents decrease with `|β|`.

## Proof outline

`exists_particleDerivativeCore_le` writes `a` as a word of coordinate directions. It expands the
core form into the list of Leibniz terms of the first linearized pairing
(`exists_particleDerivativeSum_le`). Each term is bounded by the particle pairing estimate
`exists_phaseParticlePairing_le` of Section 4. The weight `⟨v⟩^p` of the test is moved to the input
derivative by `exists_smoothWeightedDissipation_le`. The continuous form is the extension of the
core form from the dense smooth cores.
-/

open Filter MeasureTheory PDEResLib
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

open FixedCollisionInput

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "S" => smoothCollisionCore
local notation "Ix" => PhaseDerivativeIndex
local notation "D" => phaseCollisionNorm
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph

/-! ### The core form -/

/-- The differentiated linearized pairing with the derivative moved onto the independent test,
together with its velocity weight `⟨v⟩^p`. On smooth inputs it equals `(⟨v⟩^p ∂^a L_side f, h)` with
`L_side` the linearized part for that side. -/
def FixedCollisionInput.derivativeComponentCore {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (a : A) (p : ℝ) :
    S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
  (-(-1 : ℝ) ^ (∑ i, a i)) • (side.pairingCore hK [] []).compl₂
    ((smoothCollisionCoreDerivative a).comp (smoothCollisionCoreWeight p))

/-- Unfolding `derivativeComponentCore`: `-((-1)^{|a|} · pairing f (∂^a(⟨v⟩^p h)))`. -/
theorem FixedCollisionInput.derivativeComponentCore_apply {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (side : FixedCollisionInput) (a : A) (p : ℝ) (f h : S) :
    side.derivativeComponentCore hK a p f h =
      -((-1 : ℝ) ^ (∑ i, a i) * side.pairing K [] [] f
        (smoothPhaseDerivatives (phaseBracketMul p h) a)) := by
  change -(-1 : ℝ) ^ (∑ i, a i) * _ = _
  rw [neg_mul]
  rfl

/-! ### Bounds and extension for the first side -/

/-- Each differentiated particle term of the Leibniz expansion is bounded by the collision norms of
the input in the weighted graph and of the test in the order-zero graph. The output weight `⟨v⟩^p`
is transferred to the input derivative `b`, which needs `p ≤ ρ (ℓ - |β_b|)`. -/
private theorem exists_particleDerivativeTerm_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ p : ℝ} (q : Term)
    (b : Ix (derivativeOrders n n)) (hb : b.val = q.field) (hp : 0 ≤ p)
    (hpb : p ≤ ρ * polynomialWeightExponent ℓ b.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖FixedCollisionInput.first.pairing K q.fixed q.background (smoothPhaseDerivatives f q.field)
        (phaseBracketMul p h)‖ ≤
        C * D (hK.smoothGraphLinear n ρ ℓ f) * D (hK.smoothGraphLinear 0 0 0 h) := by
  obtain ⟨C, hC, hT⟩ := hK.exists_phaseParticlePairing_le p hp q.fixed q.background
  obtain ⟨B, hB, hB'⟩ := hK.exists_smoothWeightedDissipation_le b hpb
  let R := B ^ (1 / 2 : ℝ)
  refine ⟨C.toReal * R.toReal, by positivity, fun f h => ?_⟩
  let u := hK.smoothGraphLinear n ρ ℓ f
  let v := hK.smoothGraphLinear 0 0 0 h
  have h₁ := ENNReal.rpow_le_rpow (hB' u f.property.1 ((hK.smoothGraphLinear_spec n ρ ℓ f).2 b p))
    (by norm_num : 0 ≤ (1 / 2 : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), phaseDissipation_root_eq_coordinates, hb] at h₁
  have h₂ := plainCollisionGraph_norm_eq v h.property.1.continuous.measurable
    (hK.smoothGraphLinear_spec 0 0 0 h).1
  have ht := hT (contDiff_smoothPhaseDerivatives f.property.1 q.field) h.property.1
    (hasCompactSupport_smoothPhaseDerivatives f.property.2 q.field) h.property.2
  rw [← h₂] at ht
  have h := ht.trans (mul_le_mul' (mul_le_mul' le_rfl h₁) le_rfl)
  have hf : C * R * ‖u.coordinates.snd‖ₑ * ‖v.coordinates.snd‖ₑ ≠ ⊤ := by
    dsimp only [R]
    finiteness
  rw [← mul_assoc C] at h
  simpa only [ENNReal.toReal_mul, toReal_enorm, phaseCollisionNorm] using ENNReal.toReal_mono hf h

/-- The bound of `exists_particleDerivativeTerm_le` summed over a finite list of Leibniz terms, all
of whose input derivatives are admissible and carry weight at least `p`. -/
private theorem exists_particleDerivativeSum_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ p : ℝ} (hp : 0 ≤ p) (L : List Term)
    (hL : ∀ q ∈ L, q.field ∈ (derivativeOrders n n).indices ∧
      p ≤ ρ * polynomialWeightExponent ℓ q.field) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖(L.map fun q => FixedCollisionInput.first.pairing K q.fixed q.background
        (smoothPhaseDerivatives f q.field) (phaseBracketMul p h)).sum‖ ≤
        C * D (hK.smoothGraphLinear n ρ ℓ f) * D (hK.smoothGraphLinear 0 0 0 h) := by
  induction L with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons q L ih =>
    obtain ⟨C, hC, hC'⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨hIndex, hWeight⟩ := hL q List.mem_cons_self
    obtain ⟨B, hB, hB'⟩ := exists_particleDerivativeTerm_le hK q ⟨q.field, hIndex⟩ rfl hp hWeight
    refine ⟨B + C, add_nonneg hB hC, fun f h => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans
      ((add_le_add (hB' f h) (hC' f h)).trans_eq (by rw [add_mul, add_mul]))

/-- Bound for `derivativeComponentCore` on the first side: the core form is at most
`C ‖f‖_{B̃^N_ℓ} ‖h‖_{B⁰}` on smooth inputs. The Leibniz terms (4.4) only take derivatives of order
at most `a`, whose weights dominate that of `a`. -/
private theorem exists_particleDerivativeCore_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {n : ℕ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) :
    let p := ρ * polynomialWeightExponent ℓ a.val
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f h : S,
      ‖FixedCollisionInput.first.derivativeComponentCore hK a.val p f h‖ ≤
        C * D (hK.smoothGraphLinear n ρ ℓ f) * D (hK.smoothGraphLinear 0 0 0 h) := by
  intro p
  obtain ⟨l, hl⟩ := exists_phaseWordIndex_eq a.val
  have hLen : (∑ i, a.val i) = l.length := hl ▸ phaseOrder_wordIndex l
  let t : Term := ⟨0, [], []⟩
  let L := terms l t
  have hTest (q : Term) (hq : q ∈ L) :
      q.field ∈ (derivativeOrders n n).indices ∧ p ≤ ρ * polynomialWeightExponent ℓ q.field := by
    rw [show L = {t with field := t.field + phaseWordIndex l} :: lowerTerms l t from
      terms_eq_cons_lowerTerms l t, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simpa only [t, zero_add, hl] using
        (show a.val ∈ (derivativeOrders n n).indices ∧ p ≤ p from ⟨a.property, le_rfl⟩)
    · have h := lowerTerms_order_lt l t hq
      simp only [t, Pi.zero_apply, Finset.sum_const_zero, zero_add, hl,
        show velocityOrder (0 : A) = 0 by simp [velocityOrder]] at h
      have hV : (velocityOrder q.field : ℝ) ≤ velocityOrder a.val := by exact_mod_cast h.2.le
      exact ⟨⟨h.1.le.trans (hLen ▸ a.property.1), h.2.le.trans a.property.2⟩,
        mul_le_mul_of_nonneg_left (sub_le_sub_left hV ℓ) hρ⟩
  obtain ⟨C, hC, hB⟩ := exists_particleDerivativeSum_le hK (weightBudget_nonneg hρ hℓ a) L hTest
  refine ⟨C, hC, fun f h => ?_⟩
  let H := smoothCollisionCoreWeight p h
  have hT := FixedCollisionInput.leibnizPairing_eq_tested hK .first l t f.property.1 H.property.1
    f.property.2 H.property.2
  rw [← hLen, hl] at hT
  simp only [t, smoothPhaseDerivatives_zero] at hT
  rw [FixedCollisionInput.derivativeComponentCore_apply, norm_neg]
  exact (le_of_eq (congrArg norm hT.symm)).trans (hB f h)

/-- The first differentiated linearized form, for `L₁ = -Γ(√μ, ·)`, acts continuously on an
independent order-zero collision test. It is the continuous extension of `derivativeComponentCore`
from the smooth core. The core bound `exists_particleDerivativeCore_le` is
`|core(f, h)| ≤ C ‖f‖_{B̃} ‖h‖_{B⁰}`. The smooth core is dense in both graphs, so the bilinear form
extends uniquely. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_particleDerivativeForm
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ) {n : ℕ} {ρ ℓ : ℝ}
    (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ) (a : Ix (derivativeOrders n n)) :
    ∃ F : W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ, ∀ f h : S,
      F (hK.smoothGraphLinear n ρ ℓ f) (hK.smoothGraphLinear 0 0 0 h) =
        FixedCollisionInput.first.derivativeComponentCore hK a.val
          (ρ * polynomialWeightExponent ℓ a.val) f h := by
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  obtain ⟨C, hC, hB⟩ := exists_particleDerivativeCore_le hK hρ hℓ a
  have hN {m : ℕ} {r k : ℝ} (u : W K m r k) : D u ≤ ‖u‖ := WithLp.norm_snd_le _ u.coordinates
  obtain ⟨F, _, hf⟩ := exists_extend_phaseCoreBilinear L L₀
    (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ)
    (hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0)
    (FixedCollisionInput.first.derivativeComponentCore hK a.val
      (ρ * polynomialWeightExponent ℓ a.val))
    hC (fun f h => (hB f h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hN (L f)) hC) (norm_nonneg _)
      |>.trans (mul_le_mul_of_nonneg_left (hN (L₀ h)) (by positivity))))
  exact ⟨F, hf⟩

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedGraph

/-! # The mixed macroscopic and microscopic bounds in (6.13)

In the estimate (6.13) of `K₁` (pp. 1001–1003), the terms `K₁₁₂ = (W̃ ∂ Γ(g₁, g₂), W̃ ∂ g₂)` and
`K₁₂₁` apply Proposition 4.7 and then use `W̃^{-1/2} ≤ 1` and the minimum in (4.7) in two different
ways. This file proves the differentiated Proposition 4.7 in a form that keeps both alternatives.
Either input can be the one measured only in the collision norm; the other then carries energy plus
collision norm.

## Main result

* `IsPowerLawNonCutoff.exists_mixedDerivativeBound`: for the differentiated trilinear form `Γ` with
  an independent order-zero test `w`, `|Γ(u, v, w)| ≤ C (‖u‖_{H̃} + ‖u‖_{B̃}) ‖v‖_{B̃} ‖w‖_{B⁰}` and
  `|Γ(u, v, w)| ≤ C ‖u‖_{B̃} (‖v‖_{H̃} + ‖v‖_{B̃}) ‖w‖_{B⁰}`.

## Proof outline

On the smooth core, the differentiated pairing is expanded by the Leibniz formula (4.4) into
background pairings `P(∂^{a₁} f, ∂^{a₂} g, ⟨v⟩^p h)` with `|a₁| + |a₂| ≤ N`. Each is bounded by
`exists_weightedPhaseComponent_le_mixedDissipation`. The two bounds of the theorem are continuous in
`(u, v, w)`, so they extend from the dense core.
-/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "V" => Vel 3
local notation "S" => smoothCollisionCore
local notation "W" => MixedDerivativeGraph
local notation "P" => PlainCollisionGraph
local notation "D" => phaseCollisionNorm
local notation "Ix" => PhaseDerivativeIndex
local notation "A" => PhaseMultiIndex 3 3

/-- On the smooth core, the differentiated pairing admits either choice of which input uses only the
collision norm, as in the mixed terms `K₁₁₂` and `K₁₂₁` of (6.13) (p. 1002). -/
private theorem exists_mixedDerivativeBound_core
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ρ ℓ : ℝ}
    (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f g h : S,
      let u := hK.smoothGraphLinear n ρ ℓ f
      let v := hK.smoothGraphLinear n ρ ℓ g
      let w := hK.smoothGraphLinear 0 0 0 h
      let p := ρ * polynomialWeightExponent ℓ a.val
      let B := ‖(-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative [])
        f g (smoothPhaseDerivatives (phaseBracketMul p h) a.val)‖ₑ
      B ≤ C * ((‖u.toEnergy‖ₑ + ‖u.coordinates.snd‖ₑ) * ‖v.coordinates.snd‖ₑ) *
        ‖w.coordinates.snd‖ₑ ∧
      B ≤ C * (‖u.coordinates.snd‖ₑ * (‖v.toEnergy‖ₑ + ‖v.coordinates.snd‖ₑ)) *
        ‖w.coordinates.snd‖ₑ := by
  obtain ⟨word, hWord⟩ := exists_phaseWordIndex_eq a.val
  let q := phaseLeibnizTerms word ⟨0, 0, []⟩
  let p := ρ * polynomialWeightExponent ℓ a.val
  have hlen : (∑ i, a.val i) = word.length := hWord ▸ phaseOrder_wordIndex word
  have hp := weightBudget_nonneg hρ hℓ a
  have hOrd (j : Fin q.length) :
      (∑ i, (q.get j).first i) + ∑ i, (q.get j).second i ≤ n := by
    have h := phaseLeibnizTerm_order_le word ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at h
    exact h.trans (hlen ▸ a.property.1)
  have hWt (j : Fin q.length) : p ≤ ρ * polynomialWeightExponent ℓ (q.get j).second := by
    have h := phaseLeibnizTerm_second_velocityOrder_le word ⟨0, 0, []⟩ (List.get_mem q j)
    simp only [velocityOrder, Pi.zero_apply, Finset.sum_const_zero, zero_add, hWord] at h
    have h' : (velocityOrder (q.get j).second : ℝ) ≤ velocityOrder a.val := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h' ℓ) hρ
  choose C hC hBound using fun j : Fin q.length =>
    hK.exists_weightedPhaseComponent_le_mixedDissipation hsoft hβ hn hρ hℓ
      (hOrd j) hp (hWt j) (q.get j).maxwellian
  refine ⟨∑ j, C j, ENNReal.sum_ne_top.2 fun j _ => hC j, fun f g h => ?_⟩
  intro u v w p' B
  let r := smoothCollisionCoreWeight p h
  let F (j : Fin q.length) := phaseBackgroundPairing K (maxwellianDerivative (q.get j).maxwellian)
    (smoothPhaseDerivatives f (q.get j).first) (smoothPhaseDerivatives g (q.get j).second)
    (phaseBracketMul p h)
  have hr := hK.phaseLeibnizTerms_eq_tested word f.property.1 g.property.1 r.property.1
    f.property.2 g.property.2 r.property.2
  rw [hWord] at hr
  have hEq : B = ‖∑ j, F j‖ₑ := by
    change ‖(-1 : ℝ) ^ (∑ i, a.val i) * phaseBackgroundPairing K (maxwellianDerivative [])
      f g (smoothPhaseDerivatives (phaseBracketMul p h) a.val)‖ₑ = _
    rw [hlen]
    exact congrArg enorm (hr.symm.trans (Fin.sum_univ_fun_getElem (l := q) (f := fun t =>
      phaseBackgroundPairing K (maxwellianDerivative t.maxwellian)
        (smoothPhaseDerivatives f t.first) (smoothPhaseDerivatives g t.second)
        (phaseBracketMul p h))).symm)
  have hw : eLpNorm (velocityDissipationProfile K h) 2 volume = ‖w.coordinates.snd‖ₑ := by
    rw [eLpNorm_velocityDissipationProfile]
    exact (plainCollisionGraph_norm_eq w h.property.1.continuous.measurable
      (hK.smoothGraphLinear_spec 0 0 0 h).1).symm
  have ht (j) := hBound j u v f.property.1 g.property.1 h.property.1
    f.property.2 g.property.2 h.property.2 (hK.smoothGraphLinear_spec n ρ ℓ f).2
      (hK.smoothGraphLinear_spec n ρ ℓ g).2
  simp only [graphDissipation, phaseDissipation_root_eq_coordinates, hw] at ht
  rw [hEq]
  constructor
  · exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (ht j).1).trans_eq
      (by rw [Finset.sum_mul, Finset.sum_mul]))
  · exact (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (ht j).2).trans_eq
      (by rw [Finset.sum_mul, Finset.sum_mul]))

/-- Proposition 4.7 (p. 981) on the differentiated weighted graph, retaining the two mixed bounds
needed for the projected energy estimate (6.13): one input in the collision norm, the other in
energy plus collision norm. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_mixedDerivativeBound
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {n : ℕ} {ρ ℓ : ℝ}
    (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    (a : Ix (derivativeOrders n n))
    (Γ : W K n ρ ℓ →L[ℝ] W K n ρ ℓ →L[ℝ] P K →L[ℝ] ℝ)
    (hΓ : ∀ f g h : S, let L := hK.smoothGraphLinear n ρ ℓ
      Γ (L f) (L g) (hK.smoothGraphLinear 0 0 0 h) = (-1 : ℝ) ^ (∑ i, a.val i) *
        phaseBackgroundPairing K (maxwellianDerivative []) f g
          (smoothPhaseDerivatives (phaseBracketMul (ρ * polynomialWeightExponent ℓ a.val) h)
            a.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v w,
      ‖Γ u v w‖ ≤ C * ((‖u.toEnergy‖ + D u) * D v) * D w ∧
      ‖Γ u v w‖ ≤ C * (D u * (‖v.toEnergy‖ + D v)) * D w := by
  obtain ⟨C, hC, h⟩ := exists_mixedDerivativeBound_core hK hsoft hβ hn hρ hℓ a
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun u v w => ?_⟩
  let Y := W K n ρ ℓ
  let L := hK.smoothGraphLinear n ρ ℓ
  let L₀ := hK.smoothGraphLinear 0 0 0
  let J (q : S × S × S) : Y × Y × P K := (L q.1, L q.2.1, L₀ q.2.2)
  have hDense : DenseRange J := (hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).prodMap
    ((hK.denseRange_smoothGraphLinear hsoft n hρ ℓ).prodMap
      (hK.denseRange_smoothGraphLinear hsoft 0 (ρ := 0) (by norm_num) 0))
  let e (q : Y × Y × P K) := ‖Γ q.1 q.2.1 q.2.2‖
  let b₁ (q : Y × Y × P K) :=
    C.toReal * ((‖q.1.toEnergy‖ + D q.1) * D q.2.1) * D q.2.2
  let b₂ (q : Y × Y × P K) :=
    C.toReal * (D q.1 * (‖q.2.1.toEnergy‖ + D q.2.1)) * D q.2.2
  have he : Continuous e := ((Γ.continuous.comp continuous_fst).clm_apply
    (continuous_fst.comp continuous_snd) |>.clm_apply (continuous_snd.comp continuous_snd)).norm
  have hD₁ := continuous_phaseCollisionNorm (K := K) |>.comp
    (continuous_fst : Continuous (Prod.fst : Y × Y × P K → Y))
  have hD₂ := continuous_phaseCollisionNorm (K := K) |>.comp
    (continuous_fst.comp continuous_snd : Continuous (fun q : Y × Y × P K => q.2.1))
  have hD₃ := continuous_phaseCollisionNorm (K := K) |>.comp
    (continuous_snd.comp continuous_snd : Continuous (fun q : Y × Y × P K => q.2.2))
  have hE₁ : Continuous (fun q : Y × Y × P K => ‖q.1.toEnergy‖) :=
    (PhaseDissipationSpace.toEnergy.continuous.comp continuous_fst).norm
  have hE₂ : Continuous (fun q : Y × Y × P K => ‖q.2.1.toEnergy‖) :=
    (PhaseDissipationSpace.toEnergy.continuous.comp (continuous_fst.comp continuous_snd)).norm
  have hb₁ : Continuous b₁ := (continuous_const.mul ((hE₁.add hD₁).mul hD₂)).mul hD₃
  have hb₂ : Continuous b₂ := (continuous_const.mul (hD₁.mul (hE₂.add hD₂))).mul hD₃
  refine hDense.induction_on (p := fun q => e q ≤ b₁ q ∧ e q ≤ b₂ q) (u, v, w)
    ((isClosed_le he hb₁).inter (isClosed_le he hb₂)) fun ⟨f, g, z⟩ => ?_
  have hz := h f g z
  dsimp only at hz
  change ‖Γ (L f) (L g) (L₀ z)‖ ≤ b₁ (J (f, g, z)) ∧
    ‖Γ (L f) (L g) (L₀ z)‖ ≤ b₂ (J (f, g, z))
  rw [hΓ]
  exact ⟨by
    simpa [b₁, J, L, L₀, phaseCollisionNorm, ENNReal.toReal_mul,
      ENNReal.toReal_add enorm_ne_top enorm_ne_top] using ENNReal.toReal_mono (by finiteness) hz.1,
    by
    simpa [b₂, J, L, L₀, phaseCollisionNorm, ENNReal.toReal_mul,
      ENNReal.toReal_add enorm_ne_top enorm_ne_top] using ENNReal.toReal_mono (by finiteness) hz.2⟩

end KineticTheory.Boltzmann.AMUXY.JFA

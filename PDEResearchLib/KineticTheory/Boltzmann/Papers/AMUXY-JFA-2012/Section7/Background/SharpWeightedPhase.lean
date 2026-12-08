import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Background.SharpWeightedVelocity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.WeightAllocation.WeightedSpatialComponentBound

/-! # Spatial allocation in the weighted trilinear estimate

This file carries out the phase-space step of Proposition 4.7 (p. 981). A Leibniz term
`T(∂^{a} f, ∂^{b} g, ∂^E μ^{1/2})`, tested with `⟨v⟩^p h`, is first bounded at each position `x` by
the velocity estimate of `SharpWeightedVelocity.lean`. The resulting product of velocity profiles is
then integrated in `x`. Since `|a| + |b| ≤ N` with `N ≥ 4`, one of the two inputs has at least two
spare spatial derivatives. That input is put in `L^∞_x` by the embedding `H²(ℝ³) ⊂ L^∞`, and the
other is paired with the test in `L²_x`. This is the derivative count `|α₁ + β₁| + 3/2 < N` on p.
981, which needs `N ≥ 4`.

## Main results

* `IsPowerLawNonCutoff.exists_weightedPhaseComponent_le_global`: the term is at most
  `C (‖u‖_{H̃} ‖v‖_{B̃} + ‖u‖_{B̃} ‖v‖_{H̃}) ‖h‖_{B⁰}`.
* `IsPowerLawNonCutoff.exists_weightedPhaseComponent_le_mixedDissipation`: the two alternatives
  `(‖u‖_{H̃} + ‖u‖_{B̃}) ‖v‖_{B̃}` and `‖u‖_{B̃} (‖v‖_{H̃} + ‖v‖_{B̃})`, used for the mixed terms of
  (6.13).

## Proof outline

At each position `x`, `exists_weightedBackgroundPairing_le_global` (or its mixed version) bounds the
velocity pairing of the slices by products of the velocity profiles `‖F(x, ·)‖_{L²}`,
`|||F(x, ·)|||` of the two inputs and `|||h(x, ·)|||` of the test. Integrating in `x`, the lemma
`exists_weightedPhaseComponent_profiles` bounds each product of profiles. The input with at most
`N/2` spatial derivatives is put in `L^∞ₓ`, and the remaining factors are paired in `L²ₓ`.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal ContDiff SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "A" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "J" => velocityDissipationProfile
local notation "L₂" => fun (F : V → ℝ≥0∞) => eLpNorm F 2 (volume : Measure V)

/-- Multiplication by `⟨v⟩⁰` is the identity. -/
private theorem AMUXY.JFA.phaseBracketMul_zero_eq (f : Phase → ℝ) : phaseBracketMul 0 f = f := by
  funext z
  simp [phaseBracketMul]

/-! ### Spatial allocation of derivatives -/

/-- Allocate two position derivatives to one input and use Cauchy–Schwarz in `x` for the other input
against the test. The three products of velocity profiles (energy × dissipation, dissipation ×
energy, dissipation × dissipation) use the same derivative budget. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseComponent_profiles
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hp : p ≤ ρ * polynomialWeightExponent ℓ b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      let F := smoothPhaseDerivatives f a
      let G := phaseBracketMul p (smoothPhaseDerivatives g b)
      let H := J K h
      (∫⁻ x, velocityL2Profile F x * J K G x * H x) ≤
        C * (‖u.toEnergy‖ₑ * graphDissipation v) * L₂ H ∧
      (∫⁻ x, J K F x * velocityL2Profile G x * H x) ≤
        C * (graphDissipation u * ‖v.toEnergy‖ₑ) * L₂ H ∧
      (∫⁻ x, J K F x * J K G x * H x) ≤
        C * (graphDissipation u * graphDissipation v) * L₂ H := by
  let a₀ : ℕ := ∑ i, a i
  let b₀ : ℕ := ∑ i, b i
  have hab₀ : a₀ + b₀ ≤ n := hab
  let ia : I (derivativeOrders n n) := ⟨a, phaseBudget_mem (by change a₀ ≤ n; omega)⟩
  let ib : I (derivativeOrders n n) := ⟨b, phaseBudget_mem (by change b₀ ≤ n; omega)⟩
  have ha : 0 ≤ ρ * polynomialWeightExponent ℓ a := weightBudget_nonneg hρ hℓ ia
  obtain ⟨A₀, hA₀, hDa⟩ := hK.exists_smoothDissipationProfile_le ia ha
  obtain ⟨B₀, hB₀, hDb⟩ := hK.exists_smoothDissipationProfile_le ib hp
  let Amax := 1 + A₀ + B₀
  have hAmax : Amax ≠ ⊤ := by dsimp only [Amax]; finiteness
  have hAmax₁ : 1 ≤ Amax := le_self_add.trans le_self_add
  have hAmax₂ : A₀ ≤ Amax := le_add_self.trans le_self_add
  have hAmax₃ : B₀ ≤ Amax := le_add_self
  have hChoose : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      (∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g : Phase → ℝ},
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f → HasCompactSupport g →
        IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
        let F := smoothPhaseDerivatives f a
        let G := phaseBracketMul p (smoothPhaseDerivatives g b)
        ((∀ᵐ x ∂(volume : Measure V), velocityL2Profile F x ≤ M * ‖u.toEnergy‖ₑ ∧
            J K F x ≤ M * graphDissipation u) ∨
         (∀ᵐ x ∂(volume : Measure V), velocityL2Profile G x ≤ M * ‖v.toEnergy‖ₑ ∧
            J K G x ≤ M * graphDissipation v))) := by
    by_cases ha₂ : a₀ + 2 ≤ n
    · obtain ⟨M, hM, hSlice⟩ := hK.exists_smoothWeightedSlice_le hsoft (a := a) ha₂ ha
      refine ⟨M, hM, fun u v {f g} hf hg hfc hgc huf hvg => Or.inl ?_⟩
      simpa only [phaseBracketMul_zero_eq, graphDissipation] using hSlice u (huf ia 0) hf hfc
    · have hb₂ : b₀ + 2 ≤ n := by omega
      obtain ⟨M, hM, hSlice⟩ := hK.exists_smoothWeightedSlice_le hsoft (a := b) hb₂ hp
      exact ⟨M, hM, fun u v {f g} hf hg hfc hgc huf hvg => Or.inr
        (hSlice v (hvg ib p) hg hgc)⟩
  obtain ⟨M, hM, hSlice⟩ := hChoose
  refine ⟨M * Amax, by finiteness,
    fun u v {f g h₀} hf hg hh hfc hgc hhc huf hvg => ?_⟩
  let F := smoothPhaseDerivatives f a
  let G₀ := smoothPhaseDerivatives g b
  let G := phaseBracketMul p G₀
  let U := ‖u.toEnergy‖ₑ
  let W := ‖v.toEnergy‖ₑ
  let D₁ := graphDissipation u
  let D₂ := graphDissipation v
  let H := J K h₀
  have hF := contDiff_smoothPhaseDerivatives hf a
  have hG₀ := contDiff_smoothPhaseDerivatives hg b
  have hG := contDiff_phaseBracketMul p hG₀
  have hN₁ := measurable_velocityL2Profile hF.continuous.measurable
  have hN₂ := measurable_velocityL2Profile hG.continuous.measurable
  have hJ₁ := measurable_velocityDissipationProfile hF.continuous.measurable (K := K)
  have hJ₂ := measurable_velocityDissipationProfile hG.continuous.measurable (K := K)
  have hH := measurable_velocityDissipationProfile hh.continuous.measurable (K := K)
  have hD₁ : L₂ (J K F) ≤ Amax * D₁ := by
    have he := hDa u hf huf
    change L₂ (J K (phaseBracketMul 0 F)) ≤ A₀ * D₁ at he
    rw [phaseBracketMul_zero_eq] at he
    exact he.trans (mul_le_mul' hAmax₂ le_rfl)
  have hD₂ : L₂ (J K G) ≤ Amax * D₂ :=
    (hDb v hg hvg).trans (mul_le_mul' hAmax₃ le_rfl)
  have hU : L₂ (velocityL2Profile F) ≤ Amax * U := by
    have he := smoothL2Profile_le ia ha u hf huf
    change L₂ (velocityL2Profile (phaseBracketMul 0 F)) ≤ U at he
    rw [phaseBracketMul_zero_eq] at he
    exact he.trans (le_mul_of_one_le_left' hAmax₁)
  have hW : L₂ (velocityL2Profile G) ≤ Amax * W :=
    (smoothL2Profile_le ib hp v hg hvg).trans (le_mul_of_one_le_left' hAmax₁)
  have hfD := graphDissipation_ne_top u
  have hgD := graphDissipation_ne_top v
  rcases hSlice u v hf hg hfc hgc huf hvg with hSlice | hSlice
  · have h₁ := (integral_profileProduct_le hN₁ hJ₂ hH (by finiteness :
      M * U ≠ ⊤)).1 (hSlice.mono fun _ hx => hx.1)
    have h₂ := (integral_profileProduct_le hJ₁ hN₂ hH (by finiteness :
      M * D₁ ≠ ⊤)).1 (hSlice.mono fun _ hx => hx.2)
    have h₃ := (integral_profileProduct_le hJ₁ hJ₂ hH (by finiteness :
      M * D₁ ≠ ⊤)).1 (hSlice.mono fun _ hx => hx.2)
    exact ⟨(h₁.trans (mul_le_mul' (mul_le_mul' le_rfl hD₂) le_rfl)).trans_eq (by ac_rfl),
      (h₂.trans (mul_le_mul' (mul_le_mul' le_rfl hW) le_rfl)).trans_eq (by ac_rfl),
      (h₃.trans (mul_le_mul' (mul_le_mul' le_rfl hD₂) le_rfl)).trans_eq (by ac_rfl)⟩
  · have h₁ := (integral_profileProduct_le hN₁ hJ₂ hH (by finiteness :
      M * D₂ ≠ ⊤)).2 (hSlice.mono fun _ hx => hx.2)
    have h₂ := (integral_profileProduct_le hJ₁ hN₂ hH (by finiteness :
      M * W ≠ ⊤)).2 (hSlice.mono fun _ hx => hx.1)
    have h₃ := (integral_profileProduct_le hJ₁ hJ₂ hH (by finiteness :
      M * D₂ ≠ ⊤)).2 (hSlice.mono fun _ hx => hx.2)
    exact ⟨(h₁.trans (mul_le_mul' (mul_le_mul' le_rfl hU) le_rfl)).trans_eq (by ac_rfl),
      (h₂.trans (mul_le_mul' (mul_le_mul' le_rfl hD₁) le_rfl)).trans_eq (by ac_rfl),
      (h₃.trans (mul_le_mul' (mul_le_mul' le_rfl hD₁) le_rfl)).trans_eq (by ac_rfl)⟩

/-! ### The phase estimates -/

/-- With the sharper velocity bound in Proposition 4.7, two spare spatial derivatives on either
input suffice to integrate the pairing: `‖·‖ ≤ C (‖u‖_{H̃} ‖v‖_{B̃} + ‖u‖_{B̃} ‖v‖_{H̃}) ‖h‖_{B⁰}`.
-/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseComponent_le_global
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ ≤
        C * (‖u.toEnergy‖ₑ * graphDissipation v + graphDissipation u * ‖v.toEnergy‖ₑ) *
          L₂ (J K h) := by
  obtain ⟨M, hM, hProfiles⟩ := hK.exists_weightedPhaseComponent_profiles hsoft hn hρ hℓ hab hp
  obtain ⟨C, hC, h⟩ := hK.exists_weightedBackgroundPairing_le_global hsoft hβ p hp₀ E
  refine ⟨C * M, by finiteness, fun u v {f g h₀} hf hg hh hfc hgc hhc huf hvg => ?_⟩
  let F := smoothPhaseDerivatives f a
  let G₀ := smoothPhaseDerivatives g b
  let G := phaseBracketMul p G₀
  have hF := contDiff_smoothPhaseDerivatives hf a
  have hG₀ := contDiff_smoothPhaseDerivatives hg b
  have hG := contDiff_phaseBracketMul p hG₀
  have h₁ := (hProfiles u v hf hg hh hfc hgc hhc huf hvg)
  refine (enorm_integral_le_profileProducts
    (F' := J K F) (G' := velocityL2Profile G)
    (measurable_velocityL2Profile hF.continuous.measurable)
    (measurable_velocityDissipationProfile (K := K) hG.continuous.measurable)
    (measurable_velocityDissipationProfile (K := K) hh.continuous.measurable) hC
    (fun x => ?_)).trans ?_
  · let fₓ := smoothVelocitySlice F hF (hasCompactSupport_smoothPhaseDerivatives hfc a) x
    let gₓ := smoothVelocitySlice G₀ hG₀ (hasCompactSupport_smoothPhaseDerivatives hgc b) x
    let hₓ := smoothVelocitySlice h₀ hh hhc x
    have hGx : (weightedSchwartzCLM p gₓ : V → ℝ) = fun v => G (x, v) :=
      funext fun v => weightedSchwartzCLM_apply p gₓ v
    have hHx : (weightedSchwartzCLM p hₓ : V → ℝ) = fun v => phaseBracketMul p h₀ (x, v) :=
      funext fun v => weightedSchwartzCLM_apply p hₓ v
    have he := h fₓ gₓ hₓ
    rw [hGx, hHx] at he
    exact he
  · exact (mul_le_mul' le_rfl (add_le_add h₁.1 h₁.2.1)).trans_eq (by
      rw [← add_mul, ← mul_add]; ac_rfl)

/-- The phase version of the weighted estimate in either order of the Gaussian and microscopic
inputs in (6.13): one input is measured only in the collision norm `B̃`, the other in `H̃ + B̃`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_weightedPhaseComponent_le_mixedDissipation
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s)
    {n : ℕ} {ρ ℓ p : ℝ} (hn : 4 ≤ n) (hρ : 0 ≤ ρ) (hℓ : (n : ℝ) ≤ ℓ)
    {a b : A} (hab : (∑ i, a i) + ∑ i, b i ≤ n)
    (hp₀ : 0 ≤ p) (hp : p ≤ ρ * polynomialWeightExponent ℓ b) (E : List V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u v : MixedDerivativeGraph K n ρ ℓ) {f g h : Phase → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      HasCompactSupport f → HasCompactSupport g → HasCompactSupport h →
      IsSmoothGraphRepresentative u f → IsSmoothGraphRepresentative v g →
      let Q := ‖phaseBackgroundPairing K (maxwellianDerivative E) (smoothPhaseDerivatives f a)
        (smoothPhaseDerivatives g b) (phaseBracketMul p h)‖ₑ
      Q ≤ C * ((‖u.toEnergy‖ₑ + graphDissipation u) * graphDissipation v) * L₂ (J K h) ∧
      Q ≤ C * (graphDissipation u * (‖v.toEnergy‖ₑ + graphDissipation v)) * L₂ (J K h) := by
  obtain ⟨M, hM, hProfiles⟩ := hK.exists_weightedPhaseComponent_profiles hsoft hn hρ hℓ hab hp
  obtain ⟨C, hC, h⟩ := hK.exists_weightedBackgroundPairing_le_mixedDissipation hβ p hp₀ E
  refine ⟨C * M, by finiteness, fun u v {f g h₀} hf hg hh hfc hgc hhc huf hvg => ?_⟩
  let F := smoothPhaseDerivatives f a
  let G₀ := smoothPhaseDerivatives g b
  let G := phaseBracketMul p G₀
  have hF := contDiff_smoothPhaseDerivatives hf a
  have hG₀ := contDiff_smoothPhaseDerivatives hg b
  have hG := contDiff_phaseBracketMul p hG₀
  have hN₁ := measurable_velocityL2Profile hF.continuous.measurable
  have hN₂ := measurable_velocityL2Profile hG.continuous.measurable
  have hJ₁ := measurable_velocityDissipationProfile (K := K) hF.continuous.measurable
  have hJ₂ := measurable_velocityDissipationProfile (K := K) hG.continuous.measurable
  have hH := measurable_velocityDissipationProfile (K := K) hh.continuous.measurable
  have hProfiles' := hProfiles u v hf hg hh hfc hgc hhc huf hvg
  have hs (x : V) :
      let P := ‖backgroundCollisionPairing K (maxwellianDerivative E)
        (fun v => F (x, v)) (fun v => G₀ (x, v)) (fun v => phaseBracketMul p h₀ (x, v))‖ₑ
      P ≤ C * (velocityL2Profile F x * J K G x + J K F x * J K G x) * J K h₀ x ∧
      P ≤ C * (J K F x * velocityL2Profile G x + J K F x * J K G x) * J K h₀ x := by
    let fₓ := smoothVelocitySlice F hF (hasCompactSupport_smoothPhaseDerivatives hfc a) x
    let gₓ := smoothVelocitySlice G₀ hG₀ (hasCompactSupport_smoothPhaseDerivatives hgc b) x
    let hₓ := smoothVelocitySlice h₀ hh hhc x
    have hGx : (weightedSchwartzCLM p gₓ : V → ℝ) = fun v => G (x, v) :=
      funext fun v => weightedSchwartzCLM_apply p gₓ v
    have hHx : (weightedSchwartzCLM p hₓ : V → ℝ) = fun v => phaseBracketMul p h₀ (x, v) :=
      funext fun v => weightedSchwartzCLM_apply p hₓ v
    have he := h fₓ gₓ hₓ
    dsimp only at he
    rw [hGx, hHx] at he
    exact he
  refine ⟨(enorm_integral_le_profileProducts (F' := J K F) (G' := J K G)
    hN₁ hJ₂ hH hC (fun x => (hs x).1)).trans ?_,
    (enorm_integral_le_profileProducts (F' := J K F) (G' := J K G)
      hJ₁ hN₂ hH hC (fun x => (hs x).2)).trans ?_⟩
  · exact (mul_le_mul' le_rfl (add_le_add hProfiles'.1 hProfiles'.2.2)).trans_eq (by
      rw [← add_mul, ← mul_add, ← add_mul]; ac_rfl)
  · exact (mul_le_mul' le_rfl (add_le_add hProfiles'.2.1 hProfiles'.2.2)).trans_eq (by
      rw [← add_mul, ← mul_add, ← mul_add]; ac_rfl)

end KineticTheory.Boltzmann

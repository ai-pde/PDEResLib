import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Energy.Velocity.VelocityAbsorption
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.PhaseCollisionLeibniz
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.WeightedParticlePhase

/-! # Integrated velocity interpolation and weight absorption for (6.15)

This file integrates the velocity estimates of `VelocityAbsorption.lean` over position for compact
smooth phase fields. They are the phase-space inputs of
`Energy/Linearized/ComponentVelocityAbsorption.lean`.

## Main definitions and results

* `phaseVelocityEnergy`: `∫ₓ ‖f(x, ·)‖²_{L²_q}`, the lower velocity weight of (6.15) integrated in
  position.
* `IsPowerLawNonCutoff.exists_phaseVelocityEnergy_absorb`: the case without velocity derivatives.
* `IsPowerLawNonCutoff.exists_phaseVelocityDerivativeEnergy_absorb`: the case with one velocity
  derivative.

## Implementation notes

For a compact smooth phase field each velocity slice is a Schwartz function (`smoothVelocitySlice`).
The velocity estimates apply slice by slice and are integrated in `x`. The constants are uniform in
`x`.
-/

open MeasureTheory PDEResLib
open scoped ContDiff ENNReal LineDeriv SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "W" => weightedSchwartzCLM

/-! ### The integrated lower velocity norm -/

/-- The lower velocity weight `∫ₓ ∫ᵥ ⟨v⟩^q f²` in (6.15), integrated in position. -/
def AMUXY.JFA.phaseVelocityEnergy (q : ℝ) (f : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : V, weightedVelocityEnergy q (fun v => f (x, v))

/-- The weighted velocity energy of the slices of a measurable phase function is measurable in `x`.
-/
theorem AMUXY.JFA.measurable_weightedVelocityEnergy_slice (q : ℝ) {f : Phase → ℝ}
    (hf : Measurable f) :
    Measurable (fun x : V => weightedVelocityEnergy q (fun v => f (x, v))) :=
  (((continuous_bracket_rpow q).measurable.comp measurable_snd).mul
    (hf.pow_const (2 : ℕ))).ennreal_ofReal.lintegral_prod_right'

/-- `phaseVelocityEnergy q f = ‖⟨v⟩^{q/2} f‖²_{L²(ℝ⁶)}`. -/
theorem AMUXY.JFA.phaseVelocityEnergy_eq_eLpNorm_sq (q : ℝ) {f : Phase → ℝ} (hf : Measurable f) :
    phaseVelocityEnergy q f = eLpNorm (phaseBracketMul (q / 2) f) 2 volume ^ 2 := by
  rw [eLpNorm_two_sq, phaseVelocityEnergy]
  have hM : Measurable (phaseBracketMul (q / 2) f) :=
    ((contDiff_bracket_rpow (q / 2)).continuous.measurable.comp measurable_snd).mul hf
  change _ = ∫⁻ x : Phase, ‖phaseBracketMul (q / 2) f x‖ₑ ^ (2 : ℕ)
    ∂((volume : Measure V).prod (volume : Measure V))
  rw [lintegral_prod _ (hM.enorm.pow_const (2 : ℕ)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, eLpNorm_two_sq]
  rfl

/-- The weighted velocity slice of a compact smooth phase field is the slice of the weighted field.
-/
private theorem AMUXY.JFA.smoothVelocitySlice_weight {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (p : ℝ) (x : V) :
    (W p (smoothVelocitySlice f hf hc x) : V → ℝ) = fun v => phaseBracketMul p f (x, v) :=
  funext fun v => weightedSchwartzCLM_apply p (smoothVelocitySlice f hf hc x) v

/-! ### Absorption estimates -/

/-- With no velocity derivatives, the lower velocity weight is bounded by a small part of the
weighted dissipation plus the unweighted one. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseVelocityEnergy_absorb
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      phaseVelocityEnergy γ (phaseBracketMul p f) ≤
        C * sliceDissipation K f + ENNReal.ofReal δ * sliceDissipation K (phaseBracketMul p f) := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedVelocityEnergy_absorb hp hδ
  refine ⟨C, hC, fun {f} hf hc => ?_⟩
  rw [phaseVelocityEnergy, sliceDissipation, sliceDissipation, ← lintegral_const_mul' _ _ hC,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((measurable_sliceEnergy K hf.continuous.measurable).const_mul C)]
  refine lintegral_mono fun x => ?_
  have he := h (smoothVelocitySlice f hf hc x)
  rw [smoothVelocitySlice_weight hf hc] at he
  exact he

/-- One velocity derivative allows the lower weight to be charged to the preceding weighted
derivative and a small diagonal dissipation. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_phaseVelocityDerivativeEnergy_absorb
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {p q δ : ℝ} (hpq : p ≤ q) (e : V) (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      let f' := phaseDirectionalDerivative (0, e) f
      phaseVelocityEnergy γ (phaseBracketMul p f') ≤
        C * sliceDissipation K (phaseBracketMul q f) +
          ENNReal.ofReal δ * sliceDissipation K (phaseBracketMul p f') := by
  obtain ⟨C, hC, h⟩ := hK.exists_weightedLineDerivEnergy_absorb hpq e hδ
  refine ⟨C, hC, fun {f} hf hc => ?_⟩
  intro f'
  have hq := (contDiff_phaseBracketMul q hf).continuous.measurable
  rw [phaseVelocityEnergy, sliceDissipation, sliceDissipation, ← lintegral_const_mul' _ _ hC,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((measurable_sliceEnergy K hq).const_mul C)]
  refine lintegral_mono fun x => ?_
  have he := h (smoothVelocitySlice f hf hc x)
  rw [lineDeriv_smoothVelocitySlice hf hc, smoothVelocitySlice_weight,
    smoothVelocitySlice_weight hf hc] at he
  exact he

end KineticTheory.Boltzmann

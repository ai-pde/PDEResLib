import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Spatial.SpatialComponents
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeightMultipliers

/-! # Lower velocity weights on mixed-derivative phase components

The weighted spaces `H^N_ℓ` and `B^N_ℓ` of Section 4 of [AMUXY12] put the weight `W^{ℓ-|β|}` on
`∂^α_β u`, and the modified spaces of Proposition 4.7 put `W̃^{ℓ-|β|}`. Both are realized here as
one family of phase Sobolev graphs `MixedDerivativeGraph K N ρ ℓ`, with component weight
`⟨v⟩^{ρ(ℓ - |β|)}` (`ρ = 1` for the usual weight, `ρ = |2s + γ|` for the modified one) and with
the collision dissipation `∑ ∫ |||⟨v⟩^{ρ(ℓ-|β|)} ∂^α_β u(x, ·)|||² dx`. The estimates use each
component at a reduced weight `p ≤ ρ(ℓ - |β|)`; this file shows that lowering the weight keeps the
`L²` and dissipation bounds.

## Main definitions

* `AMUXY.JFA.MixedDerivativeGraph K N ρ ℓ`: the graph space with its dissipation.
* `AMUXY.JFA.mixedWeightedComponent u a p`: the component of index `a` at weight `⟨v⟩^p`.

## Main results

* `AMUXY.JFA.mixedWeightedComponent_memLp_le`: `‖⟨v⟩^p ∂^a u‖_{L²} ≤ ‖u‖`.
* `IsPowerLawNonCutoff.exists_sliceDissipation_mul_nonposWeight_le`: multiplying by `⟨v⟩^r`,
  `r ≤ 0`, is bounded in the phase dissipation.
* `IsPowerLawNonCutoff.exists_mixedWeightedComponent_dissipation_le`:
  `∫ |||⟨v⟩^p ∂^a u(x, ·)|||² dx ≤ C D(u)`.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory PDEResLib
open scoped ENNReal NNReal

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

local notation "V" => Vel 3
local notation "Idx" => PhaseMultiIndex 3 3
local notation "I" => PhaseDerivativeIndex
local notation "w" => ContinuousWeight.bracketRpow V

/-- A common polynomial graph covers the two exponents in Propositions 4.6
and 4.7. The slope is respectively one and (|2s+gamma|). The component of index `(α, β)`,
`|α| + |β| ≤ N`, `|β| ≤ N`, carries the weight `⟨v⟩^{ρ(ℓ - |β|)}`. -/
abbrev AMUXY.JFA.MixedDerivativeGraph (K : CollisionKernel 3) (N : ℕ) (ρ ℓ : ℝ) :=
  PhaseDissipationSpace K (derivativeOrders N N)
    (w ∘ fun a => ρ * polynomialWeightExponent ℓ a)

/-- The physical derivative in the mixed graph, at a test weight (p): `⟨v⟩^p ∂^a u`, computed from
the stored weighted component. -/
def AMUXY.JFA.mixedWeightedComponent {N : ℕ} {ρ ℓ : ℝ}
    (u : PhaseSobolevSpace (derivativeOrders N N)
      (w ∘ fun a => ρ * polynomialWeightExponent ℓ a)) (a : Idx) (p : ℝ) : Phase → ℝ :=
  fun z => bracket z.2 ^ p * phaseComponentRepresentative
    (w ∘ fun a => ρ * polynomialWeightExponent ℓ a) u.components a z

/-- On an admissible index the reduced weight is a multiplier of the
stored component: `⟨v⟩^p ∂^a u = ⟨v⟩^{p - ρ(ℓ - |β|)} · (stored component)`. -/
theorem AMUXY.JFA.mixedWeightedComponent_eq_mul {N : ℕ} {ρ ℓ : ℝ}
    (u : PhaseSobolevSpace (derivativeOrders N N)
      (w ∘ fun a => ρ * polynomialWeightExponent ℓ a))
    (a : I (derivativeOrders N N)) (p : ℝ) :
    mixedWeightedComponent u a.val p = fun z =>
      bracket z.2 ^ (p - ρ * polynomialWeightExponent ℓ a.val) * u.components a z := by
  funext z
  have hcomponent := phaseWeight_mul_componentRepresentative
    (w ∘ fun a => ρ * polynomialWeightExponent ℓ a) u.components a z
  rw [← hcomponent]
  change _ = bracket z.2 ^ (p - ρ * polynomialWeightExponent ℓ a.val) *
    (bracket z.2 ^ (ρ * polynomialWeightExponent ℓ a.val) *
      phaseComponentRepresentative (w ∘ fun a => ρ * polynomialWeightExponent ℓ a)
        u.components a.val z)
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos _), sub_add_cancel]
  rfl

/-- Lowering a component's weight preserves ordinary L² and gives its
bound by the same Hilbert norm. -/
theorem AMUXY.JFA.mixedWeightedComponent_memLp_le {N : ℕ} {ρ ℓ p : ℝ}
    (u : PhaseSobolevSpace (derivativeOrders N N)
      (w ∘ fun a => ρ * polynomialWeightExponent ℓ a)) (a : I (derivativeOrders N N))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val) :
    Measurable (mixedWeightedComponent u a.val p) ∧
      MemLp (mixedWeightedComponent u a.val p) 2 volume ∧
      eLpNorm (mixedWeightedComponent u a.val p) 2 volume ≤ ‖u‖ₑ := by
  rw [mixedWeightedComponent_eq_mul]
  let r := p - ρ * polynomialWeightExponent ℓ a.val
  have hr : r ≤ 0 := sub_nonpos.mpr hp
  let q (z : Phase) := bracket z.2 ^ r
  have hq : Measurable q := (continuous_bracket_rpow _).measurable.comp measurable_snd
  have hC : ∀ z : Phase, ‖q z * u.components a z‖ₑ ≤ ‖u.components a z‖ₑ := by
    intro z
    rw [enorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (bracket_rpow_nonneg _ _)]
    exact ENNReal.ofReal_le_one.mpr (by
      simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hr)
  have hmeas : Measurable (fun z => q z * u.components a z) :=
    hq.mul (Lp.stronglyMeasurable _).measurable
  have hb := eLpNorm_mono_enorm (μ := (volume : Measure Phase)) (p := 2) hC
  have hLp : MemLp (fun z => q z * u.components a z) 2 volume :=
    ⟨hmeas.aestronglyMeasurable, hb.trans_lt (Lp.memLp (u.components a)).2⟩
  refine ⟨hmeas, hLp, hb.trans ?_⟩
  rw [← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u.components a)

/-- Negative bracket multipliers are bounded in pure phase dissipation.
The bound uses the weighted L² part of Proposition 2.2:
`∫ |||⟨v⟩^r f(x, ·)|||² dx ≤ C ∫ |||f(x, ·)|||² dx` for `r ≤ 0`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_sliceDissipation_mul_nonposWeight_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (r : ℝ) (hr : r ≤ 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Phase → ℝ}, Measurable f →
      sliceDissipation K (fun z => bracket z.2 ^ r * f z) ≤ C * sliceDissipation K f := by
  obtain ⟨A, hA, hA'⟩ := hK.exists_sliceDissipation_mul_le_weighted
  obtain ⟨B, hB, hB'⟩ := exists_phaseWeightedSq_le_sliceDissipation hK
  let L := max (‖r‖ ^ 2) (2 ^ 2)
  let q (z : Phase) := bracket z.2 ^ r
  have hq : Measurable q := (continuous_bracket_rpow _).measurable.comp measurable_snd
  have hL : 0 ≤ L := le_max_of_le_left (sq_nonneg _)
  have hU (z : Phase) : |q z| ≤ 1 := by
    rw [abs_of_nonneg (bracket_rpow_nonneg _ _)]
    simpa only [Real.rpow_zero] using bracket_rpow_mono (ξ := z.2) hr
  have hq2 (z : Phase) : q z ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hU z) 2
  have hqD (x v v' : V) :
      (q (x, v') - q (x, v)) ^ 2 ≤ L * min (‖v' - v‖ ^ 2) 1 := by
    simpa only [L, NNReal.coe_one, mul_one, coe_nnnorm] using
      sq_velocityDifference_le (q := q) (A := 1) (B := ‖r‖₊) hU
        (fun _ => lipschitzWith_bracket_rpow_nonpos hr) x v v'
  refine ⟨2 * (1 + ENNReal.ofReal L * A * B), by finiteness, fun {f} hf => ?_⟩
  have h := hA' hq hf zero_le_one hL hq2 hqD
  exact h.trans (by
    simp only [ENNReal.ofReal_one, mul_assoc, mul_add, add_mul, one_mul]
    gcongr
    exact hB' hf)

/-- The dissipation bound on the mixed graph at any smaller velocity exponent:
`∫ |||⟨v⟩^p ∂^a u(x, ·)|||² dx ≤ C D(u)` for `p ≤ ρ(ℓ - |β|)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_mixedWeightedComponent_dissipation_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {N : ℕ} {ρ ℓ p : ℝ} (a : I (derivativeOrders N N))
    (hp : p ≤ ρ * polynomialWeightExponent ℓ a.val) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : MixedDerivativeGraph K N ρ ℓ,
      sliceDissipation K (mixedWeightedComponent u.toEnergy a.val p) ≤
        C * phaseDissipation K u.toEnergy := by
  obtain ⟨C, hC, h⟩ := hK.exists_sliceDissipation_mul_nonposWeight_le _
    (sub_nonpos.mpr hp)
  refine ⟨C, hC, fun u => ?_⟩
  rw [mixedWeightedComponent_eq_mul]
  refine (h (Lp.stronglyMeasurable _).measurable).trans (mul_le_mul' le_rfl ?_)
  unfold phaseDissipation
  exact Finset.single_le_sum (f := fun b => sliceDissipation K (u.toEnergy.components b))
    (fun _ _ => bot_le) (Finset.mem_univ a)

end KineticTheory.Boltzmann

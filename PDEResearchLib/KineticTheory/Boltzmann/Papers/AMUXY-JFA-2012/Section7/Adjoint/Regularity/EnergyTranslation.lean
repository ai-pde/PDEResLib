import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section7.Adjoint.Weights.WeightRatios
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Transport.EnergyRestriction
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear

/-! # Short spatial and velocity translations in the weighted energy

Translations `z ↦ z + d` of phase space act on the weighted energy `H(I, ⟨v⟩^p)` when the velocity
part of the shift is short, `|d_v| ≤ 1/2`. On the stored component `⟨v⟩^{p(a)} ∂^a u` the
translation must also correct the weight, by the factor `⟨v⟩^{p(a)} / ⟨v + d_v⟩^{p(a)}`. This factor
lies between `2^{-|p(a)|}` and `2^{|p(a)|}`. The translated components again satisfy the weak
derivative relations, so the result is an element of the same graph.

## Main results

* `phaseEnergyTranslate`: the translation as a map on the energy graph.
* `phaseEnergyTranslate_component`, `phaseEnergyTranslate_derivative`,
  `phaseEnergyTranslate_representative`: its stored components, weak derivatives and representative
  are the translates of those of `u`.

These are the translations in the difference-quotient argument of `DifferenceTests.lean` and
`VariationalRegularity.lean`.

## Implementation notes

Each stored coordinate is translated by composing with the measure-preserving translation and
multiplying by the bounded weight ratio, a composition of two bounded operators on `L²`. The
short-shift hypothesis `|d_v| ≤ 1/2` keeps the ratio bounded by `2^{|r|}` uniformly in `v`.
-/

open Filter MeasureTheory PDEResLib TopologicalSpace
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

local notation "A" => PhaseMultiIndex 3 3
local notation "w" => ContinuousWeight.bracketRpow (Vel 3)
local notation "L" => PhaseL2 3 3

variable {I : PhaseDerivativeSet 3 3} {p : A → ℝ}

/-! ### Weight ratios and measure preservation -/

/-- For `|d_v| ≤ 1/2`, the weight ratio `⟨v⟩^r / ⟨v + d_v⟩^r` is at most `2^{|r|}` (Peetre's
inequality). -/
theorem weightRatio_inv_bound (r : ℝ) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) (z : Phase) :
    ‖bracket z.2 ^ r / bracket (z + d).2 ^ r‖ ≤ 2 ^ |r| := by
  rw [Real.norm_of_nonneg (div_nonneg (bracket_rpow_pos _ _).le (bracket_rpow_pos _ _).le)]
  have h := bracketRpow_shift_ratio_le r (z + d).2 (-d.2) (by simpa only [norm_neg] using hd)
  simpa only [Prod.snd_add, add_neg_cancel_right] using h

/-- Translation of phase space preserves Lebesgue measure. -/
theorem phaseTranslationPreserving (d : Phase) :
    MeasurePreserving (fun z : Phase => z + d) volume volume := by
  letI : (volume : Measure Phase).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact measurePreserving_add_right volume d

/-! ### Translation of the stored components -/

/-- Translation of one stored `L²` coordinate with weight exponent `r`, corrected by the weight
ratio `⟨v⟩^r / ⟨v + d_v⟩^r` so that the result stores `⟨v⟩^r` times the translated derivative. -/
private def translateCoordinate (r : ℝ) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) : L →L[ℝ] L :=
  (C0Semigroup.mulL2 (fun z : Phase => bracket z.2 ^ r / bracket (z + d).2 ^ r)
    (by
      apply Continuous.aestronglyMeasurable
      exact ((continuous_bracket_rpow r).comp continuous_snd).div
        ((continuous_bracket_rpow r).comp (continuous_snd.comp (continuous_add_const d)))
        (fun _ => (bracket_rpow_pos _ _).ne'))
    (2 ^ |r|) (weightRatio_inv_bound r d hd)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ (phaseTranslationPreserving d)).toContinuousLinearMap

/-- Pointwise a.e. formula for `translateCoordinate`. -/
private theorem translateCoordinate_ae (r : ℝ) (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2) (u : L) :
    (translateCoordinate r d hd u : Phase → ℝ) =ᵐ[volume]
      fun z => (bracket z.2 ^ r / bracket (z + d).2 ^ r) * u (z + d) := by
  unfold translateCoordinate
  rw [ContinuousLinearMap.comp_apply]
  refine (C0Semigroup.coeFn_mulL2 _ _ _ _ _).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving u (phaseTranslationPreserving d)] with z hz
  exact congrArg (fun f => (bracket z.2 ^ r / bracket (z + d).2 ^ r) * f) hz

/-- Apply `translateCoordinate` to every stored component of a graph element. -/
private def translateComponents (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) : PhaseComponents I :=
  WithLp.toLp 2 fun a => translateCoordinate (p a.val) d hd (u.components a)

/-- The unweighted derivative represented by a translated component is the translate of the original
derivative. -/
private theorem translateComponents_representative (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) (a : PhaseDerivativeIndex I) :
    phaseComponentRepresentative (w ∘ p) (translateComponents d hd u) a.val =ᵐ[volume]
      fun z => phaseComponentRepresentative (w ∘ p) u.components a.val (z + d) := by
  rw [phaseComponentRepresentative_apply, phaseComponentRepresentative_apply]
  simp only [unweightPhase, Function.comp_apply, ContinuousWeight.bracketRpow_apply_eq_bracket]
  change (fun z : Phase => (bracket z.2 ^ p a.val)⁻¹ *
    (translateCoordinate (p a.val) d hd (u.components a) : Phase → ℝ) z) =ᵐ[volume] _
  filter_upwards [translateCoordinate_ae (p a.val) d hd (u.components a)] with z hz
  rw [hz]
  field_simp [(bracket_rpow_pos z.2 (p a.val)).ne']

/-- The translated components satisfy the weak derivative relations of the graph, since weak
derivatives commute with translations. -/
private theorem translateComponents_mem (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) :
    translateComponents d hd u ∈ phaseSobolevGraph I (w ∘ p) := by
  letI : (volume : Measure Phase).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply (mem_phaseSobolevGraph_iff _ _).2
  intro a j hb
  let b := a + Pi.single j 1
  have ha : a ∈ I.indices := I.downward_closed (le_add_of_nonneg_right (fun _ => Nat.zero_le _)) hb
  have h := ((mem_phaseSobolevGraph_iff _ _).1 u.ofGraph.property a j hb).comp_add_right d
  have hTop : Opens.comap ⟨(· + d), continuous_add_const d⟩ (⊤ : Opens Phase) = ⊤ := by
    ext z
    simp
  rw [hTop] at h
  exact h.congr_ae
    (ae_restrict_of_ae (translateComponents_representative d hd u ⟨a, ha⟩).symm)
    (ae_restrict_of_ae (translateComponents_representative d hd u ⟨b, hb⟩).symm)

/-! ### Translation on the energy graph -/

/-- Translate a weighted phase field by `d` with `|d_v| ≤ 1/2`, retaining the original weight
`⟨v⟩^{p(a)}` on each derivative coordinate. Its stored components are the weight-corrected
translates `translateComponents`, which satisfy the weak derivative relations
(`translateComponents_mem`). -/
def phaseEnergyTranslate (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) : PhaseSobolevSpace I (w ∘ p) :=
  ⟨⟨translateComponents d hd u, translateComponents_mem d hd u⟩⟩

/-- The stored component of a translate is the weight-corrected translate of the stored component.
-/
theorem phaseEnergyTranslate_component (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) (a : PhaseDerivativeIndex I) :
    ((phaseEnergyTranslate d hd u).components a : Phase → ℝ) =ᵐ[volume]
      fun z => (bracket z.2 ^ p a.val / bracket (z + d).2 ^ p a.val) * u.components a (z + d) :=
  translateCoordinate_ae _ d hd _

/-- The unweighted derivative of a translate is the translate of the unweighted derivative. -/
theorem phaseEnergyTranslate_derivative (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) (a : PhaseDerivativeIndex I) :
    phaseComponentRepresentative (w ∘ p) (phaseEnergyTranslate d hd u).components a.val =ᵐ[volume]
      fun z => phaseComponentRepresentative (w ∘ p) u.components a.val (z + d) :=
  translateComponents_representative d hd u a

/-- The physical representative of a translate is `z ↦ u(z + d)` almost everywhere. -/
theorem phaseEnergyTranslate_representative (d : Phase) (hd : ‖d.2‖ ≤ 1 / 2)
    (u : PhaseSobolevSpace I (w ∘ p)) :
    (phaseEnergyTranslate d hd u).representative =ᵐ[volume] fun z => u.representative (z + d) :=
  phaseEnergyTranslate_derivative d hd u ⟨0, I.zero_mem⟩

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.Translation

/-! # A single mollification preserves every admissible weak derivative

In the density argument for the energy spaces of [AMUXY12], all components of a weak derivative
family `D a = ∂^a g` are convolved with the same smooth compactly supported kernel `k`. Since
convolution commutes with weak derivatives, `k * ∂^a g = ∂^a (k * g)` and the convolved family is
again a weak derivative family for the same index set.

## Main results

* `mollify_hasPhaseWeakDerivatives`: the convolved family satisfies the weak derivative relations.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set TopologicalSpace
open scoped ContDiff Convolution ENNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- Real scalar multiplication as a continuous bilinear map. -/
local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ

/-- Convolving all components with the same smooth compact kernel preserves the
weak derivative relations, including the relations for spatial-only indices. The components only
need to be locally integrable. -/
theorem mollify_hasPhaseWeakDerivatives {I : PhaseDerivativeSet 3 3}
    {D : PhaseMultiIndex 3 3 → Phase → ℝ} (hD : HasPhaseWeakDerivatives I D)
    (hLoc : ∀ a ∈ I.indices, LocallyIntegrable (D a) volume)
    {k : Phase → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) :
    HasPhaseWeakDerivatives I (fun a => k ⋆[L, volume] D a) := by
  intro a i ha
  have ha₀ : a ∈ I.indices := I.downward_closed (fun _ => Nat.le_add_right _ _) ha
  have hWeak := hD a i ha
  let u := k ⋆[L, volume] D a
  let v := phaseDirection i
  have hu : ContDiff ℝ ∞ u := hkc.contDiff_convolution_left L hk (hLoc a ha₀)
  have huD := hasWeakLineDeriv_of_contDiffOn
    (Ω := (⊤ : Opens Phase)) (μ := (volume : Measure Phase))
    ((hu.of_le (m := 1) (by simp)).contDiffOn) v
  apply huD.congr_ae EventuallyEq.rfl
  refine ae_of_all _ fun z => ?_
  have h := fderiv_convolution_lsmul_apply_of_hasCompactSupport (μ := (volume : Measure Phase))
    (hk.of_le (by simp)) hkc (hLoc a ha₀) z v
  obtain ⟨r, hr⟩ := hkc.isCompact.isBounded.subset_closedBall 0
  exact h.trans (hWeak.convolution_fderiv_apply_eq hk
    ((subset_tsupport k).trans hr) (by simp [shrinkOpens_top]))

end KineticTheory.Boltzmann.AMUXY.JFA

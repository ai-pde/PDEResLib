import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.CompactSupport
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeakConvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeightMultipliers
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2

/-! # Common mollification in the weighted component norms

This file combines the two halves of the mollification step in the density argument for the
energy-dissipation spaces of [AMUXY12]: for a compactly supported phase function `f` with
`⟨v⟩^p f` of finite component norm, the mollifications `φ_n * f` converge to `f` both in the
weighted `L²` norm (`EnergyMollification`) and in the weighted phase dissipation (`CompactSupport`,
via the translation norm). In the soft range, multiplication by `⟨v⟩^p` is controlled on the fixed
compact support by a bounded Lipschitz multiplier.

## Main results

* `IsPowerLawNonCutoff.mollifyPhaseComponent_weighted_converges`: smoothness, compact support and
  convergence `‖⟨v⟩^p (φ_n * f - f)‖ → 0` in the component norm.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal Topology

noncomputable section

open KineticTheory.Boltzmann.NonCutoff (IsPowerLawNonCutoff)

namespace KineticTheory.Boltzmann

open AMUXY.JFA

/-- On compact phase support the common convolution approximates a component
in its bracket-weighted collision and ordinary square-integrability norms. The mollifier is
`phaseMollifier n`, of radius `1/(n+1)`. -/
theorem NonCutoff.IsPowerLawNonCutoff.mollifyPhaseComponent_weighted_converges
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hsoft : SoftPotential s γ)
    {f : Phase → ℝ} (hf : Measurable f) (hc : HasCompactSupport f) (p : ℝ)
    (hfin : phaseComponentNorm K (fun z => bracket z.2 ^ p * f z) ≠ ⊤) :
    LocallyIntegrable f volume ∧
    (∀ n, ContDiff ℝ ∞ (mollifyPhaseComponent n f) ∧
      HasCompactSupport (mollifyPhaseComponent n f)) ∧
    Tendsto (fun n => phaseComponentNorm K
      (fun z => bracket z.2 ^ p * (mollifyPhaseComponent n f z - f z))) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase)
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hSupp (z : Phase) (hz : R < ‖z‖) : f z = 0 :=
    Function.notMem_support.mp fun hz' =>
      (not_le_of_gt hz) ((mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport f hz'))).trans
        (le_max_left _ _))
  obtain ⟨q, A, L, hq, hL, hEq⟩ := exists_bounded_lipschitz_eq_bracket_rpow (-p) (R + 1)
    (by linarith)
  let w (z : Phase) := bracket z.2 ^ p * f z
  have hw : Measurable w := ((continuous_bracket_rpow p).measurable.comp measurable_snd).mul hf
  obtain ⟨C, hC, hbound⟩ := hK.exists_componentNorm_mul_le hsoft
    (q := q ∘ Prod.snd) (hL.continuous.measurable.comp measurable_snd)
    (fun z => hq z.2) (fun _ => hL)
  have he : (q ∘ Prod.snd) * w = f := by
    funext z
    by_cases hz : ‖z‖ ≤ R
    · simp only [Function.comp_apply, Pi.mul_apply, w,
        hEq _ ((norm_snd_le z).trans (hz.trans (by linarith)))]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos z.2), neg_add_cancel,
        Real.rpow_zero, one_mul]
    · simp only [Pi.mul_apply, w, hSupp z (lt_of_not_ge hz), mul_zero]
  have hfa : phaseComponentNorm K f ≠ ⊤ := by
    rw [← he]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hfin) (hbound hw)
  obtain ⟨hLp, hD⟩ := (phaseComponentNorm_ne_top hf).mp hfa
  obtain ⟨hs, hcs, h₁, h₂⟩ := hK.mollifyPhaseComponent_converges_of_support hR hf hLp hD hSupp
  let e (n : ℕ) := mollifyPhaseComponent n f - f
  have hem (n : ℕ) : Measurable (e n) := (hs n).continuous.measurable.sub hf
  refine ⟨hLp.locallyIntegrable (by norm_num), fun n => ⟨hs n,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hcs n)⟩, ?_⟩
  obtain ⟨q', A', L', hq', hL', hEq'⟩ := exists_bounded_lipschitz_eq_bracket_rpow p (R + 1)
    (by linarith)
  obtain ⟨C', hC', hbound'⟩ := hK.exists_componentNorm_mul_le hsoft
    (q := q' ∘ Prod.snd) (hL'.continuous.measurable.comp measurable_snd)
    (fun z => hq' z.2) (fun _ => hL')
  have he' (n : ℕ) : (fun z => bracket z.2 ^ p * e n z) = (q' ∘ Prod.snd) * e n := by
    funext z
    by_cases hz : ‖z‖ ≤ R + 1
    · simp [hEq' _ ((norm_snd_le z).trans hz)]
    · have hz' : mollifyPhaseComponent n f z = 0 := Function.notMem_support.mp fun hh =>
        hz (mem_closedBall_zero_iff.mp (hcs n hh))
      have hz₀ : f z = 0 := hSupp z (by linarith [lt_of_not_ge hz])
      simp [e, Pi.sub_apply, hz', hz₀]
  have ht := (tendsto_phaseComponentNorm_zero_iff (K := K) hem).mpr ⟨h₁, h₂⟩
  have hmul : Tendsto (fun n => phaseComponentNorm K ((q' ∘ Prod.snd) * e n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (a := C') (Or.inr hC'))
      (fun _ => bot_le) (fun n => hbound' (hem n))
  have hm (n : ℕ) : Measurable (fun z => bracket z.2 ^ p * e n z) :=
    ((continuous_bracket_rpow p).measurable.comp measurable_snd).mul (hem n)
  have hcollision := ((tendsto_phaseComponentNorm_zero_iff (K := K) hm).mp
    (by simpa only [he'] using hmul)).2
  have hweighted : MemLp f 2 ((phaseL2Weight p).measure volume) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_phaseL2Weight p hf]
    exact ((phaseComponentNorm_ne_top hw).mp hfin).1.eLpNorm_lt_top
  have hL2 := (phaseL2Weight p).tendsto_eLpNorm_normed_convolution_sub_of_isCompact
    (μ := volume) (isCompact_closedBall (0 : Phase) R)
    tendsto_phaseMollifierBump_rOut (by norm_num) (by norm_num)
    hweighted (ae_of_all _ fun z hz => hSupp z (lt_of_not_ge fun hh =>
      hz (mem_closedBall_zero_iff.mpr hh)))
  change Tendsto (fun n => eLpNorm (e n) 2 ((phaseL2Weight p).measure volume)) atTop
    (𝓝 0) at hL2
  simp_rw [eLpNorm_phaseL2Weight p (hem _)] at hL2
  exact (tendsto_phaseComponentNorm_zero_iff (K := K) hm).mpr ⟨hL2, hcollision⟩

end KineticTheory.Boltzmann

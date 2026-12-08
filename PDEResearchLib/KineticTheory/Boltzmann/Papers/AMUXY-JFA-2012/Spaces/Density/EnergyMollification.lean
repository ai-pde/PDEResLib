import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.WeakConvolution
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.CompactSupport

/-! # Ordinary weighted energy convergence of the phase mollifiers

For a compactly supported phase function `f` with `⟨v⟩^p f ∈ L²`, the weight is bounded above and
below on the support, so `f ∈ L²` and the mollifications `f_n = φ_n * f` (supported in a fixed
compact set) converge to `f` in the weighted norm `‖⟨v⟩^p (f_n - f)‖_{L²}`. This is the energy half
of the mollification step in the density argument for the spaces of [AMUXY12].

## Main results

* `weightedEnergy_mollify`: smoothness, compact support and weighted convergence of the
  mollifications.

## References

* [AMUXY12] R. Alexandre, Y. Morimoto, S. Ukai, C.-J. Xu, T. Yang, *The Boltzmann equation
  without angular cutoff in the whole space: I, Global existence for soft potential*,
  J. Funct. Anal. 262 (2012), 915–1010.
-/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff Convolution ENNReal Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

/-- The inverse weight is bounded on the support of a compactly supported field, so a compactly
supported `f` with `⟨v⟩^p f ∈ L²` is itself in `L²`. -/
private theorem memLp_of_bracket_mul_of_compact {p : ℝ} {f : Phase → ℝ}
    (hf : Measurable f) (hfc : HasCompactSupport f)
    (hf₂ : MemLp (fun z => bracket z.2 ^ p * f z) 2 volume) :
    MemLp f 2 volume := by
  let w (z : Phase) := bracket z.2 ^ (-p)
  have hw : Continuous w := (continuous_bracket_rpow _).comp continuous_snd
  obtain ⟨B, hB⟩ := hfc.isCompact.exists_bound_of_continuousOn hw.continuousOn
  apply hf₂.of_le_mul (c := B) hf.aestronglyMeasurable
  apply ae_of_all
  intro z
  by_cases hz : z ∈ tsupport f
  · have he : w z * (bracket z.2 ^ p * f z) = f z := by
      rw [← mul_assoc, show w z = bracket z.2 ^ (-p) from rfl, ← Real.rpow_add (bracket_pos _),
        neg_add_cancel, Real.rpow_zero, one_mul]
    calc
      _ = ‖w z‖ * ‖bracket z.2 ^ p * f z‖ := by rw [← norm_mul, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)
  · have hfz := Function.notMem_support.mp (fun hx => hz (subset_tsupport f hx))
    simp [hfz]

/-- On compact support the Toolkit approximate identity also converges
in the ordinary weighted phase norm. -/
theorem weightedEnergy_mollify {f : Phase → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    (p : ℝ) (hf₂ : MemLp (fun z => bracket z.2 ^ p * f z) 2 volume) :
    LocallyIntegrable f volume ∧
    (∀ n, ContDiff ℝ ∞ (mollifyPhaseComponent n f) ∧
      HasCompactSupport (mollifyPhaseComponent n f)) ∧
    Tendsto (fun n => eLpNorm
      (fun z => bracket z.2 ^ p * (mollifyPhaseComponent n f z - f z)) 2 volume) atTop (𝓝 0) := by
  let φ := phaseMollifierBump
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hL₂ := memLp_of_bracket_mul_of_compact hf hfc hf₂
  have hloc := hL₂.locallyIntegrable (by norm_num)
  have hsm (n : ℕ) : ContDiff ℝ ∞ (mollifyPhaseComponent n f) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left L (φ n).contDiff_normed hloc
  refine ⟨hloc, fun n => ⟨hsm n, (φ n).hasCompactSupport_normed.convolution L hfc⟩, ?_⟩
  obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Phase)
  let R := max R₀ 0
  have hfs : Function.support f ⊆ closedBall 0 R := fun z hz =>
    closedBall_subset_closedBall (le_max_left _ _) (hR₀ (subset_tsupport f hz))
  have hweighted : MemLp f 2 ((phaseL2Weight p).measure volume) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_phaseL2Weight p hf]
    exact hf₂.eLpNorm_lt_top
  have hL2 := (phaseL2Weight p).tendsto_eLpNorm_normed_convolution_sub_of_isCompact
    (μ := volume) (isCompact_closedBall (0 : Phase) R)
    tendsto_phaseMollifierBump_rOut (by norm_num) (by norm_num) hweighted
    (ae_of_all _ fun z hz => Function.notMem_support.mp fun hs => hz (hfs hs))
  change Tendsto (fun n => eLpNorm (mollifyPhaseComponent n f - f) 2
    ((phaseL2Weight p).measure volume)) atTop (𝓝 0) at hL2
  simpa only [eLpNorm_phaseL2Weight p ((hsm _).continuous.measurable.sub hf), Pi.sub_apply]
    using hL2

end KineticTheory.Boltzmann.AMUXY.JFA

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.AECompactExhaustion

/-!
# Almost everywhere convergence of mollifications on an open set

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
and `G` a real Banach space. For `f` locally integrable on `Ω` (no integrability up to `∂Ω`), the
mollifications `ρᵢ ⋆ f` converge to `f` at almost every point of `Ω` as the radii tend to `0`,
provided the ratio of the outer and inner radii of the bumps stays bounded (Lebesgue
differentiation). This complements the `L¹_loc` convergence
`PDEResLib.tendsto_eLpNorm_restrict_normed_convolution_sub`
(`Toolkit/MeasureTheory/Convolution/Mollifier.lean`), which only gives a.e. convergence along
subsequences.

## Main results

* `PDEResLib.ae_tendsto_normed_convolution`: `ρᵢ ⋆ f → f` a.e. on `Ω`, for bumps `ρᵢ` with
  `rOut → 0` and `rOut ≤ K rIn`.
* `PDEResLib.ae_tendsto_bumpOfRadius_convolution`: the case of the standard mollifier sequence
  `PDEResLib.bumpOfRadius E (1 / (n + 1))`.

## Implementation notes

On a compact `K ⊆ Ω`, `f` is replaced by its restriction `1_L f` to a compact neighbourhood
`L = cthickening δ K ⊆ Ω`, which is integrable on `E`; the mollifications agree at points of `K`
once the radius is below `δ` (`PDEResLib.convolution_eq_of_eqOn`), and Mathlib's
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable` applies to `1_L f`. The
exhaustion of `Ω` by compact sets is `PDEResLib.ae_restrict_of_forall_isCompact`
(`Toolkit/MeasureTheory/Integrals/AECompactExhaustion.lean`).
-/

open MeasureTheory Filter Set Metric
open scoped Topology Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : TopologicalSpace.Opens E}

/-- **Almost everywhere convergence of mollifications on `Ω`**: for `f` locally integrable on the
open set `Ω` and bump functions `φ i` with `rOut → 0` and `rOut ≤ K rIn` eventually,
`(φ i).normed μ ⋆ f → f` at almost every point of `Ω`. -/
theorem ae_tendsto_normed_convolution {f : E → G} (hf : LocallyIntegrableOn f Ω μ) {ι : Type*}
    {φ : ι → ContDiffBump (0 : E)} {l : Filter ι} {K : ℝ}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (h'φ : ∀ᶠ i in l, (φ i).rOut ≤ K * (φ i).rIn) :
    ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun i => ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x) l (𝓝 (f x)) := by
  refine ae_restrict_of_forall_isCompact Ω.isOpen fun C hC hCΩ => ?_
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open Ω.isOpen hCΩ
  set L := cthickening δ C
  have hLc : IsCompact L := hC.cthickening
  have hg : LocallyIntegrable (L.indicator f) μ :=
    ((hf.integrableOn_compact_subset hsub hLc).integrable_indicator
      isClosed_cthickening.measurableSet).locallyIntegrable
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) hφ h'φ hg
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hC.measurableSet] with x hx hxC
  have hxL : x ∈ L := self_subset_cthickening C hxC
  rw [indicator_of_mem hxL] at hx
  refine hx.congr' ?_
  filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with i hi
  have heq : EqOn f (L.indicator f) (closedBall x (φ i).rOut) := fun y hy =>
    (indicator_of_mem ((closedBall_subset_closedBall hi.le).trans
      (closedBall_subset_cthickening hxC δ) hy) f).symm
  exact (convolution_eq_of_eqOn _ (support_normed_subset_closedBall (φ i)) heq).symm

/-- **Almost everywhere convergence of the standard mollifications** on `Ω`: for `f` locally
integrable on `Ω`, `(bumpOfRadius E (1 / (n + 1))).normed μ ⋆ f → f` at almost every point of
`Ω`. -/
theorem ae_tendsto_bumpOfRadius_convolution {f : E → G} (hf : LocallyIntegrableOn f Ω μ) :
    ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun n : ℕ =>
      ((bumpOfRadius E (1 / ((n : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)
        atTop (𝓝 (f x)) :=
  ae_tendsto_normed_convolution hf (K := 2) ((tendsto_bumpOfRadius_rOut E).comp
    (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩))
    (Eventually.of_forall fun _ => (bumpOfRadius_rOut_eq_two_mul_rIn _).le)

end PDEResLib

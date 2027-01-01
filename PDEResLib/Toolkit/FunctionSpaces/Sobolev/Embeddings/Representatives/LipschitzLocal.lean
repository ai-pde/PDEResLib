import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Holder.Local
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.Lipschitz
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.TranslationEstimateTop

/-!
# `W^{1,∞}(Ω; F)` functions are Lipschitz along segments in `Ω`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open
(no boundedness or regularity) and `F` a real Banach space. Every `f ∈ W^{1,∞}(Ω; F)` has a
representative `g` which is continuous on `Ω`, bounded on `Ω` by `‖f‖_{L^∞(Ω)}`, and satisfies

  `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖`   whenever the segment `[x, y]` lies in `Ω`,

with `Df` measured pointwise in the operator norm. This is the analytic input for Lipschitz
representatives on Lipschitz domains, where nearby points are joined by short polygonal paths
inside the domain. On `Ω = E` it is `PDEResLib.MemWkp.exists_lipschitzWith_ae_eq_top`.

## Main results

* `PDEResLib.MemWkp.enorm_sub_le_of_segment_subset`: every representative continuous on `Ω`
  satisfies the segment Lipschitz bound.
* `PDEResLib.MemWkp.exists_segment_lipschitz_ae_eq`: the representative, with both bounds.

## Implementation notes

The representative continuous on `Ω` is the one of the local Morrey inequality
(`PDEResLib.MemWkp.exists_continuousOn_ae_eq`, with `p = ∞`). For a segment `[x, y] ⊆ Ω` the
translation estimate `‖f(· + h) - f‖_{L^∞} ≤ ‖h‖ ‖Df‖_{L^∞(Ω)}`, `h = y - x`, near `x`
(`PDEResLib.MemWkp.eLpNorm_sub_comp_add_le_top`) holds at `x` itself for the continuous
representative (`PDEResLib.enorm_le_eLpNorm_top_of_continuousOn`).
-/

open MeasureTheory Set Filter Topology Metric Module TopologicalSpace
open scoped ENNReal NNReal Convolution

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {f : E → F}

/-- **Segment Lipschitz bound on `W^{1,∞}(Ω; F)`**, any open `Ω`: every representative `g`
continuous on `Ω` satisfies `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖` whenever `[x, y] ⊆ Ω`. -/
theorem MemWkp.enorm_sub_le_of_segment_subset (hf : MemWkp μ Ω ⊤ 1 f) {g : E → F}
    (hgc : ContinuousOn g Ω) (hgf : g =ᵐ[μ.restrict Ω] f) {x y : E}
    (hseg : segment ℝ x y ⊆ Ω) :
    ‖g x - g y‖ₑ ≤ eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) * ‖x - y‖ₑ := by
  have hcpt : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδΩ⟩ := hcpt.exists_cthickening_subset_open Ω.isOpen hseg
  -- the segments `[z, z + (y - x)]` lie in `Ω` for `z` near `x`
  have hA (z) (hz : z ∈ ball x δ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z + t • (y - x) ∈ Ω := by
    refine hδΩ (mem_cthickening_of_dist_le _ (x + t • (y - x)) _ _ ?_ ?_)
    · rw [segment_eq_image']
      exact mem_image_of_mem _ ht
    · simpa using (mem_ball.1 hz).le
  have h := (hf.congr_ae hgf.symm).eLpNorm_sub_comp_add_le_top hA
  rw [eLpNorm_congr_ae (weakFDeriv_congr_ae hgf)] at h
  have hc : ContinuousOn (fun z ↦ g (z + (y - x)) - g z) (⟨ball x δ, isOpen_ball⟩ : Opens E) :=
    (hgc.comp (by fun_prop) fun z hz ↦ by simpa using hA z hz 1 (right_mem_Icc.2 zero_le_one)).sub
      (hgc.mono fun z hz ↦ by simpa using hA z hz 0 (left_mem_Icc.2 zero_le_one))
  have h' := (enorm_le_eLpNorm_top_of_continuousOn (μ := μ) hc (mem_ball_self hδ)).trans h
  rwa [add_sub_cancel, eNorm_sub_rev, eNorm_sub_rev y x, mul_comm] at h'

/-- **Lipschitz representative along segments of `W^{1,∞}(Ω; F)`**, any open `Ω`: every
`f ∈ W^{1,∞}(Ω; F)` agrees a.e. on `Ω` with a function `g` continuous on `Ω`, bounded on `Ω` by
`‖f‖_{L^∞(Ω)}`, and with `‖g x - g y‖ ≤ ‖Df‖_{L^∞(Ω)} ‖x - y‖` whenever `[x, y] ⊆ Ω`. -/
theorem MemWkp.exists_segment_lipschitz_ae_eq (hf : MemWkp μ Ω ⊤ 1 f) :
    ∃ g : E → F, ContinuousOn g Ω ∧ g =ᵐ[μ.restrict Ω] f ∧
      (∀ x ∈ Ω, ‖g x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω)) ∧
      ∀ x y, segment ℝ x y ⊆ Ω →
        ‖g x - g y‖ₑ ≤ eLpNorm (weakFDeriv μ Ω f) ⊤ (μ.restrict Ω) * ‖x - y‖ₑ := by
  obtain ⟨g, hgc, hgf⟩ := hf.exists_continuousOn_ae_eq le_top (by simp)
  refine ⟨g, hgc, hgf, fun x hx ↦ ?_, fun x y hseg ↦
    hf.enorm_sub_le_of_segment_subset hgc hgf hseg⟩
  rw [← eLpNorm_congr_ae hgf]
  exact (enorm_le_eLpNorm_top_of_continuousOn hgc hx).trans le_rfl

end PDEResLib

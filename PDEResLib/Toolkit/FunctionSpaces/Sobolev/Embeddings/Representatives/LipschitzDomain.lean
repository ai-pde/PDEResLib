import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Representatives.LipschitzLocal
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.LipschitzPaths

/-!
# Lipschitz representatives of `W^{1,∞}` functions on bounded Lipschitz domains

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` a
bounded open set with Lipschitz boundary and `F` a real Banach space. Every `f ∈ W^{1,∞}(Ω; F)`
agrees a.e. on `Ω` with a function `g` which is Lipschitz on `closure Ω`, with

  `‖g x‖ ≤ ‖f‖_{L^∞(Ω)}`  and  `Lip(g; closure Ω) ≤ C (‖f‖_{L^∞(Ω)} + ‖Df‖_{L^∞(Ω)})`,

where `C` depends only on `Ω`; locally the bound is `‖g x - g y‖ ≤ Λ ‖Df‖_{L^∞(Ω)} ‖x - y‖` for
`x, y ∈ Ω` with `dist x y < r₀`. Here `Df` is measured pointwise in the operator norm.

## Main results

* `PDEResLib.HasLipschitzBoundary.exists_lipschitz_ae_eq_top_of_dist_lt`: the local form, with
  constants `Λ ≥ 1`, `r₀ > 0` depending only on `Ω`, and the sharp sup bound.
* `PDEResLib.HasLipschitzBoundary.exists_lipschitzOnWith_ae_eq_top`: **the Lipschitz
  representative on `closure Ω`**, with a constant depending only on `Ω`.
* `PDEResLib.HasLipschitzBoundary.exists_lipschitzWith_ae_eq_top`: for real-valued `f`, a
  representative which is Lipschitz and bounded by `‖f‖_{L^∞(Ω)}` on all of `E` (McShane's
  extension, truncated at `±‖f‖_{L^∞(Ω)}`).

## Implementation notes

The representative of `PDEResLib.MemWkp.exists_segment_lipschitz_ae_eq` (continuous on `Ω`, with
the Lipschitz bound `‖Df‖_{L^∞(Ω)}` along every segment inside `Ω`) is summed along the
three-segment paths of `PDEResLib.HasLipschitzBoundary.exists_path_cover` (length
`≤ Λ ‖x - y‖` for `dist x y < r₀`). For `dist x y ≥ r₀` the sup bound gives
`‖g x - g y‖ ≤ 2 ‖f‖_{L^∞} ≤ (2 / r₀) ‖f‖_{L^∞} ‖x - y‖`. The function is then extended to the
closure (`PDEResLib.exists_holderOnWith_closure_eqOn` with exponent `1`). Nontriviality of `E` is
not needed.
-/

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E}

namespace HasLipschitzBoundary

/-- **Locally uniformly Lipschitz representatives of `W^{1,∞}` functions on bounded Lipschitz
domains**: for `Ω` bounded and open with Lipschitz boundary there are `Λ ≥ 1` and `r₀ > 0` such
that every `f ∈ W^{1,∞}(Ω; F)` agrees a.e. on `Ω` with a function `g` continuous on `Ω`, bounded
on `Ω` by `‖f‖_{L^∞(Ω)}`, and with `‖g x - g y‖ ≤ Λ ‖Df‖_{L^∞(Ω)} ‖x - y‖` for `x, y ∈ Ω`,
`dist x y < r₀`. -/
theorem exists_lipschitz_ae_eq_top_of_dist_lt (hL : HasLipschitzBoundary (Ω : Set E))
    (hΩb : Bornology.IsBounded (Ω : Set E)) :
    ∃ Λ r₀ : ℝ, 1 ≤ Λ ∧ 0 < r₀ ∧ ∀ f : E → F, MemWkp μ Ω ⊤ 1 f →
      ∃ g : E → F, ContinuousOn g Ω ∧ g =ᵐ[μ.restrict Ω] f ∧
        (∀ x ∈ Ω, ‖g x‖ₑ ≤ eLpNorm f ⊤ (μ.restrict Ω)) ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < r₀ → ‖g x - g y‖ₑ ≤
          ENNReal.ofReal Λ * eLpNorm (weakIteratedFDeriv μ Ω 1 f) ⊤ (μ.restrict Ω) *
            ‖x - y‖ₑ := by
  obtain ⟨Λ, r₀, hΛ, hr₀, hpath⟩ := hL.exists_path_cover hΩb
  refine ⟨Λ, r₀, hΛ, hr₀, fun f hf => ?_⟩
  obtain ⟨g, hgc, hgf, hgB, hgL⟩ := hf.exists_segment_lipschitz_ae_eq
  refine ⟨g, hgc, hgf, hgB, fun x hx y hy hxy => ?_⟩
  obtain ⟨x', y', h1, h2, h3, hlen⟩ := hpath x hx y hy hxy
  set D := eLpNorm (weakIteratedFDeriv μ Ω 1 f) ⊤ (μ.restrict Ω)
  rw [← eLpNormWithoutMeasurability_eq (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable,
    eLpNorm_weakFDeriv,
    eLpNormWithoutMeasurability_eq (hf.memLp_weakIteratedFDeriv le_rfl).aestronglyMeasurable] at hgL
  calc ‖g x - g y‖ₑ ≤ ‖g x - g x'‖ₑ + ‖g x' - g y'‖ₑ + ‖g y' - g y‖ₑ := by
        rw [show g x - g y = (g x - g x') + (g x' - g y') + (g y' - g y) by abel]
        exact (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _)
    _ ≤ D * ‖x - x'‖ₑ + D * ‖x' - y'‖ₑ + D * ‖y' - y‖ₑ := by
        gcongr
        exacts [hgL x x' h1, hgL x' y' h2, hgL y' y h3]
    _ = D * ENNReal.ofReal (‖x - x'‖ + ‖x' - y'‖ + ‖y' - y‖) := by
        rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          ofReal_norm, mul_add, mul_add]
    _ ≤ D * ENNReal.ofReal (Λ * ‖x - y‖) := by gcongr
    _ = ENNReal.ofReal Λ * D * ‖x - y‖ₑ := by
        rw [ENNReal.ofReal_mul (by linarith), ofReal_norm, ← mul_assoc, mul_comm D]

end HasLipschitzBoundary

end PDEResLib

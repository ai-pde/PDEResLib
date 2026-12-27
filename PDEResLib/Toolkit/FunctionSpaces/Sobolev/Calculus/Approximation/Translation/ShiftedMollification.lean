import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear

/-!
# Shifted mollification

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a real Banach space and `1 ≤ p < ∞`. Approximation up to the boundary (Evans §5.3.3, Theorem 3)
mollifies a function after shifting it into `Ω`: for a set `V` and shifts `σ i ∈ E` with

`closedBall (x + σ i) εᵢ ⊆ Ω` for every `x ∈ V`  (`εᵢ` the radius of the mollifier `ρᵢ`),

the function `vᵢ = (ρᵢ ⋆ f) (· + σ i)` is defined and smooth near `V` (in Evans, `σ = λ ε eₙ` near
a flat boundary piece). This file proves that `vᵢ` is close to the shifted function
`f (· + σ i)` in `W^{k,p}(V)`: for every `j ≤ k`,

`‖D^j vᵢ - (D^j f) (· + σ i)‖_{Lᵖ(V)} → 0`  as `εᵢ → 0`,

with the shifted weak differentials `(D^j f) (· + σ i)` (which are the weak differentials of
`f (· + σ i)`, `PDEResLib.MemWkp.weakIteratedFDeriv_comp_add_right_ae_eq`). No condition on the
shifts beyond the inclusion of the balls is needed.

## Main results

* `PDEResLib.tendsto_eLpNorm_normed_convolution_comp_add_sub`: the estimate for `g ∈ Lᵖ(Ω)`:
  `‖(ρᵢ ⋆ g) (· + σ i) - g (· + σ i)‖_{Lᵖ(V)} → 0`.
* `PDEResLib.MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_comp_add_sub`: the estimate
  for the differentials of `f ∈ W^{k,p}(Ω; F)`.

## Implementation notes

On `V` the shifted mollification of `g` coincides with the shifted mollification of the extension
`1_Ω g ∈ Lᵖ(E)` by zero (the mollifier only sees `closedBall (x + σ i) εᵢ ⊆ Ω`), and translations
preserve the `Lᵖ(E)` norm, so the estimate reduces to `ρᵢ ⋆ (1_Ω g) → 1_Ω g` in `Lᵖ(E)`
(`PDEResLib.tendsto_eLpNorm_normed_convolution_sub`).
-/

open MeasureTheory TopologicalSpace Filter Set Metric
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Opens E} {p : ℝ≥0∞} {ι : Type*} {l : Filter ι} {ψ : ι → ContDiffBump (0 : E)}
  {σ : ι → E} {V : Set E}

/-- **Shifted mollification in `Lᵖ`**: let `ρᵢ = (ψ i).normed μ` be mollifiers of radii
`εᵢ = (ψ i).rOut → 0`, `V` a measurable set and `σ i` shifts with `closedBall (x + σ i) εᵢ ⊆ Ω`
for `x ∈ V` (eventually). Then for `g ∈ Lᵖ(Ω)`, `1 ≤ p < ∞`,
`‖(ρᵢ ⋆ g) (· + σ i) - g (· + σ i)‖_{Lᵖ(V)} → 0`. -/
theorem tendsto_eLpNorm_normed_convolution_comp_add_sub
    (hψ : Tendsto (fun i => (ψ i).rOut) l (𝓝 0)) (hVm : MeasurableSet V)
    (hV : ∀ᶠ i in l, ∀ x ∈ V, closedBall (x + σ i) (ψ i).rOut ⊆ Ω) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {g : E → G} (hg : MemLp g p (μ.restrict Ω)) :
    Tendsto (fun i => eLpNorm (fun x => ((ψ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g)
      (x + σ i) - g (x + σ i)) p (μ.restrict V)) l (𝓝 0) := by
  set g₀ : E → G := (Ω : Set E).indicator g
  have hg₀ : MemLp g₀ p μ := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub hψ hp hp' hg₀) (Eventually.of_forall fun _ => bot_le)
    ?_
  filter_upwards [hV] with i hi
  set H : E → G := (ψ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g₀ - g₀
  calc eLpNorm (fun x => ((ψ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) (x + σ i) -
        g (x + σ i)) p (μ.restrict V)
      = eLpNorm (fun x => H (x + σ i)) p (μ.restrict V) := by
        refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hVm fun x hx => ?_)
        have hball := hi x hx
        have heq : EqOn g g₀ (closedBall (x + σ i) (ψ i).rOut) := fun y hy =>
          (indicator_of_mem (hball hy) g).symm
        have hc : x + σ i ∈ (Ω : Set E) := hball (mem_closedBall_self (ψ i).rOut_pos.le)
        simp only [H, Pi.sub_apply, convolution_eq_of_eqOn _
          (support_normed_subset_closedBall (ψ i)) heq, g₀, indicator_of_mem hc]
    _ ≤ eLpNorm (fun x => H (x + σ i)) p μ := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm H p μ := by
        simpa using eLpNorm_comp_add_right (μ := μ) (σ i) H p univ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k j : ℕ}
  {f : E → F}

/-- **Shifted mollification in `W^{k,p}`** (Evans §5.3.3): let `ρᵢ = (ψ i).normed μ` be
mollifiers of radii `εᵢ → 0`, `V` a measurable set and `σ i` shifts with
`closedBall (x + σ i) εᵢ ⊆ Ω` for `x ∈ V` (eventually). Then for `f ∈ W^{k,p}(Ω; F)`,
`1 ≤ p < ∞` and `j ≤ k`, `‖D^j (ρᵢ ⋆ f) (· + σ i) - (D^j f) (· + σ i)‖_{Lᵖ(V)} → 0`. -/
theorem MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_comp_add_sub
    (hf : MemWkp μ Ω p k f) (hψ : Tendsto (fun i => (ψ i).rOut) l (𝓝 0)) (hVm : MeasurableSet V)
    (hV : ∀ᶠ i in l, ∀ x ∈ V, closedBall (x + σ i) (ψ i).rOut ⊆ Ω) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hj : j ≤ k) :
    Tendsto (fun i => eLpNorm (fun x =>
      iteratedFDeriv ℝ j ((ψ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (x + σ i) -
        weakIteratedFDeriv μ Ω j f (x + σ i)) p (μ.restrict V)) l (𝓝 0) := by
  refine (tendsto_eLpNorm_normed_convolution_comp_add_sub hψ hVm hV hp hp'
    (hf.memLp_weakIteratedFDeriv hj)).congr' ?_
  filter_upwards [hV] with i hi
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hVm fun x hx => ?_)
  simp only [hf.iteratedFDeriv_normed_convolution (ψ i) hj (mem_shrinkOpens.2 (hi x hx))]

end PDEResLib

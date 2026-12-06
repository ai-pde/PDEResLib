import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# Approximation up to the boundary from an extension

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a real Banach space and `1 ≤ p < ∞`. If `f ∈ W^{k,p}(Ω; F)` is the restriction of a function
`g ∈ W^{k,p}(E; F)` (an extension of `f`), then `f` is the limit in `W^{k,p}(Ω)` of restrictions
to `Ω` of test functions on `E`, so that `C^∞(Ω̄)` is dense near `f` (Evans §5.3.3, Theorem 3, steps
"mollify and restrict"). No regularity of `Ω` is involved: the existence of the extension is the
hypothesis (it holds on Lipschitz domains, by an extension operator).

## Main results

* `PDEResLib.MemWkp.exists_testFunction_tendsto_of_ae_eq`: for `g ∈ W^{k,p}(E; F)` with `g = f`
  a.e. on `Ω`, there are test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f` in `Lᵖ(Ω)` for all
  `j ≤ k` (`D^j f` the weak differentials of `f` on `Ω`).
-/

open MeasureTheory TopologicalSpace Filter Set Distributions
open scoped ContDiff Topology ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ} {f g : E → F}

/-- **Approximation from an extension**: if `g ∈ W^{k,p}(E; F)`, `1 ≤ p < ∞`, agrees a.e. on `Ω`
with `f`, then there are test functions `φ n ∈ 𝓓(E, F)` with `D^j φ n → D^j f` in `Lᵖ(Ω)` for all
`j ≤ k`, where `D^j f` are the weak differentials of `f` on `Ω` (`f ∈ W^{k,p}(Ω; F)` by
restriction). -/
theorem MemWkp.exists_testFunction_tendsto_of_ae_eq (hg : MemWkp μ ⊤ p k g) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hgf : g =ᵐ[μ.restrict Ω] f) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω j f x) p (μ.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := hg.exists_testFunction_tendsto hp hp'
  refine ⟨φ, fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ j hj)
    (fun _ => bot_le) fun n => ?_⟩
  have h1 : weakIteratedFDeriv μ Ω j f =ᵐ[μ.restrict Ω] weakIteratedFDeriv μ ⊤ j g :=
    (weakIteratedFDeriv_congr_ae hgf.symm).trans
      (hg.weakIteratedFDeriv_mono_set_ae_eq le_top hj)
  calc eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict Ω)
      = eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x - weakIteratedFDeriv μ ⊤ j g x) p
          (μ.restrict Ω) := eLpNorm_congr_ae (by
        filter_upwards [h1] with x hx
        rw [hx])
    _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self

end PDEResLib

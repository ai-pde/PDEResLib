import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.ChangeOfVariables.Linear
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

/-!
# Translations of Sobolev functions: weak differentials and continuity

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and `F` a real
Banach space. The translate `f (· + a)` of `f ∈ W^{k,p}(Ω; F)` lies in `W^{k,p}(Ω - a; F)`
(`PDEResLib.MemWkp.comp_add_right`, `Sobolev/Calculus/ChangeOfVariables/Linear.lean`). This file
identifies its weak differentials as the translates of those of `f`, and proves that translations
act continuously on `W^{k,p}(E; F)`, `1 ≤ p < ∞`.

## Main results

* `PDEResLib.MemWkp.weakIteratedFDeriv_comp_add_right_ae_eq`:
  `D^j (f (· + a)) = (D^j f) (· + a)` a.e. on `Ω - a`, for `j ≤ k`.
* `PDEResLib.MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_comp_add_right_sub`: **continuity of
  translations in `W^{k,p}(E; F)`**: `‖D^j (f (· + a)) - D^j f‖_{Lᵖ(E)} → 0` as `a → 0`, for
  `j ≤ k` and `1 ≤ p < ∞`.

The continuity of translations in `Lᵖ(E)` is `PDEResLib.tendsto_eLpNorm_comp_sub_sub`
(`Toolkit/MeasureTheory/Convolution/ApproximateIdentity.lean`).
-/

open MeasureTheory TopologicalSpace Filter Set
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {p : ℝ≥0∞} {k j : ℕ} {f : E → F}

omit [μ.IsAddHaarMeasure] in
/-- **Weak differentials of translates**: for `f ∈ W^{k,p}(Ω; F)`, `a ∈ E` and `j ≤ k`,
`D^j (f (· + a)) = (D^j f) (· + a)` a.e. on `Ω - a = {x | x + a ∈ Ω}`. -/
theorem MemWkp.weakIteratedFDeriv_comp_add_right_ae_eq [μ.IsAddLeftInvariant]
    (hf : MemWkp μ Ω p k f) (a : E)
    (hj : j ≤ k) :
    weakIteratedFDeriv μ (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω) j
        (fun x ↦ f (x + a)) =ᵐ[μ.restrict (Opens.comap ⟨(· + a), continuous_add_const a⟩ Ω)]
      fun x ↦ weakIteratedFDeriv μ Ω j f (x + a) := by
  have hμ : μ.map (Homeomorph.addRight a) = (1 : ℝ≥0) • μ := by
    rw [one_smul]
    exact map_add_right_eq_self μ a
  have h := hf.hasWeakFTaylorSeriesUpTo.comp_homeomorph_of_map_eq (Homeomorph.addRight a) hμ
    (fun x ↦ (hasFDerivAt_id x).add_const a) (contDiff_id.add contDiff_const)
  refine (h.weakIteratedFDeriv_ae_eq hj).trans (ae_of_all _ fun x ↦ ?_)
  ext m
  simp

/-- **Continuity of translations in `W^{k,p}(E; F)`**: for `f ∈ W^{k,p}(E; F)`, `1 ≤ p < ∞` and
`j ≤ k`, `‖D^j (f (· + a)) - D^j f‖_{Lᵖ(E)} → 0` as `a → 0`. -/
theorem MemWkp.tendsto_eLpNorm_weakIteratedFDeriv_comp_add_right_sub (hf : MemWkp μ ⊤ p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hj : j ≤ k) :
    Tendsto (fun a : E ↦ eLpNorm (fun x ↦ weakIteratedFDeriv μ ⊤ j (fun y ↦ f (y + a)) x -
      weakIteratedFDeriv μ ⊤ j f x) p μ) (𝓝 0) (𝓝 0) := by
  have hg : MemLp (weakIteratedFDeriv μ ⊤ j f) p μ := by
    simpa using hf.memLp_weakIteratedFDeriv hj
  have hlim := (tendsto_eLpNorm_comp_sub_sub hp hp' hg).comp
    (show Tendsto (fun a : E ↦ -a) (𝓝 0) (𝓝 0) by simpa using (tendsto_neg (0 : E)))
  refine hlim.congr fun a ↦ eLpNorm_congr_ae ?_
  have h := hf.weakIteratedFDeriv_comp_add_right_ae_eq a hj
  have htop : Opens.comap ⟨(· + a), continuous_add_const a⟩ (⊤ : Opens E) = ⊤ := by
    ext x
    simp
  rw [htop] at h
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  simp only [sub_neg_eq_add, hx]

end PDEResLib

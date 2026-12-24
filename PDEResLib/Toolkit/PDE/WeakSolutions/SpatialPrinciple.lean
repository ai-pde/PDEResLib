import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Approximation.Density

/-!
# The spatial principle: identities extend from smooth functions by continuity

An identity between two expressions that are continuous in an energy norm, and that holds for
smooth functions, holds on the whole energy space. This is how integration by parts, Leibniz rules
and commutator identities pass from smooth functions to weak solutions. Mathlib supplies the
closure step (`Continuous.ext_on`, `ContinuousLinearMap.ext_on`); this file adds the forms that
weak-solution arguments use, the density statements they need, and a worked instance.

## Main results

* `ContinuousLinearMap.ext₂_on`: two continuous bilinear maps that agree on `s × t`, with `s`, `t`
  of dense span, are equal (identities of pairings extend from test functions).
* `dense_range_toLp_of_hasCompactSupport`: the `Lᵖ` classes of smooth compactly supported functions
  are dense in `Lᵖ(μ)`, `1 ≤ p < ∞`, for every measure finite on compact sets of a
  finite-dimensional space.
* `tendsto_integral_mul_of_tendsto_eLpNorm`: if `aₙ → a` in `L²` and `f ∈ L²`, then
  `∫ aₙ f → ∫ a f` (the limit step of the sequential form of the principle).
* `integral_weakFDeriv_apply_mul_eq_neg`: integration by parts between a function with a weak
  derivative along `v` in `L²` and a `W^{1,2}` function, `∫ (∂ᵥ g) f = -∫ g (∂ᵥ f)`, obtained
  from the defining identity on test functions by the density of test functions in `W^{1,2}`.

## Implementation notes

The density of test functions in `W^{k,p}(E)` is the library's `MemWkp.exists_testFunction_tendsto`
(additive Haar measure); the density in `Lᵖ` is Mathlib's `MemLp.exist_eLpNorm_sub_le`. Nothing is
reproved here.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS 2010, §5.3 (density) and §5.9.
* H. Brezis, *Functional Analysis, Sobolev Spaces and PDE*, Springer 2011, §9.1.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

/-- **Bilinear identities extend from dense sets.** Two continuous bilinear maps that agree on
`s × t`, where `s` and `t` have dense spans, are equal. -/
theorem ContinuousLinearMap.ext₂_on {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {s : Set E} {t : Set F}
    (hs : Dense (Submodule.span 𝕜 s : Set E)) (ht : Dense (Submodule.span 𝕜 t : Set F))
    {B C : E →L[𝕜] F →L[𝕜] G} (h : ∀ x ∈ s, ∀ y ∈ t, B x y = C x y) : B = C :=
  ContinuousLinearMap.ext_on hs fun x hx => ContinuousLinearMap.ext_on ht fun y hy => h x hx y hy

namespace PDEResLib

section Density

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Smooth compactly supported functions are dense in `Lᵖ`**, `1 ≤ p < ∞`, for every measure
finite on compact sets of a finite-dimensional space. -/
theorem dense_range_toLp_of_hasCompactSupport (hp : p ≠ ⊤) :
    Dense (range fun φ : {φ : X → ℝ // HasCompactSupport φ ∧ ContDiff ℝ ∞ φ} =>
      (φ.2.2.continuous.memLp_of_hasCompactSupport (μ := μ) (p := p) φ.2.1).toLp φ.1) := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := MemLp.exist_eLpNorm_sub_le hp Fact.out (Lp.memLp f) hε
  let hgm := hg₂.continuous.memLp_of_hasCompactSupport (μ := μ) (p := p) hg₁
  refine ⟨hgm.toLp g, ⟨⟨g, hg₁, hg₂⟩, rfl⟩, ?_⟩
  have hae : (f : X → ℝ) - (hgm.toLp g : X → ℝ) =ᵐ[μ] (f : X → ℝ) - g := by
    filter_upwards [hgm.coeFn_toLp] with x hx
    simp [hx]
  rw [Metric.mem_closedBall', Lp.dist_def, eLpNorm_congr_ae hae]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hg₃

end Density

section Limit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Limits of pairings.** If `aₙ → a` in `L²(μ)` and `f ∈ L²(μ)`, then `∫ aₙ f → ∫ a f`. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι} {a : ι → X → ℝ}
    {a₀ f : X → ℝ} (ha : ∀ i, MemLp (a i) 2 μ) (ha₀ : MemLp a₀ 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun i => eLpNorm (a i - a₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, a i x * f x ∂μ) l (𝓝 (∫ x, a₀ x * f x ∂μ)) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hL : Tendsto (fun i => (ha i).toLp (a i)) l (𝓝 (ha₀.toLp a₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
    refine hlim.congr fun i => eLpNorm_congr_ae ?_
    filter_upwards [(ha i).coeFn_toLp] with x hx
    simp [hx]
  have hinner : ∀ (b : X → ℝ) (hb : MemLp b 2 μ), ⟪hb.toLp b, hf.toLp f⟫ = ∫ x, b x * f x ∂μ :=
    fun b hb => by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb.coeFn_toLp, hf.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂, Real.inner_apply]
  have h := (hL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hf.toLp f)))
  simp only [hinner] at h
  exact h

end Limit

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_apply_const_le {j : ℕ} (A : E [×j]→L[ℝ] ℝ) (v : E) :
    ‖A (fun _ => v)‖ ≤ ‖A‖ * ‖v‖ ^ j := by
  simpa using A.le_opNorm (fun _ => v)

/-- **Integration by parts in `W^{1,2}`** (a worked instance of the spatial principle): if `f ∈ L²`
has a weak derivative `f'` along `v` in `L²`, and `g ∈ W^{1,2}(E)`, then
`∫ (∂ᵥ g) f = -∫ g f'`, where `∂ᵥ g = weakFDeriv μ ⊤ g · v`. The identity holds for test functions
`g` by the definition of the weak derivative, and passes to `W^{1,2}` by the density of test
functions. -/
theorem integral_weakFDeriv_apply_mul_eq_neg {f f' g : E → ℝ} {v : E}
    (hf : HasWeakLineDeriv μ ⊤ f v f') (hf₂ : MemLp f 2 μ) (hf'₂ : MemLp f' 2 μ)
    (hg : MemWkp μ ⊤ 2 1 g) :
    ∫ x, weakFDeriv μ ⊤ g x v * f x ∂μ = -∫ x, g x * f' x ∂μ := by
  obtain ⟨φ, hφ⟩ := hg.exists_testFunction_tendsto (by norm_num) (by norm_num)
  -- the identity on the test functions
  have htest : ∀ n, ∫ x, fderiv ℝ (φ n) x v * f x ∂μ = -∫ x, φ n x * f' x ∂μ := fun n => by
    have h := (hasWeakLineDeriv_iff_integral.1 hf).2.2 (φ n)
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, smul_eq_mul] using h
  -- the two limits
  have hg₀ : MemLp g 2 μ := by
    have := hg.memLp_weakIteratedFDeriv (j := 0) (by norm_num)
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at this
    convert (continuousMultilinearCurryFin0 ℝ E ℝ : (E [×0]→L[ℝ] ℝ) →L[ℝ] ℝ).comp_memLp' this
      using 1
    funext x
    simp
  have hg₁ : MemLp (fun x => weakFDeriv μ ⊤ g x v) 2 μ := by
    have := hg.memLp_weakFDeriv (le_refl 1)
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at this
    exact (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' this
  have hφm : ∀ n, MemLp (φ n : E → ℝ) 2 μ := fun n =>
    (φ n).contDiff.continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hφdm : ∀ n, MemLp (fun x => fderiv ℝ (φ n) x v) 2 μ := fun n =>
    ((φ n).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      |>.memLp_of_hasCompactSupport ((φ n).hasCompactSupport.fderiv_apply ℝ v)
  have hlim₀ : Tendsto (fun n => eLpNorm ((φ n : E → ℝ) - g) 2 μ) atTop (𝓝 0) := by
    have hgD := (hg.memLp_weakIteratedFDeriv (j := 0) (by norm_num)).aestronglyMeasurable
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hgD
    refine (hφ 0 (by norm_num)).congr fun n => ?_
    have hnD := ((φ n).contDiff.continuous_iteratedFDeriv (m := 0) (by simp)).aestronglyMeasurable
      (μ := μ)
    refine eLpNorm_congr_norm_ae (hnD.sub hgD)
      ((hφm n).aestronglyMeasurable.sub hg₀.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [weakIteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Pi.sub_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  have hlim₁ : Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (φ n) x v) -
      fun x => weakFDeriv μ ⊤ g x v) 2 μ) atTop (𝓝 0) := by
    have hb := ENNReal.Tendsto.const_mul (hφ 1 le_rfl) (Or.inr (ENNReal.ofReal_ne_top (r := ‖v‖)))
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hφdm n).aestronglyMeasurable.sub hg₁.aestronglyMeasurable) (ae_of_all _ fun x => ?_) 2
    have e : fderiv ℝ (φ n) x v - weakFDeriv μ ⊤ g x v =
        (iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ ⊤ 1 g x) (fun _ => v) := by
      rw [sub_apply, iteratedFDeriv_one_apply, weakFDeriv_apply]
    rw [Pi.sub_apply, e, mul_comm]
    simpa using norm_apply_const_le
      (iteratedFDeriv ℝ 1 (φ n) x - weakIteratedFDeriv μ ⊤ 1 g x) v
  have h₁ := tendsto_integral_mul_of_tendsto_eLpNorm hφdm hg₁ hf₂ hlim₁
  have h₂ := tendsto_integral_mul_of_tendsto_eLpNorm hφm hg₀ hf'₂ hlim₀
  exact tendsto_nhds_unique (h₁.congr htest) h₂.neg

end IntegrationByParts

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.BV.Approximation.Smooth
import PDEResLib.Toolkit.FunctionSpaces.BV.Compactness.Local
import PDEResLib.Toolkit.FunctionSpaces.BV.Gradient.Measure
import PDEResLib.Toolkit.MeasureTheory.RadonMeasures.WeakConvergence

/-!
# Weak-* and strict convergence in `BV`

If `uₙ → u` in `L¹_loc(Ω)` and the variations are bounded, the gradient measures converge weakly-*:
`∫ ⟪f, dDuₙ⟫ → ∫ ⟪f, dDu⟫` for continuous `f` with compact support in `Ω`. If also
`|Duₙ|(Ω) → |Du|(Ω)` (*strict convergence*), then `|Duₙ| → |Du|` against bounded continuous
functions.

## Main results

* `PDEResLib.tendsto_gradFunctional`: convergence of the gradients as distributions.
* `PDEResLib.tendsto_integral_inner_gradDensity`: weak-* convergence of the gradient measures.
* `PDEResLib.tendsto_integral_variationMeasure`: strict convergence implies weak convergence of the
  total variation measures.
* `PDEResLib.MemBV.exists_smooth_strict_approx`: every `u ∈ BV(Ω)` is the strict limit of smooth
  functions `gₙ ∈ W^{1,1}(Ω)`, and `∫ f |∇gₙ| → ∫ f d|Du|` for bounded continuous `f`.
* `PDEResLib.exists_subseq_tendsto_gradient`: **weak-* compactness in `BV`**.
-/

open MeasureTheory TopologicalSpace Distributions Set Filter Topology
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure E} {Ω : Opens E} {u : E → F}

/-- Convergence in `L¹_loc(Ω)` implies convergence of the gradients as distributions. -/
theorem tendsto_gradFunctional {ι : Type*} {l : Filter ι} {w : ι → E → F}
    (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ) (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0)) (Φ : 𝓓(Ω, HSHom E F)) :
    Tendsto (fun i ↦ gradFunctional μ Ω (w i) Φ) l (𝓝 (gradFunctional μ Ω u Φ)) := by
  simp only [gradFunctional_apply hu, gradFunctional_apply (hw _)]
  simpa only [divTest_apply] using
    (tendsto_integral_inner_testFunction hw hu h (divTest Φ)).neg

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ F] in
/-- Convergence in `L¹(Ω)` implies convergence in `L¹(K)` for `K ⊆ Ω`. -/
theorem tendsto_eLpNorm_restrict_of_subset {ι : Type*} {l : Filter ι} {w : ι → E → F}
    (h : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict Ω)) l (𝓝 0)) {K : Set E}
    (hK : K ⊆ Ω) : Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun _ ↦
    eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)

/-- **Weak-* convergence of the gradient measures**: if `wᵢ → u` in `L¹_loc(Ω)` and the variations
are bounded, then `∫ ⟪f, dDwᵢ⟫ → ∫ ⟪f, dDu⟫` for continuous `f` with compact support in `Ω`. -/
theorem tendsto_integral_inner_gradDensity [CompleteSpace F] {ι : Type*} {l : Filter ι}
    {w : ι → E → F} (hw : ∀ i, LocallyIntegrableOn (w i) Ω μ) (hu : LocallyIntegrableOn u Ω μ)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun i ↦ eLpNorm (w i - u) 1 (μ.restrict K)) l (𝓝 0)) {M : ℝ}
    (hM : ∀ i, variation μ Ω (w i) ≤ ENNReal.ofReal M) {f : E → HSHom E F} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfΩ : tsupport f ⊆ Ω) :
    Tendsto (fun i ↦ ∫ x, ⟪gradDensity μ Ω (w i) x, f x⟫ ∂variationMeasure μ Ω (w i)) l
      (𝓝 (∫ x, ⟪gradDensity μ Ω u x, f x⟫ ∂variationMeasure μ Ω u)) :=
  tendsto_integral_inner_functionalDensity (tendsto_gradFunctional hw hu h)
    (fun i ↦ (functionalMass_gradFunctional (hw i) Ω le_rfl).trans_le (hM i)) hf hfc hfΩ

/-- **Strict convergence in `BV`**: if `wₙ → u` in `L¹_loc(Ω)` and `|Dwₙ|(Ω) → |Du|(Ω)`, then
`∫ f d|Dwₙ| → ∫ f d|Du|` for every bounded continuous `f`. -/
theorem tendsto_integral_variationMeasure {w : ℕ → E → F} (hw : ∀ n, MemBV μ Ω (w n))
    (hu : MemBV μ Ω u)
    (h : ∀ K ⊆ (Ω : Set E), IsCompact K →
      Tendsto (fun n ↦ eLpNorm (w n - u) 1 (μ.restrict K)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ variation μ Ω (w n)) atTop (𝓝 (variation μ Ω u))) (f : E →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, f x ∂variationMeasure μ Ω (w n)) atTop
      (𝓝 (∫ x, f x ∂variationMeasure μ Ω u)) := by
  have h1 (n) : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω (w n))) :=
    (hw n).isFiniteMeasure_variationMeasure
  have h2 : IsFiniteMeasure (functionalMeasure (gradFunctional μ Ω u)) :=
    hu.isFiniteMeasure_variationMeasure
  refine tendsto_integral_functionalMeasure (tendsto_gradFunctional
    (fun n ↦ (hw n).locallyIntegrableOn) hu.locallyIntegrableOn h) ?_ f
  simpa only [functionalMass_gradFunctional (hw _).locallyIntegrableOn Ω le_rfl,
    functionalMass_gradFunctional hu.locallyIntegrableOn Ω le_rfl] using hv

variable [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]

/-- **Smooth functions are strictly dense in `BV(Ω)`**: there are `gₙ ∈ C^∞(Ω) ∩ W^{1,1}(Ω)` with
`gₙ → u` in `L¹(Ω)` and `|Dgₙ| → |Du|` weakly as measures. -/
theorem MemBV.exists_smooth_strict_approx (hu : MemBV μ Ω u) :
    ∃ g : ℕ → E → F, (∀ n, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g n) Ω) ∧
      (∀ n, MemWkp μ Ω 1 1 (g n)) ∧
      Tendsto (fun n ↦ eLpNorm (g n - u) 1 (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variation μ Ω (g n)) atTop (𝓝 (variation μ Ω u)) ∧
      ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, f x ∂variationMeasure μ Ω (g n)) atTop
        (𝓝 (∫ x, f x ∂variationMeasure μ Ω u)) := by
  obtain ⟨g, hg, hgW, h1, hv⟩ := hu.exists_memWkp_tendsto_variation
  exact ⟨g, hg, hgW, h1, hv, tendsto_integral_variationMeasure (fun n ↦ (hgW n).memBV) hu
    (fun _ hK _ ↦ tendsto_eLpNorm_restrict_of_subset h1 hK) hv⟩

/-- **Weak-* compactness in `BV`**: a sequence bounded in `BV(Ω)` has a subsequence which converges
in `L¹_loc(Ω)` to some `u ∈ BV(Ω)`, and whose gradient measures converge weakly-* to `Du`. -/
theorem exists_subseq_tendsto_gradient {w : ℕ → E → F} {M : ℝ} (hw : ∀ n, MemBV μ Ω (w n))
    (h1 : ∀ n, eLpNorm (w n) 1 (μ.restrict Ω) ≤ ENNReal.ofReal M)
    (hv : ∀ n, variation μ Ω (w n) ≤ ENNReal.ofReal M) :
    ∃ (u : E → F) (φ : ℕ → ℕ), StrictMono φ ∧ LocallyIntegrableOn u Ω μ ∧
      variation μ Ω u ≤ ENNReal.ofReal M ∧
      (∀ K ⊆ (Ω : Set E), IsCompact K →
        Tendsto (fun n ↦ eLpNorm (w (φ n) - u) 1 (μ.restrict K)) atTop (𝓝 0)) ∧
      ∀ f : E → HSHom E F, Continuous f → HasCompactSupport f → tsupport f ⊆ Ω →
        Tendsto (fun n ↦ ∫ x, ⟪gradDensity μ Ω (w (φ n)) x, f x⟫ ∂variationMeasure μ Ω (w (φ n)))
          atTop (𝓝 (∫ x, ⟪gradDensity μ Ω u x, f x⟫ ∂variationMeasure μ Ω u)) := by
  obtain ⟨u, φ, hφ, hu, hK, hlsc⟩ := exists_subseq_tendsto_of_forall_variation_le (μ := μ)
    (Ω := Ω) (w := w) fun V _ hV ↦ by
      have hVΩ : V ≤ Ω := subset_closure.trans hV
      exact ⟨M, fun n ↦ ⟨(hw n).mono hVΩ,
        (eLpNorm_mono_measure _ (Measure.restrict_mono hVΩ le_rfl)).trans (h1 n),
        (variation_mono hVΩ).trans (hv n)⟩⟩
  refine ⟨u, φ, hφ, hu, (hlsc Ω le_rfl).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ hv _)), hK, fun f hf hfc hfΩ ↦ ?_⟩
  exact tendsto_integral_inner_gradDensity (fun n ↦ (hw (φ n)).locallyIntegrableOn) hu hK
    (fun n ↦ hv _) hf hfc hfΩ

end PDEResLib

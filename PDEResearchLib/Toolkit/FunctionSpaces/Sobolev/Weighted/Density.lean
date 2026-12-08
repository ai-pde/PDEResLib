import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Multiplier
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# Density of test functions in weighted Sobolev spaces on `E`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
Banach space, `1 ≤ p < ∞` and `w` a continuous weight on `E` (`ContinuousWeight ⊤`). Then test
functions are dense in `W^{k,p}(E, w; F)` for every `k`
(`MemWeightedWkp.exists_testFunction_tendsto`): the weighted Sobolev space is the completion of
the test functions in the weighted Sobolev norm. No condition on `w` beyond continuity and
positivity is needed. The bundled forms (dense range, extension by continuity) are in
`Sobolev/Weighted/TestFunction.lean`.

Global bounds for mollifiers in `Lᵖ(w μ)` do need a condition on `w`: **uniform local
comparability**, `w (x + y) ≤ C w x` for `‖y‖ ≤ 1`, a hypothesis `hw` of the theorems that use it
(not a structure on weights). It holds for `w = 1`, for the weights `⟨x⟩^η`, `η ∈ ℝ`, and for every
differentiable weight with `‖D w‖ ≤ C w` (in particular for smooth weights with
`‖Dʲ w‖ ≤ Cⱼ w`).

## Main definitions

* `PDEResLib.ContinuousWeight.bracketRpow E η`: the weight `⟨x⟩^η = (1 + ‖x‖²)^{η/2}` on `E`.

## Main results

* Comparable weights: `ContinuousWeight.one_add_le` (`w = 1`),
  `ContinuousWeight.bracketRpow_add_le` (`⟨x + y⟩^η ≤ 3^{|η|/2} ⟨x⟩^η` for `‖y‖ ≤ 1`),
  `PDEResLib.le_exp_mul_norm_mul_of_norm_fderiv_le` (`w (x + y) ≤ exp (C ‖y‖) w x` if
  `‖D w‖ ≤ C w`), `ContinuousWeight.add_le_exp_mul_of_norm_fderiv_le` and
  `ContinuousWeight.add_le_exp_mul_of_norm_iteratedFDeriv_one_le` (`w (x + y) ≤ exp C · w x`).
* `ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact`: for every continuous
  weight, `ρ_ε ⋆ f → f` in `Lᵖ(w μ)` if `f` vanishes outside a compact set.
* For comparable weights: `ContinuousWeight.eLpNorm_normed_convolution_le`, **Young's inequality
  in `Lᵖ(w μ)`**, `‖ρ ⋆ f‖_{Lᵖ(w μ)} ≤ C^{1/p} ‖f‖_{Lᵖ(w μ)}` for mollifiers `ρ` of radius at most
  `1`, and `ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub`: `ρ_ε ⋆ f → f` in `Lᵖ(w μ)`.
* Mollification of weighted Sobolev functions: `MemWeightedWkp.contDiff_normed_convolution`,
  `MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact` (compact
  support, every continuous weight), and for comparable weights
  `MemWeightedWkp.memLp_iteratedFDeriv_normed_convolution` and
  `MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub`
  (`ρ_ε ⋆ f → f` in `W^{k,p}(E, w)`).
* `MemWeightedWkp.exists_testFunction_eLpNorm_sub_le`, `MemWeightedWkp.exists_testFunction_tendsto`:
  **density of test functions in `W^{k,p}(E, w; F)`** for every continuous weight.

## Implementation notes

* Density: cut off first, then mollify. Cutting off (`D^j (χ(·/R) f) → D^j f`,
  `MemWeightedWkp.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub` in
  `Sobolev/Weighted/Multiplier.lean`) uses the Leibniz rule for weak derivatives and works
  for any measure. The cut-off function vanishes outside a compact set `K`; on the compact set
  `cthickening 1 K` the continuous positive weight is bounded above and below, so `w μ` and `μ`
  are comparable there and the unweighted mollifier convergence
  (`PDEResLib.tendsto_eLpNorm_normed_convolution_sub`) applies to `D^j (ρ_ε ⋆ f) = ρ_ε ⋆ D^j f`.
* Mollifying first would need `‖ρ_ε ⋆ f‖_{Lᵖ(w μ)} ≲ ‖f‖_{Lᵖ(w μ)}` for `f` without compact
  support, which is where comparability enters.
* Young's inequality: Jensen's inequality for the probability kernel, Tonelli, and translation
  invariance of `μ`, `∫ w(x) |f(x - t)|ᵖ dx = ∫ w(z + t) |f(z)|ᵖ dz ≤ C ∫ w |f|ᵖ` for `‖t‖ ≤ 1`.
  Only this direction of the comparability is used.
* Convergence in `Lᵖ(w μ)` for comparable weights: split `f = 1_{B_R} f + 1_{B_Rᶜ} f`. The tail
  is small in `Lᵖ(w μ)` and mollification is uniformly bounded there by Young's inequality; the
  truncation has compact support.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

namespace ContinuousWeight

/-! ### Weights on the whole space -/

section Top

variable {E : Type*} [NormedAddCommGroup E] (w : ContinuousWeight (⊤ : Opens E))

/-- A continuous weight on the whole space is continuous. -/
theorem continuous_of_top : Continuous w :=
  continuousOn_univ.1 (by simpa using w.continuousOn)

/-- A continuous weight on the whole space is positive. -/
theorem pos_of_top (x : E) : 0 < w x :=
  w.pos x (by simp)

variable [MeasurableSpace E]

/-- The weighted measure of a weight on the whole space: `w μ = μ.withDensity (ofReal ∘ w)`. -/
theorem measure_of_top (μ : Measure E) :
    w.measure μ = μ.withDensity fun x => ENNReal.ofReal (w x) := by
  simp [measure]

/-- `w μ ≪ μ` for a weight on the whole space. -/
theorem measure_absolutelyContinuous_of_top (μ : Measure E) : w.measure μ ≪ μ := by
  simpa using w.measure_absolutelyContinuous μ

variable [OpensMeasurableSpace E] (μ : Measure E)

end Top

/-! ### Uniformly locally comparable weights -/

section Comparable

variable {E : Type*} [NormedAddCommGroup E]

variable (E) in
/-- The weight `⟨x⟩^η = (1 + ‖x‖²)^{η/2}` on `E` (Japanese bracket `PDEResLib.bracket`,
`Sobolev/Bessel/Bracket.lean`), for any real `η`. -/
def bracketRpow (η : ℝ) : ContinuousWeight (⊤ : Opens E) where
  toFun x := bracket x ^ η
  continuousOn := (continuous_bracket_rpow η).continuousOn
  pos x _ := Real.rpow_pos_of_pos (bracket_pos x) _

/-- `bracketRpow E η x` equals `(1 + ‖x‖ ^ 2) ^ (η / 2)`. -/
@[simp]
theorem bracketRpow_apply (η : ℝ) (x : E) : bracketRpow E η x = (1 + ‖x‖ ^ 2) ^ (η / 2) :=
  bracket_rpow_eq x η

theorem bracketRpow_apply_eq_bracket (η : ℝ) (x : E) : bracketRpow E η x = bracket x ^ η := rfl

variable [NormedSpace ℝ E]

end Comparable

/-! ### Mollification in weighted `Lᵖ` -/

section Mollification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}
  {w : ContinuousWeight (⊤ : Opens E)} {C : ℝ}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

variable [CompleteSpace G]

/-- **Mollifiers converge in weighted `Lᵖ` for compactly supported functions**, for every
continuous weight: if `f ∈ Lᵖ(w μ)` vanishes a.e. outside a compact set `K` and `1 ≤ p < ∞`, then
`φ i.normed μ ⋆ f → f` in `Lᵖ(w μ)` as the radii `(φ i).rOut` tend to `0`. On the compact set
`cthickening 1 K`, which contains the supports, `w μ` and `μ` are comparable. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_isCompact {K : Set E} (hK : IsCompact K)
    {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : MemLp f p (w.measure μ)) (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) :
    Tendsto (fun i => eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p
      (w.measure μ)) l (𝓝 0) := by
  -- `f` agrees a.e. with `g = 1_K f`, which is in `Lᵖ(μ)`
  set g := K.indicator f
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hfK] with x hx
    by_cases hxK : x ∈ K
    · exact (indicator_of_mem hxK f).symm
    · rw [show g x = 0 from indicator_of_notMem hxK f, hx hxK]
  obtain ⟨c, hc, hle⟩ := w.restrict_le_smul_measure_restrict μ hK (subset_univ _)
  have hg : MemLp g p μ :=
    (memLp_indicator_iff_restrict hK.measurableSet).2 ((hf.restrict K).of_measure_le_smul hc hle)
  -- the mollifications of `g` converge in `Lᵖ(w μ)`: they vanish outside a fixed compact set
  set L : Set E := cthickening 1 K
  obtain ⟨c', hc', hle'⟩ := w.measure_restrict_le_smul_restrict μ hK.cthickening (subset_univ _)
  have hlim := ENNReal.Tendsto.const_mul
    (PDEResLib.tendsto_eLpNorm_normed_convolution_sub (μ := μ) hφ hp hp' hg)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc') :
      (0 : ℝ≥0∞) ≠ 0 ∨ c' ^ (1 / p).toReal ≠ ⊤)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hφ.eventually (Iio_mem_nhds one_pos)] with i hi
  set X := (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g - g
  have hfX : (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f =ᵐ[w.measure μ] X := by
    rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hfg]
    filter_upwards [(w.measure_absolutelyContinuous_of_top μ).ae_le hfg] with x hx
    simp only [X, Pi.sub_apply, hx]
  have hgK : support g ⊆ K := support_indicator_subset
  have hXL : support X ⊆ L := by
    refine (support_sub _ _).trans (union_subset ?_ (hgK.trans (self_subset_cthickening K)))
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le _ b 1 K (hgK hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (ha.trans hi).le
  calc eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p (w.measure μ)
      = eLpNorm X p ((w.measure μ).restrict L) := by
        rw [eLpNorm_congr_ae hfX, eLpNorm_restrict_eq_of_support_subset hXL]
    _ ≤ eLpNorm X p (c' • μ.restrict L) := eLpNorm_mono_measure _ hle'
    _ = c' ^ (1 / p).toReal * eLpNorm X p (μ.restrict L) := by
        rw [eLpNorm_smul_measure_of_ne_top hp', smul_eq_mul]
    _ ≤ c' ^ (1 / p).toReal * eLpNorm X p μ :=
        mul_le_mul_right (eLpNorm_mono_measure X Measure.restrict_le_self) _

end Mollification

end ContinuousWeight

/-! ### Density of test functions -/

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
  {w : ContinuousWeight (⊤ : Opens E)} {C : ℝ} {k j : ℕ} {f : E → F}

/-- A function of `W^{k,p}(E, w)`, `1 ≤ p`, is locally integrable. -/
theorem MemWeightedWkp.locallyIntegrable (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p) :
    LocallyIntegrable f μ := by
  have := w.locallyIntegrableOn_of_memLp μ hf.memLp hp
  rwa [Opens.coe_top, locallyIntegrableOn_univ] at this

/-- For `f ∈ W^{k,p}(E, w)` and `j ≤ k`, `D^j (φ.normed μ ⋆ f) = φ.normed μ ⋆ D^j f` everywhere. -/
theorem MemWeightedWkp.iteratedFDeriv_normed_convolution (hf : MemWeightedWkp μ w p k f)
    (φ : ContDiffBump (0 : E)) (hj : j ≤ k) (x : E) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] weakIteratedFDeriv μ ⊤ j f) x :=
  hf.hasWeakFTaylorSeriesUpTo.iteratedFDeriv_normed_convolution φ hj (by simp)

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- The mollification of `f ∈ W^{k,p}(E, w)` (`1 ≤ p`) is smooth. -/
theorem MemWeightedWkp.contDiff_normed_convolution (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    (hf.locallyIntegrable hp)

/-- **Mollifying a compactly supported weighted Sobolev function**, for every continuous weight:
for `f ∈ W^{k,p}(E, w)` vanishing a.e. outside a compact set, `1 ≤ p < ∞` and `j ≤ k`,
`D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(w μ)` as the radii tend to `0`. -/
theorem MemWeightedWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact
    (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K)
    (hfK : ∀ᵐ x ∂μ, x ∉ K → f x = 0) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hj : j ≤ k) :
    Tendsto (fun i => eLpNorm (fun x => iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p
        (w.measure μ)) l (𝓝 0) := by
  -- the weak differentials vanish a.e. on the open set `Kᶜ`, where `f` vanishes
  set V : Opens E := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hf0 : f =ᵐ[μ.restrict V] 0 := by
    filter_upwards [ae_restrict_of_ae hfK, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    exact hx hxV
  have hDV : ∀ᵐ x ∂μ.restrict V, weakIteratedFDeriv μ ⊤ j f x = 0 := by
    filter_upwards [hf.hasWeakFTaylorSeriesUpTo.weakIteratedFDeriv_mono_set_ae_eq le_top hj,
      weakIteratedFDeriv_congr_ae (j := j) hf0,
      (HasWeakFTaylorSeriesUpTo.zero (μ := μ) (Ω := V) (k := j) (F := F)).weakIteratedFDeriv_ae_eq
        le_rfl] with x h1 h2 h3
    rw [← h1, h2, h3]
    rfl
  refine (ContinuousWeight.tendsto_eLpNorm_normed_convolution_sub_of_isCompact hK hφ hp hp'
    (hf.memLp_weakIteratedFDeriv hj) ((ae_restrict_iff' V.isOpen.measurableSet).1 hDV)).congr
      fun i => ?_
  congr 1
  funext x
  simp only [Pi.sub_apply, hf.iteratedFDeriv_normed_convolution (φ i) hj x]

/-- **Test functions are dense in `W^{k,p}(E, w)`**, quantitative form: for every continuous
weight `w` on `E`, `f ∈ W^{k,p}(E, w)`, `1 ≤ p < ∞`, and `ε > 0` there is a test function
`ψ ∈ 𝓓(E)` with `‖D^j ψ - D^j f‖_{Lᵖ(w μ)} ≤ ε` for all `j ≤ k` (cut off at infinity, then
mollify). -/
theorem MemWeightedWkp.exists_testFunction_eLpNorm_sub_le (hf : MemWeightedWkp μ w p k f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      eLpNorm (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p
        (w.measure μ) ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- cutoff
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : ∀ x : E, ‖x‖ ≤ 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by simpa [χ] using hx)
  obtain ⟨m, hm⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj =>
    ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_weakIteratedFDeriv_cutoff_smul_sub hp'
      χ.contDiff χ.hasCompactSupport hχ1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _
        hε2).exists
  set R : ℝ := (m : ℝ) + 1
  have hR : R⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  set g : E → F := fun y => χ (R⁻¹ • y) • f y
  have hχR : HasCompactSupport fun y => χ (R⁻¹ • y) := χ.hasCompactSupport.comp_smul hR
  have hg : MemWeightedWkp μ w p k g := hf.contDiff_smul_of_hasCompactSupport
    ((χ.contDiff.comp (contDiff_const_smul _)).of_le (by exact_mod_cast le_top)) hχR
  have hgc : HasCompactSupport g := hχR.smul_right
  -- mollification
  have hmoll : Tendsto (fun n : ℕ => (bumpOfRadius E (1 / ((n : ℝ) + 1))).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  obtain ⟨i, hi⟩ := ((eventually_all_finset (Finset.range (k + 1))).2 fun j hj =>
    ENNReal.tendsto_nhds_zero.1
      (hg.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_isCompact hp hp' hgc
        (ae_of_all _ fun _ hx => image_eq_zero_of_notMem_tsupport hx) hmoll
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _ hε2).exists
  let ψ : 𝓓((⊤ : Opens E), F) :=
    ⟨(bumpOfRadius E (1 / ((i : ℝ) + 1))).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g,
      hg.contDiff_normed_convolution hp _,
      (bumpOfRadius E (1 / ((i : ℝ) + 1))).hasCompactSupport_normed.convolution _ hgc,
      subset_univ _⟩
  refine ⟨ψ, fun j hj => ?_⟩
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  have hψ : ContDiff ℝ ∞ (ψ : E → F) := ψ.contDiff
  have hgj := (hg.memLp_weakIteratedFDeriv hj).1
  calc eLpNorm (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)
      = eLpNorm ((fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j g x) +
          fun x => weakIteratedFDeriv μ ⊤ j g x - weakIteratedFDeriv μ ⊤ j f x) p
            (w.measure μ) := by
        congr 1
        funext x
        simp only [Pi.add_apply, sub_add_sub_cancel]
    _ ≤ eLpNorm (fun x => iteratedFDeriv ℝ j ψ x - weakIteratedFDeriv μ ⊤ j g x) p
          (w.measure μ) +
          eLpNorm (fun x => weakIteratedFDeriv μ ⊤ j g x - weakIteratedFDeriv μ ⊤ j f x) p
            (w.measure μ) :=
        eLpNorm_add_le (ε := E [×j]→L[ℝ] F)
          ((hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).aestronglyMeasurable.sub
            hgj) (hgj.sub (hf.memLp_weakIteratedFDeriv hj).1) hp
    _ ≤ ε / 2 + ε / 2 := add_le_add (hi j hj') (hm j hj')
    _ = ε := ENNReal.add_halves ε

/-- **Test functions are dense in `W^{k,p}(E, w)`**: for every continuous weight `w` on `E`,
`f ∈ W^{k,p}(E, w)` and `1 ≤ p < ∞`, there are test functions `φ n ∈ 𝓓(E)` whose derivatives of
every order `j ≤ k` converge in `Lᵖ(w μ)` to the weak derivatives of `f`. -/
theorem MemWeightedWkp.exists_testFunction_tendsto (hf : MemWeightedWkp μ w p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ ⊤ j f x) p (w.measure μ)) atTop (𝓝 0) := by
  choose φ hφ using fun n : ℕ => hf.exists_testFunction_eLpNorm_sub_le hp hp'
    (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n) (α := ℝ)))
  refine ⟨φ, fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) fun n => hφ n j hj⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Sobolev

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# Interior approximation by smooth functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
`F` a real Banach space and `1 ≤ p < ∞`. For an open set `Ω'` with `Ω' ⋐ Ω` (here: `Ω'` lies in a
compact subset `K` of `Ω`), the mollifications `ρ_ε ⋆ f` of `f ∈ W^{k,p}(Ω; F)` converge to `f` in
`W^{k,p}(Ω'; F)`, and `f|_{Ω'}` is a limit of test functions on `E` (Evans §5.3.1, Theorem 1).
This is the local step of the global approximation theorem (`Sobolev/Calculus/Approximation/
MeyersSerrin.lean`).

## Main results

* `MemWkp.eventually_memWkp_normed_convolution`: as the radii tend to `0`, the mollifications of
  `f ∈ W^{k,p}(Ω)` are eventually smooth elements of `W^{k,p}(Ω')`.
* `MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_subset`: **interior
  approximation**, `D^j (ρ_ε ⋆ f) → D^j f` in `Lᵖ(Ω')` for `j ≤ k`.
* `MemWkp.exists_testFunction_tendsto_of_subset`: `f|_{Ω'}` is the limit in `W^{k,p}(Ω')` of test
  functions on `E` (mollifications of `f` cut off outside a neighbourhood of `K`).

## Implementation notes

* The restriction of weak differentials (`MemWkp.weakIteratedFDeriv_mono_set_ae_eq`) and the local
  Sobolev regularity of smooth functions (`PDEResLib.memWkp_of_contDiffOn_of_isCompact`) are in
  `Sobolev/Basic/MemWkp.lean`.
* The relation `Ω' ⋐ Ω` is expressed through a compact set `Ω' ⊆ K ⊆ Ω` (for instance
  `K = closure Ω'`), which avoids closures in the statements.
* The convergence in `W^{k,p}(Ω')` is measured, as in `MemWkpZero`, by the `Lᵖ(Ω')` norms of the
  differences of the classical differentials of the approximants and the weak differentials of
  `f` on `Ω'`.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω Ω' : Opens E} {p : ℝ≥0∞} {k j : ℕ} {f : E → F}

variable [μ.IsAddHaarMeasure]

/-! ### Interior convergence of mollifications -/

/-- **Interior mollification**: if `Ω'` lies in a compact subset `K` of `Ω` and the radii of the
bump functions `φ i` tend to `0`, then eventually the mollification `φ i.normed μ ⋆ f` of
`f ∈ W^{k,p}(Ω)` (`1 ≤ p < ∞`) is smooth on `Ω'` and lies in `W^{k,p}(Ω')`. -/
theorem MemWkp.eventually_memWkp_normed_convolution (h : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K) (hΩ'K : (Ω' : Set E) ⊆ K) (hKΩ : K ⊆ Ω)
    {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    ∀ᶠ i in l, ContDiffOn ℝ ∞ ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) Ω' ∧
      MemWkp μ Ω' p k ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
  filter_upwards [hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ)] with i hi
  have hle : Ω' ≤ shrinkOpens Ω (φ i).rOut := fun x hx => hi (hΩ'K hx)
  exact ⟨(contDiffOn_normed_convolution (φ i)
    (locallyIntegrableOn_of_memLp_restrict h.memLp hp)).mono hle,
    (h.normed_convolution_shrinkOpens hp hp' (φ i)).mono_set hle⟩

/-- **Interior approximation by mollification** (Evans §5.3.1, Theorem 1): for `f ∈ W^{k,p}(Ω)`,
`1 ≤ p < ∞`, an open `Ω'` contained in a compact subset `K` of `Ω`, and `j ≤ k`,
`D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(Ω')` as the radii of the bump functions tend to `0`; that
is, `ρ_ε ⋆ f → f` in `W^{k,p}(Ω')`. -/
theorem MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_subset
    (h : MemWkp μ Ω p k f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K)
    (hΩ'K : (Ω' : Set E) ⊆ K) (hKΩ : K ⊆ Ω) {ι : Type*} {φ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hj : j ≤ k) :
    Tendsto (fun i => eLpNorm (fun x => iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ Ω' j f x) p
        (μ.restrict Ω')) l (𝓝 0) := by
  have hle : Ω' ≤ Ω := fun x hx => hKΩ (hΩ'K hx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub hp hp' hK hKΩ hφ hj)
    (fun _ => bot_le) fun i => ?_
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hΩ'K le_rfl))
  filter_upwards [h.weakIteratedFDeriv_mono_set_ae_eq hle hj] with x hx
  rw [hx]

/-- **Interior approximation by test functions**: for `f ∈ W^{k,p}(Ω)`, `1 ≤ p < ∞`, and an open
`Ω'` contained in a compact subset `K` of `Ω`, there are test functions `φ n ∈ 𝓓(E, F)` with
`D^j φ n → D^j f` in `Lᵖ(Ω')` for all `j ≤ k`. They are mollifications of `f` cut off outside a
neighbourhood of `K`. -/
theorem MemWkp.exists_testFunction_tendsto_of_subset (h : MemWkp μ Ω p k f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K) (hΩ'K : (Ω' : Set E) ⊆ K) (hKΩ : K ⊆ Ω) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens E), F), ∀ j ≤ k,
      Tendsto (fun n => eLpNorm (fun x => iteratedFDeriv ℝ j (φ n) x -
        weakIteratedFDeriv μ Ω' j f x) p (μ.restrict Ω')) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set L := cthickening δ K
  have hLc : IsCompact L := hK.cthickening
  set g : E → F := L.indicator f
  have hg : MemLp g p μ := (memLp_indicator_iff_restrict isClosed_cthickening.measurableSet.nullMeasurableSet).2
    (h.memLp.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro hLc fun x hx => indicator_of_notMem hx f
  set b : ℕ → ContDiffBump (0 : E) := fun n => bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_bumpOfRadius_rOut E).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  set ρ : ℕ → E → ℝ := fun n => (b n).normed μ
  have hsm : ∀ n, ContDiff ℝ ∞ (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) := fun n =>
    ((b n).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _
      (b n).contDiff_normed (hg.locallyIntegrable hp)
  have hcs : ∀ n, HasCompactSupport (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) := fun n =>
    ((b n).hasCompactSupport_normed (μ := μ)).convolution _ hgc
  let φ : ℕ → 𝓓((⊤ : Opens E), F) := fun n =>
    ⟨ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g, hsm n, hcs n, subset_univ _⟩
  refine ⟨φ, fun j hj => ?_⟩
  refine (h.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub_of_subset hp hp' hK hΩ'K hKΩ
    hb hj).congr' ?_
  -- for small radii, `ρ n ⋆ g = ρ n ⋆ f` near `K`
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem Ω'.isOpen.measurableSet fun x hx => ?_)
  have heq : ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f =ᶠ[𝓝 x]
      ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g := by
    filter_upwards [ball_mem_nhds x (half_pos hδ)] with y hy
    refine convolution_eq_of_eqOn _ (support_normed_subset_closedBall _) fun z hz => ?_
    refine (indicator_of_mem ?_ f).symm
    refine mem_cthickening_of_dist_le z x δ K (hΩ'K hx) ?_
    rw [mem_ball] at hy
    rw [mem_closedBall] at hz
    linarith [dist_triangle z y x]
  change _ = iteratedFDeriv ℝ j (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - _
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]

end PDEResLib

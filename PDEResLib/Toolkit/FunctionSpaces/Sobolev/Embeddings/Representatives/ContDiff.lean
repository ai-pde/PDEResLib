import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Calculus.Mollification.Basic

/-!
# Continuous weak derivatives are classical derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E`
open and `F` a real Banach space. If a function and its weak differentials up to order `k` are
continuous on `Ω`, then the function is `Cᵏ` on `Ω` and its classical iterated derivatives are the
weak ones. Consequently a Sobolev function whose weak differentials up to order `k` have
representatives continuous on `Ω` has a `Cᵏ(Ω)` representative.

## Main results

* `PDEResLib.tendstoUniformlyOn_normed_convolution`: mollifications of a function continuous on a
  compact set `K` converge uniformly, as the radii tend to `0`, on every set `s` with
  `closedBall y δ ⊆ K` for `y ∈ s`.
* `PDEResLib.HasWeakFDeriv.hasFDerivAt_of_continuousOn`: if `G` and a weak differential `DG` of `G`
  are continuous on `Ω`, then `DG x` is the Fréchet derivative of `G` at every `x ∈ Ω`.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.hasFTaylorSeriesUpToOn`: a family of weak differentials up to
  order `k` which is continuous on `Ω` is a Taylor series of `f` on `Ω` in Mathlib's sense
  (`HasFTaylorSeriesUpToOn`), so `f` is `Cᵏ` on `Ω`
  (`PDEResLib.HasWeakFTaylorSeriesUpTo.contDiffOn`) and `iteratedFDeriv ℝ j f = D j` on `Ω`
  (`PDEResLib.HasWeakFTaylorSeriesUpTo.iteratedFDeriv_eq`).
* `PDEResLib.HasWeakFTaylorSeriesUpTo.exists_contDiffOn_ae_eq`: if the weak differentials `D j`,
  `j ≤ k`, of `f` have representatives `G j` continuous on `Ω`, then `f` has a representative
  `g ∈ Cᵏ(Ω)` with `iteratedFDeriv ℝ j g = G j` on `Ω`.
* `PDEResLib.HasWeakFTaylorSeriesUpTo.contDiffOn_of_ae_eq`: the form with a given representative
  `g` of `f`: if `f` has weak differentials `D j` up to
  order `k` on `Ω`, `g = f` and `G j = D j` (`1 ≤ j ≤ k`) a.e. on `Ω` with `g`, `G j` continuous on
  `Ω`, then `g ∈ Cᵏ(Ω)` and `iteratedFDeriv ℝ j g = G j` on `Ω`.

## Implementation notes

The derivative is identified through Mathlib's `hasFDerivAt_of_tendstoUniformlyOnFilter`: on a
ball `B(x, r)` with `closedBall x (3r) ⊆ Ω`, the mollifications `ρₙ ⋆ G` are smooth with
derivative `ρₙ ⋆ DG` (`PDEResLib.HasWeakFDeriv.fderiv_normed_convolution`), and converge uniformly
to `G` and `DG` by uniform continuity on the compact ball `closedBall x (2r)`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Convolution ContDiff

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Uniform convergence of mollifications of continuous functions**: if `G` is continuous on a
compact set `K`, `δ > 0` and `closedBall y δ ⊆ K` for every `y ∈ s`, then `ρᵢ ⋆ G → G` uniformly
on `s` for every family of normed bump functions `ρᵢ` whose radii tend to `0` along `l`. -/
theorem tendstoUniformlyOn_normed_convolution {G : E → F} {K s : Set E} (hK : IsCompact K)
    (hG : ContinuousOn G K) {δ : ℝ} (hδ : 0 < δ) (hs : ∀ y ∈ s, closedBall y δ ⊆ K)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) :
    TendstoUniformlyOn (fun i ↦ (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) G l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hG) (ε / 2) (half_pos hε)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hGm : AEStronglyMeasurable (K.indicator G) μ :=
    (aestronglyMeasurable_indicator_iff hKm).2 (hG.aestronglyMeasurable hKm)
  filter_upwards [hφ.eventually (gt_mem_nhds (lt_min hη hδ))] with n hn y hy
  have hyK : y ∈ K := hs y hy (mem_closedBall_self hδ.le)
  have hball : closedBall y (φ n).rOut ⊆ K :=
    (closedBall_subset_closedBall (hn.trans_le (min_le_right _ _)).le).trans (hs y hy)
  have heq : ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G) y =
      ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator G) y :=
    convolution_eq_of_eqOn _ (support_normed_subset_closedBall (φ n))
      fun z hz ↦ (indicator_of_mem (hball hz) G).symm
  rw [dist_comm, heq]
  have h := ContDiffBump.dist_normed_convolution_le (μ := μ) (φ := φ n) (x₀ := y) (ε := ε / 2)
    hGm fun z hz ↦ by
      have hzK : z ∈ K := hball (ball_subset_closedBall hz)
      rw [indicator_of_mem hzK, indicator_of_mem hyK]
      exact (hU z hzK y hyK ((mem_ball.1 hz).trans (hn.trans_le (min_le_left _ _)))).le
  rw [indicator_of_mem hyK] at h
  linarith

/-- **Continuous weak differentials are Fréchet derivatives**: if `G` is continuous on `Ω` and has
a weak differential `DG` continuous on `Ω`, then `HasFDerivAt G (DG x) x` for every `x ∈ Ω`. -/
theorem HasWeakFDeriv.hasFDerivAt_of_continuousOn {Ω : TopologicalSpace.Opens E} {G : E → F}
    {DG : E → E →L[ℝ] F} (h : HasWeakFDeriv μ Ω G DG) (hG : ContinuousOn G Ω)
    (hDG : ContinuousOn DG Ω) {x : E} (hx : x ∈ Ω) : HasFDerivAt G (DG x) x := by
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set r := r₀ / 4
  have hr : 0 < r := by positivity
  have hK : closedBall x (2 * r) ⊆ Ω :=
    (closedBall_subset_ball (by simp only [r]; linarith)).trans hsub
  have hs : ∀ y ∈ ball x r, closedBall y r ⊆ closedBall x (2 * r) := fun y hy ↦
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])
  set φ : ℕ → ContDiffBump (0 : E) := fun n ↦ bumpOfRadius E (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_bumpOfRadius_one_div_rOut E
  have hunif := tendstoUniformlyOn_normed_convolution (μ := μ) (isCompact_closedBall x (2 * r))
    (hDG.mono hK) hr hs hφ
  have hunifG := tendstoUniformlyOn_normed_convolution (μ := μ) (isCompact_closedBall x (2 * r))
    (hG.mono hK) hr hs hφ
  have hball : ball x r ∈ 𝓝 x := ball_mem_nhds x hr
  refine hasFDerivAt_of_tendstoUniformlyOnFilter
    (hunif.tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 hball)) ?_
    (eventually_of_mem hball fun y hy ↦ hunifG.tendsto_at hy)
  have hev : ∀ᶠ n in atTop, (φ n).rOut < r := hφ.eventually (gt_mem_nhds hr)
  refine (hev.prod_mk hball).mono fun ⟨n, y⟩ ⟨hn, hy⟩ ↦ ?_
  have hyΩ : y ∈ shrinkOpens Ω (φ n).rOut :=
    ((closedBall_subset_closedBall hn.le).trans ((hs y hy).trans hK))
  have hdiff := ((contDiffOn_normed_convolution (μ := μ) (φ n) (h.2 0).1).differentiableOn
    (by simp)).differentiableAt ((shrinkOpens Ω (φ n).rOut).isOpen.mem_nhds hyΩ)
  rw [← h.fderiv_normed_convolution (φ n) hyΩ]
  exact hdiff.hasFDerivAt

/-- **A continuous family of weak differentials is a Taylor series**: if `D` is a family of weak
differentials of `f` up to order `k` on `Ω` and every `D j`, `j ≤ k`, is continuous on `Ω`, then
`HasFTaylorSeriesUpToOn k f (fun x j ↦ D j x) Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.hasFTaylorSeriesUpToOn {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hc : ∀ j ≤ k, ContinuousOn (D j) Ω) :
    HasFTaylorSeriesUpToOn k f (fun x j ↦ D j x) Ω where
  zero_eq x _ := by simp [hD.1 x]
  fderivWithin m hm x hx := by
    have hm' : m < k := by exact_mod_cast hm
    have h := (hD.2 m hm').hasFDerivAt_of_continuousOn (hc m hm'.le)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F).continuous
        |>.comp_continuousOn (hc (m + 1) hm')) hx
    exact h.hasFDerivWithinAt
  cont m hm := hc m (by exact_mod_cast hm)

/-- A function with a continuous family of weak differentials up to order `k` on `Ω` is `Cᵏ`
on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.contDiffOn {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hc : ∀ j ≤ k, ContinuousOn (D j) Ω) : ContDiffOn ℝ k f Ω :=
  (hD.hasFTaylorSeriesUpToOn hc).contDiffOn

/-- The classical iterated derivatives of a function with a continuous family of weak differentials
up to order `k` on `Ω` are the weak ones on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.iteratedFDeriv_eq {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    (hc : ∀ j ≤ k, ContinuousOn (D j) Ω) {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ j f x = D j x := by
  rw [← iteratedFDerivWithin_of_isOpen j Ω.isOpen hx,
    ← (hD.hasFTaylorSeriesUpToOn hc).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (by exact_mod_cast hj) Ω.isOpen.uniqueDiffOn hx]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **A.e. modifications of weak Taylor series**: if `D` is a family of weak differentials of `f` up
to order `k` on `Ω`, `G j = D j` a.e. on `Ω` for `j ≤ k`, and `G 0` is the function `g`, then `G` is
a family of weak differentials of `g` up to order `k` on `Ω`. -/
theorem HasWeakFTaylorSeriesUpTo.of_ae_eq {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    {g : E → F} {G : (j : ℕ) → E → E [×j]→L[ℝ] F} (hG : ∀ j ≤ k, G j =ᵐ[μ.restrict Ω] D j)
    (hg : ∀ x, G 0 x = (continuousMultilinearCurryFin0 ℝ E F).symm (g x)) :
    HasWeakFTaylorSeriesUpTo μ Ω k g G :=
  ⟨hg, fun j hj ↦ (hD.2 j hj).congr_ae (hG j hj.le).symm
    ((hG (j + 1) hj).fun_comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ ↦ E) F)).symm⟩

/-- **`Cᵏ` representatives from continuous representatives of all weak differentials**: let `D` be a
family of weak differentials of `f` up to order `k` on `Ω` and let `G j` be continuous on `Ω` with
`G j = D j` a.e. on `Ω`, `j ≤ k`. Then `f` has a representative `g ∈ Cᵏ(Ω)` with
`iteratedFDeriv ℝ j g = G j` on `Ω` for `j ≤ k`. -/
theorem HasWeakFTaylorSeriesUpTo.exists_contDiffOn_ae_eq {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    {G : (j : ℕ) → E → E [×j]→L[ℝ] F} (hG : ∀ j ≤ k, G j =ᵐ[μ.restrict Ω] D j)
    (hGc : ∀ j ≤ k, ContinuousOn (G j) Ω) :
    ∃ g : E → F, g =ᵐ[μ.restrict Ω] f ∧ ContDiffOn ℝ k g Ω ∧
      ∀ j ≤ k, ∀ x ∈ Ω, iteratedFDeriv ℝ j g x = G j x := by
  have hD' := hD.of_ae_eq (g := fun x ↦ continuousMultilinearCurryFin0 ℝ E F (G 0 x)) hG
    fun x ↦ (LinearIsometryEquiv.symm_apply_apply _ _).symm
  refine ⟨_, (hG 0 k.zero_le).mono fun x hx ↦ ?_, hD'.contDiffOn hGc,
    fun j hj x hx ↦ hD'.iteratedFDeriv_eq hGc hj hx⟩
  simp only [hx, hD.1 x, LinearIsometryEquiv.apply_symm_apply]

/-- **`Cᵏ` representatives**: let `D` be a family of weak differentials of `f` up to order `k` on
`Ω`, `g = f` a.e. on `Ω` with `g` continuous on `Ω`, and `G j = D j` a.e. on `Ω` with `G j`
continuous on `Ω` for `1 ≤ j ≤ k`. Then `g ∈ Cᵏ(Ω)` and `iteratedFDeriv ℝ j g = G j` on `Ω` for
`1 ≤ j ≤ k`. -/
theorem HasWeakFTaylorSeriesUpTo.contDiffOn_of_ae_eq {Ω : TopologicalSpace.Opens E} {k : ℕ}
    {f : E → F} {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (hD : HasWeakFTaylorSeriesUpTo μ Ω k f D)
    {g : E → F} (hgf : g =ᵐ[μ.restrict Ω] f) (hg : ContinuousOn g Ω)
    {G : (j : ℕ) → E → E [×j]→L[ℝ] F} (hG : ∀ j, 1 ≤ j → j ≤ k → G j =ᵐ[μ.restrict Ω] D j)
    (hGc : ∀ j, 1 ≤ j → j ≤ k → ContinuousOn (G j) Ω) :
    ContDiffOn ℝ k g Ω ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ x ∈ Ω, iteratedFDeriv ℝ j g x = G j x := by
  set G' := Function.update G 0 fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (g x)
  have h0 : G' 0 = fun x ↦ (continuousMultilinearCurryFin0 ℝ E F).symm (g x) :=
    Function.update_self ..
  have hG' (j) (hj : 1 ≤ j) : G' j = G j := Function.update_of_ne (by omega) ..
  have hD' : HasWeakFTaylorSeriesUpTo μ Ω k g G' := hD.of_ae_eq (fun j hj ↦ by
    rcases j.eq_zero_or_pos with rfl | hj0
    · exact h0 ▸ hgf.mono fun x hx ↦ by simp only [hx, hD.1 x]
    · exact hG' j hj0 ▸ hG j hj0 hj) fun x ↦ congrFun h0 x
  have hc (j) (hj : j ≤ k) : ContinuousOn (G' j) Ω := by
    rcases j.eq_zero_or_pos with rfl | hj0
    · exact h0 ▸ (LinearIsometryEquiv.continuous _).comp_continuousOn hg
    · exact hG' j hj0 ▸ hGc j hj0 hj
  exact ⟨hD'.contDiffOn hc, fun j hj1 hj x hx ↦ by rw [hD'.iteratedFDeriv_eq hc hj hx, hG' j hj1]⟩

end PDEResLib

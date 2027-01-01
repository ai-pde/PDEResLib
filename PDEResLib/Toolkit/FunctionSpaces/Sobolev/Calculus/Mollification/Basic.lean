import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkp
import PDEResLib.Toolkit.MeasureTheory.Convolution.Mollifier

/-!
# Mollification of Sobolev functions

Mollification of weakly differentiable and of Sobolev functions on an open set `Ω` of a
finite-dimensional real normed space `E`, with an additive Haar measure `μ` and values in a real
Banach space. Mollifiers are Mathlib's normed bump functions `φ.normed μ` for
`φ : ContDiffBump (0 : E)`, of radius `ε = φ.rOut`, and the mollification of `f` is Mathlib's
convolution `φ.normed μ ⋆[lsmul ℝ ℝ, μ] f`. The weak-derivative-free part (the sets
`PDEResLib.shrinkOpens Ω ε = Ω_ε`, the mollifiers `PDEResLib.bumpOfRadius E ε`, locality,
smoothness and derivatives of mollifications of `L¹_loc` functions, and the `Lᵖ` theory) is in
`Toolkit/MeasureTheory/Convolution/Mollifier.lean`.

## Main results

* Weak derivatives commute with mollification on `Ω_ε`:
  `PDEResLib.HasWeakLineDeriv.convolution_fderiv_apply_eq`,
  `PDEResLib.HasWeakLineDeriv.clm_fderiv_normed_convolution_eq` (under a linear map),
  `PDEResLib.HasWeakFDeriv.fderiv_normed_convolution` (`D (ρ ⋆ f) = ρ ⋆ Df`),
  `PDEResLib.HasWeakFTaylorSeriesUpTo.iteratedFDeriv_normed_convolution` and
  `PDEResLib.MemWkp.iteratedFDeriv_normed_convolution` (`D^j (ρ ⋆ f) = ρ ⋆ D^j f`, `j ≤ k`).
* Sobolev functions: `PDEResLib.MemWkp.normed_convolution_shrinkOpens` (`ρ_ε ⋆ f` is a smooth
  element of `W^{k,p}(Ω_ε)`),
  `PDEResLib.MemWkp.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub`
  (`ρ_ε ⋆ f → f` in `W^{k,p}_loc(Ω)`), and on `E`: `PDEResLib.MemWkp.normed_convolution`
  (`ρ ⋆ f` is a smooth element of `W^{k,p}(E)`) and
  `PDEResLib.MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub`
  (`ρ_ε ⋆ f → f` in `W^{k,p}(E)`).
* Smooth approximation near a compact set: `PDEResLib.HasWeakFDeriv.exists_seq_contDiffOn_tendsto`
  (functions `wₙ` smooth near `K` with `wₙ → f`, `Dwₙ → Df` in `Lᵖ(K)`).
* Uniform convergence: `PDEResLib.tendstoUniformly_normed_convolution` (`ρ_ε ⋆ h → h` uniformly for
  uniformly continuous `h`) and `PDEResLib.exists_seq_testFunction_tendstoUniformly` (`C¹` functions
  with compact support in `Ω` are `C¹` limits of test functions on `Ω`).
* `Lᵖ` functions: `PDEResLib.memWkp_normed_convolution` (`ρ ⋆ f` is a smooth element of
  `W^{k,p}(E)` for every `k`, for `f ∈ Lᵖ(E)`, `1 ≤ p`).
* Smooth cutoff functions: `PDEResLib.exists_contDiff_eqOn_one_tsupport_subset_mem_Icc` (a smooth
  compactly supported `χ` with values in `[0, 1]`, `tsupport χ ⊆ U` and `χ = 1` on a compact
  `K ⊆ U`) and the smooth Urysohn lemma `PDEResLib.exists_contDiff_eqOn_one_tsupport_subset`.

## Implementation notes

* The commutation `D (ρ ⋆ f) = ρ ⋆ Df` is the definition of the weak derivative tested against
  the reflected kernel `y ↦ ρ (x - y)`, a test function on `Ω` for `x ∈ Ω_ε`; iterated derivatives
  follow by induction, using that `Ω_ε` is open.
* The reflection invariance of `μ` (`Measure.IsNegInvariant`, an instance-free consequence of
  being an additive Haar measure in finite dimension) is enabled as a local instance.
-/

open MeasureTheory TopologicalSpace Distributions Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Weak derivatives commute with convolution -/

section WeakConvolution

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {r : ℝ} {x : E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [CompleteSpace F] in
/-- **Weak derivatives commute with convolution**: if `g` is a weak derivative of `f` along `v` on
`Ω` and `k` is a smooth kernel supported in `closedBall 0 r`, then `(∂_v k) ⋆ f = k ⋆ g` on
`Ω_r`. -/
theorem HasWeakLineDeriv.convolution_fderiv_apply_eq {f g : E → F} {v : E}
    (h : HasWeakLineDeriv μ Ω f v g) {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hks : support k ⊆ closedBall 0 r) (hx : x ∈ shrinkOpens Ω r) :
    ((fun t ↦ fderiv ℝ k t v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x := by
  have hψs : support (fun y ↦ k (x - y)) ⊆ closedBall x r := fun y hy ↦ by
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hks hy
  let ψ : 𝓓(Ω, ℝ) := ⟨fun y ↦ k (x - y), hk.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.intro (isCompact_closedBall x r) fun y hy ↦
      notMem_support.1 fun h ↦ hy (hψs h),
    (closure_minimal hψs isClosed_closedBall).trans hx⟩
  have hd : ∀ y, fderiv ℝ ψ y v = -fderiv ℝ k (x - y) v := fun y ↦ by
    have : HasFDerivAt (fun y ↦ k (x - y))
        ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
      ((hk.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    change fderiv ℝ (fun y ↦ k (x - y)) y v = _
    simp [this.fderiv]
  have h1 := h.integral_fderiv_smul_eq ψ
  simp only [hd, neg_smul, integral_neg, neg_inj] at h1
  rw [convolution_eq_swap, convolution_eq_swap]
  exact h1

/-- **Weak differentials commute with convolution**: if `Df` is a weak differential of `f` on `Ω`
and `k` is a smooth kernel supported in `closedBall 0 r`, then `D (k ⋆ f) = k ⋆ Df` on `Ω_r`. -/
theorem HasWeakFDeriv.fderiv_convolution_eq {f : E → F} {Df : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ Ω f Df) {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hks : support k ⊆ closedBall 0 r) (hx : x ∈ shrinkOpens Ω r) (hr : 0 ≤ r) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Df) x := by
  ext v
  rw [fderiv_convolution_lsmul_apply h.locallyIntegrableOn (hk.of_le (by simp)) hks hx hr v,
    (h.hasWeakLineDeriv v).convolution_fderiv_apply_eq hk hks hx, convolution_def,
    convolution_def, ContinuousLinearMap.integral_apply
      (convolutionExistsAt_of_locallyIntegrableOn (ContinuousLinearMap.lsmul ℝ ℝ)
        h.locallyIntegrableOn_deriv hk.continuous hks hx hr).integrable]
  rfl

/-- **Iterated weak differentials commute with convolution**: if `D` is a family of weak
differentials of `f` up to order `n` on `Ω` and `k` is a smooth kernel supported in
`closedBall 0 r`, then `D^j (k ⋆ f) = k ⋆ D j` on `Ω_r` for `j ≤ n`. -/
theorem HasWeakFTaylorSeriesUpTo.iteratedFDeriv_convolution_eq {n : ℕ} {f : E → F}
    {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ Ω n f D) {k : E → ℝ}
    (hk : ContDiff ℝ ∞ k) (hks : support k ⊆ closedBall 0 r) (hr : 0 ≤ r) {j : ℕ}
    (hj : j ≤ n) : ∀ x ∈ shrinkOpens Ω r,
      iteratedFDeriv ℝ j (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] D j) x := by
  induction j with
  | zero =>
    intro x _
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, convolution_def, convolution_def,
      h.zero_eq]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ) (E := F)
      (F := E [×0]→L[ℝ] F) (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
        _).symm.trans ?_
    congr 1
  | succ j ih =>
    intro x hx
    have heq : iteratedFDeriv ℝ j (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) =ᶠ[𝓝 x]
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] D j) :=
      Filter.eventuallyEq_of_mem ((shrinkOpens Ω r).isOpen.mem_nhds hx) (ih (by omega))
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq,
      (h.hasWeakFDeriv (by omega)).fderiv_convolution_eq hk hks hx hr, convolution_def,
      convolution_def]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := E →L[ℝ] (E [×j]→L[ℝ] F)) (F := E [×(j + 1)]→L[ℝ] F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E)
        F).symm.toContinuousLinearEquiv
        _).symm.trans ?_
    congr 1
    funext t
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [map_smul]
    congr 1
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm_apply_apply _

end WeakConvolution

/-- **Weak derivatives commute with mollification, under a linear map**: if `T ∘ f` has the weak
derivative `g` in the direction `v`, then `T (∂_v (φ ⋆ f)) = φ ⋆ g` on `Ω_r`, where `r` is the
radius of `φ`. The function `f` itself does not need a weak derivative. -/
theorem HasWeakLineDeriv.clm_fderiv_normed_convolution_eq {E F F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {Ω : Opens E} {T : F →L[ℝ] F'}
    {f : E → F} {g : E → F'} {v : E} (h : HasWeakLineDeriv μ Ω (fun x ↦ T (f x)) v g)
    (hf : LocallyIntegrableOn f Ω μ) (φ : ContDiffBump (0 : E)) {x : E}
    (hx : x ∈ shrinkOpens Ω φ.rOut) :
    T (fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x v) =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x := by
  have hk := support_normed_subset_closedBall (μ := μ) φ
  rw [fderiv_normed_convolution_apply φ hf hx, ← h.convolution_fderiv_apply_eq φ.contDiff_normed
    hk hx]
  simp only [convolution_def]
  rw [← T.integral_comp_comm (convolutionExistsAt_of_locallyIntegrableOn
    (ContinuousLinearMap.lsmul ℝ ℝ) hf ((φ.contDiff_normed.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) ((Function.support_comp_subset (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl _).trans
        ((support_fderiv_subset ℝ).trans (closure_minimal hk Metric.isClosed_closedBall))) hx
      φ.rOut_pos.le).integrable]
  simp

/-! ### Mollification of weakly differentiable functions -/

section Mollifier

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} (φ : ContDiffBump (0 : E)) {x : E}

/-- **Weak differentials commute with mollification**: `D (φ.normed μ ⋆ f) = φ.normed μ ⋆ Df` on
`Ω_ε`. -/
theorem HasWeakFDeriv.fderiv_normed_convolution {f : E → F} {Df : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ Ω f Df) (hx : x ∈ shrinkOpens Ω φ.rOut) :
    fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Df) x :=
  h.fderiv_convolution_eq φ.contDiff_normed (support_normed_subset_closedBall φ) hx
    φ.rOut_pos.le

/-- **Iterated weak differentials commute with mollification**: `D^j (φ.normed μ ⋆ f) =
φ.normed μ ⋆ D j` on `Ω_ε` for a family `D` of weak differentials up to order `n ≥ j`. -/
theorem HasWeakFTaylorSeriesUpTo.iteratedFDeriv_normed_convolution {n j : ℕ} {f : E → F}
    {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ Ω n f D) (hj : j ≤ n)
    (hx : x ∈ shrinkOpens Ω φ.rOut) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] D j) x :=
  h.iteratedFDeriv_convolution_eq φ.contDiff_normed (support_normed_subset_closedBall φ)
    φ.rOut_pos.le hj x hx

/-- **Iterated weak differentials commute with mollification**, after composition with a linear
equivalence `T` of the multilinear maps (e.g. to the Frobenius norm):
`T (D^n (φ.normed μ ⋆ f)) = φ.normed μ ⋆ (T ∘ D n)` on `E`. -/
theorem HasWeakFTaylorSeriesUpTo.comp_iteratedFDeriv_normed_convolution {n : ℕ} {f : E → F}
    {D : (j : ℕ) → E → E [×j]→L[ℝ] F} (h : HasWeakFTaylorSeriesUpTo μ ⊤ n f D) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : (E [×n]→L[ℝ] F) ≃L[ℝ] G) :
    (fun x ↦ T (iteratedFDeriv ℝ n (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x)) =
      φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun x ↦ T (D n x) := by
  funext x
  rw [h.iteratedFDeriv_normed_convolution φ le_rfl (by simp), convolution_def, convolution_def,
    ← T.integral_comp_comm]
  simp

/-- **Derivatives of mollified Sobolev functions**: for `f ∈ W^{n,p}(Ω)` and `j ≤ n`,
`D^j (φ.normed μ ⋆ f) = φ.normed μ ⋆ D^j f` on `Ω_ε` (`D^j f` the weak differential). -/
theorem MemWkp.iteratedFDeriv_normed_convolution {p : ℝ≥0∞} {n j : ℕ} {f : E → F}
    (h : MemWkp μ Ω p n f) (hj : j ≤ n) (hx : x ∈ shrinkOpens Ω φ.rOut) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] weakIteratedFDeriv μ Ω j f) x :=
  h.hasWeakFTaylorSeriesUpTo.iteratedFDeriv_normed_convolution φ hj hx

end Mollifier

/-! ### Mollification of Sobolev functions -/

section Sobolev

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} {n j : ℕ} {Ω : Opens E} {f : E → F}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

/-- **Local convergence of mollified Sobolev functions**: for `f ∈ W^{n,p}(Ω)`, `1 ≤ p < ∞`, a
compact set `K ⊆ Ω` and `j ≤ n`, `D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(K)` as the radii tend to
`0` (`u^ε → u` in `W^{n,p}_loc(Ω)`). -/
theorem MemWkp.tendsto_eLpNorm_restrict_iteratedFDeriv_normed_convolution_sub
    (h : MemWkp μ Ω p n f) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hj : j ≤ n) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict K)) l (𝓝 0) := by
  refine (tendsto_eLpNorm_restrict_normed_convolution_sub hK hKΩ hφ hp hp'
    (h.memLp_weakIteratedFDeriv hj)).congr' ?_
  filter_upwards [hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ)] with i hi
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
  simp only [Pi.sub_apply, h.iteratedFDeriv_normed_convolution (φ i) hj (hi hx)]

/-- **Smooth approximation near a compact set**: let `f` have the weak differential `Df` on `Ω`,
with `f, Df ∈ Lᵖ(K')` for every compact `K' ⊆ Ω`, `1 ≤ p < ∞`. For every compact `K ⊆ Ω` there are
functions `wₙ`, smooth on a common neighbourhood of `K`, such that `wₙ → f` and `Dwₙ → Df` in
`Lᵖ(K)`. -/
theorem HasWeakFDeriv.exists_seq_contDiffOn_tendsto {f : E → F} {Df : E → E →L[ℝ] F}
    (h : HasWeakFDeriv μ Ω f Df) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : ∀ K, IsCompact K → K ⊆ Ω → MemLp f p (μ.restrict K))
    (hDf : ∀ K, IsCompact K → K ⊆ Ω → MemLp Df p (μ.restrict K))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (W : Opens E) (w : ℕ → E → F), K ⊆ W ∧ W ≤ Ω ∧ (∀ n, ContDiffOn ℝ ∞ (w n) W) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - f x) p (μ.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ fderiv ℝ (w n) x - Df x) p (μ.restrict K)) atTop (𝓝 0) := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  have hmoll := tendsto_bumpOfRadius_one_div_rOut E
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually (hVc.eventually_subset_shrinkOpens hVΩ))
  have hψ := hmoll.comp (tendsto_add_atTop_nat N)
  have hVψ (n : ℕ) := subset_closure.trans (hN _ (Nat.le_add_left N n))
  have hr := Measure.restrict_mono (μ := μ) (subset_closure (s := V)) le_rfl
  refine ⟨⟨V, hVo⟩, fun n ↦ (bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))).normed μ
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f, hKV, subset_closure.trans hVΩ,
    fun n ↦ (contDiffOn_normed_convolution _ h.locallyIntegrableOn).mono (hVψ n),
    tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := ⟨V, hVo⟩) hK hKV hψ hp hp'
      ((hf _ hVc hVΩ).mono_measure hr),
    (tendsto_eLpNorm_restrict_normed_convolution_sub (Ω := ⟨V, hVo⟩) hK hKV hψ hp hp'
      ((hDf _ hVc hVΩ).mono_measure hr)).congr fun n ↦ eLpNorm_congr_ae
        (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)⟩
  exact congrArg (· - Df x) (h.fderiv_normed_convolution _ (hVψ n (hKV hx))).symm

/-- **Interior mollification of Sobolev functions**: for `f ∈ W^{n,p}(Ω)`, `1 ≤ p`, the
mollification `φ.normed μ ⋆ f` is smooth on `Ω_ε` (`contDiffOn_normed_convolution`) and lies in
`W^{n,p}(Ω_ε)`. -/
theorem MemWkp.normed_convolution_shrinkOpens (h : MemWkp μ Ω p n f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) :
    MemWkp μ (shrinkOpens Ω φ.rOut) p n (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
  refine memWkp_of_contDiffOn ((contDiffOn_normed_convolution φ
    (locallyIntegrableOn_of_memLp_restrict h.memLp hp)).of_le
      (WithTop.coe_le_coe.2 le_top)) fun j hj ↦ ?_
  set D := weakIteratedFDeriv μ Ω j f
  have hD : MemLp ((Ω : Set E).indicator D) p μ :=
    (memLp_indicator_iff_restrict (ε := E [×j]→L[ℝ] F) Ω.isOpen.measurableSet.nullMeasurableSet).2
      (h.memLp_weakIteratedFDeriv hj)
  have hm : MemLp (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator D) p μ :=
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      ((eLpNorm_normed_convolution_le φ hp hD.aestronglyMeasurable).trans_lt hD.eLpNorm_lt_top))
  refine MemLp.ae_eq (ε := E [×j]→L[ℝ] F) ?_ (hm.restrict _)
  refine (ae_restrict_of_forall_mem
    (shrinkOpens Ω φ.rOut).isOpen.measurableSet fun x hx ↦ ?_)
  rw [h.iteratedFDeriv_normed_convolution φ hj hx]
  exact convolution_eq_of_eqOn _ (support_normed_subset_closedBall φ)
    fun y hy ↦ indicator_of_mem (hx hy) D

/-- For `f ∈ W^{n,p}(E)` and `j ≤ n`, `D^j (φ.normed μ ⋆ f) = φ.normed μ ⋆ D^j f` everywhere. -/
theorem MemWkp.iteratedFDeriv_normed_convolution_top (h : MemWkp μ ⊤ p n f)
    (φ : ContDiffBump (0 : E)) (hj : j ≤ n) (x : E) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] weakIteratedFDeriv μ ⊤ j f) x :=
  h.iteratedFDeriv_normed_convolution φ hj (by simp)

/-- The mollification of `f ∈ W^{n,p}(E)` (`1 ≤ p`) is smooth. -/
theorem MemWkp.contDiff_normed_convolution (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    ((by simpa using h.memLp : MemLp f p μ).locallyIntegrable hp)

/-- The derivatives up to order `n` of the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p`, satisfy
`‖D^j (φ.normed μ ⋆ f)‖_p ≤ ‖D^j f‖_p`. -/
theorem MemWkp.eLpNorm_iteratedFDeriv_normed_convolution_le (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) (hj : j ≤ n) :
    eLpNorm (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p μ ≤
      eLpNorm (weakIteratedFDeriv μ ⊤ j f) p μ := by
  rw [funext (h.iteratedFDeriv_normed_convolution_top φ hj)]
  exact eLpNorm_normed_convolution_le φ hp (h.memLp_weakIteratedFDeriv_top hj).aestronglyMeasurable

/-- The derivatives up to order `n` of the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, are in
`Lᵖ(E)`. -/
theorem MemWkp.memLp_iteratedFDeriv_normed_convolution (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) (hj : j ≤ n) :
    MemLp (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (h.eLpNorm_iteratedFDeriv_normed_convolution_le hp φ hj).trans_lt
    (h.memLp_weakIteratedFDeriv_top hj).eLpNorm_lt_top

/-- **Mollification in `W^{n,p}(E)`**: the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p`, is a smooth
function in `W^{n,p}(E)`. -/
theorem MemWkp.normed_convolution (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (φ : ContDiffBump (0 : E)) :
    MemWkp μ ⊤ p n (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  memWkp_of_contDiffOn ((h.contDiff_normed_convolution hp φ).of_le
    (WithTop.coe_le_coe.2 le_top)).contDiffOn
    fun j hj ↦ by simpa using h.memLp_iteratedFDeriv_normed_convolution hp φ hj

/-- **Convergence of mollified Sobolev functions on `E`**: for `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, and
`j ≤ n`, `D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(E)` as the radii tend to `0`. -/
theorem MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub (h : MemWkp μ ⊤ p n f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hj : j ≤ n) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p
        μ) l (𝓝 0) := by
  refine (tendsto_eLpNorm_normed_convolution_sub hφ hp hp'
    (h.memLp_weakIteratedFDeriv_top hj)).congr fun i ↦ ?_
  congr 1
  funext x
  simp only [Pi.sub_apply, h.iteratedFDeriv_normed_convolution_top (φ i) hj x]

/-- **Mollification of `Lᵖ` functions**: the mollification of `f ∈ Lᵖ(E)`, `1 ≤ p`, is a smooth
function in `W^{k,p}(E)` for every `k`. -/
theorem memWkp_normed_convolution (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p)
    (hf : MemLp f p μ) (k : ℕ) :
    MemWkp μ ⊤ p k (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  memWkp_of_contDiffOn (((φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _
    φ.contDiff_normed (hf.locallyIntegrable hp)).of_le (by exact_mod_cast le_top)).contDiffOn
    fun j _ ↦ by simpa using memLp_iteratedFDeriv_normed_convolution φ hp hf j

end Sobolev

/-! ### Smooth cutoff functions -/

section Cutoff

/-- **Smooth cutoff functions**: for a compact set `K` inside an open set `U` there is a smooth,
compactly supported `χ` with values in `[0, 1]`, `tsupport χ ⊆ U` and `χ = 1` on `K`. -/
theorem exists_contDiff_eqOn_one_tsupport_subset_mem_Icc {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ EqOn χ 1 K ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 :=
  exists_smooth_cutoff hK hU hKU

/-- **Smooth Urysohn functions**: for a compact set `K` inside an open set `U` there is a smooth,
compactly supported `χ` with `tsupport χ ⊆ U` and `χ = 1` on `K`. -/
theorem exists_contDiff_eqOn_one_tsupport_subset {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ EqOn χ 1 K := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK hU hKU
  exact ⟨χ, h1, h2, h3, h4⟩

end Cutoff

/-! ### Compactly supported `C¹` functions -/

section TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Uniform convergence of mollifiers**: if `h` is uniformly continuous, then `φᵢ.normed μ ⋆ h →
h` uniformly as the radii tend to `0`. -/
theorem tendstoUniformly_normed_convolution [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {h : E → F}
    (hh : UniformContinuous h) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) : TendstoUniformly (fun i ↦
      (φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) h l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 hh (ε / 2) (half_pos hε)
  filter_upwards [hφ.eventually (gt_mem_nhds hη)] with i hi x
  rw [dist_comm]
  exact ((φ i).dist_normed_convolution_le hh.continuous.aestronglyMeasurable fun y hy ↦
    (hηε ((mem_ball.1 hy).trans hi)).le).trans_lt (half_lt_self hε)

/-- **`C¹` functions of compact support are limits of test functions in `C¹`**: for `g ∈ C¹` with
compact support in `Ω` there are test functions `φₙ` on `Ω`, supported in a common compact set, with
`φₙ → g` and `Dφₙ → Dg` uniformly. -/
theorem exists_seq_testFunction_tendstoUniformly {Ω : Opens E} {g : E → F} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) :
    ∃ (K : Set E) (φ : ℕ → 𝓓(Ω, F)), IsCompact K ∧ K ⊆ Ω ∧
      (∀ n, tsupport (φ n) ⊆ K) ∧ TendstoUniformly (fun n ↦ ⇑(φ n)) g atTop ∧
      TendstoUniformly (fun n ↦ fderiv ℝ (φ n)) (fderiv ℝ g) atTop := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨δ, hδ, hsub⟩ := hgc.isCompact.exists_cthickening_subset_open Ω.isOpen hgΩ
  have hmoll := tendsto_bumpOfRadius_one_div_rOut E
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmoll.eventually (gt_mem_nhds hδ))
  let ρ (n : ℕ) : ContDiffBump (0 : E) := bumpOfRadius E (1 / (((n + N : ℕ) : ℝ) + 1))
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := hmoll.comp (tendsto_add_atTop_nat N)
  have hsupp (n : ℕ) : tsupport ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      cthickening δ (tsupport g) := by
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_cthickening
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport g hb) ?_
    simpa using (ha.trans (hN _ (Nat.le_add_left N n))).le
  have hD (n : ℕ) : fderiv ℝ ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) =
      (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ g := funext fun x ↦
    (hgc.hasFDerivAt_convolution_right _ (ρ n).continuous_normed.locallyIntegrable hg x).fderiv
  refine ⟨_, fun n ↦ ⟨(ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g,
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hg.continuous.locallyIntegrable, (ρ n).hasCompactSupport_normed.convolution _ hgc,
    (hsupp n).trans hsub⟩, hgc.isCompact.cthickening, hsub, hsupp,
    tendstoUniformly_normed_convolution (hgc.uniformContinuous_of_continuous hg.continuous) hρ, ?_⟩
  have h := tendstoUniformly_normed_convolution (μ := μ)
    ((hgc.fderiv ℝ).uniformContinuous_of_continuous (hg.continuous_fderiv one_ne_zero)) hρ
  simp only [← hD] at h
  exact h

end TestFunctions

end PDEResLib

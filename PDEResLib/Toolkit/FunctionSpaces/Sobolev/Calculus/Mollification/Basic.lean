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
* `Lᵖ` functions: `PDEResLib.memWkp_normed_convolution` (`ρ ⋆ f` is a smooth element of
  `W^{k,p}(E)` for every `k`, for `f ∈ Lᵖ(E)`, `1 ≤ p < ∞`).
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

/-- **Weak derivatives commute with convolution**: if `g` is a weak derivative of `f` along `v` on
`Ω` and `k` is a smooth kernel supported in `closedBall 0 r`, then `(∂_v k) ⋆ f = k ⋆ g` on
`Ω_r`. -/
theorem HasWeakLineDeriv.convolution_fderiv_apply_eq {f g : E → F} {v : E}
    (h : HasWeakLineDeriv μ Ω f v g) {k : E → ℝ} (hk : ContDiff ℝ ∞ k)
    (hks : support k ⊆ closedBall 0 r) (hx : x ∈ shrinkOpens Ω r) :
    ((fun t => fderiv ℝ k t v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x := by
  have hψs : support (fun y => k (x - y)) ⊆ closedBall x r := fun y hy => by
    simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hks hy
  let ψ : 𝓓(Ω, ℝ) := ⟨fun y => k (x - y), hk.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.intro (isCompact_closedBall x r) fun y hy =>
      notMem_support.1 fun h => hy (hψs h),
    (closure_minimal hψs isClosed_closedBall).trans hx⟩
  have hd : ∀ y, fderiv ℝ ψ y v = -fderiv ℝ k (x - y) v := fun y => by
    have : HasFDerivAt (fun y => k (x - y))
        ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
      ((hk.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    change fderiv ℝ (fun y => k (x - y)) y v = _
    rw [this.fderiv]
    simp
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
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
        F).symm.toContinuousLinearEquiv
        _).symm.trans ?_
    congr 1
    funext t
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [map_smul]
    congr 1
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm_apply_apply _

end WeakConvolution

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
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hj : j ≤ n) :
    Tendsto (fun i => eLpNorm (fun x => iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ Ω j f x) p
        (μ.restrict K)) l (𝓝 0) := by
  refine (tendsto_eLpNorm_restrict_normed_convolution_sub hK hKΩ hφ hp hp'
    (h.memLp_weakIteratedFDeriv hj)).congr' ?_
  filter_upwards [hφ.eventually (hK.eventually_subset_shrinkOpens hKΩ)] with i hi
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_)
  simp only [Pi.sub_apply, h.iteratedFDeriv_normed_convolution (φ i) hj (hi hx)]

/-- **Interior mollification of Sobolev functions**: for `f ∈ W^{n,p}(Ω)`, `1 ≤ p < ∞`, the
mollification `φ.normed μ ⋆ f` is smooth on `Ω_ε` (`contDiffOn_normed_convolution`) and lies in
`W^{n,p}(Ω_ε)`. -/
theorem MemWkp.normed_convolution_shrinkOpens (h : MemWkp μ Ω p n f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (φ : ContDiffBump (0 : E)) :
    MemWkp μ (shrinkOpens Ω φ.rOut) p n (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
  refine memWkp_of_contDiffOn ((contDiffOn_normed_convolution φ
    (locallyIntegrableOn_of_memLp_restrict h.memLp hp)).of_le
      (WithTop.coe_le_coe.2 le_top)) fun j hj => ?_
  set D := weakIteratedFDeriv μ Ω j f
  have hD : MemLp ((Ω : Set E).indicator D) p μ :=
    (memLp_indicator_iff_restrict (ε := E [×j]→L[ℝ] F) Ω.isOpen.measurableSet).2
      (h.memLp_weakIteratedFDeriv hj)
  have hm : MemLp (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (Ω : Set E).indicator D) p μ :=
    ⟨(φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      (hD.locallyIntegrable hp)).aestronglyMeasurable,
      (eLpNorm_normed_convolution_le φ hp hD.1).trans_lt hD.2⟩
  refine MemLp.ae_eq (ε := E [×j]→L[ℝ] F) ?_ (hm.restrict _)
  refine (ae_restrict_of_forall_mem
    (shrinkOpens Ω φ.rOut).isOpen.measurableSet fun x hx => ?_)
  rw [h.iteratedFDeriv_normed_convolution φ hj hx]
  exact convolution_eq_of_eqOn _ (support_normed_subset_closedBall φ)
    fun y hy => indicator_of_mem (hx hy) D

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

/-- The derivatives up to order `n` of the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, satisfy
`‖D^j (φ.normed μ ⋆ f)‖_p ≤ ‖D^j f‖_p`. -/
theorem MemWkp.eLpNorm_iteratedFDeriv_normed_convolution_le (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (φ : ContDiffBump (0 : E)) (hj : j ≤ n) :
    eLpNorm (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p μ ≤
      eLpNorm (weakIteratedFDeriv μ ⊤ j f) p μ := by
  rw [funext (h.iteratedFDeriv_normed_convolution_top φ hj)]
  exact eLpNorm_normed_convolution_le φ hp (h.memLp_weakIteratedFDeriv_top hj).1

/-- The derivatives up to order `n` of the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, are in
`Lᵖ(E)`. -/
theorem MemWkp.memLp_iteratedFDeriv_normed_convolution (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (φ : ContDiffBump (0 : E)) (hj : j ≤ n) :
    MemLp (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p μ :=
  ⟨((h.contDiff_normed_convolution hp φ).continuous_iteratedFDeriv
    (WithTop.coe_le_coe.2 le_top)).aestronglyMeasurable,
    (h.eLpNorm_iteratedFDeriv_normed_convolution_le hp hp' φ hj).trans_lt
      (h.memLp_weakIteratedFDeriv_top hj).2⟩

/-- **Mollification in `W^{n,p}(E)`**: the mollification of `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, is a
smooth function in `W^{n,p}(E)`. -/
theorem MemWkp.normed_convolution (h : MemWkp μ ⊤ p n f) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (φ : ContDiffBump (0 : E)) :
    MemWkp μ ⊤ p n (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  memWkp_of_contDiffOn ((h.contDiff_normed_convolution hp φ).of_le
    (WithTop.coe_le_coe.2 le_top)).contDiffOn
    fun j hj => by simpa using h.memLp_iteratedFDeriv_normed_convolution hp hp' φ hj

/-- **Convergence of mollified Sobolev functions on `E`**: for `f ∈ W^{n,p}(E)`, `1 ≤ p < ∞`, and
`j ≤ n`, `D^j (φ i.normed μ ⋆ f) → D^j f` in `Lᵖ(E)` as the radii tend to `0`. -/
theorem MemWkp.tendsto_eLpNorm_iteratedFDeriv_normed_convolution_sub (h : MemWkp μ ⊤ p n f)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) (hj : j ≤ n) :
    Tendsto (fun i => eLpNorm (fun x => iteratedFDeriv ℝ j
      ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - weakIteratedFDeriv μ ⊤ j f x) p
        μ) l (𝓝 0) := by
  refine (tendsto_eLpNorm_normed_convolution_sub hφ hp hp'
    (h.memLp_weakIteratedFDeriv_top hj)).congr fun i => ?_
  congr 1
  funext x
  simp only [Pi.sub_apply, h.iteratedFDeriv_normed_convolution_top (φ i) hj x]

/-- **Mollification of `Lᵖ` functions**: the mollification of `f ∈ Lᵖ(E)`, `1 ≤ p < ∞`, is a
smooth function in `W^{k,p}(E)` for every `k`. -/
theorem memWkp_normed_convolution (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p μ) (k : ℕ) :
    MemWkp μ ⊤ p k (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  memWkp_of_contDiffOn (((φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _
    φ.contDiff_normed (hf.locallyIntegrable hp)).of_le (by exact_mod_cast le_top)).contDiffOn
    fun j _ => by simpa using memLp_iteratedFDeriv_normed_convolution φ hp hp' hf j

end Sobolev

/-! ### Smooth cutoff functions -/

section Cutoff

open scoped Manifold

/-- **Smooth cutoff functions**: for a compact set `K` inside an open set `U` there is a smooth,
compactly supported `χ` with values in `[0, 1]`, `tsupport χ ⊆ U` and `χ = 1` on `K`. -/
theorem exists_contDiff_eqOn_one_tsupport_subset_mem_Icc {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ EqOn χ 1 K ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKi : K ⊆ interior (cthickening δ K) := (self_subset_thickening hδ K).trans
    (isOpen_thickening.subset_interior_iff.2 (thickening_subset_cthickening δ K))
  obtain ⟨χ, h1, h0, hI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E)
    hK.isClosed hKi (n := ⊤)
  have hs : support χ ⊆ cthickening δ K := fun x hx => by_contra fun h => hx (h0 x h)
  refine ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, ?_, ?_, fun x hx => h1.self_of_nhdsSet x hx,
    hI⟩
  · exact HasCompactSupport.intro hK.cthickening fun x hx => h0 x hx
  · exact (closure_minimal hs isClosed_cthickening).trans hsub

/-- **Smooth Urysohn functions**: for a compact set `K` inside an open set `U` there is a smooth,
compactly supported `χ` with `tsupport χ ⊆ U` and `χ = 1` on `K`. -/
theorem exists_contDiff_eqOn_one_tsupport_subset {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ EqOn χ 1 K := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := exists_contDiff_eqOn_one_tsupport_subset_mem_Icc hK hU hKU
  exact ⟨χ, h1, h2, h3, h4⟩

end Cutoff

end PDEResLib

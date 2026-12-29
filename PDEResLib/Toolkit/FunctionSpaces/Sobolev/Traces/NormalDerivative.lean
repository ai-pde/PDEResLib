import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.Operator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Divergence

/-!
# The normal-derivative trace

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, `F` a
real Banach space, `Ω ⊆ E` open, `1 ≤ p < ∞`. For `u ∈ W^{2,p}(Ω; F)` the weak differential
`Du` lies in `W^{1,p}(Ω; E →L[ℝ] F)`, so it has a trace on `∂Ω`; the **normal-derivative trace**
is this trace evaluated at the outward unit normal,

  `∂_ν u = (trace (Du)) (ν)`,

a basis-free definition (the old layer used `Σᵢ ⟪ν, eᵢ⟫ Tr(∂ᵢu)` in coordinates).

## Main definitions

* `PDEResLib.WkpSpace.fderivCLM μ Ω p k F`: the weak differential
  `W^{k+1,p}(Ω; F) → W^{k,p}(Ω; E →L[ℝ] F)` as a continuous linear map.
* `PDEResLib.outwardNormalLinfty Ω`: the outward unit normal as an element of `L^∞(∂Ω, σ; E)`.
* `PDEResLib.normalDerivTrace μ Ω p F`: the normal-derivative trace
  `W^{2,p}(Ω; F) → Lᵖ(∂Ω, σ; F)`, a continuous linear map.

## Main results

* `MemWkpZero.weakFDeriv_memWkpZero`, `WkpSpace.fderivCLM_mem_WkpZero`: the weak differential
  maps `W₀^{k+1,p}` into `W₀^{k,p}`.
* `HasCkBoundary.normalDerivTrace_ae_eq`: on a `C¹` domain, `∂_ν u = (trace (Du)) (ν)` σ-a.e.
* `HasCkBoundary.normalDerivTrace_ae_eq_of_contDiffOn`: on a bounded `C¹` domain, for `u` agreeing
  in `Ω` with a function `w` of class `C¹` near `closure Ω`, `∂_ν u = Dw (ν)` σ-a.e.
* `normalDerivTrace_apply_eq_zero_of_mem_WkpZero`: `∂_ν u = 0` for `u ∈ W₀^{2,p}(Ω; F)`, every
  open `Ω`. With `trace_apply_eq_zero_of_mem_WkpZero`, this is the easy inclusion of
  `W₀^{2,p}(Ω) = {u ∈ W^{2,p}(Ω) | u = ∂_ν u = 0 on ∂Ω}`.

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d.
* `outwardNormalLinfty` is a total definition: the normal is in `L^∞(σ)` as soon as it is
  measurable for `σ`, e.g. on `C¹` domains; otherwise the junk value `0` is used. The pointwise
  evaluation `L ↦ L (ν)` is then the Hölder map `Lᵖ(σ; E →L[ℝ] F) × L^∞(σ; E) → Lᵖ(σ; F)`
  (`ContinuousLinearMap.holderL`), so `normalDerivTrace` is a composition of continuous linear
  maps without hypotheses on `Ω`.
* Continuity of `WkpSpace.fderivCLM` is proved through the characterisation of convergence in
  `W^{k,p}` (`WkpSpace.tendsto_iff_eLpNorm`): the `j`-th weak differential of `Du` is the
  `(j + 1)`-th weak differential of `u`, up to a linear isometry.
-/

open MeasureTheory Measure Set Filter Topology Bornology TopologicalSpace Distributions ENNReal
open scoped NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} {k : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### The weak differential as a map between Sobolev spaces -/

section FDerivCLM

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `D (f + g) = Df + Dg` a.e. on `Ω`, for `f, g ∈ W^{1,p}`. -/
private theorem weakFDeriv_add_ae [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → F} (hf : MemWkp μ Ω p 1 f)
    (hg : MemWkp μ Ω p 1 g) :
    weakFDeriv μ Ω (f + g) =ᵐ[μ.restrict Ω] weakFDeriv μ Ω f + weakFDeriv μ Ω g := by
  filter_upwards [hf.weakIteratedFDeriv_add hg (j := 1) le_rfl] with x hx
  simp [weakFDeriv, hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `D (c • f) = c • Df` a.e. on `Ω`, for `f ∈ W^{1,p}`. -/
private theorem weakFDeriv_smul_ae [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : ℝ) {f : E → F} (hf : MemWkp μ Ω p 1 f) :
    weakFDeriv μ Ω (c • f) =ᵐ[μ.restrict Ω] c • weakFDeriv μ Ω f := by
  filter_upwards [hf.weakIteratedFDeriv_const_smul c (j := 1) le_rfl] with x hx
  simp [weakFDeriv, hx]

variable (μ Ω p k F) in
/-- The weak differential `u ↦ Du`, `W^{k+1,p}(Ω; F) → W^{k,p}(Ω; E →L[ℝ] F)`, as a linear
map. -/
def WkpSpace.fderivₗ : WkpSpace μ Ω p (k + 1) F →ₗ[ℝ] WkpSpace μ Ω p k (E →L[ℝ] F) where
  toFun u := WkpSpace.ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp)
  map_add' u v := by
    refine WkpSpace.ext (Lp.ext ?_)
    filter_upwards [WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp (u + v).memWkp),
      WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp),
      WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp v.memWkp),
      Lp.coeFn_add (WkpSpace.ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp)).toLp
        (WkpSpace.ofMemWkp (MemWkp.weakFDeriv_memWkp v.memWkp)).toLp,
      weakFDeriv_congr_ae (μ := μ) (Ω := Ω) (Lp.coeFn_add u.toLp v.toLp),
      weakFDeriv_add_ae (MemWkp.of_le u.memWkp (by omega)) (MemWkp.of_le v.memWkp (by omega))]
      with x h1 h2 h3 h4 h5 h6
    exact h1.trans (h5.trans (h6.trans ((congrArg₂ (· + ·) h2.symm h3.symm).trans h4.symm)))
  map_smul' c u := by
    refine WkpSpace.ext (Lp.ext ?_)
    filter_upwards [WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp (c • u).memWkp),
      WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp),
      Lp.coeFn_smul c (WkpSpace.ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp)).toLp,
      weakFDeriv_congr_ae (μ := μ) (Ω := Ω) (Lp.coeFn_smul c u.toLp),
      weakFDeriv_smul_ae c (MemWkp.of_le u.memWkp (by omega))] with x h1 h2 h3 h4 h5
    exact h1.trans (h4.trans (h5.trans ((congrArg (c • ·) h2.symm).trans h3.symm)))

/-- The representative of `WkpSpace.fderivₗ u` is the weak differential of `u`. -/
theorem WkpSpace.coeFn_fderivₗ (u : WkpSpace μ Ω p (k + 1) F) :
    (WkpSpace.fderivₗ μ Ω p k F u : E → E →L[ℝ] F) =ᵐ[μ.restrict Ω] weakFDeriv μ Ω (u : E → F) :=
  WkpSpace.coeFn_ofMemWkp (MemWkp.weakFDeriv_memWkp u.memWkp)

variable [Fact (1 ≤ p)]

variable (μ Ω p k F) in
/-- The weak differential `u ↦ Du` as a continuous linear map
`W^{k+1,p}(Ω; F) → W^{k,p}(Ω; E →L[ℝ] F)`. -/
def WkpSpace.fderivCLM : WkpSpace μ Ω p (k + 1) F →L[ℝ] WkpSpace μ Ω p k (E →L[ℝ] F) :=
  LinearMap.mkContinuous (WkpSpace.fderivₗ μ Ω p k F) 1 fun u ↦ by
    rw [one_mul]
    exact WkpSpace.norm_ofMemWkp_weakFDeriv_le u

/-- The weak differential has norm at most `1`: `‖Du‖_{W^{k,p}} ≤ ‖u‖_{W^{k+1,p}}`. -/
theorem WkpSpace.norm_fderivCLM_le : ‖WkpSpace.fderivCLM μ Ω p k F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The representative of `WkpSpace.fderivCLM u` is the weak differential of `u`. -/
theorem WkpSpace.coeFn_fderivCLM (u : WkpSpace μ Ω p (k + 1) F) :
    (WkpSpace.fderivCLM μ Ω p k F u : E → E →L[ℝ] F) =ᵐ[μ.restrict Ω]
      weakFDeriv μ Ω (u : E → F) :=
  WkpSpace.coeFn_fderivₗ u

omit [Fact (1 ≤ p)] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The weak differential of a `W₀^{k+1,p}` function is in `W₀^{k,p}`**. -/
theorem MemWkpZero.weakFDeriv_memWkpZero [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → F} (h : MemWkpZero μ Ω p (k + 1) f) :
    MemWkpZero μ Ω p k (weakFDeriv μ Ω f) := by
  obtain ⟨hf, φ, hφ⟩ := h
  refine ⟨MemWkp.weakFDeriv_memWkp hf, fun n ↦ TestFunction.fderivCLM ℝ ⊤ ⊤ (φ n), fun j hj ↦
    (hφ (j + 1) (by omega)).congr' (Eventually.of_forall fun n ↦ eLpNorm_congr_norm_ae
      ((aestronglyMeasurable_iteratedFDeriv_testFunction (φ n) (j + 1) _).sub
        (hf.memLp_weakIteratedFDeriv (by omega)).aestronglyMeasurable)
      ((aestronglyMeasurable_iteratedFDeriv_testFunction
        (TestFunction.fderivCLM ℝ ⊤ ⊤ (φ n)) j _).sub
        ((MemWkp.weakFDeriv_memWkp hf).memLp_weakIteratedFDeriv hj).aestronglyMeasurable) ?_)⟩
  filter_upwards [MemWkp.weakIteratedFDeriv_weakFDeriv_ae_eq hf hj] with x hx
  have hd : ⇑(TestFunction.fderivCLM ℝ ⊤ ⊤ (φ n)) = fderiv ℝ (φ n) :=
    TestFunction.fderivCLM_apply_of_le _ le_top
  simp only [Pi.sub_apply]
  rw [hd, hx, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply]
  have h := (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.norm_map
    (iteratedFDeriv ℝ j (fderiv ℝ (φ n)) x -
      continuousMultilinearCurryRightEquiv' ℝ j E F (weakIteratedFDeriv μ Ω (j + 1) f x))
  rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.symm_apply_apply] at h
  exact h

omit [Fact (1 ≤ p)] in
/-- The weak differential maps `W₀^{k+1,p}(Ω; F)` into `W₀^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem WkpSpace.fderivₗ_mem_WkpZero {u : WkpSpace μ Ω p (k + 1) F}
    (hu : u ∈ WkpZero μ Ω p (k + 1) F) :
    WkpSpace.fderivₗ μ Ω p k F u ∈ WkpZero μ Ω p k (E →L[ℝ] F) :=
  mem_WkpZero_iff.2 ((mem_WkpZero_iff.1 hu).weakFDeriv_memWkpZero.congr_ae
    (WkpSpace.coeFn_fderivₗ u).symm)

/-- The weak differential maps `W₀^{k+1,p}(Ω; F)` into `W₀^{k,p}(Ω; E →L[ℝ] F)`. -/
theorem WkpSpace.fderivCLM_mem_WkpZero {u : WkpSpace μ Ω p (k + 1) F}
    (hu : u ∈ WkpZero μ Ω p (k + 1) F) :
    WkpSpace.fderivCLM μ Ω p k F u ∈ WkpZero μ Ω p k (E →L[ℝ] F) :=
  WkpSpace.fderivₗ_mem_WkpZero hu

end FDerivCLM

/-! ### The normal field in `L^∞(σ)` -/

section Normal

open Classical in
variable (Ω) in
/-- The outward unit normal of `Ω` as an element of `L^∞(∂Ω, σ; E)`, `σ = boundaryMeasure Ω`
(the junk value `0` if the normal field is not `σ`-measurable). -/
def outwardNormalLinfty (Ω : Set E) : Lp E ⊤ (boundaryMeasure Ω) :=
  if h : MemLp (outwardNormal Ω) ⊤ (boundaryMeasure Ω) then h.toLp _ else 0

/-- On a `C¹` domain the outward normal field is in `L^∞(σ)`. -/
theorem HasCkBoundary.memLp_outwardNormal {Ω : Set E} (h : HasCkBoundary 1 Ω) :
    MemLp (outwardNormal Ω) ⊤ (boundaryMeasure Ω) :=
  memLp_top_of_bound (h.measurable_outwardNormal le_rfl).aestronglyMeasurable 1
    (Eventually.of_forall norm_outwardNormal_le_one)

/-- On a `C¹` domain, `outwardNormalLinfty Ω` is the outward normal field, σ-a.e. -/
theorem HasCkBoundary.coeFn_outwardNormalLinfty {Ω : Set E} (h : HasCkBoundary 1 Ω) :
    (outwardNormalLinfty Ω : E → E) =ᵐ[boundaryMeasure Ω] outwardNormal Ω := by
  rw [outwardNormalLinfty, dite_eq_left h.memLp_outwardNormal]
  exact h.memLp_outwardNormal.coeFn_toLp

end Normal

/-! ### The normal-derivative trace -/

section NormalDeriv

variable [Fact (1 ≤ p)]

variable (μ Ω p F) in
/-- The **normal-derivative trace** `∂_ν u = (trace (Du)) (ν)` of `u ∈ W^{2,p}(Ω; F)`: the trace
of the weak differential `Du ∈ W^{1,p}(Ω; E →L[ℝ] F)` evaluated at the outward unit normal, an
element of `Lᵖ(∂Ω, σ; F)`. -/
def normalDerivTrace : WkpSpace μ Ω p 2 F →L[ℝ] Lp F p (boundaryMeasure (Ω : Set E)) :=
  (((ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip.holderL
    (boundaryMeasure (Ω : Set E)) p ⊤ p).flip (outwardNormalLinfty (Ω : Set E))).comp
    ((trace μ Ω p (E →L[ℝ] F)).comp (WkpSpace.fderivCLM μ Ω p 1 F))

/-- **The normal-derivative trace on a `C¹` domain**: `∂_ν u = (trace (Du)) (ν)` σ-a.e. -/
theorem HasCkBoundary.normalDerivTrace_ae_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (u : WkpSpace μ Ω p 2 F) :
    (normalDerivTrace μ Ω p F u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)]
      fun x ↦ trace μ Ω p (E →L[ℝ] F) (WkpSpace.fderivCLM μ Ω p 1 F u) x
        (outwardNormal (Ω : Set E) x) := by
  have e : normalDerivTrace μ Ω p F u =
      (ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip.holder p
        (trace μ Ω p (E →L[ℝ] F) (WkpSpace.fderivCLM μ Ω p 1 F u))
        (outwardNormalLinfty (Ω : Set E)) := rfl
  rw [e]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p)
    (ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip
    (trace μ Ω p (E →L[ℝ] F) (WkpSpace.fderivCLM μ Ω p 1 F u)) (outwardNormalLinfty (Ω : Set E)),
    hΩ.coeFn_outwardNormalLinfty] with x h1 h2
  rw [h1, h2]
  rfl

/-- **The normal-derivative trace of a classical function**: on a bounded `C¹` domain,
`1 ≤ p < ∞`, if `u ∈ W^{2,p}(Ω; F)` agrees a.e. in `Ω` with a function `w` of class `C¹` on an
open set containing `closure Ω`, then `∂_ν u = Dw(x) (ν x)` σ-a.e. -/
theorem HasCkBoundary.normalDerivTrace_ae_eq_of_contDiffOn [μ.IsAddHaarMeasure]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O) {w : E → F}
    (hw : ContDiffOn ℝ 1 w O) {u : WkpSpace μ Ω p 2 F} (huw : (u : E → F) =ᵐ[μ.restrict Ω] w) :
    (normalDerivTrace μ Ω p F u : E → F) =ᵐ[boundaryMeasure (Ω : Set E)]
      fun x ↦ fderiv ℝ w x (outwardNormal (Ω : Set E) x) := by
  have hD : (WkpSpace.fderivCLM μ Ω p 1 F u : E → E →L[ℝ] F) =ᵐ[μ.restrict Ω] fderiv ℝ w :=
    (WkpSpace.coeFn_fderivCLM u).trans ((weakFDeriv_congr_ae huw).trans
      (weakFDeriv_ae_eq_fderiv (hw.mono (subset_closure.trans hΩO))))
  have hT := trace_ae_eq_of_continuousOn (hΩ.hasLipschitzBoundary le_rfl) hb hp
    ((hw.continuousOn_fderiv_of_isOpen hO le_rfl).mono hΩO) hD
  filter_upwards [hΩ.normalDerivTrace_ae_eq u, hT] with x h1 h2
  rw [h1, h2]

/-- **The normal-derivative trace vanishes on `W₀^{2,p}(Ω; F)`**, for every open `Ω`. -/
theorem normalDerivTrace_apply_eq_zero_of_mem_WkpZero [μ.IsAddHaarMeasure] {u : WkpSpace μ Ω p 2 F}
    (hu : u ∈ WkpZero μ Ω p 2 F) : normalDerivTrace μ Ω p F u = 0 := by
  have e : normalDerivTrace μ Ω p F u =
      (((ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).flip.holderL
        (boundaryMeasure (Ω : Set E)) p ⊤ p).flip (outwardNormalLinfty (Ω : Set E)))
        (trace μ Ω p (E →L[ℝ] F) (WkpSpace.fderivCLM μ Ω p 1 F u)) := rfl
  rw [e, trace_apply_eq_zero_of_mem_WkpZero (WkpSpace.fderivCLM_mem_WkpZero hu), map_zero]

end NormalDeriv

end PDEResLib

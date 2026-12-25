import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Traces.Operator
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.DivergenceField

/-!
# Integration by parts with traces

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, `Ω ⊆ E` a bounded
open set with `C¹` boundary, outward unit normal `ν = outwardNormal Ω`, surface measure
`σ = boundaryMeasure Ω` and trace operator `trace` (`Traces/Operator.lean`). For a continuous
bilinear map `B : F →L[ℝ] G →L[ℝ] W` and a vector field `V` of class `C¹` near `closure Ω`, with
`div V = tr (DV)`, this file proves **integration by parts with traces** (Gauss–Green for Sobolev
functions):

* for `u ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, and `g : E → G` of class `C¹` near `closure Ω`,
  `∫_Ω B (Du(V)) g = ∫_{∂Ω} ⟪V, ν⟫ • B (trace u) g dσ - ∫_Ω (B u (Dg(V)) + div V • B u g)`;
* for `u ∈ W^{1,p}(Ω; F)`, `v ∈ W^{1,q}(Ω; G)` with Hölder conjugate `1 < p, q < ∞`,
  `∫_Ω B (Du(V)) v = ∫_{∂Ω} ⟪V, ν⟫ • B (trace u) (trace v) dσ - ∫_Ω (B u (Dv(V)) + div V • B u v)`

(Evans §5.5, Problem; Green's formula with traces). The weak differential of `u` is
`Du = weakFDeriv volume Ω u`.

## Main results

* `HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq`,
  `HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq_trace`: the two identities above.
* Constant directions `w` (`div w = 0`): `HasCkBoundary.setIntegral_bilinear_weakFDeriv_eq`,
  `HasCkBoundary.setIntegral_bilinear_weakFDeriv_eq_trace`, and the scalar form
  `HasCkBoundary.setIntegral_weakFDeriv_mul_eq_trace`
  (`∫_Ω (∂_w u) v = ∫_{∂Ω} ⟪w, ν⟫ (trace u)(trace v) dσ - ∫_Ω u ∂_w v`).
* `HasCkBoundary.setIntegral_weakFDeriv_field_eq`: the vector-field form for one function,
  `∫_Ω Du(V) = ∫_{∂Ω} ⟪V, ν⟫ • trace u dσ - ∫_Ω div V • u`.
* `HasCkBoundary.inner_trace_trace_eq_setIntegral`: **the boundary pairing as a volume integral**:
  for a `C¹` field `α` with `⟪α, ν⟫ = 1` on `∂Ω` and `u, v ∈ W^{1,2}(Ω; F)` (Hilbert `F`),
  `⟪trace u, trace v⟫_{L²(σ)} = ∫_Ω (⟪Du(α), v⟫ + ⟪u, Dv(α)⟫ + div α ⟪u, v⟫)`.
* `HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_add_eq_zero_of_trace_eq_zero`: the
  volume form vanishes when `trace u = 0`.
* Helpers: `WkpSpace.fderivLpCLM` (the weak differential `W^{k,p} → Lᵖ(Ω; E →L[ℝ] F)` as a
  continuous linear map, `k ≥ 1`), `continuous_integral_apply_of_memLp` (`f ↦ ∫ K f` is continuous
  on `Lᵖ` for `K ∈ L^q`, `q` the conjugate exponent).

## Implementation notes

* Design: `Core/Design-Note/TRACES-DESIGN-2026-11-25.md`, wave T3d. Every term of the identities
  is a continuous function of `u` (resp. `v`) of the form `∫ K f` with `K` in the conjugate
  Lebesgue space and `f` the image of `u` under one of the continuous linear maps `u ↦ u`,
  `u ↦ Du`, `u ↦ trace u`. Both sides agree on restrictions of test functions by the classical
  identity (`Domains/Boundary/DivergenceField.lean`), which are dense in `W^{1,p}(Ω)`
  (`Calculus/Approximation/SegmentCondition.lean`).
* The weighted boundary pairing `∫_{∂Ω} ⟪V, ν⟫ g h dσ` and the volume form of the old layer are
  written out as integrals; no separate definitions are introduced.
-/

open MeasureTheory Measure Set Metric Module Filter Topology Bornology TopologicalSpace
  Distributions ENNReal
open scoped NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace PDEResLib

/-! ### Continuity of integral pairings -/

section Pairing

variable {X : Type*} {m : MeasurableSpace X} {ν : Measure X} {p q : ℝ≥0∞} [HolderConjugate p q]
  {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Hölder's inequality, integrability**: `x ↦ K x (f x)` is integrable for `f ∈ Lᵖ` and
`K ∈ L^q`, `p`, `q` Hölder conjugate. -/
theorem integrable_apply_of_memLp {K : X → A →L[ℝ] W} (hK : MemLp K q ν) {f : X → A}
    (hf : MemLp f p ν) : Integrable (fun x => K x (f x)) ν :=
  memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ W).memLp_of_bilin 1 hf hK)

omit [HolderConjugate p q] in
/-- A continuous bilinear map applied to an essentially bounded function and an `Lᵖ` function is
in `Lᵖ`. -/
theorem memLp_bilin_of_bound_left {A' W' : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (L : A →L[ℝ] A' →L[ℝ] W') {a : X → A}
    {f : X → A'} (ha : AEStronglyMeasurable a ν) {M : ℝ} (hM : ∀ᵐ x ∂ν, ‖a x‖ ≤ M)
    (hf : MemLp f p ν) : MemLp (fun x => L (a x) (f x)) p ν :=
  L.memLp_of_bilin p (memLp_top_of_bound ha M hM) hf

omit [HolderConjugate p q] in
/-- A continuous bilinear map applied to an `Lᵖ` function and an essentially bounded function is
in `Lᵖ`. -/
theorem memLp_bilin_of_bound_right {A' W' : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (L : A →L[ℝ] A' →L[ℝ] W') {f : X → A}
    {a : X → A'} (hf : MemLp f p ν) (ha : AEStronglyMeasurable a ν) {M : ℝ}
    (hM : ∀ᵐ x ∂ν, ‖a x‖ ≤ M) : MemLp (fun x => L (f x) (a x)) p ν :=
  L.memLp_of_bilin p hf (memLp_top_of_bound ha M hM)

variable [CompleteSpace W]

/-- **Continuity of the pairing with an `L^q` kernel**: for `K ∈ L^q(X; A →L[ℝ] W)` and `p`, `q`
Hölder conjugate, `f ↦ ∫ K x (f x)` is continuous on `Lᵖ(X; A)`. -/
theorem continuous_integral_apply_of_memLp [Fact (1 ≤ p)] {K : X → A →L[ℝ] W}
    (hK : MemLp K q ν) : Continuous fun f : Lp A p ν => ∫ x, K x (f x) ∂ν := by
  haveI : Fact (1 ≤ q) := ⟨HolderConjugate.one_le q p⟩
  refine (((ContinuousLinearMap.apply ℝ W : A →L[ℝ] (A →L[ℝ] W) →L[ℝ] W).lpPairing ν p q).flip
    (hK.toLp K)).continuous.congr fun f => ?_
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hK.coeFn_toLp.mono fun x hx => by simp [hx])

end Pairing

/-! ### The weak differential as a continuous linear map into `Lᵖ` -/

section FDerivLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (E F) in
/-- The identification of `FrobeniusMultilinear E F 1` with `E →L[ℝ] F`. -/
private def frobeniusOneToCLM : FrobeniusMultilinear E F 1 →L[ℝ] E →L[ℝ] F :=
  (continuousMultilinearCurryFin1 ℝ E F : (E [×1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F).comp
    (FrobeniusMultilinear.continuousLinearEquiv E F 1 :
      FrobeniusMultilinear E F 1 →L[ℝ] E [×1]→L[ℝ] F)

variable (μ Ω p F) in
/-- The weak differential `u ↦ Du` of `W^{k,p}(Ω; F)`, `k ≥ 1`, as a continuous linear map into
`Lᵖ(Ω; E →L[ℝ] F)` (pointwise operator norm). -/
def WkpSpace.fderivLpCLM (hk : 1 ≤ k) :
    WkpSpace μ Ω p k F →L[ℝ] Lp (E →L[ℝ] F) p (μ.restrict Ω) :=
  (ContinuousLinearMap.compLpL p (μ.restrict Ω) (frobeniusOneToCLM E F)).comp
    (WkpSpace.derivLpCLM ℝ μ Ω p k F 1 hk)

/-- `WkpSpace.fderivLpCLM` is the weak differential. -/
theorem WkpSpace.coeFn_fderivLpCLM (hk : 1 ≤ k) (u : WkpSpace μ Ω p k F) :
    (WkpSpace.fderivLpCLM μ Ω p F hk u : E → E →L[ℝ] F) =ᵐ[μ.restrict Ω]
      weakFDeriv μ Ω (u : E → F) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ.restrict Ω)
    (frobeniusOneToCLM E F) (WkpSpace.derivLpCLM ℝ μ Ω p k F 1 hk u),
    WkpSpace.coeFn_derivLp 1 hk u] with x h1 h2
  rw [WkpSpace.fderivLpCLM, ContinuousLinearMap.comp_apply, h1, WkpSpace.derivLpCLM_apply, h2]
  rfl

end FDerivLp

/-! ### Integration by parts with traces -/

section IBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F G W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W]

/-- On a bounded set, a function continuous on an open set containing `closure Ω` is in every
`Lᵖ(Ω)`. -/
private theorem memLp_of_continuousOn {H : Type*} [NormedAddCommGroup H] {q : ℝ≥0∞}
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hΩO : closure (Ω : Set E) ⊆ O) {k : E → H}
    (hk : ContinuousOn k O) : MemLp k q (volume.restrict (Ω : Set E)) :=
  (memLp_restrict_of_continuousOn hb.isCompact_closure (hk.mono hΩO)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

/-- On a bounded `C¹` domain, `⟪V, ν⟫ • k` is in every `Lᵖ(σ)` for `V`, `k` continuous on an open
set containing `closure Ω`. -/
private theorem memLp_inner_outwardNormal_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {q : ℝ≥0∞} (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hΩO : closure (Ω : Set E) ⊆ O) {V : E → E}
    {k : E → H} (hV : ContinuousOn V O) (hk : ContinuousOn k O) :
    MemLp (fun x => ⟪V x, outwardNormal (Ω : Set E) x⟫ • k x)
      q (boundaryMeasure (Ω : Set E)) := by
  haveI := (hΩ.hasLipschitzBoundary le_rfl).isFiniteMeasure_boundaryMeasure hb
  have hfr : frontier (Ω : Set E) ⊆ O := frontier_subset_closure.trans hΩO
  have hc : IsCompact (frontier (Ω : Set E)) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (f := fun x => ‖V x‖ * ‖k x‖)
    ((hV.mono hfr).norm.mul (hk.mono hfr).norm)
  refine MemLp.of_bound ?_ M (ae_mem_frontier_boundaryMeasure.mono fun x hx => ?_)
  · exact ((hV.mono hfr).aestronglyMeasurable isClosed_frontier.measurableSet).inner
      ((hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable) |>.smul
      ((hk.mono hfr).aestronglyMeasurable isClosed_frontier.measurableSet)
  · rw [norm_smul]
    refine le_trans ?_ ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM x hx)))
    gcongr
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_outwardNormal_le_one x))

/-- A trivial reformulation: `Dense` gives membership in the closure. -/
private theorem dense_testFunction (hΩ : HasCkBoundary 1 (Ω : Set E)) (hp : p ≠ ⊤)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] :
    Dense {u : WkpSpace volume Ω p 1 H | ∃ φ : 𝓓((⊤ : Opens E), H),
      (u : E → H) =ᵐ[volume.restrict Ω] φ} :=
  WkpSpace.dense_setOf_testFunction_of_segmentCondition hp
    (hΩ.hasLipschitzBoundary le_rfl).hasSegmentCondition

/-- **Integration by parts with traces**, one Sobolev function: on a bounded open set `Ω` with
`C¹` boundary, for `u ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, a continuous bilinear map `B`, and `g`,
`V` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω B (Du(x) (V x)) (g x) dx = ∫_{∂Ω} ⟪V, ν⟫ • B (trace u) g dσ
  - ∫_Ω (B (u x) (Dg(x) (V x)) + div V(x) • B (u x) (g x)) dx`, `div V = tr (DV)`. -/
theorem HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤)
    (B : F →L[ℝ] G →L[ℝ] W) {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O)
    {g : E → G} {V : E → E} (hg : ContDiffOn ℝ 1 g O) (hV : ContDiffOn ℝ 1 V O)
    (u : WkpSpace volume Ω p 1 F) :
    ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (g x) =
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • B (trace volume Ω p F u x) (g x)
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, (B (u x) (fderiv ℝ g x (V x)) +
          LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (g x)) := by
  have hL := hΩ.hasLipschitzBoundary le_rfl
  have htr : Continuous fun A : E →L[ℝ] E => LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hgc := hg.continuousOn
  have hDg := hg.continuousOn_fderiv_of_isOpen hO le_rfl
  have hDV := hV.continuousOn_fderiv_of_isOpen hO le_rfl
  -- the kernels
  set K₁ : E → (E →L[ℝ] F) →L[ℝ] W :=
    fun x => (B.flip (g x)).comp (ContinuousLinearMap.apply ℝ F (V x))
  set K₂ : E → F →L[ℝ] W := fun x => B.flip (fderiv ℝ g x (V x)) +
    LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B.flip (g x)
  have hK₁ : MemLp K₁ p.conjExponent (volume.restrict (Ω : Set E)) :=
    memLp_of_continuousOn (k := K₁) hb hΩO ((B.flip.continuous.comp_continuousOn hgc).clm_comp
      ((ContinuousLinearMap.apply ℝ F).continuous.comp_continuousOn hV.continuousOn))
  have hK₂ : MemLp K₂ p.conjExponent (volume.restrict (Ω : Set E)) :=
    memLp_of_continuousOn (k := K₂) hb hΩO ((B.flip.continuous.comp_continuousOn
      (hDg.clm_apply hV.continuousOn)).add ((htr.comp_continuousOn hDV).smul
        (B.flip.continuous.comp_continuousOn hgc)))
  have hK₃ := memLp_inner_outwardNormal_smul (q := p.conjExponent) hΩ hb hΩO hV.continuousOn
    (B.flip.continuous.comp_continuousOn hgc)
  -- continuity of the three terms
  have hc₁ : Continuous fun u : WkpSpace volume Ω p 1 F =>
      ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (g x) := by
    refine ((continuous_integral_apply_of_memLp hK₁).comp
      (WkpSpace.fderivLpCLM volume Ω p F le_rfl).continuous).congr fun u => ?_
    refine integral_congr_ae ((WkpSpace.coeFn_fderivLpCLM le_rfl u).mono fun x hx => ?_)
    simp [K₁, hx]
  have hc₂ : Continuous fun u : WkpSpace volume Ω p 1 F =>
      ∫ x in Ω, (B (u x) (fderiv ℝ g x (V x)) +
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (g x)) := by
    refine ((continuous_integral_apply_of_memLp hK₂).comp
      (WkpSpace.toLpCLM ℝ volume Ω p 1 F).continuous).congr fun u => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [K₂]
  have hc₃ : Continuous fun u : WkpSpace volume Ω p 1 F =>
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • B (trace volume Ω p F u x) (g x)
        ∂boundaryMeasure (Ω : Set E) := by
    refine ((continuous_integral_apply_of_memLp hK₃).comp
      (trace volume Ω p F).continuous).congr fun u => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  -- the identity on the dense set of restrictions of test functions
  refine (isClosed_eq hc₁ (hc₃.sub hc₂)).closure_subset_iff.2 ?_ (dense_testFunction hΩ hp u)
  rintro u ⟨φ, hφ⟩
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hD : weakFDeriv volume Ω (u : E → F) =ᵐ[volume.restrict Ω] fderiv ℝ φ :=
    (weakFDeriv_congr_ae hφ).trans (weakFDeriv_ae_eq_fderiv hφ1.contDiffOn)
  have hT := trace_ae_eq_of_ae_eq_testFunction hL hb hp hφ
  have key := hΩ.setIntegral_bilinear_fderiv_field_eq hb hO hΩO B hφ1.contDiffOn hg hV
  have e₁ : ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (g x) =
      ∫ x in Ω, B (fderiv ℝ φ x (V x)) (g x) :=
    integral_congr_ae (hD.mono fun x hx => by simp only [hx])
  have e₂ : ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • B (trace volume Ω p F u x) (g x)
      ∂boundaryMeasure (Ω : Set E) =
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • B (φ x) (g x) ∂boundaryMeasure (Ω : Set E) :=
    integral_congr_ae (hT.mono fun x hx => by simp only [hx])
  have e₃ : ∫ x in Ω, (B (u x) (fderiv ℝ g x (V x)) +
      LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (g x)) =
      ∫ x in Ω, (B (φ x) (fderiv ℝ g x (V x)) +
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (φ x) (g x)) :=
    integral_congr_ae (hφ.mono fun x hx => by simp only [hx])
  simp only [mem_setOf_eq, Pi.sub_apply]
  rw [e₁, e₂, e₃]
  exact key

/-- A function continuous on an open set containing `closure Ω` (`Ω` bounded) is essentially
bounded and strongly measurable on `Ω`. -/
private theorem exists_bound_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hΩO : closure (Ω : Set E) ⊆ O) {k : E → H}
    (hk : ContinuousOn k O) : AEStronglyMeasurable k (volume.restrict (Ω : Set E)) ∧
      ∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖k x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hk.mono hΩO)
  exact ⟨(hk.mono (subset_closure.trans hΩO)).aestronglyMeasurable Ω.isOpen.measurableSet, M,
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => hM x (subset_closure hx)⟩

/-- **Integration by parts with traces**, two Sobolev functions (Green's formula with traces): on
a bounded open set `Ω` with `C¹` boundary, for `u ∈ W^{1,p}(Ω; F)`, `v ∈ W^{1,q}(Ω; G)` with `p`,
`q` Hölder conjugate and finite (so `1 < p < ∞`), a continuous bilinear map `B`, and a vector
field `V` of class `C¹` on an open set containing `closure Ω`,
`∫_Ω B (Du(x) (V x)) (v x) dx = ∫_{∂Ω} ⟪V, ν⟫ • B (trace u) (trace v) dσ
  - ∫_Ω (B (u x) (Dv(x) (V x)) + div V(x) • B (u x) (v x)) dx`, `div V = tr (DV)`. -/
theorem HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq_trace [CompleteSpace G]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (B : F →L[ℝ] G →L[ℝ] W) {O : Set E}
    (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O)
    (u : WkpSpace volume Ω p 1 F) (v : WkpSpace volume Ω q 1 G) :
    ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (v x) =
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ •
          B (trace volume Ω p F u x) (trace volume Ω q G v x) ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, (B (u x) (weakFDeriv volume Ω v x (V x)) +
          LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (v x)) := by
  have hL := hΩ.hasLipschitzBoundary le_rfl
  haveI := hL.isFiniteMeasure_boundaryMeasure hb
  have htr : Continuous fun A : E →L[ℝ] E => LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
    (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  obtain ⟨hVm, MV, hMV⟩ := exists_bound_of_continuousOn hb hΩO hV.continuousOn
  obtain ⟨hdm, Md, hMd⟩ := exists_bound_of_continuousOn hb hΩO
    (htr.comp_continuousOn (hV.continuousOn_fderiv_of_isOpen hO le_rfl))
  have hfr : frontier (Ω : Set E) ⊆ O := frontier_subset_closure.trans hΩO
  obtain ⟨Mb, hMb⟩ := (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_bound_of_continuousOn (hV.continuousOn.mono hfr)
  have hnm : AEStronglyMeasurable (fun x => ⟪V x, outwardNormal (Ω : Set E) x⟫)
      (boundaryMeasure (Ω : Set E)) :=
    ((hV.continuousOn.mono hfr).aestronglyMeasurable isClosed_frontier.measurableSet).inner
      (hΩ.measurable_outwardNormal le_rfl).aestronglyMeasurable
  have hnb : ∀ᵐ x ∂boundaryMeasure (Ω : Set E), ‖⟪V x, outwardNormal (Ω : Set E) x⟫‖ ≤ Mb :=
    ae_mem_frontier_boundaryMeasure.mono fun x hx => (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_outwardNormal_le_one x)).trans (hMb x hx))
  -- the kernels, for fixed `u`
  have hS : ∀ (t : ℝ) (a : F), ((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.id ℝ ℝ) B : ℝ →L[ℝ] F →L[ℝ] G →L[ℝ] W) t a = t • B a :=
    fun t a => rfl
  have hL₁ : MemLp (fun x => ContinuousLinearMap.compL ℝ E F (G →L[ℝ] W) B
      (weakFDeriv volume Ω u x) (V x)) p (volume.restrict (Ω : Set E)) :=
    memLp_bilin_of_bound_right (ContinuousLinearMap.compL ℝ E F (G →L[ℝ] W) B)
      (u.memWkp.memLp_weakFDeriv le_rfl) hVm hMV
  have hL₂ : MemLp (fun x => B (u x)) p (volume.restrict (Ω : Set E)) :=
    B.comp_memLp' u.memWkp.memLp
  -- `v ↦ Dv(V)` as a continuous linear map into `L^q`
  have hVt : MemLp V ⊤ (volume.restrict (Ω : Set E)) := memLp_top_of_bound hVm MV hMV
  set D : WkpSpace volume Ω q 1 G →L[ℝ] Lp G q (volume.restrict (Ω : Set E)) :=
    (((ContinuousLinearMap.apply ℝ G : E →L[ℝ] (E →L[ℝ] G) →L[ℝ] G).flip.holderL
      (volume.restrict (Ω : Set E)) q ⊤ q).flip (hVt.toLp V)).comp
      (WkpSpace.fderivLpCLM volume Ω q G le_rfl) with hD_def
  have hD : ∀ v, (D v : E → G) =ᵐ[volume.restrict (Ω : Set E)]
      fun x => weakFDeriv volume Ω v x (V x) := fun v => by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := q)
      (ContinuousLinearMap.apply ℝ G : E →L[ℝ] (E →L[ℝ] G) →L[ℝ] G).flip
      (WkpSpace.fderivLpCLM volume Ω q G le_rfl v) (hVt.toLp V),
      WkpSpace.coeFn_fderivLpCLM le_rfl v, hVt.coeFn_toLp] with x h1 h2 h3
    simp only [hD_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.holderL_apply_apply]
    rw [h1, h2, h3]
    rfl
  have hL₃ : MemLp (fun x => ((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.id ℝ ℝ) B : ℝ →L[ℝ] F →L[ℝ] G →L[ℝ] W)
      (LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) (u x)) p (volume.restrict (Ω : Set E)) :=
    memLp_bilin_of_bound_left _ hdm hMd u.memWkp.memLp
  have hL₄ : MemLp (fun x => ((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.id ℝ ℝ) B : ℝ →L[ℝ] F →L[ℝ] G →L[ℝ] W)
      ⟪V x, outwardNormal (Ω : Set E) x⟫ (trace volume Ω p F u x)) p
      (boundaryMeasure (Ω : Set E)) :=
    memLp_bilin_of_bound_left _ hnm hnb (Lp.memLp _)
  -- continuity of the terms in `v`
  have hc₁ : Continuous fun v : WkpSpace volume Ω q 1 G =>
      ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (v x) :=
    ((continuous_integral_apply_of_memLp hL₁).comp
      (WkpSpace.toLpCLM ℝ volume Ω q 1 G).continuous).congr fun v => by simp
  have hc₂ : Continuous fun v : WkpSpace volume Ω q 1 G =>
      ∫ x in Ω, (B (u x) (weakFDeriv volume Ω v x (V x)) +
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (v x)) := by
    refine (((continuous_integral_apply_of_memLp hL₂).comp D.continuous).add
      ((continuous_integral_apply_of_memLp hL₃).comp
        (WkpSpace.toLpCLM ℝ volume Ω q 1 G).continuous)).congr fun v => ?_
    rw [Pi.add_apply, Function.comp_apply, Function.comp_apply, ← integral_add
      (integrable_apply_of_memLp hL₂ (Lp.memLp _)) (integrable_apply_of_memLp hL₃ (Lp.memLp _))]
    refine integral_congr_ae ((hD v).mono fun x hx => ?_)
    simp [hS, hx]
  have hc₃ : Continuous fun v : WkpSpace volume Ω q 1 G =>
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ •
        B (trace volume Ω p F u x) (trace volume Ω q G v x) ∂boundaryMeasure (Ω : Set E) :=
    ((continuous_integral_apply_of_memLp hL₄).comp
      (trace volume Ω q G).continuous).congr fun v => by simp [hS]
  -- the identity on restrictions of test functions
  refine (isClosed_eq hc₁ (hc₃.sub hc₂)).closure_subset_iff.2 ?_ (dense_testFunction hΩ hq v)
  rintro v ⟨ψ, hψ⟩
  have hψ1 : ContDiff ℝ 1 ψ := ψ.contDiff.of_le (by exact_mod_cast le_top)
  have hD : weakFDeriv volume Ω (v : E → G) =ᵐ[volume.restrict Ω] fderiv ℝ ψ :=
    (weakFDeriv_congr_ae hψ).trans (weakFDeriv_ae_eq_fderiv hψ1.contDiffOn)
  have hT := trace_ae_eq_of_ae_eq_testFunction hL hb hq hψ
  have key := hΩ.setIntegral_bilinear_weakFDeriv_field_eq hb hp B hO hΩO hψ1.contDiffOn hV u
  have e₁ : ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (v x) =
      ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (ψ x) :=
    integral_congr_ae (hψ.mono fun x hx => by simp only [hx])
  have e₂ : ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ •
      B (trace volume Ω p F u x) (trace volume Ω q G v x) ∂boundaryMeasure (Ω : Set E) =
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • B (trace volume Ω p F u x) (ψ x)
        ∂boundaryMeasure (Ω : Set E) :=
    integral_congr_ae (hT.mono fun x hx => by simp only [hx])
  have e₃ : ∫ x in Ω, (B (u x) (weakFDeriv volume Ω v x (V x)) +
      LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (v x)) =
      ∫ x in Ω, (B (u x) (fderiv ℝ ψ x (V x)) +
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (ψ x)) :=
    integral_congr_ae ((hψ.and hD).mono fun x hx => by simp only [hx.1, hx.2])
  simp only [mem_setOf_eq, Pi.sub_apply]
  rw [e₁, e₂, e₃]
  exact key

/-! ### Special cases -/

/-- **Integration by parts with traces along a vector field**: on a bounded open set with `C¹`
boundary, for `u ∈ W^{1,p}(Ω; F)`, `1 ≤ p < ∞`, and a vector field `V` of class `C¹` on an open
set containing `closure Ω`, `∫_Ω Du(x) (V x) dx = ∫_{∂Ω} ⟪V, ν⟫ • trace u dσ - ∫_Ω div V • u dx`. -/
theorem HasCkBoundary.setIntegral_weakFDeriv_field_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) {O : Set E} (hO : IsOpen O)
    (hΩO : closure (Ω : Set E) ⊆ O) {V : E → E} (hV : ContDiffOn ℝ 1 V O)
    (u : WkpSpace volume Ω p 1 F) :
    ∫ x in Ω, weakFDeriv volume Ω u x (V x) =
      ∫ x, ⟪V x, outwardNormal (Ω : Set E) x⟫ • trace volume Ω p F u x
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • u x := by
  have h := hΩ.setIntegral_bilinear_weakFDeriv_field_eq hb hp
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip hO hΩO
    (contDiffOn_const (c := (1 : ℝ))) hV u
  simpa using h

/-- **Integration by parts with traces**, constant direction: for `u ∈ W^{1,p}(Ω; F)`,
`1 ≤ p < ∞`, `g` of class `C¹` on an open set containing `closure Ω` and `w : E`,
`∫_Ω B (Du(x) w) (g x) dx = ∫_{∂Ω} ⟪w, ν⟫ • B (trace u) g dσ - ∫_Ω B (u x) (Dg(x) w) dx`. -/
theorem HasCkBoundary.setIntegral_bilinear_weakFDeriv_eq (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) (hp : p ≠ ⊤) (B : F →L[ℝ] G →L[ℝ] W) {O : Set E}
    (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O) {g : E → G} (hg : ContDiffOn ℝ 1 g O)
    (w : E) (u : WkpSpace volume Ω p 1 F) :
    ∫ x in Ω, B (weakFDeriv volume Ω u x w) (g x) =
      ∫ x, ⟪w, outwardNormal (Ω : Set E) x⟫ • B (trace volume Ω p F u x) (g x)
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, B (u x) (fderiv ℝ g x w) := by
  have h := hΩ.setIntegral_bilinear_weakFDeriv_field_eq hb hp B hO hΩO hg
    (contDiffOn_const (c := w)) u
  simpa using h

/-- **Integration by parts with traces**, two Sobolev functions, constant direction: for
`u ∈ W^{1,p}(Ω; F)`, `v ∈ W^{1,q}(Ω; G)`, `p`, `q` Hölder conjugate and finite, and `w : E`,
`∫_Ω B (Du(x) w) (v x) dx = ∫_{∂Ω} ⟪w, ν⟫ • B (trace u) (trace v) dσ - ∫_Ω B (u x) (Dv(x) w) dx`.
-/
theorem HasCkBoundary.setIntegral_bilinear_weakFDeriv_eq_trace [CompleteSpace G]
    (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) (B : F →L[ℝ] G →L[ℝ] W) (w : E)
    (u : WkpSpace volume Ω p 1 F) (v : WkpSpace volume Ω q 1 G) :
    ∫ x in Ω, B (weakFDeriv volume Ω u x w) (v x) =
      ∫ x, ⟪w, outwardNormal (Ω : Set E) x⟫ •
          B (trace volume Ω p F u x) (trace volume Ω q G v x) ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, B (u x) (weakFDeriv volume Ω v x w) := by
  have h := hΩ.setIntegral_bilinear_weakFDeriv_field_eq_trace hb hp hq B isOpen_univ
    (subset_univ _) (contDiffOn_const (c := w)) u v
  simpa using h

/-- **Integration by parts with traces**, real-valued functions: for `u ∈ W^{1,p}(Ω)`,
`v ∈ W^{1,q}(Ω)`, `p`, `q` Hölder conjugate and finite, and `w : E`,
`∫_Ω (∂_w u) v dx = ∫_{∂Ω} ⟪w, ν⟫ (trace u) (trace v) dσ - ∫_Ω u (∂_w v) dx`. -/
theorem HasCkBoundary.setIntegral_weakFDeriv_mul_eq_trace (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {q : ℝ≥0∞} [Fact (1 ≤ q)] [HolderConjugate p q] (hp : p ≠ ⊤)
    (hq : q ≠ ⊤) (w : E) (u : WkpSpace volume Ω p 1 ℝ) (v : WkpSpace volume Ω q 1 ℝ) :
    ∫ x in Ω, weakFDeriv volume Ω u x w * v x =
      ∫ x, ⟪w, outwardNormal (Ω : Set E) x⟫ * (trace volume Ω p ℝ u x * trace volume Ω q ℝ v x)
          ∂boundaryMeasure (Ω : Set E) -
        ∫ x in Ω, u x * weakFDeriv volume Ω v x w := by
  simpa using hΩ.setIntegral_bilinear_weakFDeriv_eq_trace hb hp hq
    (ContinuousLinearMap.mul ℝ ℝ) w u v

/-- **Zero trace**: if `trace u = 0`, the boundary term vanishes:
`∫_Ω B (Du(x) (V x)) (v x) dx = -∫_Ω (B (u x) (Dv(x) (V x)) + div V(x) • B (u x) (v x)) dx`. -/
theorem HasCkBoundary.setIntegral_bilinear_weakFDeriv_field_eq_of_trace_eq_zero
    [CompleteSpace G] (hΩ : HasCkBoundary 1 (Ω : Set E)) (hb : IsBounded (Ω : Set E))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (B : F →L[ℝ] G →L[ℝ] W) {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O)
    {V : E → E} (hV : ContDiffOn ℝ 1 V O) {u : WkpSpace volume Ω p 1 F}
    (hu : trace volume Ω p F u = 0) (v : WkpSpace volume Ω q 1 G) :
    ∫ x in Ω, B (weakFDeriv volume Ω u x (V x)) (v x) =
      -∫ x in Ω, (B (u x) (weakFDeriv volume Ω v x (V x)) +
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) • B (u x) (v x)) := by
  rw [hΩ.setIntegral_bilinear_weakFDeriv_field_eq_trace hb hp hq B hO hΩO hV u v, sub_eq_neg_add,
    add_eq_left, hu]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero F p (boundaryMeasure (Ω : Set E))] with x hx
  rw [hx]
  simp

/-- **The boundary pairing as a volume integral**: on a bounded open set with `C¹` boundary, for a
vector field `α` of class `C¹` on an open set containing `closure Ω` with `⟪α, ν⟫ = 1` on `∂Ω`,
and `u, v ∈ W^{1,2}(Ω; F)` (`F` a Hilbert space),
`⟪trace u, trace v⟫_{L²(σ)} = ∫_Ω ⟪Du(α), v⟫ + ∫_Ω (⟪u, Dv(α)⟫ + div α ⟪u, v⟫)`. -/
theorem HasCkBoundary.inner_trace_trace_eq_setIntegral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hΩ : HasCkBoundary 1 (Ω : Set E))
    (hb : IsBounded (Ω : Set E)) {O : Set E} (hO : IsOpen O) (hΩO : closure (Ω : Set E) ⊆ O)
    {α : E → E} (hα : ContDiffOn ℝ 1 α O)
    (hαν : ∀ x ∈ frontier (Ω : Set E), ⟪α x, outwardNormal (Ω : Set E) x⟫ = 1)
    (u v : WkpSpace volume Ω 2 1 H) :
    ⟪trace volume Ω 2 H u, trace volume Ω 2 H v⟫ =
      (∫ x in Ω, ⟪weakFDeriv volume Ω u x (α x), v x⟫) +
        ∫ x in Ω, (⟪u x, weakFDeriv volume Ω v x (α x)⟫ +
          LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * ⟪u x, v x⟫) := by
  have h := hΩ.setIntegral_bilinear_weakFDeriv_field_eq_trace hb ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) hO hΩO hα u v
  have h' : ∫ x in Ω, ⟪weakFDeriv volume Ω u x (α x), v x⟫ =
      ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ *
        ⟪trace volume Ω 2 H u x, trace volume Ω 2 H v x⟫ ∂boundaryMeasure (Ω : Set E) -
      ∫ x in Ω, (⟪u x, weakFDeriv volume Ω v x (α x)⟫ +
        LinearMap.trace ℝ E (fderiv ℝ α x : E →ₗ[ℝ] E) * ⟪u x, v x⟫) := h
  have hbd : ∫ x, ⟪α x, outwardNormal (Ω : Set E) x⟫ *
      ⟪trace volume Ω 2 H u x, trace volume Ω 2 H v x⟫ ∂boundaryMeasure (Ω : Set E) =
      ⟪trace volume Ω 2 H u, trace volume Ω 2 H v⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_mem_frontier_boundaryMeasure.mono fun x hx => ?_)
    simp [hαν x hx]
  rw [h', hbd, sub_add_cancel]

end IBP

end PDEResLib

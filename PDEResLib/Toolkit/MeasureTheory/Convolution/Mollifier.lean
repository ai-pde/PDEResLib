import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Mollifiers and mollification of locally integrable functions

Mollification (convolution with a smooth bump function of integral `1`) of locally integrable and
of `Lᵖ` functions on an open set `Ω` of a finite-dimensional real normed space `E`, with an
additive Haar measure `μ`. Values lie in a real normed space; no basis of `E` is used. Mollifiers
are Mathlib's normed bump functions `φ.normed μ` for `φ : ContDiffBump (0 : E)`, of radius
`ε = φ.rOut`, and the mollification of `f` is Mathlib's convolution `φ.normed μ ⋆[lsmul ℝ ℝ, μ] f`,
`x ↦ ∫ φ.normed μ t • f (x - t) dμ(t)`.

No weak derivatives are involved. The commutation of mollification with weak derivatives and the
mollification of Sobolev functions are in
`FunctionSpaces/Sobolev/Calculus/Mollification/Basic.lean`.

## Main definitions

* `PDEResLib.shrinkOpens Ω ε`: the open set `Ω_ε = {x | closedBall x ε ⊆ Ω}` on which
  mollifications of radius `ε` of functions on `Ω` are defined (for `Ω ≠ E` the points at distance
  `> ε` from `Ωᶜ`, `PDEResLib.mem_shrinkOpens_iff_lt_infDist`; `Ω_ε = E` for `Ω = ⊤`). It is
  convex if `Ω` is (`PDEResLib.convex_shrinkOpens`).
* `PDEResLib.bumpOfRadius E ε`: the standard bump function of radius `ε > 0` (inner radius
  `ε / 2`); `(bumpOfRadius E ε).normed μ` is the mollifier of radius `ε`, and the standard
  mollifier sequence is `bumpOfRadius E (1 / (n + 1))`.

## Main results

* Locality: the convolution at `x` with a kernel supported in `closedBall 0 r` only depends on
  the function on `closedBall x r` (`PDEResLib.convolution_eq_of_eqOn`); near a point of `Ω_r` a
  function locally integrable on `Ω` may be replaced by an integrable one
  (`PDEResLib.exists_integrable_eventually_eqOn_closedBall`).
* Smoothness and derivatives for `f ∈ L¹_loc(Ω)`: `PDEResLib.contDiffOn_normed_convolution`
  (`φ.normed μ ⋆ f` is `C^∞` on `Ω_ε`), `PDEResLib.fderiv_normed_convolution_apply`
  (`∂_v (ρ ⋆ f) = (∂_v ρ) ⋆ f`) and `PDEResLib.iteratedFDeriv_normed_convolution`
  (`D^j (ρ ⋆ f) = D^j ρ ⋆ f`), from the versions for general kernels
  (`PDEResLib.contDiffOn_convolution_left_of_locallyIntegrableOn`,
  `PDEResLib.hasFDerivAt_convolution_left_of_locallyIntegrableOn`,
  `PDEResLib.iteratedFDeriv_convolution_lsmul`); on the whole space,
  `PDEResLib.fderiv_convolution_lsmul_apply_of_hasCompactSupport` (`∂_v (k ⋆ f) = (∂_v k) ⋆ f`
  for `f ∈ L¹_loc(E)` and a compactly supported `C¹` kernel `k`).
* `PDEResLib.lintegral_mul_rpow_le`: Jensen's inequality `(∫ w h)^q ≤ ∫ w h^q` for a probability
  weight `w` and `q ≥ 1`.
* `Lᵖ` theory: `PDEResLib.eLpNorm_normed_convolution_le` (Young's inequality
  `‖ρ ⋆ f‖_p ≤ ‖f‖_p`, `1 ≤ p ≤ ∞`); for `1 ≤ p < ∞`,
  `PDEResLib.tendsto_eLpNorm_normed_convolution_sub` (`ρ_ε ⋆ f → f` in
  `Lᵖ(E)` as `ε → 0`) and its local version on compact subsets of `Ω`,
  `PDEResLib.tendsto_eLpNorm_restrict_normed_convolution_sub`; and
  `PDEResLib.memLp_iteratedFDeriv_normed_convolution` (for `f ∈ Lᵖ(E)` every derivative of
  `ρ ⋆ f` is in `Lᵖ(E)`).

## Implementation notes

* Mathlib has the smoothness of `ρ ⋆ f` and the formula for its first derivative only for `f`
  locally integrable on the whole space. For `f ∈ L¹_loc(Ω)` they are transferred to `Ω_ε` by
  locality, replacing `f` near a point of `Ω_ε` by its restriction to a compact ball in `Ω`.
* The `Lᵖ` bound and the convergence in `Lᵖ` are the cases of normed bump kernels (nonnegative,
  of integral `1`, supported in `closedBall 0 ε`) of Young's inequality
  `PDEResLib.eLpNorm_convolution_lsmul_le` and of the approximate identity theorem
  `PDEResLib.tendsto_eLpNorm_convolution_sub_of_support_subset`
  (`Toolkit/MeasureTheory/Convolution/ApproximateIdentity.lean`).
* The reflection invariance of `μ` (`Measure.IsNegInvariant`, an instance-free consequence of
  being an additive Haar measure in finite dimension) is enabled as a local instance.
-/

open MeasureTheory TopologicalSpace Filter Set Metric Function
open scoped ContDiff Topology Convolution ENNReal

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The open sets `Ω_ε` -/

section Shrink

/-- The **inner parallel set** `Ω_ε = {x | closedBall x ε ⊆ Ω}` of an open set `Ω` (for `ε > 0`,
the points at distance greater than `ε` from the complement of `Ω`). The mollification of a
function on `Ω` by a mollifier of radius `ε` is defined and smooth on `Ω_ε`. For `Ω = ⊤` it is the
whole space (`shrinkOpens_top`). -/
def shrinkOpens (Ω : Opens E) (ε : ℝ) : Opens E where
  carrier := {x | closedBall x ε ⊆ Ω}
  is_open' := by
    refine isOpen_iff_mem_nhds.2 fun x (hx : closedBall x ε ⊆ Ω) ↦ ?_
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open Ω.isOpen hx
    filter_upwards [ball_mem_nhds x hδ] with y hy
    refine Subset.trans (fun z hz ↦ ?_) hsub
    rcases (closedBall x ε).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · have h' := closedBall_eq_empty.1 h
      have := dist_nonneg (x := z) (y := y)
      rw [mem_closedBall] at hz
      linarith
    · have hε : 0 ≤ ε := (dist_nonneg).trans hw
      rw [cthickening_closedBall hδ.le hε]
      rw [mem_closedBall] at hz ⊢
      have := dist_triangle z y x
      rw [mem_ball] at hy
      linarith

variable {Ω Ω' : Opens E} {ε ε' : ℝ} {x : E}

/-- `x` belongs to `shrinkOpens Ω ε` if and only if `closedBall x ε` is contained in `Ω`. -/
theorem mem_shrinkOpens : x ∈ shrinkOpens Ω ε ↔ closedBall x ε ⊆ Ω :=
  Iff.rfl

/-- `shrinkOpens (⊤ : Opens E) ε` equals `⊤`. -/
@[simp]
theorem shrinkOpens_top : shrinkOpens (⊤ : Opens E) ε = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ subset_univ _

/-- If `0 ≤ ε`, then `shrinkOpens Ω ε` is bounded above by `Ω`. -/
theorem shrinkOpens_le (hε : 0 ≤ ε) : shrinkOpens Ω ε ≤ Ω :=
  fun _ hx ↦ hx (mem_closedBall_self hε)

/-- If `ε ≤ ε'`, then `shrinkOpens Ω ε'` is bounded above by `shrinkOpens Ω ε`. -/
theorem shrinkOpens_anti (h : ε ≤ ε') : shrinkOpens Ω ε' ≤ shrinkOpens Ω ε :=
  fun _ hx ↦ (closedBall_subset_closedBall h).trans hx

/-- The shrunken open set is monotone in the set. -/
theorem shrinkOpens_mono (h : Ω ≤ Ω') : shrinkOpens Ω ε ≤ shrinkOpens Ω' ε :=
  fun _ hx ↦ hx.trans (SetLike.coe_subset_coe.2 h)

/-- A compact subset of `Ω` lies in `Ω_ε` for some `ε > 0`. -/
theorem _root_.IsCompact.exists_subset_shrinkOpens {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ δ > 0, K ⊆ shrinkOpens Ω δ := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  exact ⟨δ, hδ, fun x hx ↦ (closedBall_subset_cthickening hx δ).trans hsub⟩

/-- A compact subset of `Ω` lies in `Ω_ε` for all sufficiently small `ε`. -/
theorem _root_.IsCompact.eventually_subset_shrinkOpens {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∀ᶠ ε in 𝓝 (0 : ℝ), K ⊆ shrinkOpens Ω ε := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_subset_shrinkOpens hKΩ
  filter_upwards [Iio_mem_nhds hδ] with ε hε
  exact hsub.trans (shrinkOpens_anti (le_of_lt hε))

/-- Every point of `Ω` lies in `Ω_ε` for all sufficiently small `ε`. -/
theorem eventually_mem_shrinkOpens (hx : x ∈ Ω) : ∀ᶠ ε in 𝓝 (0 : ℝ), x ∈ shrinkOpens Ω ε := by
  simpa using (isCompact_singleton (x := x)).eventually_subset_shrinkOpens
    (singleton_subset_iff.2 hx)

/-- Around a point of `Ω_ε` (`ε ≥ 0`), `Ω` contains a strictly larger closed ball. -/
theorem exists_closedBall_add_subset_of_mem_shrinkOpens (hx : x ∈ shrinkOpens Ω ε)
    (hε : 0 ≤ ε) : ∃ δ > 0, closedBall x (ε + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x ε).exists_cthickening_subset_open Ω.isOpen hx
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hε, add_comm] at hsub⟩

/-- If `Ω ≠ E`, then `Ω_ε` is the set of points at distance greater than `ε` from `Ωᶜ`. -/
theorem mem_shrinkOpens_iff_lt_infDist (hΩ : ((Ω : Set E)ᶜ).Nonempty) :
    x ∈ shrinkOpens Ω ε ↔ ε < infDist x (Ω : Set E)ᶜ := by
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · rcases lt_or_ge ε 0 with hε | hε
    · exact hε.trans_le infDist_nonneg
    obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_add_subset_of_mem_shrinkOpens hx hε
    refine (lt_add_of_pos_right ε hδ).trans_le ((le_infDist hΩ).2 fun y hy ↦ ?_)
    by_contra! h
    exact hy (hsub (mem_closedBall'.2 h.le))
  · by_contra hyΩ
    exact (hx.trans_le ((infDist_le_dist_of_mem hyΩ).trans (mem_closedBall'.1 hy))).false

/-- The sets `Ω_ε = {x | closedBall x ε ⊆ Ω}` of a convex set `Ω` are convex. -/
theorem convex_shrinkOpens (hΩ : Convex ℝ (Ω : Set E)) (ε : ℝ) :
    Convex ℝ (shrinkOpens Ω ε : Set E) := by
  intro x hx y hy a b ha hb hab z hz
  set w := z - (a • x + b • y)
  have hw : ‖w‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hz
  have h1 : x + w ∈ (Ω : Set E) := hx (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have h2 : y + w ∈ (Ω : Set E) := hy (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  convert hΩ h1 h2 ha hb hab using 1
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  simp only [w]
  abel

end Shrink

/-! ### Locality of convolution -/

section Locality

variable [MeasurableSpace E] {K G H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (L : K →L[ℝ] G →L[ℝ] H) {μ : Measure E} {k : E → K} {f g : E → G} {r : ℝ} {x : E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- The convolution integrand at `x` of a kernel supported in `closedBall 0 r` only sees the values
of the function on `closedBall x r`. -/
theorem convolution_integrand_eq_of_eqOn (hk : support k ⊆ closedBall 0 r)
    (hfg : EqOn f g (closedBall x r)) (t : E) : L (k t) (f (x - t)) = L (k t) (g (x - t)) := by
  by_cases ht : k t = 0
  · simp [ht]
  · have : t ∈ closedBall (0 : E) r := hk ht
    rw [hfg (by simpa [mem_closedBall, dist_eq_norm] using this)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The convolution at `x` with a kernel supported in `closedBall 0 r` only depends on the values
of the function on `closedBall x r`. -/
theorem convolution_eq_of_eqOn (hk : support k ⊆ closedBall 0 r)
    (hfg : EqOn f g (closedBall x r)) : (k ⋆[L, μ] f) x = (k ⋆[L, μ] g) x := by
  simp only [convolution_def, convolution_integrand_eq_of_eqOn L hk hfg]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Existence of the convolution at `x` with a kernel supported in `closedBall 0 r` only depends on
the values of the function on `closedBall x r`. -/
theorem convolutionExistsAt_congr_of_eqOn (hk : support k ⊆ closedBall 0 r)
    (hfg : EqOn f g (closedBall x r)) :
    ConvolutionExistsAt k f x L μ ↔ ConvolutionExistsAt k g x L μ := by
  simp only [ConvolutionExistsAt, convolution_integrand_eq_of_eqOn L hk hfg]

variable [BorelSpace E] {Ω : Opens E}

omit [NormedSpace ℝ H] in
/-- A function locally integrable on `Ω` agrees, on the closed `r`-balls around all points near a
point of `Ω_r`, with an integrable function (its restriction to a compact ball in `Ω`). -/
theorem exists_integrable_eventually_eqOn_closedBall {f : E → H}
    (hf : LocallyIntegrableOn f Ω μ) (hx : x ∈ shrinkOpens Ω r) (hr : 0 ≤ r) :
    ∃ g : E → H, Integrable g μ ∧ ∀ᶠ y in 𝓝 x, EqOn f g (closedBall y r) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_add_subset_of_mem_shrinkOpens hx hr
  refine ⟨(closedBall x (r + δ)).indicator f, ?_, ?_⟩
  · exact (hf.integrableOn_compact_subset hsub (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  · filter_upwards [ball_mem_nhds x hδ] with y hy z hz
    refine (indicator_of_mem ?_ f).symm
    refine closedBall_subset_closedBall' ?_ hz
    rw [mem_ball] at hy
    linarith

variable [μ.IsAddHaarMeasure]

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Convolutions with a kernel supported in `closedBall 0 r` agree near `x` if the functions agree
on the closed `r`-balls around all points near `x`. -/
theorem convolution_eventuallyEq_of_eventually_eqOn (hk : support k ⊆ closedBall 0 r)
    (h : ∀ᶠ y in 𝓝 x, EqOn f g (closedBall y r)) : k ⋆[L, μ] f =ᶠ[𝓝 x] k ⋆[L, μ] g := by
  filter_upwards [h] with y hy using convolution_eq_of_eqOn L hk hy

omit [MeasurableSpace E] [NormedSpace ℝ K] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `support k ⊆ closedBall 0 r`, then `k` has compact support. -/
private theorem hasCompactSupport_of_support_subset (hks : support k ⊆ closedBall 0 r) :
    HasCompactSupport k :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun _ ht ↦ notMem_support.1 (ht <| hks ·)

/-- The convolution of a function locally integrable on `Ω` with a continuous kernel supported in
`closedBall 0 r` exists at every point of `Ω_r`. -/
theorem convolutionExistsAt_of_locallyIntegrableOn (hf : LocallyIntegrableOn f Ω μ)
    (hk : Continuous k) (hks : support k ⊆ closedBall 0 r) (hx : x ∈ shrinkOpens Ω r)
    (hr : 0 ≤ r) : ConvolutionExistsAt k f x L μ := by
  obtain ⟨g, hg, h⟩ := exists_integrable_eventually_eqOn_closedBall hf hx hr
  exact (convolutionExistsAt_congr_of_eqOn L hks h.self_of_nhds).2
    ((hasCompactSupport_of_support_subset hks).convolutionExists_left L hk hg.locallyIntegrable x)

/-- **Smoothness of the convolution** of a function locally integrable on `Ω` with a `Cⁿ` kernel
supported in `closedBall 0 r`: it is `Cⁿ` on `Ω_r`. -/
theorem contDiffOn_convolution_left_of_locallyIntegrableOn {n : ℕ∞}
    (hf : LocallyIntegrableOn f Ω μ) (hk : ContDiff ℝ n k) (hks : support k ⊆ closedBall 0 r)
    (hr : 0 ≤ r) : ContDiffOn ℝ n (k ⋆[L, μ] f) (shrinkOpens Ω r) := by
  intro x hx
  obtain ⟨g, hg, h⟩ := exists_integrable_eventually_eqOn_closedBall hf hx hr
  exact (((hasCompactSupport_of_support_subset hks).contDiff_convolution_left L hk
    hg.locallyIntegrable).contDiffAt.congr_of_eventuallyEq
    (convolution_eventuallyEq_of_eventually_eqOn L hks h)).contDiffWithinAt

/-- **Derivative of the convolution** of a function locally integrable on `Ω` with a `C¹` kernel
supported in `closedBall 0 r`, at a point of `Ω_r`: the derivative falls on the kernel. -/
theorem hasFDerivAt_convolution_left_of_locallyIntegrableOn (hf : LocallyIntegrableOn f Ω μ)
    (hk : ContDiff ℝ 1 k) (hks : support k ⊆ closedBall 0 r) (hx : x ∈ shrinkOpens Ω r)
    (hr : 0 ≤ r) :
    HasFDerivAt (k ⋆[L, μ] f) ((fderiv ℝ k ⋆[L.precompL E, μ] f) x) x := by
  obtain ⟨g, hg, h⟩ := exists_integrable_eventually_eqOn_closedBall hf hx hr
  have hks' : support (fderiv ℝ k) ⊆ closedBall 0 r :=
    (support_fderiv_subset ℝ).trans (closure_minimal hks isClosed_closedBall)
  rw [convolution_eq_of_eqOn (L.precompL E) hks' h.self_of_nhds]
  exact ((hasCompactSupport_of_support_subset hks).hasFDerivAt_convolution_left L hk
    hg.locallyIntegrable x).congr_of_eventuallyEq
      (convolution_eventuallyEq_of_eventually_eqOn L hks h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If `support k ⊆ closedBall 0 r`, then the support of `fderiv ℝ k` is contained in `closedBall
0 r`. -/
private theorem support_fderiv_subset_closedBall (hks : support k ⊆ closedBall 0 r) :
    support (fderiv ℝ k) ⊆ closedBall 0 r :=
  (support_fderiv_subset ℝ).trans (closure_minimal hks isClosed_closedBall)

/-- **Derivative of the convolution** along `v`, applied form: at a point of `Ω_r`,
`∂_v (k ⋆ f) = (∂_v k) ⋆ f`. -/
theorem fderiv_convolution_lsmul_apply {f : E → G} (hf : LocallyIntegrableOn f Ω μ)
    {k : E → ℝ} (hk : ContDiff ℝ 1 k) (hks : support k ⊆ closedBall 0 r)
    (hx : x ∈ shrinkOpens Ω r) (hr : 0 ≤ r) (v : E) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x v =
      ((fun t ↦ fderiv ℝ k t v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] E →L[ℝ] G :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).precompL E
  have hi : ConvolutionExistsAt (fderiv ℝ k) f x L μ :=
    convolutionExistsAt_of_locallyIntegrableOn L hf
      (hk.continuous_fderiv one_ne_zero) (support_fderiv_subset_closedBall hks) hx hr
  rw [(hasFDerivAt_convolution_left_of_locallyIntegrableOn _ hf hk hks hx hr).fderiv,
    convolution_def, ContinuousLinearMap.integral_apply hi, convolution_def]
  rfl

/-- **Derivative of the convolution** on the whole space, applied form: for `f ∈ L¹_loc(E)` and a
compactly supported `C¹` kernel `k`, `∂_v (k ⋆ f) = (∂_v k) ⋆ f` (the case `Ω = E` of
`PDEResLib.fderiv_convolution_lsmul_apply`). -/
theorem fderiv_convolution_lsmul_apply_of_hasCompactSupport {f : E → G} {k : E → ℝ}
    (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (hf : LocallyIntegrable f μ) (x v : E) :
    fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x v =
      ((fun t ↦ fderiv ℝ k t v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x := by
  obtain ⟨r, hr⟩ := hkc.isCompact.isBounded.subset_closedBall 0
  exact fderiv_convolution_lsmul_apply (Ω := ⊤) (hf.locallyIntegrableOn _) hk
    ((subset_tsupport k).trans (hr.trans (closedBall_subset_closedBall (le_max_left r 0))))
    (by simp) (le_max_right r 0) v

/-- **Iterated derivatives of the convolution**: at a point of `Ω_r`, the `j`-th derivative of
`k ⋆ f` is the convolution of the `j`-th derivative of the kernel with `f`
(`D^j (k ⋆ f) = D^j k ⋆ f`, the bilinear map being `(A, y) ↦ A.smulRight y`). -/
theorem iteratedFDeriv_convolution_lsmul {f : E → G} (hf : LocallyIntegrableOn f Ω μ)
    {k : E → ℝ} (hk : ContDiff ℝ ∞ k) (hks : support k ⊆ closedBall 0 r) (hr : 0 ≤ r) (j : ℕ) :
    ∀ x ∈ shrinkOpens Ω r, iteratedFDeriv ℝ j (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (iteratedFDeriv ℝ j k ⋆[ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) G, μ] f)
        x := by
  induction j with
  | zero =>
    intro x hx
    ext m
    rw [iteratedFDeriv_zero_apply, convolution_def, convolution_def,
      ContinuousMultilinearMap.integral_apply
      (convolutionExistsAt_of_locallyIntegrableOn
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 0 ↦ E) G) hf
        (hk.continuous_iteratedFDeriv (by simp))
        ((support_iteratedFDeriv_subset 0).trans (closure_minimal hks isClosed_closedBall)) hx
          hr).integrable]
    simp
  | succ j ih =>
    intro x hx
    have hkj : ContDiff ℝ ∞ (iteratedFDeriv ℝ j k) := hk.iteratedFDeriv_right (by
      rw [← WithTop.coe_natCast, ← WithTop.coe_add]; simp)
    have hkjs : support (iteratedFDeriv ℝ j k) ⊆ closedBall 0 r :=
      (support_iteratedFDeriv_subset j).trans (closure_minimal hks isClosed_closedBall)
    have heq : iteratedFDeriv ℝ j (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) =ᶠ[𝓝 x]
        (iteratedFDeriv ℝ j k ⋆[ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) G, μ]
          f) :=
      Filter.eventuallyEq_of_mem ((shrinkOpens Ω r).isOpen.mem_nhds hx) ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq.fderiv_eq,
      (hasFDerivAt_convolution_left_of_locallyIntegrableOn _ hf (hkj.of_le (by simp)) hkjs hx
        hr).fderiv, convolution_def, convolution_def]
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := E →L[ℝ] (E [×j]→L[ℝ] G))
      (F := E [×(j + 1)]→L[ℝ] G) (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) ↦ E) G).symm.toContinuousLinearEquiv _).symm.trans ?_
    congr 1

end Locality

/-! ### Bump functions of a given radius -/

section BumpOfRadius

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The standard bump of outer radius `ε` (inner radius `ε / 2`): the smooth bump function equal to
`1` on `closedBall 0 (ε / 2)` and supported in `ball 0 ε`, whose normalization
`(bumpOfRadius E ε).normed μ` is the mollifier of radius `ε`. For `ε ≤ 0` it is a fixed
placeholder (radii `1/2`, `1`); every result about it assumes `0 < ε`. -/
def bumpOfRadius (ε : ℝ) : ContDiffBump (0 : E) :=
  if hε : 0 < ε then ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  else ⟨1 / 2, 1, by norm_num, by norm_num⟩

variable {ε : ℝ}

/-- If `0 < ε`, then `(bumpOfRadius E ε).rOut` equals `ε`. -/
@[simp]
theorem bumpOfRadius_rOut (hε : 0 < ε) : (bumpOfRadius E ε).rOut = ε := by
  simp [bumpOfRadius, hε]

/-- If `0 < ε`, then `(bumpOfRadius E ε).rIn` equals `ε / 2`. -/
@[simp]
theorem bumpOfRadius_rIn (hε : 0 < ε) : (bumpOfRadius E ε).rIn = ε / 2 := by
  simp [bumpOfRadius, hε]

/-- The bump functions `bumpOfRadius E ε` have ratio `rOut / rIn = 2` (by construction, for every
`ε`). -/
theorem bumpOfRadius_rOut_eq_two_mul_rIn (ε : ℝ) :
    (bumpOfRadius E ε).rOut = 2 * (bumpOfRadius E ε).rIn := by
  unfold bumpOfRadius
  split_ifs <;> dsimp only <;> ring

variable (E) in
/-- The radius of `bumpOfRadius E ε` tends to `0` as `ε → 0⁺`. For the standard mollifier sequence
`bumpOfRadius E (1 / (n + 1))`, compose with `tendsto_one_div_add_atTop_nhds_zero_nat`. -/
theorem tendsto_bumpOfRadius_rOut :
    Tendsto (fun ε ↦ (bumpOfRadius E ε).rOut) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
    (eventually_nhdsWithin_of_forall fun _ hε ↦ (bumpOfRadius_rOut hε).symm)

end BumpOfRadius

/-! ### Mollification by a normed bump function -/

section Mollifier

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Opens E} (φ : ContDiffBump (0 : E)) {x : E}

omit [μ.IsAddHaarMeasure] in
/-- The normed bump function `φ.normed μ` is supported in `closedBall 0 φ.rOut`. -/
theorem support_normed_subset_closedBall [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] :
    support (φ.normed μ) ⊆ closedBall 0 φ.rOut :=
  φ.support_normed_eq.trans_subset ball_subset_closedBall

omit [μ.IsAddHaarMeasure] in
/-- The mollifier of radius `ε > 0` is supported in `closedBall 0 ε`. -/
theorem support_bumpOfRadius_normed_subset [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {ε : ℝ} (hε : 0 < ε) :
    support ((bumpOfRadius E ε).normed μ) ⊆ closedBall 0 ε :=
  (support_normed_subset_closedBall _).trans
    (closedBall_subset_closedBall (bumpOfRadius_rOut hε).le)

omit [μ.IsAddHaarMeasure] in
/-- The topological support of the mollifier of radius `ε > 0` is in `closedBall 0 ε`. -/
theorem tsupport_bumpOfRadius_normed_subset [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {ε : ℝ} (hε : 0 < ε) :
    tsupport ((bumpOfRadius E ε).normed μ) ⊆ closedBall 0 ε :=
  ((bumpOfRadius E ε).tsupport_normed_eq (μ := μ)).trans_subset
    (closedBall_subset_closedBall (bumpOfRadius_rOut hε).le)

/-- **Smoothness of mollifications**: the mollification `φ.normed μ ⋆ f` of a function locally
integrable on `Ω` is smooth on `Ω_ε`, `ε = φ.rOut`. -/
theorem contDiffOn_normed_convolution {f : E → G} (hf : LocallyIntegrableOn f Ω μ) :
    ContDiffOn ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) (shrinkOpens Ω φ.rOut) :=
  contDiffOn_convolution_left_of_locallyIntegrableOn _ hf φ.contDiff_normed
    (support_normed_subset_closedBall φ) φ.rOut_pos.le

/-- The derivative of a mollification along `v` on `Ω_ε` is the convolution with the derivative of
the mollifier along `v`. -/
theorem fderiv_normed_convolution_apply {f : E → G} (hf : LocallyIntegrableOn f Ω μ)
    (hx : x ∈ shrinkOpens Ω φ.rOut) (v : E) :
    fderiv ℝ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x v =
      ((fun t ↦ fderiv ℝ (φ.normed μ) t v) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x :=
  fderiv_convolution_lsmul_apply hf φ.contDiff_normed (support_normed_subset_closedBall φ) hx
    φ.rOut_pos.le v

/-- The iterated derivatives of a mollification on `Ω_ε` are the convolutions with the iterated
derivatives of the mollifier. -/
theorem iteratedFDeriv_normed_convolution {f : E → G} (hf : LocallyIntegrableOn f Ω μ)
    (hx : x ∈ shrinkOpens Ω φ.rOut) (j : ℕ) :
    iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x =
      (iteratedFDeriv ℝ j (φ.normed μ) ⋆[ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin j ↦ E) G, μ] f) x :=
  iteratedFDeriv_convolution_lsmul hf φ.contDiff_normed (support_normed_subset_closedBall φ)
    φ.rOut_pos.le j x hx

end Mollifier

/-! ### Convergence in `Lᵖ` -/

section Lp

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞}

attribute [local instance] Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- **Jensen's inequality** for a probability weight `w`: `(∫ w h)^q ≤ ∫ w h^q` for `q ≥ 1`. -/
theorem lintegral_mul_rpow_le {w h : E → ℝ≥0∞} (hw : Measurable w) (hh : Measurable h)
    (hw1 : ∫⁻ t, w t ∂μ = 1) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ t, w t * h t ∂μ) ^ q ≤ ∫⁻ t, w t * h t ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  have hexp1 : (0 : ℝ) ≤ 1 / q := by positivity
  have hexp2 : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    ((hw.mul (hh.pow_const q)).aemeasurable) hw.aemeasurable hexp1 hexp2 (by ring)
  have hc : (fun t ↦ (w t * h t ^ q) ^ (1 / q) * w t ^ (1 - 1 / q)) = fun t ↦ w t * h t := by
    funext t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hexp1, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
      ENNReal.rpow_one, mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ hexp1 hexp2,
      show 1 / q + (1 - 1 / q) = 1 by ring, ENNReal.rpow_one]
  simp only [Pi.mul_apply] at hH
  rw [hc, hw1, ENNReal.one_rpow, mul_one] at hH
  calc (∫⁻ t, w t * h t ∂μ) ^ q ≤ ((∫⁻ t, w t * h t ^ q ∂μ) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow hH hq0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- **Young's inequality for mollifiers**: mollification does not increase the `Lᵖ` norm,
`‖φ.normed μ ⋆ f‖_p ≤ ‖f‖_p` for `1 ≤ p ≤ ∞` (the case of the probability kernel `φ.normed μ` of
Young's inequality `PDEResLib.eLpNorm_convolution_lsmul_le`). -/
theorem eLpNorm_normed_convolution_le (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p) {f : E → G}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) p μ ≤ eLpNorm f p μ := by
  refine (eLpNorm_convolution_lsmul_le φ.continuous_normed.aestronglyMeasurable hf hp).trans_eq ?_
  rw [lintegral_enorm_eq_ofReal_integral φ.integrable_normed
    (Eventually.of_forall fun t ↦ φ.nonneg_normed t), φ.integral_normed, ENNReal.ofReal_one,
    one_mul]

variable [CompleteSpace G]

/-- **Mollifiers converge in `Lᵖ`**: for `f ∈ Lᵖ(E)`, `1 ≤ p < ∞`, the mollifications
`φ i.normed μ ⋆ f` converge to `f` in `Lᵖ` as the radii `(φ i).rOut` tend to `0` (the case of
normed bump kernels of `PDEResLib.tendsto_eLpNorm_convolution_sub_of_support_subset`). -/
theorem tendsto_eLpNorm_normed_convolution_sub {ι : Type*} {φ : ι → ContDiffBump (0 : E)}
    {l : Filter ι} (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : E → G} (hf : MemLp f p μ) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p μ) l
      (𝓝 0) :=
  tendsto_eLpNorm_convolution_sub_of_support_subset
    (.of_forall fun i ↦ (φ i).integrable_normed)
    (.of_forall fun i ↦ .of_forall fun t ↦ (φ i).nonneg_normed t)
    (.of_forall fun i ↦ (φ i).integral_normed)
    (.of_forall fun i ↦ support_normed_subset_closedBall (φ i)) hφ hp hp' hf

/-- **Local convergence of mollifiers in `Lᵖ`**: for `f ∈ Lᵖ(Ω)`, `1 ≤ p < ∞`, and a compact set
`K ⊆ Ω`, the mollifications `φ i.normed μ ⋆ f` converge to `f` in `Lᵖ(K)` as the radii tend to
`0`. -/
theorem tendsto_eLpNorm_restrict_normed_convolution_sub {Ω : Opens E} {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E → G}
    (hf : MemLp f p (μ.restrict Ω)) :
    Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f - f) p
      (μ.restrict K)) l (𝓝 0) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set L := cthickening δ K
  have hg : MemLp (L.indicator f) p μ :=
    (memLp_indicator_iff_restrict isClosed_cthickening.measurableSet.nullMeasurableSet).2
      (hf.mono_measure (Measure.restrict_mono hsub le_rfl))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' hg) (Eventually.of_forall fun _ ↦ bot_le)
    ?_
  filter_upwards [hφ.eventually (Iio_mem_nhds hδ)] with i hi
  refine le_of_eq_of_le (eLpNorm_congr_ae (ae_restrict_of_forall_mem hK.measurableSet
    fun x hx ↦ ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hxL : x ∈ L := self_subset_cthickening K hx
  have heq : EqOn f (L.indicator f) (closedBall x (φ i).rOut) := fun y hy ↦
    (indicator_of_mem ((closedBall_subset_closedBall (le_of_lt hi)).trans
      (closedBall_subset_cthickening hx δ) hy) f).symm
  simp only [Pi.sub_apply, convolution_eq_of_eqOn _ (support_normed_subset_closedBall (φ i)) heq,
    indicator_of_mem hxL]

end Lp

/-! ### Derivatives of mollifications of `Lᵖ` functions -/

section LpDeriv

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} {f : E → F}

/-- A Young-type bound for a bounded kernel supported in a ball: `‖κ ⋆ g‖_p ≤ C ‖g‖_p`. -/
private theorem eLpNorm_convolution_le_of_bounded {G₁ H₁ K₁ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup K₁]
    [NormedSpace ℝ K₁] (L : G₁ →L[ℝ] H₁ →L[ℝ] K₁) {κ : E → G₁} {r : ℝ}
    (hr : 0 < r) (hκs : support κ ⊆ closedBall 0 r) {B : ℝ} (hB : ∀ t, ‖κ t‖ ≤ B) {g : E → H₁}
    (hp : 1 ≤ p) (hg : MemLp g p μ)
    (hm : AEStronglyMeasurable (κ ⋆[L, μ] g) μ) :
    ∃ C : ℝ, eLpNorm (κ ⋆[L, μ] g) p μ ≤ ENNReal.ofReal C * eLpNorm g p μ := by
  let ψ : ContDiffBump (0 : E) := ⟨r, 2 * r, hr, by linarith⟩
  have hc : 0 < ∫ x, ψ x ∂μ := ψ.integral_pos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hκψ : ∀ t, ‖κ t‖ ≤ B * (∫ x, ψ x ∂μ) * ψ.normed μ t := fun t ↦ by
    by_cases ht : t ∈ closedBall (0 : E) r
    · rw [ψ.normed_def, ψ.one_of_mem_closedBall ht, mul_one_div, mul_div_assoc, div_self hc.ne',
        mul_one]
      exact hB t
    · rw [notMem_support.1 fun h ↦ ht (hκs h), norm_zero]
      exact mul_nonneg (mul_nonneg hB0 hc.le) (ψ.nonneg_normed t)
  have hgl : LocallyIntegrable (fun x ↦ ‖g x‖) μ := hg.norm.locallyIntegrable hp
  have hex := (ψ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (ψ.continuous_normed (μ := μ)) hgl
  set c := ‖L‖ * (B * ∫ x, ψ x ∂μ)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, ?_⟩
  calc eLpNorm (κ ⋆[L, μ] g) p μ ≤ ENNReal.ofReal c *
        eLpNorm (ψ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun x ↦ ‖g x‖) p μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x ↦ ?_) _
        rw [convolution_def, convolution_def]
        refine (norm_integral_le_of_norm_le ((hex x).integrable.const_mul c)
          (Eventually.of_forall fun t ↦ ?_)).trans ?_
        · calc ‖L (κ t) (g (x - t))‖ ≤ ‖L‖ * ‖κ t‖ * ‖g (x - t)‖ := L.le_opNorm₂ _ _
            _ ≤ ‖L‖ * (B * (∫ x, ψ x ∂μ) * ψ.normed μ t) * ‖g (x - t)‖ := by
                gcongr; exact hκψ t
            _ = c * (ContinuousLinearMap.lsmul ℝ ℝ (ψ.normed μ t) ‖g (x - t)‖) := by
                simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, c]; ring
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) hc0
    _ ≤ ENNReal.ofReal c * eLpNorm g p μ := by
        gcongr
        refine (eLpNorm_normed_convolution_le ψ hp hg.aestronglyMeasurable.norm).trans ?_
        rw [eLpNorm_norm _ hg.aestronglyMeasurable]

omit [CompleteSpace F] in
/-- The derivatives of the mollification of an `Lᵖ` function, `1 ≤ p < ∞`, are in `Lᵖ(E)`. -/
theorem memLp_iteratedFDeriv_normed_convolution (φ : ContDiffBump (0 : E)) (hp : 1 ≤ p)
    (hf : MemLp f p μ) (j : ℕ) :
    MemLp (iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) p μ := by
  have hloc := hf.locallyIntegrable hp
  have hsm : ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
    (φ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ φ.contDiff_normed hloc
  have heq : iteratedFDeriv ℝ j (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) =
      iteratedFDeriv ℝ j (φ.normed μ) ⋆[ContinuousMultilinearMap.smulRightL ℝ
        (fun _ : Fin j ↦ E) F, μ] f := funext fun x ↦
    iteratedFDeriv_normed_convolution (Ω := ⊤) φ (hloc.locallyIntegrableOn _) (by simp) j
  have hc : Continuous (iteratedFDeriv ℝ j (φ.normed μ)) :=
    φ.contDiff_normed.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support
    ((φ.hasCompactSupport_normed (μ := μ)).iteratedFDeriv j)
  have hm :=
    (hsm.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).aestronglyMeasurable
    (μ := μ)
  obtain ⟨C, hC⟩ := eLpNorm_convolution_le_of_bounded
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j ↦ E) F) φ.rOut_pos
    ((support_iteratedFDeriv_subset j).trans φ.tsupport_normed_eq.subset) hB hp hf
    (heq ▸ hm)
  rw [← heq] at hC
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hC.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

end LpDeriv

end PDEResLib

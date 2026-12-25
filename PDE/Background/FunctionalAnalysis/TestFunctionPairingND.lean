import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Pairing with Test Functions on an Open Set (`n` dimensions)

Integration by parts against smooth compactly supported test functions supported in an open
set `U` of a finite-dimensional real vector space, formulated with *directional derivatives*
`fun x => fderiv ℝ φ x v`.  This is the analytic backbone of weak (distributional) solution
concepts: no boundary terms appear because the test function vanishes near `∂U`, and the
"coefficient" function only needs regularity on `U`.

## Main declarations

* `tsupport_dirDeriv_subset`, `hasCompactSupport_dirDeriv`, `contDiff_dirDeriv`,
  `contDiffOn_dirDeriv_of_isOpen` — bookkeeping for directional derivatives.
* `continuous_mul_of_continuousOn_of_tsupport_subset`,
  `integrable_mul_of_continuousOn_of_tsupport_subset` — a product `g · h` with `g` merely
  continuous on `U` and `h` compactly supported in `U` is continuous / integrable on the whole
  space.
* `integral_mul_dirDeriv_eq_neg`, `setIntegral_mul_dirDeriv_eq_neg` — first-order IBP
  `∫ g ∂_vφ = −∫ (∂_v g) φ` for `g ∈ C¹(U)` (over the whole space / over `U`).
* `integral_mul_dirDeriv2_eq` — second-order IBP `∫ g ∂_v∂_vφ = ∫ (∂_v∂_v g) φ` for `g ∈ C²(U)`.
* `fderiv_dirDeriv_eq`, `dirDeriv2_comm` — mixed directional derivatives of a `C²` function
  commute (Schwarz/Clairaut, from Mathlib's `isSymmSndFDerivAt`).
* `hasLineDerivAt_zero_of_forall_eq`, `integral_mul_dirDeriv_eq_zero_of_hasLineDerivAt_zero` —
  a function constant along the direction `v` pairs to zero with `∂_vφ` (the mechanism behind
  "travelling waves are weak solutions").
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PDE.Background.FunctionalAnalysis.TestFunctionPairingND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Directional derivatives: supports and regularity -/

/-- The directional derivative of `φ` is supported in the support of `φ`. -/
theorem tsupport_dirDeriv_subset (φ : E → ℝ) (v : E) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ v

/-- A directional derivative of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_dirDeriv {φ : E → ℝ} (hφ : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  hφ.mono' ((subset_tsupport _).trans (tsupport_dirDeriv_subset φ v))

/-- The directional derivative of a `C^{n+1}` function is `C^n`. -/
theorem contDiff_dirDeriv {n : ℕ} {φ : E → ℝ} (hφ : ContDiff ℝ (n + 1) φ) (v : E) :
    ContDiff ℝ n (fun x => fderiv ℝ φ x v) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

/-- The directional derivative of a `C^∞` function is `C^∞`. -/
theorem contDiff_dirDeriv_infty {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) :=
  contDiff_infty.mpr fun n => contDiff_dirDeriv (contDiff_infty.mp hφ (n + 1)) v

/-- On an open set, the directional derivative of a `C^{n+1}` function is `C^n`. -/
theorem contDiffOn_dirDeriv_of_isOpen {n : ℕ} {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ (n + 1) g U) (v : E) :
    ContDiffOn ℝ n (fun x => fderiv ℝ g x v) U :=
  (hg.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

/-- On an open set, the directional derivative of a `C¹` function is continuous. -/
theorem continuousOn_dirDeriv_of_isOpen {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (v : E) :
    ContinuousOn (fun x => fderiv ℝ g x v) U :=
  (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-! ## Products of an interior-regular function with a test function -/

omit [NormedSpace ℝ E] in
/-- If `g` is continuous on the open set `U` and `h` is continuous with `tsupport h ⊆ U`, then
`g · h` is continuous on the whole space (it vanishes near every point outside `U`). -/
theorem continuous_mul_of_continuousOn_of_tsupport_subset {U : Set E} (hU : IsOpen U)
    {g h : E → ℝ} (hg : ContinuousOn g U) (hh : Continuous h) (hhU : tsupport h ⊆ U) :
    Continuous (fun x => g x * h x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hh.continuousAt
  · have hx' : x ∉ tsupport h := fun h' => hx (hhU h')
    have hev : (fun _ : E => (0 : ℝ)) =ᶠ[𝓝 x] fun y => g y * h y := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
      simp [hy]
    exact continuousAt_const.congr hev

omit [NormedSpace ℝ E] in
/-- If `g` is continuous on the open set `U` and `h` is continuous, compactly supported with
`tsupport h ⊆ U`, then `g · h` is integrable for any locally finite measure. -/
theorem integrable_mul_of_continuousOn_of_tsupport_subset [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {g h : E → ℝ} (hg : ContinuousOn g U) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hhU : tsupport h ⊆ U) :
    Integrable (fun x => g x * h x) μ :=
  (continuous_mul_of_continuousOn_of_tsupport_subset hU hg hh hhU).integrable_of_hasCompactSupport
    hhc.mul_left

omit [NormedSpace ℝ E] in
/-- Same, with the factors in the other order. -/
theorem integrable_mul_of_continuousOn_of_tsupport_subset' [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E}
    (hU : IsOpen U) {g h : E → ℝ} (hg : ContinuousOn g U) (hh : Continuous h)
    (hhc : HasCompactSupport h) (hhU : tsupport h ⊆ U) :
    Integrable (fun x => h x * g x) μ := by
  simpa only [mul_comm] using
    integrable_mul_of_continuousOn_of_tsupport_subset (μ := μ) hU hg hh hhc hhU

omit [NormedSpace ℝ E] in
/-- An integrand of the form `h · g` with `tsupport h ⊆ U` vanishes outside `U`, so its integral
over `U` is its integral over the whole space. -/
theorem setIntegral_eq_integral_of_tsupport_subset [MeasurableSpace E] {μ : Measure E}
    {U : Set E} {g h : E → ℝ} (hhU : tsupport h ⊆ U) :
    ∫ x in U, h x * g x ∂μ = ∫ x, h x * g x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hhU h')), zero_mul]

/-! ## Symmetry of mixed directional derivatives -/

/-- Rewriting a mixed directional derivative through the second Fréchet derivative. -/
theorem fderiv_dirDeriv_eq {φ : E → ℝ} {p : E} (hφ : DifferentiableAt ℝ (fderiv ℝ φ) p)
    (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) p w = fderiv ℝ (fderiv ℝ φ) p w v := by
  have h := fderiv_clm_apply (c := fderiv ℝ φ) (u := fun _ => v) hφ (differentiableAt_const v)
  rw [h]
  simp

/-- **Schwarz/Clairaut for directional derivatives**: for a `C²` function the mixed directional
derivatives commute, `∂_w ∂_v φ = ∂_v ∂_w φ`. -/
theorem dirDeriv2_comm {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (v w p : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) p w = fderiv ℝ (fun y => fderiv ℝ φ y w) p v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) p
  rw [fderiv_dirDeriv_eq hd, fderiv_dirDeriv_eq hd]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-! ## Functions constant along a direction -/

/-- A function constant along the lines `p + t v` has zero line derivative in direction `v`. -/
theorem hasLineDerivAt_zero_of_forall_eq {u : E → ℝ} {v : E} (h : ∀ (p : E) (t : ℝ), u (p + t • v) = u p)
    (p : E) : HasLineDerivAt ℝ u 0 p v := by
  have : (fun t : ℝ => u (p + t • v)) = fun _ => u p := funext (h p)
  show HasDerivAt (fun t : ℝ => u (p + t • v)) 0 0
  rw [this]
  exact hasDerivAt_const _ _

/-- **Schwarz/Clairaut, local version**: for a function `C²` at `p` the mixed directional
derivatives commute at `p`. -/
theorem dirDeriv2_comm_of_contDiffAt {φ : E → ℝ} {p : E} (hφ : ContDiffAt ℝ 2 φ p) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) p w = fderiv ℝ (fun y => fderiv ℝ φ y w) p v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [fderiv_dirDeriv_eq hd, fderiv_dirDeriv_eq hd]
  exact (hφ.isSymmSndFDerivAt (by simp)) w v

omit [NormedSpace ℝ E] in
/-- A function continuous on the open set `U` and vanishing outside a closed `K ⊆ U` is
continuous everywhere. -/
theorem continuous_of_continuousOn_of_eq_zero_outside {U K : Set E} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hf0 : ∀ x, x ∉ K → f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt (hU.mem_nhds hx)
  · have hx' : x ∉ K := fun h => hx (hKU h)
    have hev : (fun _ : E => (0 : ℝ)) =ᶠ[𝓝 x] f := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx'] with y hy
      exact (hf0 y hy).symm
    exact continuousAt_const.congr hev

omit [NormedSpace ℝ E] in
/-- A function continuous on the open set `U` and vanishing outside a compact `K ⊆ U` is
integrable (for any measure finite on compacts). -/
theorem integrable_of_continuousOn_of_eq_zero_outside [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hf0 : ∀ x, x ∉ K → f x = 0) : Integrable f μ :=
  (continuous_of_continuousOn_of_eq_zero_outside hU hK.isClosed hKU hf hf0)
    |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
        by_contra h; exact hx (hf0 x h))


/-! ## Integration by parts against test functions supported in `U` -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **First-order integration by parts against a test function.**  For `g ∈ C¹(U)` and a `C¹`
compactly supported `φ` with `tsupport φ ⊆ U`, `∫ g ∂_vφ = −∫ (∂_v g) φ`; no boundary terms
appear. -/
theorem integral_mul_dirDeriv_eq_neg {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (v : E) :
    ∫ x, g x * fderiv ℝ φ x v ∂μ = - ∫ x, fderiv ℝ g x v * φ x ∂μ := by
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) := (contDiff_dirDeriv (n := 0) hφ v).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU
      (continuousOn_dirDeriv_of_isOpen hU hg v) hφ.continuous hφc hφU
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU (hg.continuousOn) hφ'
      (hasCompactSupport_dirDeriv hφc v) ((tsupport_dirDeriv_subset φ v).trans hφU)
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU (hg.continuousOn) hφ.continuous
      hφc hφU
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hφU hx))
  · intro x _
    exact (hφ.differentiable one_ne_zero).differentiableAt

/-- `integral_mul_dirDeriv_eq_neg` with both integrals taken over `U` (`∫_U g ∂_vφ = −∫_U (∂_v g) φ`),
the form in which the weak derivative is usually defined. -/
theorem setIntegral_mul_dirDeriv_eq_neg {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (v : E) :
    ∫ x in U, g x * fderiv ℝ φ x v ∂μ = - ∫ x in U, fderiv ℝ g x v * φ x ∂μ := by
  have h1 : ∫ x in U, g x * fderiv ℝ φ x v ∂μ = ∫ x, g x * fderiv ℝ φ x v ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun h => hx (hφU h)
    rw [fderiv_of_notMem_tsupport ℝ hx', zero_apply, mul_zero]
  have h2 : ∫ x in U, fderiv ℝ g x v * φ x ∂μ = ∫ x, fderiv ℝ g x v * φ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), mul_zero]
  rw [h1, h2]
  exact integral_mul_dirDeriv_eq_neg hU hg hφ hφc hφU v

/-- **Second-order integration by parts against a test function.**  For `g ∈ C²(U)` and a `C²`
compactly supported `φ` with `tsupport φ ⊆ U`, `∫ g ∂_v∂_vφ = ∫ (∂_v∂_v g) φ`. -/
theorem integral_mul_dirDeriv2_eq {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 2 g U) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (v : E) :
    ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v ∂μ =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ g y v) x v * φ x ∂μ := by
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h1 : ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v ∂μ =
      - ∫ x, fderiv ℝ g x v * fderiv ℝ φ x v ∂μ :=
    integral_mul_dirDeriv_eq_neg hU hg1 (contDiff_dirDeriv (n := 1) hφ v)
      (hasCompactSupport_dirDeriv hφc v) ((tsupport_dirDeriv_subset φ v).trans hφU) v
  have h2 : ∫ x, fderiv ℝ g x v * fderiv ℝ φ x v ∂μ =
      - ∫ x, fderiv ℝ (fun y => fderiv ℝ g y v) x v * φ x ∂μ :=
    integral_mul_dirDeriv_eq_neg hU (contDiffOn_dirDeriv_of_isOpen (n := 1) hU hg v) hφ1 hφc
      hφU v
  rw [h1, h2, neg_neg]

/-- If `u` is continuous on the open set `U` and has zero line derivative in direction `v` at
every point of `U`, then `∫ u ∂_vφ = 0` for every `C¹` test function supported in `U`. -/
theorem integral_mul_dirDeriv_eq_zero_of_hasLineDerivAt_zero {U : Set E} (hU : IsOpen U)
    {u φ : E → ℝ} (hu : ContinuousOn u U) (hv : ∀ p ∈ U, HasLineDerivAt ℝ u 0 p v)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, u x * fderiv ℝ φ x v ∂μ = 0 := by
  have hφ' : Continuous (fun x => fderiv ℝ φ x v) := (contDiff_dirDeriv (n := 0) hφ v).continuous
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (B := ContinuousLinearMap.mul ℝ ℝ) (f := u) (f' := fun _ => (0 : ℝ)) (g := φ)
    (g' := fun x => fderiv ℝ φ x v) (v := v) ?_ ?_ ?_ ?_ ?_
  · simpa using h
  · simp
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU hu hφ'
      (hasCompactSupport_dirDeriv hφc v) ((tsupport_dirDeriv_subset φ v).trans hφU)
  · exact integrable_mul_of_continuousOn_of_tsupport_subset hU hu hφ.continuous hφc hφU
  · intro x hx
    exact hv x (hφU hx)
  · intro x _
    exact ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v

/-! ## Fundamental lemma of the calculus of variations -/

/-- **Fundamental lemma of the calculus of variations (du Bois-Reymond).** If `f` is continuous on
an open set `U` and `∫ φ f = 0` for every `φ ∈ C_c^∞(U)`, then `f = 0` on `U`. -/
theorem eq_zero_of_integral_mul_eq_zero_of_continuousOn {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContinuousOn f U)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, φ x * f x ∂μ = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hli : LocallyIntegrableOn f U μ := hf.locallyIntegrableOn hU.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ U → f x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hli
    intro g hg hgc hgU
    simp only [smul_eq_mul]
    exact h g hg hgc hgU
  intro x hx
  by_contra hne
  have hVopen : IsOpen (U ∩ f ⁻¹' {(0 : ℝ)}ᶜ) :=
    hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hVne : (U ∩ f ⁻¹' {(0 : ℝ)}ᶜ).Nonempty :=
    ⟨x, hx, Set.mem_compl_singleton_iff.mpr hne⟩
  have hVpos := hVopen.measure_pos μ hVne
  have hVzero : μ (U ∩ f ⁻¹' {(0 : ℝ)}ᶜ) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro y hy
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hy
    simp only [Set.mem_setOf_eq]
    exact fun h => hy.2 (h hy.1)
  exact absurd hVzero hVpos.ne'

end PDE.Background.FunctionalAnalysis.TestFunctionPairingND

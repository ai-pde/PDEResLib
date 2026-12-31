import PDEResLib.Toolkit.PDE.WeakLimits.DivCurl.Lemma
import PDEResLib.Toolkit.FunctionalAnalysis.WeakConvergence.BoundedLift

/-!
# Murat's lemma

Let `Ω` be a bounded open set. If `(fₖ)` is bounded in `W^{-1,p}(Ω)` for some `p > 2`, and
`fₖ = gₖ + hₖ` with `(gₖ)` relatively compact in `H⁻¹(Ω)` and `(hₖ)` bounded in the space of
measures, then `(fₖ)` is relatively compact in `H⁻¹(Ω)`.

## Main definitions

* `PDEResLib.H1Zero.ofTest φ`: a test function as an element of `H¹₀(Ω)`.

## Main results

* `PDEResLib.H1Neg.tendsto_zero`: the case `fₖ ⇀ 0`, `gₖ → 0`.
* `PDEResLib.H1Neg.isCompact_closure_range`: **Murat's lemma**.
* `PDEResLib.H1Neg.isCompact_closure_range_divergence`: for `fₖ = div wₖ` with `(wₖ)`
  bounded in `Lᵖ(Ω; E)`, `p > 2`.

## Implementation notes

Boundedness in `W^{-1,p}` is stated by duality on test functions, with the conjugate exponent
`q < 2`: `|fₖ(φ)| ≤ C (‖φ‖_q + ‖Dφ‖_q)`; boundedness in measures is `|hₖ(φ)| ≤ M sup |φ|`.

The proof needs no theory of singular integrals. Let `fₖ ⇀ 0` and let `ψₖ` be a test function
close to the Riesz representative of `fₖ`, so that `‖fₖ‖² ≈ fₖ(ψₖ)`. For the truncation `T ψₖ` of
`ψₖ` at height `δ`, `hₖ(T ψₖ) = O(δ)` and `gₖ(T ψₖ) → 0`, while `ψₖ - T ψₖ` vanishes outside
`{|ψₖ| ≥ δ}`, whose measure tends to zero as `ψₖ → 0` in `L²`; by Hölder's inequality,
`ψₖ - T ψₖ → 0` in `W^{1,q}`.
-/

open MeasureTheory TopologicalSpace Filter Topology Metric Set WeakConv
open scoped ENNReal NNReal RealInnerProductSpace Distributions ContDiff

noncomputable section

namespace PDEResLib

/-! ### A smooth truncation -/

/-- A smooth truncation `θ : ℝ → ℝ`: `θ s = s` for `|s| ≤ 1`, `|θ| ≤ 2` and `θ'` is bounded. -/
theorem exists_smooth_truncation : ∃ (θ : ℝ → ℝ) (c : ℝ), 0 ≤ c ∧ ContDiff ℝ ∞ θ ∧
    (∀ s, |θ s| ≤ 2) ∧ (∀ s, |θ s| ≤ |s|) ∧ (∀ s, |s| ≤ 1 → θ s = s) ∧ ∀ s, |deriv θ s| ≤ c := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hθ : ContDiff ℝ ∞ fun s ↦ s * χ s := contDiff_id.mul χ.contDiff
  have hsupp : HasCompactSupport fun s ↦ s * χ s := χ.hasCompactSupport.mul_left
  obtain ⟨c, hc⟩ := hsupp.deriv.exists_bound_of_continuous (hθ.continuous_deriv (by simp))
  refine ⟨fun s ↦ s * χ s, c, (norm_nonneg _).trans (hc 0), hθ, fun s ↦ ?_, fun s ↦ ?_,
    fun s hs ↦ ?_, fun s ↦ hc s⟩
  · rcases le_or_gt 2 |s| with h | h
    · have h0 : χ s = 0 := χ.zero_of_le_dist (by simpa [χ] using h)
      simp [h0]
    · rw [abs_mul, abs_of_nonneg (χ.nonneg' s)]
      exact (mul_le_of_le_one_right (abs_nonneg s) χ.le_one).trans h.le
  · rw [abs_mul, abs_of_nonneg (χ.nonneg' s)]
    exact mul_le_of_le_one_right (abs_nonneg s) χ.le_one
  · have h1 : χ s = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hs)
    simp [h1]

/-- Hölder's inequality on a small set: if `‖g‖ ≤ K ‖h‖` and `g = 0` outside `s`, then
`‖g‖_q ≤ K ‖h‖₂ ν(s)^{1/q - 1/2}` for `q ≤ 2`. -/
theorem eLpNorm_le_mul_rpow_measure_of_support {α G H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup G] [NormedAddCommGroup H] {q : ℝ≥0∞} (hq : q ≤ 2)
    {g : α → G} {h : α → H} {s : Set α} (hs : MeasurableSet s) (hg : AEStronglyMeasurable g ν)
    {K : ℝ≥0} (hgh : ∀ x, ‖g x‖ ≤ K * ‖h x‖) (h0 : ∀ x ∉ s, g x = 0) :
    eLpNorm g q ν ≤ K * eLpNorm h 2 ν * ν s ^ (1 / q.toReal - 1 / 2) := by
  have hsupp : s.indicator g = g := indicator_eq_self.2 fun x hx ↦ by
    by_contra hxs
    exact hx (h0 x hxs)
  have h1 : eLpNorm g q ν = eLpNorm g q (ν.restrict s) := by
    conv_lhs => rw [← hsupp]
    exact eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet
  rw [h1]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hg.restrict).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
  gcongr
  refine (eLpNorm_mono_measure g Measure.restrict_le_self).trans ?_
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg (ae_of_all ν hgh) 2
  rwa [ENNReal.ofReal_coe_nnreal] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- **Truncation of a test function** at height `δ`: `T φ` with `|T φ| ≤ 2δ`,
`‖D(T φ)‖ ≤ c ‖Dφ‖`, and `T φ = φ` where `|φ| < δ`. The constant `c` is universal. -/
theorem exists_testFunction_truncation [NormedSpace ℝ E] :
    ∃ c : ℝ≥0, ∀ (φ : 𝓓(Ω, ℝ)) (δ : ℝ), 0 < δ →
    ∃ T : 𝓓(Ω, ℝ), (∀ x, ‖T x‖ ≤ 2 * δ) ∧ (∀ x, ‖T x‖ ≤ ‖φ x‖) ∧
      (∀ x, ‖fderiv ℝ T x‖ ≤ c * ‖fderiv ℝ φ x‖) ∧
      ∀ x, ‖φ x‖ < δ → T x = φ x ∧ fderiv ℝ T x = fderiv ℝ φ x := by
  obtain ⟨θ, c, hc, hθ, h2, hle, h1, hd⟩ := exists_smooth_truncation
  refine ⟨⟨c, hc⟩, fun φ δ hδ ↦ ?_⟩
  have hθ0 : θ 0 = 0 := h1 0 (by simp)
  let f : E → ℝ := fun x ↦ δ * θ (δ⁻¹ * φ x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hθ.comp (contDiff_const.mul φ.contDiff))
  have hsub : tsupport f ⊆ tsupport φ := closure_mono fun x hx hφ ↦ hx (by simp [f, hφ, hθ0])
  let T : 𝓓(Ω, ℝ) := ⟨f, hf, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport f) hsub,
    hsub.trans φ.tsupport_subset⟩
  have hT (x : E) : T x = δ * θ (δ⁻¹ * φ x) := rfl
  have hφd (x : E) : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hTd (x : E) : fderiv ℝ T x = deriv θ (δ⁻¹ * φ x) • fderiv ℝ φ x := by
    have h3 := ((hθ.differentiable (by simp) (δ⁻¹ * φ x)).hasDerivAt.comp_hasFDerivAt x
      ((hφd x).const_mul δ⁻¹)).const_mul δ
    have h4 : HasFDerivAt T (δ • deriv θ (δ⁻¹ * φ x) • δ⁻¹ • fderiv ℝ φ x) x := h3
    rw [h4.fderiv, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨T, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hT, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 _) hδ.le
  · rw [hT, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    refine (mul_le_mul_of_nonneg_left (hle _) hδ.le).trans_eq ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hδ), mul_inv_cancel_left₀ hδ.ne', Real.norm_eq_abs]
  · rw [hTd, norm_smul]
    exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  · have h5 : |δ⁻¹ * φ x| < 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_lt_iff₀ hδ, mul_one]
      exact hx
    refine ⟨by rw [hT, h1 _ h5.le, mul_inv_cancel_left₀ hδ.ne'], ?_⟩
    have h6 : θ =ᶠ[𝓝 (δ⁻¹ * φ x)] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h5] with s hs
      exact h1 s (le_of_lt hs)
    rw [hTd, h6.deriv_eq, deriv_id, one_smul]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Test functions in `H¹₀(Ω)` -/

namespace H1Zero

variable (μ) in
/-- A test function as an element of `H¹₀(Ω)`. -/
def ofTest (φ : 𝓓(Ω, ℝ)) : H1Zero μ Ω ℝ :=
  ⟨testFunctionToWkpSpace μ Ω 2 1 ℝ φ, testFunctionToWkpSpace_mem_WkpZero φ⟩

/-- `ofTest` is additive. -/
theorem ofTest_add (φ ψ : 𝓓(Ω, ℝ)) : ofTest μ (φ + ψ) = ofTest μ φ + ofTest μ ψ :=
  Subtype.ext (map_add (testFunctionToWkpSpace μ Ω 2 1 ℝ) φ ψ)

/-- The class of a test function in `L²(Ω)`. -/
theorem coeFn_toLp_ofTest (φ : 𝓓(Ω, ℝ)) :
    (HkZero.toLpCLM ℝ μ Ω 1 ℝ (ofTest μ φ) : E → ℝ) =ᵐ[μ.restrict Ω] φ :=
  coeFn_testFunctionToWkpSpace (p := 2) (k := 1) φ

/-- The `L²` norm of a test function is that of its class in `L²(Ω)`. -/
theorem enorm_toLp_ofTest (φ : 𝓓(Ω, ℝ)) :
    ‖HkZero.toLpCLM ℝ μ Ω 1 ℝ (ofTest μ φ)‖ₑ = eLpNorm φ 2 (μ.restrict Ω) := by
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae (coeFn_toLp_ofTest φ)

/-- The `L²` norm of the weak differential of a test function, in the Frobenius norm. -/
private theorem enorm_derivLp_ofTest (φ : 𝓓(Ω, ℝ)) :
    ‖WkpSpace.derivLp 1 le_rfl (testFunctionToWkpSpace μ Ω 2 1 ℝ φ)‖ₑ =
      eLpNorm (fderiv ℝ φ) 2 (μ.restrict Ω) := by
  rw [WkpSpace.enorm_derivLp]
  refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).congr
    (WkpSpace.coeFn_derivLp 1 le_rfl _))
    (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable ?_
  filter_upwards [weakIteratedFDeriv_testFunctionToWkpSpace_ae_eq (μ := μ) (p := 2) (k := 1)
    φ 1] with x hx
  rw [FrobeniusMultilinear.norm_toFrobenius_of_fin_one, hx, norm_iteratedFDeriv_one]

/-- `‖Dφ‖₂ ≤ ‖φ‖_{H¹}` for a test function. -/
theorem eLpNorm_fderiv_le_enorm_ofTest (φ : 𝓓(Ω, ℝ)) :
    eLpNorm (fderiv ℝ φ) 2 (μ.restrict Ω) ≤ ‖ofTest μ φ‖ₑ := by
  rw [← enorm_derivLp_ofTest]
  exact eNorm_le_iff_norm_le.2 (WkpSpace.norm_derivLp_le 1 le_rfl _)

/-- `‖φ‖₂ ≤ ‖φ‖_{H¹}` for a test function. -/
theorem eLpNorm_le_enorm_ofTest (φ : 𝓓(Ω, ℝ)) :
    eLpNorm φ 2 (μ.restrict Ω) ≤ ‖ofTest μ φ‖ₑ := by
  rw [← enorm_toLp_ofTest]
  exact eNorm_le_iff_norm_le.2 (HkZero.norm_toLpCLM_apply_le _)

/-- `‖φ‖_{H¹} ≤ ‖φ‖₂ + ‖Dφ‖₂` for a test function. -/
theorem enorm_ofTest_le (φ : 𝓓(Ω, ℝ)) : ‖ofTest μ φ‖ₑ ≤
    eLpNorm φ 2 (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) 2 (μ.restrict Ω) := by
  let u := testFunctionToWkpSpace μ Ω 2 1 ℝ φ
  have h1 : ‖ofTest μ φ‖ ≤ ‖u.toLp‖ + ‖WkpSpace.derivLp 1 le_rfl u‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h2 : ‖ofTest μ φ‖ ^ 2 = ‖u.toLp‖ ^ 2 + ‖WkpSpace.derivLp 1 le_rfl u‖ ^ 2 := by
      rw [HkZero.norm_def]
      refine (WkpSpace.norm_sq_eq_sum u).trans ?_
      rw [Fin.sum_univ_two, ← WkpSpace.norm_derivLp_zero u]
      rfl
    rw [h2]
    nlinarith [norm_nonneg u.toLp, norm_nonneg (WkpSpace.derivLp 1 le_rfl u)]
  rw [← enorm_toLp_ofTest, ← enorm_derivLp_ofTest, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- Test functions are dense in `H¹₀(Ω)`. -/
theorem exists_norm_sub_ofTest_lt (v : H1Zero μ Ω ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω, ℝ), ‖v - ofTest μ φ‖ < ε := by
  have h1 : (v : WkpSpace μ Ω 2 1 ℝ) ∈
      closure (range (testFunctionToWkpSpace μ Ω 2 1 ℝ)) := by
    have h2 : (WkpZero μ Ω 2 1 ℝ : Set (WkpSpace μ Ω 2 1 ℝ)) =
        closure (range (testFunctionToWkpSpace μ Ω 2 1 ℝ)) := by
      rw [WkpZero_eq_topologicalClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range]
    exact h2 ▸ v.property
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := Metric.mem_closure_iff.1 h1 ε hε
  exact ⟨φ, by rwa [dist_eq_norm] at h⟩

/-- Two elements of `H⁻¹(Ω)` which agree on test functions are equal. -/
theorem _root_.PDEResLib.H1Neg.ext_ofTest {ℓ ℓ' : H1Neg μ Ω ℝ}
    (h : ∀ φ : 𝓓(Ω, ℝ), ℓ (ofTest μ φ) = ℓ' (ofTest μ φ)) : ℓ = ℓ' := by
  have hdense : DenseRange (ofTest (Ω := Ω) μ) := Metric.denseRange_iff.2 fun w ε hε ↦ by
    obtain ⟨φ, hφ⟩ := exists_norm_sub_ofTest_lt w hε
    exact ⟨φ, by rwa [dist_eq_norm]⟩
  exact ContinuousLinearMap.ext fun v ↦ hdense.induction_on (p := fun v ↦ ℓ v = ℓ' v) v
    (isClosed_eq ℓ.continuous ℓ'.continuous) h

/-- The weak differential of a test function is its classical differential. -/
theorem weakFDeriv_ofTest_ae_eq (φ : 𝓓(Ω, ℝ)) :
    weakFDeriv μ Ω (ofTest μ φ : WkpSpace μ Ω 2 1 ℝ) =ᵐ[μ.restrict Ω] fderiv ℝ φ := by
  filter_upwards [weakIteratedFDeriv_testFunctionToWkpSpace_ae_eq (μ := μ) (p := 2) (k := 1)
    φ 1] with x hx
  ext a
  change weakFDeriv μ Ω (testFunctionToWkpSpace μ Ω 2 1 ℝ φ) x a = _
  rw [weakFDeriv_apply, hx, iteratedFDeriv_one_apply]

end H1Zero

/-! ### Murat's lemma -/

namespace H1Neg

open H1Zero

/-- If `‖gₖ‖ ≤ K ‖hₖ‖` with `(hₖ)` bounded in `L²`, and `gₖ` vanishes outside `sₖ` with
`ν(sₖ) → 0`, then `gₖ → 0` in `L^q` for `1 ≤ q < 2`. -/
private theorem tendsto_eLpNorm_of_support {α G H : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup G] [NormedAddCommGroup H] {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q < 2) {g : ℕ → α → G} {h : ℕ → α → H} {s : ℕ → Set α} (hs : ∀ k, MeasurableSet (s k))
    (hsν : Tendsto (fun k ↦ ν (s k)) atTop (𝓝 0)) (hg : ∀ k, AEStronglyMeasurable (g k) ν)
    {K : ℝ≥0} (hgh : ∀ k x, ‖g k x‖ ≤ K * ‖h k x‖) (h0 : ∀ k, ∀ x ∉ s k, g k x = 0)
    {D : ℝ≥0} (hD : ∀ k, eLpNorm (h k) 2 ν ≤ D) :
    Tendsto (fun k ↦ eLpNorm (g k) q ν) atTop (𝓝 0) := by
  have hqt : q ≠ ⊤ := (hq.trans ENNReal.ofNat_lt_top).ne
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (one_pos.trans_le hq1).ne' hqt
  have hα : 0 < 1 / q.toReal - 1 / 2 := by
    have h2 : q.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hqt ENNReal.ofNat_ne_top).2 hq
    exact sub_pos.2 (one_div_lt_one_div_of_lt hq0 h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun k ↦ (K * D : ℝ≥0∞) * ν (s k) ^ (1 / q.toReal - 1 / 2)) ?_ (fun k ↦ zero_le)
    fun k ↦ (eLpNorm_le_mul_rpow_measure_of_support hq.le (hs k) (hg k) (hgh k) (h0 k)).trans ?_
  · have h1 := (ENNReal.continuous_rpow_const (y := 1 / q.toReal - 1 / 2)).tendsto (0 : ℝ≥0∞)
    have h2 := ENNReal.Tendsto.const_mul (a := (K * D : ℝ≥0∞)) (h1.comp hsν)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
    rwa [ENNReal.zero_rpow_of_pos hα, mul_zero] at h2
  · exact mul_le_mul_left (mul_le_mul_right (hD k) _) _

/-- `L²` convergence to zero implies convergence in measure: `ν {δ ≤ |ψₖ|} → 0`. -/
private theorem tendsto_measure_superlevel {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ψ : ℕ → α → ℝ} (h : Tendsto (fun k ↦ eLpNorm (ψ k) 2 ν) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ ν {x | δ ≤ ‖ψ k x‖}) atTop (𝓝 0) := by
  have h0 : ENNReal.ofReal δ ^ (2 : ℝ) ≠ 0 := by simp [hδ]
  have ht : ENNReal.ofReal δ ^ (2 : ℝ) ≠ ⊤ := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun k ↦ (ENNReal.ofReal δ ^ (2 : ℝ))⁻¹ * eLpNorm (ψ k) 2 ν ^ (2 : ℝ)) ?_
    (fun k ↦ zero_le) fun k ↦ ?_
  · have h1 := (ENNReal.continuous_rpow_const (y := 2)).tendsto (0 : ℝ≥0∞)
    have h2 := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal δ ^ (2 : ℝ))⁻¹) (h1.comp h)
      (Or.inr (ENNReal.inv_ne_top.2 h0))
    simpa using h2
  · have h1 := mul_meas_ge_le_pow_eLpNorm' ν two_ne_zero ENNReal.ofNat_ne_top (f := ψ k)
      (ENNReal.ofReal δ)
    rw [ENNReal.toReal_ofNat] at h1
    have h2 : {x | ENNReal.ofReal δ ≤ ‖ψ k x‖ₑ} = {x | δ ≤ ‖ψ k x‖} := by
      ext x
      simp only [mem_ofPred_eq, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
    rw [h2] at h1
    change _ ≤ (ENNReal.ofReal δ ^ (2 : ℝ))⁻¹ * _
    rwa [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), mul_comm]

/-- If `vₖ ⇀ 0` in `H¹₀(Ω)`, `Ω` bounded, and the test functions `ψₖ` satisfy
`‖vₖ - ψₖ‖_{H¹} → 0`, then `ψₖ → 0` in `L²(Ω)`. -/
private theorem tendsto_eLpNorm_ofTest (hΩ : Bornology.IsBounded (Ω : Set E))
    {v : ℕ → H1Zero μ Ω ℝ} (hv : ∀ w, Tendsto (fun k ↦ ⟪v k, w⟫) atTop (𝓝 ⟪(0 : H1Zero μ Ω ℝ), w⟫))
    {ψ : ℕ → 𝓓(Ω, ℝ)} (hψ : Tendsto (fun k ↦ v k - ofTest μ (ψ k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (ψ k) 2 (μ.restrict Ω)) atTop (𝓝 0) := by
  have h1 := IsCompactOperator.tendsto_of_tendsto_inner
    (HkZero.isCompactOperator_toLpCLM_of_one_le (μ := μ) (F := ℝ) (k := 1) hΩ le_rfl) hv
  have h3 := h1.sub (((HkZero.toLpCLM ℝ μ Ω 1 ℝ).continuous.tendsto 0).comp hψ)
  rw [map_zero, sub_zero] at h3
  have h4 := h3.eNorm
  rw [eNorm_zero] at h4
  refine h4.congr fun k ↦ ?_
  rw [Function.comp_apply, ← map_sub, sub_sub_cancel, enorm_toLp_ofTest]

/-- The decomposition behind Murat's lemma: for `f, g ∈ H⁻¹`, `v` the Riesz representative of `f`,
and `a, b ∈ H¹₀` (the truncation and the remainder). -/
private theorem norm_sq_le_of_riesz (f g : H1Neg μ Ω ℝ) (a b : H1Zero μ Ω ℝ) :
    ‖f‖ ^ 2 ≤ ‖f‖ * ‖(HkZero.riesz μ Ω 1 ℝ).symm f - (a + b)‖ + ‖f b‖ + ‖(f - g) a‖ +
      ‖g‖ * ‖a‖ := by
  let v : H1Zero μ Ω ℝ := (HkZero.riesz μ Ω 1 ℝ).symm f
  have h1 : ‖f‖ ^ 2 = f v := by
    have h2 : ⟪v, v⟫ = f v := HkZero.inner_riesz_symm_apply f v
    have h3 : ‖v‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
    rw [← h2, real_inner_self_eq_norm_sq, h3]
  have h2 : f v = f (v - (a + b)) + f b + (f - g) a + g a := by
    rw [map_sub, map_add, sub_apply]
    ring
  rw [h1, h2]
  refine (le_abs_self _).trans ?_
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) ?_)
  · exact f.le_opNorm _
  · exact g.le_opNorm _

/-- **The truncation remainder is small**: for `ψₖ` bounded in `H¹₀(Ω)` and tending to zero in
`L²(Ω)`, the test functions `ψₖ - Tₖ`, with `Tₖ` the truncation at height `δ`, tend to zero in
`W^{1,q}(Ω)`, `1 ≤ q < 2`. -/
private theorem tendsto_remainder {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q < 2) {ψ T : ℕ → 𝓓(Ω, ℝ)}
    {A c : ℝ≥0} (hA : ∀ k, ‖ofTest μ (ψ k)‖ₑ ≤ A)
    (h2 : Tendsto (fun k ↦ eLpNorm (ψ k) 2 (μ.restrict Ω)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hTle : ∀ k x, ‖T k x‖ ≤ ‖ψ k x‖) (hTd : ∀ k x, ‖fderiv ℝ (T k) x‖ ≤ c * ‖fderiv ℝ (ψ k) x‖)
    (hTeq : ∀ k x, ‖ψ k x‖ < δ → T k x = ψ k x ∧ fderiv ℝ (T k) x = fderiv ℝ (ψ k) x) :
    Tendsto (fun k ↦ eLpNorm (ψ k - T k : 𝓓(Ω, ℝ)) q (μ.restrict Ω) +
      eLpNorm (fderiv ℝ (ψ k - T k : 𝓓(Ω, ℝ))) q (μ.restrict Ω)) atTop (𝓝 0) := by
  have hρ (k : ℕ) (x : E) : (ψ k - T k : 𝓓(Ω, ℝ)) x = ψ k x - T k x := rfl
  have hρd (k : ℕ) (x : E) :
      fderiv ℝ (ψ k - T k : 𝓓(Ω, ℝ)) x = fderiv ℝ (ψ k) x - fderiv ℝ (T k) x :=
    fderiv_sub ((ψ k).contDiff.differentiable (by simp) x)
      ((T k).contDiff.differentiable (by simp) x)
  have hsm (k : ℕ) : MeasurableSet {x | δ ≤ ‖ψ k x‖} :=
    (isClosed_le continuous_const (ψ k).continuous.norm).measurableSet
  have hs0 := tendsto_measure_superlevel h2 hδ
  have h3 := tendsto_eLpNorm_of_support hq1 hq hsm hs0
    (g := fun k ↦ (ψ k - T k : 𝓓(Ω, ℝ))) (h := fun k ↦ ψ k) (K := 2)
    (fun k ↦ (ψ k - T k).continuous.aestronglyMeasurable)
    (fun k x ↦ by
      rw [hρ, NNReal.coe_ofNat, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hTle k x)))
    (fun k x hx ↦ by rw [hρ, (hTeq k x (not_le.1 hx)).1, sub_self])
    fun k ↦ (eLpNorm_le_enorm_ofTest (ψ k)).trans (hA k)
  have h4 := tendsto_eLpNorm_of_support hq1 hq hsm hs0
    (g := fun k ↦ fderiv ℝ (ψ k - T k : 𝓓(Ω, ℝ))) (h := fun k ↦ fderiv ℝ (ψ k)) (K := 1 + c)
    (fun k ↦ ((ψ k - T k).contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
    (fun k x ↦ by
      rw [hρd, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hTd k x)))
    (fun k x hx ↦ by rw [hρd, (hTeq k x (not_le.1 hx)).2, sub_self])
    fun k ↦ (eLpNorm_fderiv_le_enorm_ofTest (ψ k)).trans (hA k)
  simpa using h3.add h4

/-- The truncation is bounded in `H¹₀(Ω)`. -/
private theorem norm_ofTest_le_of_le {ψ T : 𝓓(Ω, ℝ)} {c : ℝ≥0} (hTle : ∀ x, ‖T x‖ ≤ ‖ψ x‖)
    (hTd : ∀ x, ‖fderiv ℝ T x‖ ≤ c * ‖fderiv ℝ ψ x‖) :
    ‖ofTest μ T‖ ≤ (1 + c) * ‖ofTest μ ψ‖ := by
  have h1 : ‖ofTest μ T‖ₑ ≤ (1 + c : ℝ≥0) * ‖ofTest μ ψ‖ₑ := by
    refine (enorm_ofTest_le T).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add ((eLpNorm_mono T.continuous.aestronglyMeasurable hTle).trans
      (eLpNorm_le_enorm_ofTest ψ)) ?_
    have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (T.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable (ae_of_all (μ.restrict Ω) hTd) 2
    rw [ENNReal.ofReal_coe_nnreal] at h2
    exact h2.trans (mul_le_mul_right (eLpNorm_fderiv_le_enorm_ofTest ψ) _)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  simpa using (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- **Murat's lemma, for sequences tending to zero.** Let `Ω` be bounded, `fₖ ⇀ 0` in `H⁻¹(Ω)`,
bounded in `W^{-1,q'}(Ω)` with `1 ≤ q < 2`, `gₖ → 0` in `H⁻¹(Ω)` and `fₖ - gₖ` bounded in
measures. Then `fₖ → 0` in `H⁻¹(Ω)`. -/
theorem tendsto_zero (hΩ : Bornology.IsBounded (Ω : Set E)) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q < 2) {f g : ℕ → H1Neg μ Ω ℝ} (hf : WeakTendsto f 0) (hg : Tendsto g atTop (𝓝 0))
    {C M : ℝ≥0} (hC : ∀ k (φ : 𝓓(Ω, ℝ)), ‖f k (ofTest μ φ)‖ₑ ≤
      C * (eLpNorm φ q (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) q (μ.restrict Ω)))
    (hM : ∀ k (φ : 𝓓(Ω, ℝ)) (B : ℝ), (∀ x, ‖φ x‖ ≤ B) → ‖(f k - g k) (ofTest μ φ)‖ ≤ M * B) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c, htrunc⟩ := exists_testFunction_truncation (Ω := Ω)
  let v (k : ℕ) : H1Zero μ Ω ℝ := (HkZero.riesz μ Ω 1 ℝ).symm (f k)
  have hvn (k : ℕ) : ‖v k‖ = ‖f k‖ := LinearIsometryEquiv.norm_map _ _
  have hv0 (w : H1Zero μ Ω ℝ) :
      Tendsto (fun k ↦ ⟪v k, w⟫) atTop (𝓝 ⟪(0 : H1Zero μ Ω ℝ), w⟫) := by
    have h1 := hf (ContinuousLinearMap.apply ℝ ℝ w)
    rw [inner_zero_left]
    rw [map_zero] at h1
    exact h1.congr fun k ↦ (HkZero.inner_riesz_symm_apply (f k) w).symm
  obtain ⟨A, hA⟩ := (weakTendsto_of_tendsto_inner hv0).exists_norm_le
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  -- test functions close to the Riesz representatives
  choose ψ hψ using fun k : ℕ ↦ exists_norm_sub_ofTest_lt (v k)
    (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have hψ0 : Tendsto (fun k ↦ v k - ofTest μ (ψ k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (hψ k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hψA (k : ℕ) : ‖ofTest μ (ψ k)‖ ≤ A + 1 := by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc ‖ofTest μ (ψ k)‖ = ‖v k - (v k - ofTest μ (ψ k))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v k‖ + ‖v k - ofTest μ (ψ k)‖ := norm_sub_le _ _
      _ ≤ A + 1 := add_le_add (hA k) ((hψ k).le.trans h1)
  have hψ2 := tendsto_eLpNorm_ofTest hΩ hv0 hψ0
  have hψA' (k : ℕ) : ‖ofTest μ (ψ k)‖ₑ ≤ (Real.toNNReal (A + 1) : ℝ≥0) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hψA k)
  -- the main estimate, for a truncation at height `δ`
  have key (δ : ℝ) (hδ : 0 < δ) : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ k, ‖f k‖ ^ 2 ≤ r k + M * (2 * δ) := by
    choose T hT2 hTle hTd hTeq using fun k ↦ htrunc (ψ k) δ hδ
    have h1 : Tendsto (fun k ↦ ‖f k (ofTest μ (ψ k - T k))‖) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (tendsto_remainder hq1 hq hψA' hψ2 hδ hTle hTd hTeq) (Or.inr ENNReal.coe_ne_top)
      rw [mul_zero] at h2
      have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun k ↦ zero_le) fun k ↦ hC k (ψ k - T k)
      exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3).congr fun k ↦ toReal_eNorm _
    refine ⟨fun k ↦ A * ‖v k - ofTest μ (ψ k)‖ + ‖f k (ofTest μ (ψ k - T k))‖ +
      ‖g k‖ * ((1 + c) * (A + 1)), ?_, fun k ↦ ?_⟩
    · have h4 := ((hψ0.norm.const_mul A).add h1).add (hg.norm.mul_const ((1 + c) * (A + 1)))
      simpa using h4
    · have h5 := norm_sq_le_of_riesz (f k) (g k) (ofTest μ (T k)) (ofTest μ (ψ k - T k))
      rw [← ofTest_add, add_sub_cancel] at h5
      have h6 : ‖f k‖ * ‖v k - ofTest μ (ψ k)‖ ≤ A * ‖v k - ofTest μ (ψ k)‖ :=
        mul_le_mul_of_nonneg_right ((hvn k).symm.trans_le (hA k)) (norm_nonneg _)
      have h7 : ‖g k‖ * ‖ofTest μ (T k)‖ ≤ ‖g k‖ * ((1 + c) * (A + 1)) :=
        mul_le_mul_of_nonneg_left ((norm_ofTest_le_of_le (hTle k) (hTd k)).trans
          (mul_le_mul_of_nonneg_left (hψA k) (by positivity))) (norm_nonneg _)
      have h8 := hM k (T k) (2 * δ) (hT2 k)
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hle⟩ := key (ε ^ 2 / (4 * (M + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := (le_abs_self (r k)).trans_lt (by simpa [Real.dist_eq] using hN k hk)
  have h2 : M * (2 * (ε ^ 2 / (4 * (M + 1)))) ≤ ε ^ 2 / 2 := by
    rw [show (M : ℝ) * (2 * (ε ^ 2 / (4 * (M + 1)))) = M / (M + 1) * (ε ^ 2 / 2) by
      field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hle k])

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Hölder's inequality on `Ω`, with the constant named. -/
private theorem eLpNorm_le_of_eq [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [NormedAddCommGroup G] {q : ℝ≥0∞} (hq : q ≤ 2)
    {V : ℝ≥0} (hV : (V : ℝ≥0∞) = (μ.restrict Ω) univ ^ (1 / q.toReal - 1 / 2)) {h : E → G}
    (hc : Continuous h) : eLpNorm h q (μ.restrict Ω) ≤ eLpNorm h 2 (μ.restrict Ω) * V := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
    (hc.aestronglyMeasurable (μ := μ.restrict Ω))
  rwa [ENNReal.toReal_ofNat, ← hV] at h1

/-- A functional bounded in `W^{-1,q'}(Ω)`, `q ≤ 2`, `Ω` bounded, is bounded in `H⁻¹(Ω)`. -/
private theorem exists_norm_le_of_dual_bound (hΩ : Bornology.IsBounded (Ω : Set E)) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq : q ≤ 2) (C : ℝ≥0) : ∃ A : ℝ, ∀ f : H1Neg μ Ω ℝ,
      (∀ φ : 𝓓(Ω, ℝ), ‖f (ofTest μ φ)‖ₑ ≤
        C * (eLpNorm φ q (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) q (μ.restrict Ω))) → ‖f‖ ≤ A := by
  have hqt : q ≠ ⊤ := (hq.trans_lt ENNReal.ofNat_lt_top).ne
  have hα : 0 ≤ 1 / q.toReal - 1 / 2 := by
    have h2 : q.toReal ≤ 2 := by
      simpa using (ENNReal.toReal_le_toReal hqt ENNReal.ofNat_ne_top).2 hq
    exact sub_nonneg.2 (one_div_le_one_div_of_le
      (ENNReal.toReal_pos (one_pos.trans_le hq1).ne' hqt) h2)
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, (V : ℝ≥0∞) = (μ.restrict Ω) univ ^ (1 / q.toReal - 1 / 2) := by
    refine ⟨_, ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hα ?_)⟩
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top.ne
  refine ⟨C * (2 * V), fun f hf ↦ f.opNorm_le_bound (by positivity) fun v ↦ ?_⟩
  have htest (φ : 𝓓(Ω, ℝ)) : ‖f (ofTest μ φ)‖ ≤ C * (2 * V) * ‖ofTest μ φ‖ := by
    have h1 : ‖f (ofTest μ φ)‖ₑ ≤ (C * (2 * V) : ℝ≥0) * ‖ofTest μ φ‖ₑ := by
      refine (hf φ).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc, two_mul, mul_comm (V : ℝ≥0∞)]
      exact add_le_add
        ((eLpNorm_le_of_eq hq hV φ.continuous).trans
          (mul_le_mul_left (eLpNorm_le_enorm_ofTest φ) _))
        ((eLpNorm_le_of_eq hq hV (φ.contDiff.continuous_fderiv (by simp))).trans
          (mul_le_mul_left (eLpNorm_fderiv_le_enorm_ofTest φ) _))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)] at h1
    simpa using (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hdense : DenseRange (ofTest (Ω := Ω) μ) := Metric.denseRange_iff.2 fun w ε hε ↦ by
    obtain ⟨φ, hφ⟩ := exists_norm_sub_ofTest_lt w hε
    exact ⟨φ, by rwa [dist_eq_norm]⟩
  exact hdense.induction_on (p := fun v ↦ ‖f v‖ ≤ C * (2 * V) * ‖v‖) v
    (isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)) htest

/-- **Murat's lemma.** Let `Ω` be bounded and `fₖ, gₖ ∈ H⁻¹(Ω)` with

* `(fₖ)` bounded in `W^{-1,q'}(Ω)`, `1 ≤ q < 2` (so `2 < q' ≤ ∞`):
  `|fₖ(φ)| ≤ C (‖φ‖_q + ‖Dφ‖_q)` for test functions `φ`;
* `(gₖ)` relatively compact in `H⁻¹(Ω)`;
* `(fₖ - gₖ)` bounded in the space of measures: `|(fₖ - gₖ)(φ)| ≤ M sup |φ|`.

Then `(fₖ)` is relatively compact in `H⁻¹(Ω)`. -/
theorem isCompact_closure_range (hΩ : Bornology.IsBounded (Ω : Set E)) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq : q < 2) {f g : ℕ → H1Neg μ Ω ℝ} (hg : IsCompact (closure (range g)))
    {C M : ℝ≥0} (hC : ∀ k (φ : 𝓓(Ω, ℝ)), ‖f k (ofTest μ φ)‖ₑ ≤
      C * (eLpNorm φ q (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) q (μ.restrict Ω)))
    (hM : ∀ k (φ : 𝓓(Ω, ℝ)) (B : ℝ), (∀ x, ‖φ x‖ ≤ B) → ‖(f k - g k) (ofTest μ φ)‖ ≤ M * B) :
    IsCompact (closure (range f)) := by
  obtain ⟨A, hA⟩ := exists_norm_le_of_dual_bound (μ := μ) hΩ hq1 hq.le C
  -- every sequence in the range has a convergent subsequence
  have key (m : ℕ → ℕ) : ∃ (s : ℕ → ℕ) (f₀ : H1Neg μ Ω ℝ), StrictMono s ∧
      Tendsto (fun n ↦ f (m (s n))) atTop (𝓝 f₀) := by
    obtain ⟨s, f₀, hs, hf₀⟩ := exists_weakTendsto_subseq_of_norm_le
      (x := fun n ↦ f (m n)) fun n ↦ hA _ (hC (m n))
    obtain ⟨g₀, -, t, ht, hg₀⟩ := hg.tendsto_subseq (x := fun n ↦ g (m (s n)))
      fun n ↦ subset_closure (mem_range_self _)
    refine ⟨s ∘ t, f₀, hs.comp ht, ?_⟩
    have hw : WeakTendsto (fun n ↦ f (m (s (t n)))) f₀ :=
      fun ℓ ↦ (hf₀ ℓ).comp ht.tendsto_atTop
    have hev (φ : 𝓓(Ω, ℝ)) :
        Tendsto (fun n ↦ f (m (s (t n))) (ofTest μ φ)) atTop (𝓝 (f₀ (ofTest μ φ))) :=
      hw (ContinuousLinearMap.apply ℝ ℝ (ofTest μ φ))
    have hev' (φ : 𝓓(Ω, ℝ)) :
        Tendsto (fun n ↦ g (m (s (t n))) (ofTest μ φ)) atTop (𝓝 (g₀ (ofTest μ φ))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (ofTest μ φ)).continuous.tendsto g₀).comp hg₀
    have hC₀ (φ : 𝓓(Ω, ℝ)) : ‖f₀ (ofTest μ φ)‖ₑ ≤
        C * (eLpNorm φ q (μ.restrict Ω) + eLpNorm (fderiv ℝ φ) q (μ.restrict Ω)) :=
      le_of_tendsto (hev φ).eNorm (Eventually.of_forall fun n ↦ hC _ φ)
    have hM₀ (φ : 𝓓(Ω, ℝ)) (B : ℝ) (hB : ∀ x, ‖φ x‖ ≤ B) :
        ‖(f₀ - g₀) (ofTest μ φ)‖ ≤ M * B :=
      le_of_tendsto ((hev φ).sub (hev' φ)).norm (Eventually.of_forall fun n ↦ hM _ φ B hB)
    have h0 : Tendsto (fun n ↦ f (m (s (t n))) - f₀) atTop (𝓝 0) := by
      refine tendsto_zero hΩ hq1 hq (g := fun n ↦ g (m (s (t n))) - g₀)
        (C := 2 * C) (M := 2 * M) (fun ℓ ↦ ?_) ?_ (fun k φ ↦ ?_) fun k φ B hB ↦ ?_
      · simpa using (hw ℓ).sub_const (ℓ f₀)
      · simpa using hg₀.sub_const g₀
      · rw [sub_apply, ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, add_mul]
        exact eNorm_sub_le.trans (add_le_add (hC _ φ) (hC₀ φ))
      · have h1 : (f (m (s (t k))) - f₀ - (g (m (s (t k))) - g₀)) (ofTest μ φ) =
            (f (m (s (t k))) - g (m (s (t k)))) (ofTest μ φ) - (f₀ - g₀) (ofTest μ φ) := by
          simp only [sub_apply]
          ring
        rw [h1, NNReal.coe_mul, NNReal.coe_ofNat, two_mul, add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hM _ φ B hB) (hM₀ φ B hB))
    simpa using h0.add_const f₀
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  choose x hx hxy using fun n : ℕ ↦ Metric.mem_closure_iff.1 (hy n) _
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose m hm using hx
  obtain ⟨s, f₀, hs, hf₀⟩ := key m
  refine ⟨f₀, mem_closure_of_tendsto hf₀ (Eventually.of_forall fun n ↦ mem_range_self _), s, hs,
    ?_⟩
  refine tendsto_of_tendsto_of_dist hf₀ ?_
  refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
  rw [hm, dist_comm]
  exact (hxy (s n)).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Hölder's inequality for `∫ L(w)`, `L` a field of linear forms. -/
private theorem enorm_integral_apply_le [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {L : α → E →L[ℝ] ℝ} {w : α → E}
    (hL : AEStronglyMeasurable L ν) (hw : AEStronglyMeasurable w ν) :
    ‖∫ x, L x (w x) ∂ν‖ₑ ≤ eLpNorm w p ν * eLpNorm L q ν := by
  have h1 : AEStronglyMeasurable ((fun x ↦ ‖w x‖) • L) ν := hw.norm.smul hL
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hw.norm hL
  rw [eLpNorm_norm _ hw, eLpNorm_one_eq_lintegral_eNorm h1] at h2
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans (lintegral_mono fun x ↦ ?_) h2)
  rw [eNorm_le_iff_norm_le, Pi.smul_apply', norm_smul, norm_norm, mul_comm]
  exact (L x).le_opNorm (w x)

/-- `⟨div w, φ⟩ = -∫_Ω Dφ(w)` for a test function `φ`. -/
theorem divergence_ofTest (w : Lp E 2 (μ.restrict Ω)) (φ : 𝓓(Ω, ℝ)) :
    divergence μ Ω w (ofTest μ φ) = -∫ x in Ω, fderiv ℝ φ x (w x) ∂μ := by
  rw [divergence_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [weakFDeriv_ofTest_ae_eq (μ := μ) φ] with x hx
  rw [hx]

/-- `⟨∂_a g, φ⟩ = -∫_Ω g ∂_a φ` for a test function `φ`. -/
theorem lineDeriv_ofTest (a : E) (g : Lp ℝ 2 (μ.restrict Ω)) (φ : 𝓓(Ω, ℝ)) :
    lineDeriv μ Ω ℝ a g (ofTest μ φ) = -∫ x in Ω, fderiv ℝ φ x a * g x ∂μ := by
  rw [lineDeriv_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [weakFDeriv_ofTest_ae_eq (μ := μ) φ] with x hx
  rw [hx]
  rfl

/-- `|⟨div w, φ⟩| ≤ ‖w‖_p ‖Dφ‖_q` for a test function `φ` and conjugate exponents `p`, `q`. -/
theorem enorm_divergence_ofTest_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (w : Lp E 2 (μ.restrict Ω)) (φ : 𝓓(Ω, ℝ)) :
    ‖divergence μ Ω w (ofTest μ φ)‖ₑ ≤
      eLpNorm w p (μ.restrict Ω) * eLpNorm (fderiv ℝ φ) q (μ.restrict Ω) := by
  rw [divergence_ofTest, eNorm_neg]
  exact enorm_integral_apply_le (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
    (Lp.aestronglyMeasurable w)

/-- **Murat's lemma for divergences.** Let `Ω` be bounded and `(wₖ)` bounded in `Lᵖ(Ω; E)`,
`2 < p ≤ ∞`. If `div wₖ` is the sum of a relatively compact sequence of `H⁻¹(Ω)` and a bounded
sequence of measures, then `(div wₖ)` is relatively compact in `H⁻¹(Ω)`. -/
theorem isCompact_closure_range_divergence (hΩ : Bornology.IsBounded (Ω : Set E))
    {p : ℝ≥0∞} (hp : 2 < p) {w : ℕ → Lp E 2 (μ.restrict Ω)} {C M : ℝ≥0}
    (hw : ∀ k, eLpNorm (w k) p (μ.restrict Ω) ≤ C) {g : ℕ → H1Neg μ Ω ℝ}
    (hg : IsCompact (closure (range g)))
    (hM : ∀ k (φ : 𝓓(Ω, ℝ)) (B : ℝ), (∀ x, ‖φ x‖ ≤ B) →
      ‖(divergence μ Ω (w k) - g k) (ofTest μ φ)‖ ≤ M * B) :
    IsCompact (closure (range fun k ↦ divergence μ Ω (w k))) := by
  have hpc : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    .conjExponent (ENNReal.one_lt_two.trans hp).le
  have hq1 : 1 ≤ ENNReal.conjExponent p := hpc.symm.one_le
  have hq2 : ENNReal.conjExponent p < 2 := by
    by_contra h
    have h1 := hpc.inv_add_inv_eq_one
    have h2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
    have h3 : (ENNReal.conjExponent p)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 (not_lt.1 h)
    have h4 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h3) h2 h3
    rw [h1, ENNReal.inv_two_add_inv_two] at h4
    exact h4.false
  refine isCompact_closure_range hΩ hq1 hq2 hg (C := C) (fun k φ ↦ ?_) hM
  refine (enorm_divergence_ofTest_le (p := p) (q := ENNReal.conjExponent p) (w k) φ).trans ?_
  exact mul_le_mul' (hw k) le_add_self

end H1Neg

end PDEResLib

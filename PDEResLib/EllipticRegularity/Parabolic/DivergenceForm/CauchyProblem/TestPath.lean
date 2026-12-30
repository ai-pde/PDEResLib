import PDEResLib.EllipticRegularity.Parabolic.DivergenceForm.CauchyProblem.Form
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.Calculus
import PDEResLib.Toolkit.FunctionSpaces.TimeDependent.JointLp

/-!
# Space-time test functions as paths in `H¹₀(Ω)`

A test function `φ` on `(T₀, T₁) × Ω` is a continuous path `t ↦ φ(t, ·)` in `H¹₀(Ω)`, and its
derivative in time is the path `t ↦ ∂ₜφ(t, ·)` in `L²(Ω)`. So `φ` can be used as a test function for
an evolution equation on the Gelfand triple `H¹₀(Ω) ⊂ L²(Ω)`.

## Main definitions

* `testPath φ`: the path `t ↦ φ(t, ·)` in `H¹₀(Ω)`.
* `timeDerivPath φ`: the path `t ↦ ∂ₜφ(t, ·)` in `L²(Ω)`.

## Main results

* `continuous_testPath`: the path is continuous in `H¹₀(Ω)`.
* `memW_testPath`: the path has the weak derivative `timeDerivPath φ` in time.
-/

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology Distributions ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T₀ T₁ : ℝ}

/-- The path `t ↦ φ(t, ·)` in `H¹₀(Ω)` of a test function. -/
def testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) : H1Zero volume Ω ℝ :=
  testH1Zero (sliceTest φ t)

/-- The path `t ↦ ∂ₜφ(t, ·)` in `L²(Ω)` of a test function. -/
def timeDerivPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  TimeDependent.sectionLp 2 (volume.restrict (Ω : Set E)) (fun z ↦ fderiv ℝ φ z (1, 0)) t

/-- The value of `testPath φ` at `t` is `φ(t, ·)`. -/
theorem coeFn_testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) :
    (testPath φ t : WkpSpace volume Ω 2 1 ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ φ (t, x) :=
  coeFn_testH1Zero _

/-- The weak differential of `testPath φ` at `t` is the spatial differential of `φ`. -/
theorem weakFDeriv_testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) :
    weakFDeriv volume Ω (testPath φ t : WkpSpace volume Ω 2 1 ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ spatialPart (fderiv ℝ φ (t, x)) := by
  refine (weakFDeriv_testH1Zero _).trans (.of_forall fun x ↦ ?_)
  ext v
  exact fderiv_slice_apply (φ.contDiff.differentiable (by simp)) t x v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The time derivative of a test function is continuous with compact support. -/
private theorem timeDeriv_facts (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    Continuous (fun z ↦ fderiv ℝ φ z (1, 0)) ∧
      HasCompactSupport fun z ↦ fderiv ℝ φ z (1, 0) :=
  ⟨(φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
    φ.hasCompactSupport.fderiv_apply ℝ _⟩

/-- The value of `timeDerivPath φ` at `t` is `∂ₜφ(t, ·)`. -/
theorem coeFn_timeDerivPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (t : ℝ) :
    timeDerivPath φ t =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ fderiv ℝ φ (t, x) (1, 0) := by
  have h := TimeDependent.memLp_prodMk_left_of_hasCompactSupport (p := 2)
    (ν := volume.restrict (Ω : Set E)) (timeDeriv_facts φ).1 (timeDeriv_facts φ).2 t
  rw [timeDerivPath, TimeDependent.sectionLp_of_memLp h]
  exact h.coeFn_toLp

/-- The path `timeDerivPath φ` is continuous. -/
theorem continuous_timeDerivPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) :
    Continuous (timeDerivPath φ) :=
  TimeDependent.continuous_sectionLp_of_hasCompactSupport (timeDeriv_facts φ).1
    (timeDeriv_facts φ).2

/-- **The path of a test function is continuous in `H¹₀(Ω)`.** -/
theorem continuous_testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) : Continuous (testPath φ) := by
  set ν := volume.restrict (Ω : Set E)
  have hD : Continuous fun z ↦ spatialPart (fderiv ℝ φ z) :=
    continuous_spatialPart.comp (φ.contDiff.continuous_fderiv (by simp))
  have hDc : HasCompactSupport fun z ↦ spatialPart (fderiv ℝ φ z) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := spatialPart) (by simp [spatialPart])
  have hF := TimeDependent.continuous_sectionLp_of_hasCompactSupport (p := 2) (ν := ν)
    φ.continuous φ.hasCompactSupport
  have hG := TimeDependent.continuous_sectionLp_of_hasCompactSupport (p := 2) (ν := ν) hD hDc
  have mF (t : ℝ) := TimeDependent.memLp_prodMk_left_of_hasCompactSupport (p := 2) (ν := ν)
    φ.continuous φ.hasCompactSupport t
  have mG (t : ℝ) := TimeDependent.memLp_prodMk_left_of_hasCompactSupport (p := 2) (ν := ν)
    hD hDc t
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim := ((tendsto_iff_norm_sub_tendsto_zero.1 (hF.tendsto s)).add
    ((tendsto_iff_norm_sub_tendsto_zero.1 (hG.tendsto s)).const_mul
      √(Module.finrank ℝ E : ℝ)))
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
  refine (norm_h1Zero_le _).trans (le_of_eq ?_)
  have h1 : ((testPath φ t - testPath φ s : H1Zero volume Ω ℝ) : WkpSpace volume Ω 2 1 ℝ) =ᵐ[ν]
      fun x ↦ φ (t, x) - φ (s, x) := by
    filter_upwards [Lp.coeFn_sub (testPath φ t : WkpSpace volume Ω 2 1 ℝ).toLp
      (testPath φ s : WkpSpace volume Ω 2 1 ℝ).toLp, coeFn_testPath φ t, coeFn_testPath φ s]
      with x h2 h3 h4
    exact h2.trans (by rw [Pi.sub_apply, h3, h4])
  have h2 : weakFDeriv volume Ω
      ((testPath φ t - testPath φ s : H1Zero volume Ω ℝ) : WkpSpace volume Ω 2 1 ℝ) =ᵐ[ν]
      fun x ↦ spatialPart (fderiv ℝ φ (t, x)) - spatialPart (fderiv ℝ φ (s, x)) := by
    refine (coeFn_diffCLM _).symm.trans ?_
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (diffCLM Ω (testPath φ t)) (diffCLM Ω (testPath φ s)),
      coeFn_diffCLM (testPath φ t), coeFn_diffCLM (testPath φ s), weakFDeriv_testPath φ t,
      weakFDeriv_testPath φ s] with x h3 h4 h5 h6 h7
    rw [h3, Pi.sub_apply, h4, h5, h6, h7]
  rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h2, TimeDependent.sectionLp_of_memLp (mF t),
    TimeDependent.sectionLp_of_memLp (mF s), TimeDependent.sectionLp_of_memLp (mG t),
    TimeDependent.sectionLp_of_memLp (mG s), ← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp,
    Lp.norm_toLp]
  rfl

/-- The pairing of a test function with a function in `L²(Ω)` is `C¹` in time. -/
private theorem hasDerivAt_inner_testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ))
    (v : Lp ℝ 2 (volume.restrict (Ω : Set E))) (t : ℝ) :
    HasDerivAt (fun t ↦ inner ℝ ((h1Triple Ω).ι (testPath φ t)) v)
      (inner ℝ (timeDerivPath φ t) v) t := by
  obtain ⟨hc, hcc⟩ := timeDeriv_facts φ
  obtain ⟨M, hM⟩ := hcc.exists_bound_of_continuous hc
  set K : Set E := Prod.snd '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.image continuous_snd
  have e1 (s : ℝ) : inner ℝ ((h1Triple Ω).ι (testPath φ s)) v = ∫ x, φ (s, x) * v x
        ∂volume.restrict (Ω : Set E) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testPath φ s] with x hx
    have h3 : ((h1Triple Ω).ι (testPath φ s) : E → ℝ) x = φ (s, x) := hx
    rw [h3]
    simp [mul_comm]
  have e2 : inner ℝ (timeDerivPath φ t) v = ∫ x, fderiv ℝ φ (t, x) (1, 0) * v x
        ∂volume.restrict (Ω : Set E) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeDerivPath φ t] with x hx
    rw [hx]
    simp [mul_comm]
  rw [show (fun t ↦ inner ℝ ((h1Triple Ω).ι (testPath φ t)) v) = _ from funext e1, e2]
  have hv := Lp.memLp v
  have hmeas (s : ℝ) : AEStronglyMeasurable (fun x ↦ φ (s, x) * v x)
      (volume.restrict (Ω : Set E)) :=
    (φ.continuous.comp (by fun_prop : Continuous fun x : E ↦ (s, x))).aestronglyMeasurable.mul
      hv.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun s x ↦ φ (s, x) * v x) (F' := fun s x ↦ fderiv ℝ φ (s, x) (1, 0) * v x)
    (bound := K.indicator fun x ↦ |M| * ‖v x‖)
    univ_mem (.of_forall hmeas) ?_ ?_ (.of_forall fun x s _ ↦ ?_) ?_
    (.of_forall fun x s _ ↦ ?_)).2
  · exact (TimeDependent.memLp_prodMk_left_of_hasCompactSupport (p := 2)
        (ν := volume.restrict (Ω : Set E))
      φ.continuous φ.hasCompactSupport t).integrable_mul hv
  · exact ((hc.comp (by fun_prop : Continuous fun x : E ↦ (t, x))).aestronglyMeasurable).mul
      hv.aestronglyMeasurable
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self M)) (norm_nonneg _)
    · have h0 : fderiv ℝ φ (s, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hx ⟨(s, x), tsupport_fderiv_subset ℝ h, rfl⟩
      rw [indicator_of_notMem hx, h0]
      simp
  · rw [integrable_indicator_iff hK.measurableSet]
    have : IsFiniteMeasure ((volume.restrict (Ω : Set E)).restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact ((hv.restrict K).integrable one_le_two).norm.const_mul _
  · have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : E)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact (((φ.contDiff.differentiable (by simp)) (s, x)).hasFDerivAt.comp_hasDerivAt s
      h1).mul_const _

/-- **The path of a test function in `W(0, T)`**: on every time interval, `t ↦ φ(t, ·)` is in
`L²(H¹₀(Ω))` with the weak derivative `t ↦ ∂ₜφ(t, ·)`. -/
theorem memW_testPath (φ : 𝓓(timeCylinder T₀ T₁ Ω, ℝ)) (a b : ℝ) :
    (h1Triple Ω).MemW a b 2 2 (testPath φ) fun t ↦ (h1Triple Ω).j (timeDerivPath φ t) := by
  have hc := continuous_testPath φ
  have hd : Continuous fun t ↦ (h1Triple Ω).j (timeDerivPath φ t) :=
    (h1Triple Ω).j.continuous.comp (continuous_timeDerivPath φ)
  have hm {G : Type _} [NormedAddCommGroup G] {f : ℝ → G} (hf : Continuous f) :
      MemLp f 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn (s := Icc a b)
    exact .of_bound hf.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ hM t (Ioo_subset_Icc_self ht))
  refine ⟨hm hc, hm hd, TimeDependent.hasWeakLineDeriv_iff_forall_apply.2
    ⟨((h1Triple Ω).jι.continuous.comp hc).continuousOn.locallyIntegrableOn measurableSet_Ioo,
      hd.continuousOn.locallyIntegrableOn measurableSet_Ioo, fun v ↦ ?_⟩⟩
  have h1 := hasDerivAt_inner_testPath φ ((h1Triple Ω).ι v)
  have h2 : ContDiff ℝ 1 fun t ↦ inner ℝ ((h1Triple Ω).ι (testPath φ t)) ((h1Triple Ω).ι v) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (h1 t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (h1 t).deriv]
    exact (continuous_timeDerivPath φ).inner continuous_const
  convert hasWeakLineDeriv_of_contDiffOn (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    h2.contDiffOn (1 : ℝ) using 2 with t t
  · rfl
  · rw [fderiv_apply_one_eq_deriv, (h1 t).deriv]
    rfl

end EllipticRegularity.Parabolic

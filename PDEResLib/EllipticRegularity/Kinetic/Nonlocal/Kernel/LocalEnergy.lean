import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Kernel.VelocityEnergy
import PDEResLib.Toolkit.Calculus.Cutoffs.SmoothCutoffGlobalExtension
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Lp

/-!
# Functions of locally finite energy in the velocity variable

Bounded functions whose products with test functions have finite energy, and their approximation by
smooth functions.

## Main definitions

* `HasLocalVelocityEnergy s U f`: bounded functions of locally finite energy on `U`.
* `IsEnergyTest s U φ`: functions of finite energy with compact support in `U`.
* `IsSmoothApproximation s U l G f`: the uniformly bounded smooth functions `G i` converge to `f`
  almost everywhere and in the local energy norm.

## Main results

* `HasLocalVelocityEnergy.isSmoothApproximation`: mollifications are smooth approximations.
* `IsSmoothApproximation.comp`: compositions with smooth functions.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff Convolution

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ} {U : Set (Phase d)} {f g φ ψ χ : Phase d → ℝ} {ι : Type*} {l : Filter ι}

/-- Bounded measurable functions of locally finite energy on `U`. -/
structure HasLocalVelocityEnergy (s : ℝ) (U : Set (Phase d)) (f : Phase d → ℝ) : Prop where
  /-- The function is measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable f volume
  /-- The function is bounded. -/
  exists_bound : ∃ M : ℝ, ∀ᵐ z, |f z| ≤ M
  /-- Products with test functions have finite energy. -/
  velocityNorm_mul_ne_top : ∀ χ, IsTest U χ → velocityNorm s (fun z ↦ χ z * f z) ≠ ⊤

/-- Functions of finite energy with compact support in `U`. -/
structure IsEnergyTest (s : ℝ) (U : Set (Phase d)) (φ : Phase d → ℝ) : Prop where
  /-- The energy is finite. -/
  velocityNorm_ne_top : velocityNorm s φ ≠ ⊤
  /-- The support is compact. -/
  hasCompactSupport : HasCompactSupport φ
  /-- The support lies in `U`. -/
  tsupport_subset : tsupport φ ⊆ U

/-! ### Test functions -/

/-- Around a compact subset of `U` there is a test function that is `1` on a neighbourhood of
uniform size. -/
theorem exists_isTest_eq_one_near {k : Set (Phase d)} (hk : IsCompact k) (hU : IsOpen U)
    (hkU : k ⊆ U) : ∃ χ, IsTest U χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      ∃ δ > 0, ∀ z ∈ k, ∀ y, ‖y‖ < δ → χ (z + y) = 1 := by
  obtain ⟨δ, hδ, h⟩ := hk.exists_cthickening_subset_open hU hkU
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := PDEResLib.exists_smooth_cutoff hk.cthickening hU h
  exact ⟨χ, ⟨h1, h2, h3⟩, h5, δ, hδ, fun z hz y hy ↦ h4 (mem_cthickening_of_dist_le _ z _ _ hz
    (by simpa using hy.le))⟩

/-- Products with test functions are continuous in the energy norm. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.tendsto_velocityNorm_mul (hs : 0 < s)
    (hs1 : s < 1) (hχ : IsTest U χ) {F : ι → Phase d → ℝ}
    (h : Tendsto (fun i ↦ velocityNorm s (F i)) l (𝓝 0)) :
    Tendsto (fun i ↦ velocityNorm s fun z ↦ χ z * F i z) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_velocityNorm_mul_le hs hs1 (hχ.contDiff.of_le (by simp))
    hχ.hasCompactSupport
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    fun i ↦ hC (F i)
  simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

/-- Convergence in the energy norm implies convergence of the two parts of the norm. -/
theorem tendsto_eLpNorm_of_velocityNorm {F : ι → Phase d → ℝ}
    (hf : velocityNorm s f ≠ ⊤) (h : Tendsto (fun i ↦ velocityNorm s (F i - f)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) 2 volume) l (𝓝 (eLpNorm f 2 volume)) ∧
      Tendsto (fun i ↦ eLpNorm (velocityQuotient s (F i)) 2 volume) l
        (𝓝 (eLpNorm (velocityQuotient s f) 2 volume)) := by
  have hq (i) : velocityQuotient s (F i) - velocityQuotient s f = velocityQuotient s (F i - f) := by
    funext q; simp only [velocityQuotient, Pi.sub_apply]; ring
  constructor <;> refine PDEResLib.tendsto_eLpNorm_of_tendsto_eLpNorm_sub ?_
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun i ↦ ?_)
  exacts [memLp_of_velocityNorm_ne_top hf, le_self_add, memLp_velocityQuotient hf,
    (congrArg (eLpNorm · 2 volume) (hq i)).trans_le le_add_self]

/-- Convergence in the energy norm implies convergence of the norms. -/
theorem tendsto_velocityNorm_of_sub {F : ι → Phase d → ℝ}
    (hf : velocityNorm s f ≠ ⊤) (h : Tendsto (fun i ↦ velocityNorm s (F i - f)) l (𝓝 0)) :
    Tendsto (fun i ↦ velocityNorm s (F i)) l (𝓝 (velocityNorm s f)) :=
  have h' := tendsto_eLpNorm_of_velocityNorm hf h
  h'.1.add h'.2

/-- Test functions have finite energy. -/
theorem _root_.EllipticRegularity.Kinetic.IsTest.isEnergyTest (hs : 0 < s) (hs1 : s < 1)
    (hφ : IsTest U φ) : IsEnergyTest s U φ :=
  ⟨velocityNorm_ne_top_of_contDiff hs hs1 (hφ.contDiff.of_le (by simp)) hφ.hasCompactSupport,
    hφ.hasCompactSupport, hφ.tsupport_subset⟩

/-- Energy tests are integrable. -/
theorem IsEnergyTest.integrable (hφ : IsEnergyTest s U φ) : Integrable φ :=
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by simpa using hφ.hasCompactSupport.isCompact.measure_lt_top⟩
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1
    (((memLp_of_velocityNorm_ne_top hφ.velocityNorm_ne_top).restrict _).integrable one_le_two)

/-- Sums of energy tests are energy tests. -/
theorem IsEnergyTest.add (hφ : IsEnergyTest s U φ) (hψ : IsEnergyTest s U ψ) :
    IsEnergyTest s U (φ + ψ) :=
  ⟨(velocityNorm_add_le.trans_lt (ENNReal.add_lt_top.2
    ⟨hφ.velocityNorm_ne_top.lt_top, hψ.velocityNorm_ne_top.lt_top⟩)).ne,
    hφ.hasCompactSupport.add hψ.hasCompactSupport,
    (tsupport_add φ ψ).trans (union_subset hφ.tsupport_subset hψ.tsupport_subset)⟩

/-- Multiples of energy tests are energy tests. -/
theorem IsEnergyTest.const_smul (hφ : IsEnergyTest s U φ) (c : ℝ) : IsEnergyTest s U (c • φ) :=
  ⟨(velocityNorm_const_smul c φ).trans_ne (ENNReal.mul_ne_top (by simp) hφ.velocityNorm_ne_top),
    hφ.hasCompactSupport.mono (support_const_smul_subset c φ),
    (closure_mono (support_const_smul_subset c φ)).trans hφ.tsupport_subset⟩

/-- Differences of energy tests are energy tests. -/
theorem IsEnergyTest.sub (hφ : IsEnergyTest s U φ) (hψ : IsEnergyTest s U ψ) :
    IsEnergyTest s U (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add (hψ.const_smul (-1))

/-- Energy tests on `V` are energy tests on larger sets. -/
theorem IsEnergyTest.mono {V : Set (Phase d)} (hφ : IsEnergyTest s V φ) (hV : V ⊆ U) :
    IsEnergyTest s U φ :=
  ⟨hφ.1, hφ.2, hφ.3.trans hV⟩

/-! ### Functions of locally finite energy -/

/-- Sums have locally finite energy. -/
theorem HasLocalVelocityEnergy.add (hf : HasLocalVelocityEnergy s U f)
    (hg : HasLocalVelocityEnergy s U g) : HasLocalVelocityEnergy s U (f + g) := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  obtain ⟨N, hN⟩ := hg.exists_bound
  refine ⟨hf.1.add hg.1, ⟨M + N, ?_⟩, fun χ hχ ↦ ?_⟩
  · filter_upwards [hM, hN] with z h1 h2 using (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h := velocityNorm_add_le (s := s) (F := fun z ↦ χ z * f z) (G := fun z ↦ χ z * g z)
    simp only [Pi.add_apply, mul_add]
    exact (h.trans_lt (ENNReal.add_lt_top.2 ⟨(hf.velocityNorm_mul_ne_top χ hχ).lt_top,
      (hg.velocityNorm_mul_ne_top χ hχ).lt_top⟩)).ne

/-- Multiples have locally finite energy. -/
theorem HasLocalVelocityEnergy.const_smul (hf : HasLocalVelocityEnergy s U f) (c : ℝ) :
    HasLocalVelocityEnergy s U (c • f) := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  refine ⟨hf.1.const_smul c, ⟨|c| * M, hM.mono fun z hz ↦ ?_⟩, fun χ hχ ↦ ?_⟩
  · simpa [abs_mul] using mul_le_mul_of_nonneg_left hz (abs_nonneg c)
  · have h := velocityNorm_const_smul (s := s) c fun z ↦ χ z * f z
    simp only [Pi.smul_def, smul_eq_mul, mul_left_comm (χ _)] at h ⊢
    exact h.trans_ne (ENNReal.mul_ne_top (by simp) (hf.velocityNorm_mul_ne_top χ hχ))

/-- Bounded `C¹` functions have locally finite energy. -/
theorem hasLocalVelocityEnergy_of_contDiff (hs : 0 < s) (hs1 : s < 1) (hf : ContDiff ℝ 1 f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) : HasLocalVelocityEnergy s U f :=
  ⟨hf.continuous.aestronglyMeasurable, ⟨M, .of_forall hM⟩, fun _ hχ ↦
    velocityNorm_ne_top_of_contDiff hs hs1 ((hχ.contDiff.of_le (by simp)).mul hf)
      hχ.hasCompactSupport.mul_right⟩

/-- Products of a function of locally finite energy with a test function are energy tests. -/
theorem HasLocalVelocityEnergy.isEnergyTest_mul (hf : HasLocalVelocityEnergy s U f)
    (hφ : IsTest U φ) : IsEnergyTest s U fun z ↦ φ z * f z :=
  ⟨hf.velocityNorm_mul_ne_top φ hφ, hφ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hφ.tsupport_subset⟩

/-- Bounded energy tests have locally finite energy on every set. -/
theorem IsEnergyTest.hasLocalVelocityEnergy (hs : 0 < s) (hs1 : s < 1) (hφ : IsEnergyTest s U φ)
    {M : ℝ} (hM : ∀ᵐ z, |φ z| ≤ M) (V : Set (Phase d)) : HasLocalVelocityEnergy s V φ := by
  refine ⟨hφ.integrable.1, ⟨M, hM⟩, fun χ hχ ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_velocityNorm_mul_le hs hs1 (hχ.contDiff.of_le (by simp))
    hχ.hasCompactSupport
  exact ((hC φ).trans_lt (ENNReal.mul_lt_top (by simp) hφ.velocityNorm_ne_top.lt_top)).ne

/-- A cutoff that is `1` on the support of `χ` can be inserted in the argument of a function. -/
private theorem mul_comp_eq {χ χ' : Phase d → ℝ} (h1 : ∀ z ∈ tsupport χ, χ' z = 1) (β : ℝ → ℝ)
    (f : Phase d → ℝ) (z : Phase d) : χ z * β (χ' z * f z) = χ z * β (f z) := by
  by_cases hz : z ∈ tsupport χ
  · rw [h1 z hz, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Compositions with Lipschitz functions have locally finite energy. -/
theorem HasLocalVelocityEnergy.comp (hs : 0 < s) (hs1 : s < 1)
    (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U) {L : ℝ≥0} {β : ℝ → ℝ}
    (hβ : LipschitzWith L β) : HasLocalVelocityEnergy s U fun z ↦ β (f z) := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have h0 : LipschitzWith L fun r ↦ β r - β 0 := by simpa using hβ.sub (.const (β 0))
  refine ⟨hβ.continuous.comp_aestronglyMeasurable hf.1, ⟨|β 0| + L * M, hM.mono fun z hz ↦ ?_⟩,
    fun χ hχ ↦ ?_⟩
  · have h := hβ.norm_sub_le (f z) 0
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    linarith [abs_sub_abs_le_abs_sub (β (f z)) (β 0), mul_le_mul_of_nonneg_left hz L.coe_nonneg]
  obtain ⟨χ', hχ', -, δ, hδ, h1⟩ :=
    exists_isTest_eq_one_near hχ.hasCompactSupport hU hχ.tsupport_subset
  have hE := hf.isEnergyTest_mul hχ'
  have hF := (velocityNorm_comp_le (s := s) h0 (sub_self _) hE.integrable.1).trans_lt
    (ENNReal.mul_lt_top (by simp) hE.velocityNorm_ne_top.lt_top)
  obtain ⟨C, hC⟩ := exists_velocityNorm_mul_le hs hs1 (hχ.contDiff.of_le (by simp))
    hχ.hasCompactSupport
  have h2 := velocityNorm_add_le (s := s) (F := fun z ↦ χ z * (β (χ' z * f z) - β 0))
    (G := β 0 • χ)
  have he : (fun z ↦ χ z * (β (χ' z * f z) - β 0)) + β 0 • χ = fun z ↦ χ z * β (f z) := by
    funext z
    have := mul_comp_eq (fun z hz ↦ by simpa using h1 z hz 0 (by simpa)) β f z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  rw [he, velocityNorm_const_smul] at h2
  exact (h2.trans_lt (ENNReal.add_lt_top.2 ⟨(hC _).trans_lt (ENNReal.mul_lt_top (by simp) hF),
    ENNReal.mul_lt_top (by simp) (hχ.isEnergyTest hs hs1).velocityNorm_ne_top.lt_top⟩)).ne

/-! ### Smooth approximations -/

/-- **Smooth approximations** of `f` on `U`: uniformly bounded smooth functions that converge
almost everywhere, and in the local energy norm. -/
structure IsSmoothApproximation (s : ℝ) (U : Set (Phase d)) (l : Filter ι) (G : ι → Phase d → ℝ)
    (f : Phase d → ℝ) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (G i)
  /-- The functions are uniformly bounded. -/
  exists_bound : ∃ M : ℝ, ∀ i z, |G i z| ≤ M
  /-- The functions converge almost everywhere. -/
  ae_tendsto : ∀ᵐ z, Tendsto (fun i ↦ G i z) l (𝓝 (f z))
  /-- The functions converge in the local energy norm. -/
  tendsto_velocityNorm : ∀ χ, IsTest U χ →
    Tendsto (fun i ↦ velocityNorm s (fun z ↦ χ z * (G i z - f z))) l (𝓝 0)

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_smoothing (hf : LocallyIntegrable f) (n : ℕ) : ContDiff ℝ ∞ (smoothing n f) :=
  (smoothingBump d n).hasCompactSupport_normed.contDiff_convolution_left _
    (smoothingBump d n).contDiff_normed hf

/-- The mollification depends only on nearby values. -/
theorem smoothing_congr {n : ℕ} {z : Phase d}
    (h : ∀ᵐ y, ‖y‖ < 1 / (n + 1) → f (z + y) = g (z + y)) : smoothing n f z = smoothing n g z := by
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h] with y h'
  by_cases hy : y ∈ support ((smoothingBump d n).normed volume)
  · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hy
    simp only [sub_eq_add_neg, h' (by rwa [norm_neg])]
  · simp [notMem_support.1 hy]

/-- Mollification does not increase the bound of a function. -/
theorem abs_smoothing_le {M : ℝ} (hM : ∀ᵐ z, |f z| ≤ M) (n : ℕ) (z : Phase d) :
    |smoothing n f z| ≤ M := by
  let b := smoothingBump d n
  have h : ‖smoothing n f z‖ ≤ ∫ y, b.normed volume y * M := by
    refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const M) ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hM]
      with y hy
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left hy (b.nonneg_normed y)
  rwa [integral_mul_const, b.integral_normed, one_mul] at h

/-- The mollifications converge almost everywhere. -/
theorem ae_tendsto_smoothing (hf : LocallyIntegrable f) :
    ∀ᵐ z, Tendsto (fun n ↦ smoothing n f z) atTop (𝓝 (f z)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n ↦ le_of_eq ?_) hf
  simp only [smoothingBump]
  field_simp

/-- A mollification at a small scale does not see a cutoff that is `1` near the point. -/
theorem eventually_smoothing_mul_eq {k : Set (Phase d)} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ z ∈ k, ∀ y, ‖y‖ < δ → χ (z + y) = 1) (f : Phase d → ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ k, smoothing n (fun z ↦ χ z * f z) z = smoothing n f z := by
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn z hz
  exact smoothing_congr <| .of_forall fun y hy ↦ by rw [h1 z hz y (hy.trans hn), one_mul]

/-- The mollifications of a function with compact support in `U` are test functions supported in a
fixed compact subset of `U`. -/
theorem IsEnergyTest.exists_isTest_smoothing (hφ : IsEnergyTest s U φ) (hU : IsOpen U) :
    ∃ k ⊆ U, IsCompact k ∧ tsupport φ ⊆ k ∧ ∀ᶠ n in atTop, IsTest k (smoothing n φ) := by
  obtain ⟨δ, hδ, h⟩ := hφ.hasCompactSupport.isCompact.exists_cthickening_subset_open hU
    hφ.tsupport_subset
  have hk : IsCompact (cthickening δ (tsupport φ)) := hφ.hasCompactSupport.isCompact.cthickening
  refine ⟨_, h, hk, self_subset_cthickening _, ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn
  have h0 (z) (hz : z ∉ cthickening δ (tsupport φ)) : smoothing n φ z = 0 := by
    refine (smoothing_congr (g := 0) <| .of_forall fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hzy ↦ hz
        (mem_cthickening_of_dist_le _ _ _ _ hzy ?_)).trans (by simp [smoothing])
    simpa using (hy.trans hn).le
  exact ⟨contDiff_smoothing hφ.integrable.locallyIntegrable n, .intro hk h0,
    closure_minimal (fun z hz ↦ not_imp_comm.1 (h0 z) hz) hk.isClosed⟩

/-- Functions of locally finite energy are locally integrable. -/
theorem HasLocalVelocityEnergy.locallyIntegrable (hf : HasLocalVelocityEnergy s U f) :
    LocallyIntegrable f :=
  have ⟨M, hM⟩ := hf.exists_bound
  (memLp_top_of_bound hf.1 M hM).locallyIntegrable le_top

/-- **Mollifications are smooth approximations.** -/
theorem HasLocalVelocityEnergy.isSmoothApproximation (hs : 0 < s) (hs1 : s < 1)
    (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U) :
    IsSmoothApproximation s U atTop (fun n ↦ smoothing n f) f := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  refine ⟨contDiff_smoothing hf.locallyIntegrable, ⟨M, abs_smoothing_le hM⟩,
    ae_tendsto_smoothing hf.locallyIntegrable, fun χ hχ ↦ ?_⟩
  obtain ⟨χ', hχ', -, δ, hδ, h1⟩ :=
    exists_isTest_eq_one_near hχ.hasCompactSupport hU hχ.tsupport_subset
  refine (hχ.tendsto_velocityNorm_mul hs hs1 (tendsto_velocityNorm_smoothing_sub
    (hf.velocityNorm_mul_ne_top χ' hχ'))).congr' ?_
  filter_upwards [eventually_smoothing_mul_eq hδ h1 f] with n hn
  congr 1 with z
  by_cases hz : z ∈ tsupport χ
  · simp [hn z hz, (by simpa using h1 z hz 0 (by simpa) : χ' z = 1)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

namespace IsSmoothApproximation

variable {G G' : ι → Phase d → ℝ}

/-- Sums of smooth approximations. -/
theorem add (hG : IsSmoothApproximation s U l G f) (hG' : IsSmoothApproximation s U l G' g) :
    IsSmoothApproximation s U l (fun i ↦ G i + G' i) (f + g) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  obtain ⟨N, hN⟩ := hG'.exists_bound
  refine ⟨fun i ↦ (hG.contDiff i).add (hG'.contDiff i), ⟨M + N, fun i z ↦
    (abs_add_le _ _).trans (add_le_add (hM i z) (hN i z))⟩, ?_, fun χ hχ ↦ ?_⟩
  · filter_upwards [hG.ae_tendsto, hG'.ae_tendsto] with z h1 h2 using h1.add h2
  have h := (hG.tendsto_velocityNorm χ hχ).add (hG'.tendsto_velocityNorm χ hχ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ ?_
  convert velocityNorm_add_le (F := fun z ↦ χ z * (G i z - f z))
    (G := fun z ↦ χ z * (G' i z - g z)) using 2
  funext z
  simp only [Pi.add_apply]
  ring

/-- Multiples of smooth approximations. -/
theorem const_smul (hG : IsSmoothApproximation s U l G f) (c : ℝ) :
    IsSmoothApproximation s U l (fun i ↦ c • G i) (c • f) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  refine ⟨fun i ↦ (hG.contDiff i).const_smul c, ⟨|c| * M, fun i z ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM i z) (abs_nonneg c)⟩,
    hG.ae_tendsto.mono fun z h ↦ h.const_smul c, fun χ hχ ↦ ?_⟩
  have h := ENNReal.Tendsto.const_mul (hG.tendsto_velocityNorm χ hχ) (.inr (eNorm_ne_top (x := c)))
  rw [mul_zero] at h
  refine h.congr fun i ↦ (velocityNorm_const_smul c _).symm.trans (congrArg _ ?_)
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Reindexing of smooth approximations. -/
theorem comp_tendsto {ι' : Type*} {l' : Filter ι'} (hG : IsSmoothApproximation s U l G f)
    {u : ι' → ι} (hu : Tendsto u l' l) : IsSmoothApproximation s U l' (fun i ↦ G (u i)) f :=
  have ⟨M, hM⟩ := hG.exists_bound
  ⟨fun i ↦ hG.contDiff (u i), ⟨M, fun i ↦ hM (u i)⟩, hG.ae_tendsto.mono fun _ h ↦ h.comp hu,
    fun χ hχ ↦ (hG.tendsto_velocityNorm χ hχ).comp hu⟩

/-- The energies of products with test functions converge. -/
theorem tendsto_mul (hG : IsSmoothApproximation s U l G f)
    (hf : HasLocalVelocityEnergy s U f) (hχ : IsTest U χ) :
    Tendsto (fun i ↦ velocityNorm s fun z ↦ χ z * G i z) l
      (𝓝 (velocityNorm s fun z ↦ χ z * f z)) :=
  tendsto_velocityNorm_of_sub
    (hf.velocityNorm_mul_ne_top χ hχ)
    (by simpa only [Pi.sub_def, mul_sub] using hG.tendsto_velocityNorm χ hχ)

/-- Products of smooth approximations with a bounded smooth function. -/
theorem mul (hG : IsSmoothApproximation s U l G f) {θ : Phase d → ℝ} (hθ : ContDiff ℝ ∞ θ) {M : ℝ}
    (hM : ∀ z, |θ z| ≤ M) :
    IsSmoothApproximation s U l (fun i z ↦ θ z * G i z) fun z ↦ θ z * f z := by
  obtain ⟨N, hN⟩ := hG.exists_bound
  refine ⟨fun i ↦ hθ.mul (hG.contDiff i), ⟨M * N, fun i z ↦ by
    rw [abs_mul]; exact mul_le_mul (hM z) (hN i z) (abs_nonneg _) ((abs_nonneg _).trans (hM z))⟩,
    hG.ae_tendsto.mono fun z h ↦ h.const_mul _, fun χ hχ ↦ ?_⟩
  refine (hG.tendsto_velocityNorm (fun z ↦ χ z * θ z) ⟨hχ.contDiff.mul hθ,
    hχ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans hχ.tsupport_subset⟩).congr
      fun i ↦ ?_
  congr 1 with z
  ring

/-- Functions with a smooth approximation have locally finite energy. -/
theorem hasLocalVelocityEnergy [l.NeBot] (hs : 0 < s) (hs1 : s < 1)
    (hG : IsSmoothApproximation s U l G f) (hf : AEStronglyMeasurable f volume) :
    HasLocalVelocityEnergy s U f := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  refine ⟨hf, ⟨M, hG.ae_tendsto.mono fun z h ↦
    le_of_tendsto h.abs (.of_forall fun i ↦ hM i z)⟩, fun χ hχ ↦ ?_⟩
  obtain ⟨i, hi⟩ := ((hG.tendsto_velocityNorm χ hχ).eventually_lt_const ENNReal.zero_lt_top).exists
  have hχG : ContDiff ℝ ∞ fun z ↦ χ z * G i z := hχ.contDiff.mul (hG.contDiff i)
  have h := velocityNorm_sub_le (s := s) (F := fun z ↦ χ z * G i z)
    (G := fun z ↦ χ z * (G i z - f z))
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨velocityNorm_ne_top_of_contDiff hs hs1
    (hχG.of_le (by simp)) hχ.hasCompactSupport.mul_right, hi.ne⟩) (le_trans (le_of_eq ?_) h)
  congr 1 with z
  simp only [Pi.sub_apply]
  ring

end IsSmoothApproximation

/-- **Compositions with smooth functions**: if `G n → f`, then `β(G n) → β(f)`. -/
theorem IsSmoothApproximation.comp {G : ℕ → Phase d → ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hG : IsSmoothApproximation s U atTop G f) (hf : HasLocalVelocityEnergy s U f) (hU : IsOpen U)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    IsSmoothApproximation s U atTop (fun n z ↦ β (G n z)) fun z ↦ β (f z) := by
  obtain ⟨M, hM⟩ := hG.exists_bound
  have hfM : ∀ᵐ z, |f z| ≤ M := hG.ae_tendsto.mono fun z h ↦
    le_of_tendsto h.abs (.of_forall fun n ↦ hM n z)
  obtain ⟨L, hL⟩ := (hβ.contDiffOn (s := Icc (-M) M)).exists_lipschitzOnWith (by simp)
    (convex_Icc _ _) isCompact_Icc
  obtain ⟨β', hβ', h'⟩ := hL.extend_real
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.continuous.continuousOn
    (s := Icc (-M) M))
  refine ⟨fun n ↦ hβ.comp (hG.contDiff n), ⟨B, fun n z ↦ hB _ (abs_le.1 (hM n z))⟩,
    hG.ae_tendsto.mono fun z h ↦ (hβ.continuous.tendsto _).comp h, fun χ hχ ↦ ?_⟩
  obtain ⟨χ', hχ', -, δ, hδ, h1⟩ :=
    exists_isTest_eq_one_near hχ.hasCompactSupport hU hχ.tsupport_subset
  have h := hχ.tendsto_velocityNorm_mul hs hs1 (tendsto_velocityNorm_comp
    (β := fun _ r ↦ β' r - β' 0) (Fₙ := fun n z ↦ χ' z * G n z) (F := fun z ↦ χ' z * f z)
    (fun _ ↦ by simpa using hβ'.sub (.const (β' 0))) (fun _ ↦ sub_self _)
    (fun _ ↦ tendsto_const_nhds) (hf.velocityNorm_mul_ne_top χ' hχ')
    (fun n ↦ velocityNorm_ne_top_of_contDiff hs hs1 ((hχ'.contDiff.mul (hG.contDiff n)).of_le
      (by simp)) hχ'.hasCompactSupport.mul_right)
    (by simpa only [Pi.sub_def, mul_sub] using hG.tendsto_velocityNorm χ' hχ'))
  refine h.congr fun n ↦ velocityNorm_congr_ae ?_
  have hc := mul_comp_eq fun z hz ↦ by simpa using h1 z hz 0 (by simpa)
  filter_upwards [hfM] with z hz
  rw [h' (abs_le.1 hz), h' (abs_le.1 (hM n z))]
  linear_combination hc β' (G n) z - hc β' f z

end EllipticRegularity.Kinetic.Nonlocal

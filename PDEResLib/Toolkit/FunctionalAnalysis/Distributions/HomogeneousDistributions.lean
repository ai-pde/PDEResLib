import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Homogeneous distributions

Distributions on a finite-dimensional real normed space `V` are modelled as linear functionals on
the test functions `C_c^∞(V)` (`TestFn V`). We define the pullback under dilations
`⟨F ∘ S_r, φ⟩ = r^{−d} ⟨F, φ(·/r)⟩` (`d = dim V`), homogeneity of degree `λ`
(`F ∘ S_r = r^λ F` for all `r > 0`), the Dirac mass (homogeneous of degree `−d`), directional
distributional derivatives (lowering the degree by one), the distribution of a locally integrable
function, and the counterexample `T = (1_{(0,∞)} log x)'` on `ℝ`: `T ∘ S_r = r⁻¹T + r⁻¹ log r δ₀`,
so `T` is not homogeneous although it equals `1_{(0,∞)}(x)/x` away from the origin.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Distrib

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Test functions `C_c^∞(V)`. -/
def TestFn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (V → ℝ) where
  carrier := {φ | HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}
  zero_mem' := ⟨HasCompactSupport.zero, contDiff_zero_fun⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' _ _ hf := ⟨hf.1.smul_left, contDiff_const.smul hf.2⟩

/-- A test function is applied as a function. -/
instance : CoeFun (TestFn V) (fun _ ↦ V → ℝ) := ⟨fun φ ↦ φ.val⟩

/-- Distributions: linear functionals on test functions (continuity is not needed for the
algebraic theory of homogeneity). -/
abbrev Dist (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := TestFn V →ₗ[ℝ] ℝ

omit [FiniteDimensional ℝ V] in
/-- Dilation of a test function: `φ ↦ φ(·/r)`. -/
theorem dilate_mem {r : ℝ} (hr : r ≠ 0) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x ↦ φ (r⁻¹ • x)) ∈ TestFn V := by
  refine ⟨?_, ?_⟩
  · have : (fun x ↦ φ (r⁻¹ • x)) = φ ∘ (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr)) := by
      ext x; simp [Homeomorph.smulOfNeZero]
    rw [this]
    exact hφ.1.comp_homeomorph _
  · exact hφ.2.comp (contDiff_const.smul contDiff_id)

/-- The dilation operator on test functions, `(dilateTest r φ)(x) = φ(x/r)`. -/
noncomputable def dilateTest (r : ℝ) (hr : r ≠ 0) : TestFn V →ₗ[ℝ] TestFn V where
  toFun φ := ⟨fun x ↦ φ.val (r⁻¹ • x), dilate_mem hr φ.property⟩
  map_add' φ ψ := by ext x; simp
  map_smul' a φ := by ext x; simp

omit [FiniteDimensional ℝ V] in
/-- If `r ≠ 0`, then `(dilateTest r hr φ : V → ℝ) x` equals `φ (r⁻¹ • x)`. -/
@[simp] theorem dilateTest_apply (r : ℝ) (hr : r ≠ 0) (φ : TestFn V) (x : V) :
    (dilateTest r hr φ : V → ℝ) x = φ (r⁻¹ • x) := rfl

/-- **Pullback of a distribution under the dilation `S_r(x) = rx`**:
`⟨F ∘ S_r, φ⟩ = r^{−d} ⟨F, φ(·/r)⟩`, `d = dim V`. -/
noncomputable def pullbackScale (r : ℝ) (hr : 0 < r) (F : Dist V) : Dist V :=
  (r ^ (-(Module.finrank ℝ V : ℝ))) • (F ∘ₗ dilateTest r hr.ne')

omit [FiniteDimensional ℝ V] in
/-- The pullback of a distribution under dilation, tested against `φ`. -/
theorem pullbackScale_apply (r : ℝ) (hr : 0 < r) (F : Dist V) (φ : TestFn V) :
    pullbackScale r hr F φ = r ^ (-(Module.finrank ℝ V : ℝ)) * F (dilateTest r hr.ne' φ) := rfl

/-- **Homogeneity of degree `λ`**: `F ∘ S_r = r^λ F` for every `r > 0`. -/
def IsHomogeneous (lam : ℝ) (F : Dist V) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r, pullbackScale r hr F = (r ^ lam) • F

/-- The Dirac mass at the origin. -/
def dirac : Dist V where
  toFun φ := φ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V] in
/-- `dirac φ` equals `φ 0`. -/
@[simp] theorem dirac_apply (φ : TestFn V) : dirac φ = φ 0 := rfl

omit [FiniteDimensional ℝ V] in
/-- **`δ₀` is homogeneous of degree `−d`.** -/
theorem dirac_isHomogeneous : IsHomogeneous (-(Module.finrank ℝ V : ℝ)) (dirac : Dist V) := by
  intro r hr
  ext φ
  simp [pullbackScale_apply, dirac_apply, dilateTest_apply, LinearMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ V] in
/-- The directional derivative `x ↦ Dφ(x) v` of a test function is a test function. -/
theorem dirDeriv_mem (v : V) {φ : V → ℝ} (hφ : φ ∈ TestFn V) :
    (fun x ↦ fderiv ℝ φ x v) ∈ TestFn V :=
  ⟨hφ.1.fderiv_apply ℝ v, (hφ.2.fderiv_right le_rfl).clm_apply contDiff_const⟩

/-- Directional derivative of test functions as a linear map. -/
noncomputable def dirDerivTest (v : V) : TestFn V →ₗ[ℝ] TestFn V where
  toFun φ := ⟨fun x ↦ fderiv ℝ φ.val x v, dirDeriv_mem v φ.property⟩
  map_add' φ ψ := by
    apply Subtype.ext; funext x
    have hφd := φ.property.2.differentiable (by decide)
    have hψd := ψ.property.2.differentiable (by decide)
    change fderiv ℝ (φ.val + ψ.val) x v = fderiv ℝ φ.val x v + fderiv ℝ ψ.val x v
    rw [fderiv_add hφd.differentiableAt hψd.differentiableAt]; rfl
  map_smul' a φ := by
    apply Subtype.ext; funext x
    have hφd := φ.property.2.differentiable (by decide)
    change fderiv ℝ (a • φ.val) x v = a • fderiv ℝ φ.val x v
    rw [fderiv_const_smul hφd.differentiableAt]; rfl

/-- **Distributional directional derivative** `⟨∂_v F, φ⟩ = −⟨F, ∂_v φ⟩`. -/
noncomputable def dirDeriv (v : V) (F : Dist V) : Dist V := -(F ∘ₗ dirDerivTest v)

omit [FiniteDimensional ℝ V] in
/-- The directional derivative of a distribution, tested against `φ`. -/
theorem dirDeriv_apply (v : V) (F : Dist V) (φ : TestFn V) :
    dirDeriv v F φ = -F (dirDerivTest v φ) := rfl

omit [FiniteDimensional ℝ V] in
/-- Dilation and differentiation of test functions: `∂_v[φ(·/r)] = r⁻¹ (∂_vφ)(·/r)`. -/
theorem dirDerivTest_dilateTest (v : V) (r : ℝ) (hr : r ≠ 0) (φ : TestFn V) :
    dirDerivTest v (dilateTest r hr φ) = r⁻¹ • dilateTest r hr (dirDerivTest v φ) := by
  apply Subtype.ext; funext x
  change fderiv ℝ (fun x ↦ (φ : V → ℝ) (r⁻¹ • x)) x v = r⁻¹ * fderiv ℝ (φ : V → ℝ) (r⁻¹ • x) v
  rw [fderiv_comp_smul]
  rfl

omit [FiniteDimensional ℝ V] in
/-- **Scaling rule (3)**: `∂_v (F ∘ S_r) = r (∂_v F) ∘ S_r`. -/
theorem dirDeriv_pullbackScale (v : V) (r : ℝ) (hr : 0 < r) (F : Dist V) :
    dirDeriv v (pullbackScale r hr F) = r • pullbackScale r hr (dirDeriv v F) := by
  ext φ
  simp only [dirDeriv_apply, pullbackScale_apply, LinearMap.smul_apply, smul_eq_mul,
    dirDerivTest_dilateTest, map_smul]
  field_simp

omit [FiniteDimensional ℝ V] in
/-- **Derivatives lower the degree by one**: if `F` is homogeneous of degree `λ`, then `∂_v F` is
homogeneous of degree `λ − 1`. -/
theorem IsHomogeneous.dirDeriv {lam : ℝ} {F : Dist V} (h : IsHomogeneous lam F) (v : V) :
    IsHomogeneous (lam - 1) (Distrib.dirDeriv v F) := by
  intro r hr
  have h1 := dirDeriv_pullbackScale v r hr F
  rw [h r hr] at h1
  ext φ
  have h2 := LinearMap.congr_fun h1 φ
  simp only [Distrib.dirDeriv_apply, LinearMap.smul_apply, smul_eq_mul] at h2 ⊢
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  linarith

omit [FiniteDimensional ℝ V] in
/-- Iterated derivatives `∂^α` along a list of directions lower the degree by `|α|`. -/
theorem IsHomogeneous.iterate_dirDeriv {lam : ℝ} {F : Dist V} (h : IsHomogeneous lam F)
    (vs : List V) :
    IsHomogeneous (lam - vs.length) (vs.foldr Distrib.dirDeriv F) := by
  induction vs with
  | nil => simpa using h
  | cons v vs ih => simpa [sub_add_eq_sub_sub] using ih.dirDeriv v

/-! ### Distributions of locally integrable functions, and the counterexample on `ℝ` -/

variable [MeasureSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
/-- If `g` is locally integrable and `φ` is a test function, then `g φ` is integrable. -/
private theorem integrable_mul_testFn {g : V → ℝ} (hg : LocallyIntegrable g volume)
    (φ : TestFn V) : Integrable fun x ↦ g x * φ x := by
  simpa using hg.integrable_smul_right_of_hasCompactSupport φ.2.2.continuous φ.2.1

/-- The distribution `⟨T_g, φ⟩ = ∫ g φ` of a locally integrable `g`. -/
noncomputable def ofLocallyIntegrable (g : V → ℝ) (hg : LocallyIntegrable g volume) : Dist V where
  toFun φ := ∫ x, g x * φ x
  map_add' φ ψ := by
    change ∫ x, g x * (φ.val x + ψ.val x) = (∫ x, g x * φ.val x) + ∫ x, g x * ψ.val x
    simp_rw [mul_add]
    exact integral_add (integrable_mul_testFn hg φ) (integrable_mul_testFn hg ψ)
  map_smul' a φ := by
    change ∫ x, g x * (a * φ.val x) = a * ∫ x, g x * φ.val x
    simp_rw [mul_left_comm _ a]
    exact integral_const_mul a _

omit [FiniteDimensional ℝ V] in
/-- The distribution of a locally integrable function, tested against `φ`. -/
theorem ofLocallyIntegrable_apply (g : V → ℝ) (hg : LocallyIntegrable g volume) (φ : TestFn V) :
    ofLocallyIntegrable g hg φ = ∫ x, g x * φ x := rfl

/-- `g(x) = 1_{(0,∞)}(x) log x` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_indicator_log :
    LocallyIntegrable (fun x : ℝ ↦ if 0 < x then Real.log x else 0) volume := by
  have heq : (fun x : ℝ ↦ if 0 < x then Real.log x else 0) = Set.indicator (Ioi 0) Real.log := by
    ext x; simp [Set.indicator_apply, mem_Ioi]
  have hlog : LocallyIntegrable Real.log := locallyIntegrable_iff.2 fun K hK ↦
    ((intervalIntegrable_iff' (by simp)).1 intervalIntegral.intervalIntegrable_log').mono_set
      (hK.isBounded.subset_Icc_sInf_sSup.trans Icc_subset_uIcc)
  exact heq ▸ hlog.indicator measurableSet_Ioi

/-- The Heaviside function is locally integrable. -/
theorem locallyIntegrable_heaviside :
    LocallyIntegrable (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) volume := by
  have : (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) = Set.indicator (Ioi 0) 1 := by
    ext x; simp [Set.indicator_apply, mem_Ioi]
  rw [this]
  exact (locallyIntegrable_const 1).indicator measurableSet_Ioi

/-- `T := (1_{(0,∞)} log x)'` in the sense of distributions on `ℝ`. -/
noncomputable def logDeriv : Dist ℝ :=
  dirDeriv 1 (ofLocallyIntegrable _ locallyIntegrable_indicator_log)

/-- The derivative of the Heaviside function is the Dirac mass at `0`. -/
theorem dirDeriv_heaviside :
    dirDeriv 1 (ofLocallyIntegrable _ locallyIntegrable_heaviside) = (dirac : Dist ℝ) := by
  ext φ
  have hd : ∀ y, dirDerivTest 1 φ y = deriv (φ : ℝ → ℝ) y := fun y ↦ fderiv_apply_one_eq_deriv
  have h := φ.2.1.integral_Ioi_deriv_eq (φ.2.2.of_le (by simp)) 0
  rw [← integral_indicator measurableSet_Ioi] at h
  simp only [dirDeriv_apply, ofLocallyIntegrable_apply, dirac_apply, hd, ite_mul, one_mul, zero_mul]
  exact neg_eq_iff_eq_neg.2 h

/-- **Scaling of `g = 1_{(0,∞)} log`**: `g ∘ S_r = g + (log r) H` as distributions, i.e.
`⟨g ∘ S_r, φ⟩ = ⟨g, φ⟩ + log r ⟨H, φ⟩`. -/
private lemma indicator_log_mul {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (if 0 < r * y then Real.log (r * y) else 0) =
    (if 0 < y then Real.log y else 0) + Real.log r * (if 0 < y then (1 : ℝ) else 0) := by
  by_cases hy : 0 < y
  · simp only [hy, mul_pos hr hy, ite_true, mul_one, Real.log_mul hr.ne' hy.ne', add_comm]
  · have hny : ¬(0 < y) := hy
    have hry : ¬(0 < r * y) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hy))
    simp only [hny, hry, ite_false, mul_zero, add_zero]

/-- Under dilation by `r`, the distribution of the cut-off logarithm changes by `log r` times the
Heaviside function. -/
theorem pullbackScale_indicator_log (r : ℝ) (hr : 0 < r) :
    pullbackScale r hr (ofLocallyIntegrable _ locallyIntegrable_indicator_log) =
      ofLocallyIntegrable _ locallyIntegrable_indicator_log +
        (Real.log r) • ofLocallyIntegrable _ locallyIntegrable_heaviside := by
  ext φ
  simp only [pullbackScale_apply, ofLocallyIntegrable_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, Module.finrank_self, Nat.cast_one, dilateTest_apply]
  -- `∫ g(x) φ(r⁻¹ x) dx = r ∫ g(r y) φ(y) dy`
  have key := Measure.integral_comp_inv_mul_left
    (fun y ↦ (if 0 < r * y then Real.log (r * y) else 0) * (φ : ℝ → ℝ) y) r
  simp only [mul_inv_cancel_left₀ hr.ne', abs_of_pos hr, smul_eq_mul] at key
  rw [key, Real.rpow_neg_one, inv_mul_cancel_left₀ hr.ne']
  simp_rw [indicator_log_mul hr, add_mul, mul_assoc]
  rw [integral_add (integrable_mul_testFn locallyIntegrable_indicator_log φ)
    ((integrable_mul_testFn locallyIntegrable_heaviside φ).const_mul _), integral_const_mul]

/-- **Identity (5)**: `T ∘ S_r = r⁻¹ T + r⁻¹ (log r) δ₀`. -/
theorem pullbackScale_logDeriv (r : ℝ) (hr : 0 < r) :
    pullbackScale r hr logDeriv = r⁻¹ • logDeriv + (r⁻¹ * Real.log r) • (dirac : Dist ℝ) := by
  ext φ
  have h1 := LinearMap.congr_fun (dirDeriv_pullbackScale 1 r hr
    (ofLocallyIntegrable _ locallyIntegrable_indicator_log)) φ
  have hH := LinearMap.congr_fun dirDeriv_heaviside φ
  rw [pullbackScale_indicator_log] at h1
  simp only [logDeriv, dirDeriv_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    dirac_apply] at h1 hH ⊢
  rw [← hH]
  field_simp
  linarith

/-- For a test function `φ` vanishing near `0`, `x ↦ 1_{(0,∞)}(x) φ(x)/x` is continuous. -/
private theorem continuous_indicator_inv_mul {φ : TestFn ℝ}
    (hφ : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ)) :
    Continuous fun x ↦ (if 0 < x then x⁻¹ else 0) * φ x := by
  refine continuous_of_tsupport fun x hx ↦ ?_
  have hx0 : x ≠ 0 := fun h ↦ hφ (h ▸ tsupport_mul_subset_right hx)
  refine ContinuousAt.mul ?_ φ.2.2.continuous.continuousAt
  rcases hx0.lt_or_gt with h | h
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_lt_nhds h).mono fun y hy ↦ (ite_eq_right hy.not_gt).symm)
  · exact (continuousAt_inv₀ hx0).congr
      ((eventually_gt_nhds h).mono fun y hy ↦ (ite_eq_left hy).symm)

/-- Away from the origin `T` is the function `1_{(0,∞)}(x)/x`:
`⟨T, φ⟩ = ∫_0^∞ φ(x)/x dx` for test functions vanishing near `0`. -/
theorem logDeriv_apply_of_tsupport {φ : TestFn ℝ} (hφ : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ)) :
    logDeriv φ = ∫ x, (if 0 < x then x⁻¹ else 0) * φ x := by
  have hint := integrable_mul_testFn locallyIntegrable_indicator_log
  have hinv := (continuous_indicator_inv_mul hφ).integrable_of_hasCompactSupport (μ := volume)
    φ.2.1.mul_left
  -- `1_{(0,∞)} log · φ` is differentiable everywhere, so its derivative has integral zero
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ (if 0 < x then Real.log x else 0) * φ x)
      ((if 0 < x then x⁻¹ else 0) * φ x +
        (if 0 < x then Real.log x else 0) * dirDerivTest 1 φ x) x := by
    have hd : HasDerivAt φ (dirDerivTest 1 φ x) x :=
      (φ.2.2.differentiable (by simp) x).hasFDerivAt.hasDerivAt
    rcases lt_trichotomy x 0 with h | rfl | h
    · refine HasDerivAt.mul ?_ hd
      rw [ite_eq_right h.not_gt]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun y hy ↦ ite_eq_right hy.not_gt)
    · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hφ).mono fun y hy ↦ by simp [hy])
    · refine HasDerivAt.mul ?_ hd
      rw [ite_eq_left h]
      exact (Real.hasDerivAt_log h.ne').congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun y hy ↦ ite_eq_left hy)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hinv.add (hint _)) (hint φ)
  rw [integral_add hinv (hint _)] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- There is a test function supported in `(0, ∞)` with `⟨T, φ⟩ ≠ 0`, so `T` is not a multiple
of `δ₀`. -/
theorem exists_testFn_logDeriv_ne_zero :
    ∃ φ : TestFn ℝ, (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) ∧ logDeriv φ ≠ 0 := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩
  let φ : TestFn ℝ := ⟨f, f.hasCompactSupport, f.contDiff⟩
  have hφ : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := by
    change (0 : ℝ) ∉ tsupport f
    rw [f.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
    norm_num
  refine ⟨φ, hφ, ?_⟩
  rw [logDeriv_apply_of_tsupport hφ]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 3 / 2)
    (continuous_indicator_inv_mul hφ) φ.2.1.mul_left (fun x ↦ ?_) ?_).ne'
  · exact mul_nonneg (by split_ifs <;> positivity) f.nonneg
  · have : f (3 / 2) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    simp [φ, this]

/-- **`T` is not homogeneous** (of any degree). -/
theorem not_isHomogeneous_logDeriv : ¬ ∃ lam : ℝ, IsHomogeneous lam logDeriv := by
  intro ⟨lam, hlam⟩
  -- From homogeneity and the pullback formula:
  -- r^lam • T = r⁻¹ • T + (r⁻¹ log r) • δ₀
  -- ⟹ (r^lam − r⁻¹) T(φ) = (r⁻¹ log r) φ(0)
  have key : ∀ (r : ℝ) (hr : 0 < r) (φ : TestFn ℝ),
      (r ^ lam - r⁻¹) * logDeriv φ = (r⁻¹ * Real.log r) * (φ : ℝ → ℝ) 0 := by
    intro r hr φ
    have h := LinearMap.congr_fun ((hlam r hr).symm.trans (pullbackScale_logDeriv r hr)) φ
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, dirac_apply] at h
    linarith
  obtain rfl | hne := eq_or_ne lam (-1)
  · -- Case λ = −1: key gives 0 = (r⁻¹ log r) φ(0)
    -- Take r = 2, φ = bump at 0 with φ(0) = 1: contradiction since 2⁻¹ log 2 > 0
    let g : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by positivity, by norm_num⟩
    have hk := key 2 two_pos ⟨(g : ℝ → ℝ), g.hasCompactSupport, g.contDiff⟩
    simp only [g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le),
      mul_one, Real.rpow_neg_one, sub_self, zero_mul] at hk
    linarith [mul_pos (inv_pos.mpr two_pos) (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  · -- Case λ ≠ −1: take φ with 0 ∉ tsupport, so φ(0) = 0
    -- ⟹ (2^λ − 2⁻¹) T(φ) = 0 with 2^λ ≠ 2⁻¹ ⟹ T(φ) = 0. Contradicts ∃ φ, T(φ) ≠ 0.
    obtain ⟨φ, hφts, hφne⟩ := exists_testFn_logDeriv_ne_zero
    have hφ0 : (φ : ℝ → ℝ) 0 = 0 := image_eq_zero_of_notMem_tsupport hφts
    have hk := key 2 two_pos φ
    rw [hφ0, mul_zero] at hk
    have h2ne : (2 : ℝ) ^ lam - 2⁻¹ ≠ 0 := fun heq ↦ hne
      ((Real.rpow_right_inj two_pos (by norm_num)).1 (by rw [Real.rpow_neg_one]; linarith))
    exact hφne ((mul_eq_zero.mp hk).resolve_left h2ne)

end Distrib

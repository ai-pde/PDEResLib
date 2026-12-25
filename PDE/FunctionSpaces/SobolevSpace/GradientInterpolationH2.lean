import PDE.FunctionSpaces.SobolevSpace.LaplacianHessianIdentity
import PDE.FunctionSpaces.SobolevSpace.PoincareInequalityL2
import PDE.FunctionSpaces.SobolevSpace.TestFunctionsDenseWkp
import Mathlib.Algebra.Order.Chebyshev

/-!
# The gradient interpolation inequality `∫|Du|² ≤ ‖u‖_{L²} ‖D²u‖_{L²}` on `H²₀(U)`

For a test function `φ ∈ C_c^∞(U)`, one integration by parts gives `∫ (∂ᵢφ)² = −∫ φ ∂ᵢᵢφ`, so
`∫ |Dφ|² = −∫ φ Δφ ≤ ‖φ‖_{L²} ‖Δφ‖_{L²}` by Cauchy–Schwarz, and `‖Δφ‖²_{L²} = Σᵢⱼ ‖∂ᵢⱼφ‖²_{L²}`
(`Sobolev.norm_weakLaplacian_sq`). Both sides are continuous in the `H²` norm, so the inequality
extends to the closure `H²₀(U) = W₀^{2,2}(U)`, with constant exactly `1`:

  `Σᵢ ‖∂ᵢu‖²_{L²(U)} ≤ ‖u‖_{L²(U)} · (Σᵢⱼ ‖∂ᵢⱼu‖²_{L²(U)})^{1/2}`.

## Main declarations

* `Sobolev.grad u i` — the first weak partial `∂ᵢu ∈ L²(U)` of `u ∈ H²(U)`;
* `Sobolev.testElemH2` — a test function `φ ∈ C_c^∞(U)` as an element of `H²(U)`;
* `Sobolev.sum_norm_grad_sq_le_norm_mul_norm_laplacian` — `Σᵢ‖∂ᵢu‖² ≤ ‖u‖ ‖Δu‖` on `H²₀(U)`;
* `Sobolev.sum_norm_grad_sq_le_norm_mul_sqrt_hess` — `Σᵢ‖∂ᵢu‖² ≤ ‖u‖ (Σᵢⱼ‖∂ᵢⱼu‖²)^{1/2}` on
  `H²₀(U)`;
* `Sobolev.integral_sum_sq_fderiv_le` — the classical form for `φ ∈ C_c^∞(U)`:
  `∫ Σᵢ (∂ᵢφ)² ≤ (∫ φ²)^{1/2} (∫ Σᵢⱼ (∂ᵢⱼφ)²)^{1/2}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
open PDE.Background.FunctionalAnalysis.TestFunctionPairingND

namespace Sobolev

variable {d : ℕ+} {U : Set (Fin d → ℝ)} {hU : IsOpen U}

theorem one_le_two_pnat : ((1 : ℕ+) : ℕ) ≤ 2 := by decide

/-- The first weak partial `∂ᵢu ∈ L²(U)` of `u ∈ H²(U)`. -/
noncomputable def grad (u : WkpU d 2 2 U hU) (i : Fin d) : Lp ℝ 2 (μU d U) :=
  WkpU.derivtoLp u 1 one_le_two_pnat (fun _ => i)

/-- For `u ∈ W^{k,p}(U)` (`k ≥ 1`) with a `C_c^∞(U)` representative `φ`, the first weak partial
`∂ᵢu` is the classical partial `∂ᵢφ` a.e. on `U`. -/
theorem weakDeriv_one_ae_eq_classical_of_repr' {k : ℕ} {p : ℝ≥0∞} (hU : IsOpen U)
    {u : WkpU d k p U hU} (hk : ((1 : ℕ+) : ℕ) ≤ k) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv u 1 hk (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  set s : Fin 1 → Fin d := fun _ => i
  have hIs0 := isWeakMultiDerivU_contClass hU hφ1 s
  have hF_eq : ((contClass (U := U) hφ1.continuous : (Fin d → ℝ) →ₘ[μU d U] ℝ) :
      (Fin d → ℝ) → ℝ) =ᵐ[μU d U] (u.val : (Fin d → ℝ) → ℝ) :=
    (contClass_coe _).trans hrep.symm
  have hIs : IsWeakMultiDerivU U s u.val (contClass (U := U) (continuous_derivAlong hφ1 s)) := by
    intro ψ hψ
    rw [← hIs0 ψ hψ]
    exact integral_congr_ae (hF_eq.mono fun x hx => by simp only [hx])
  have huniq := WeakmultiderivU_unique hU s u.val (WkpU.hasWeakDeriv u 1 hk s) _ hIs
  refine huniq.trans ((contClass_coe _).trans (.of_forall fun x => ?_))
  exact derivAlong_eq_partialDeriv φ i x

/-- For `u ∈ H²(U)` with a `C_c^∞(U)` representative `φ`, the first weak partial `∂ᵢu` is the
classical partial `∂ᵢφ` a.e. on `U`. -/
theorem weakDeriv_one_ae_eq_classical_of_repr (hU : IsOpen U) {u : WkpU d 2 2 U hU}
    {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    (WkpU.weakDeriv u 1 one_le_two_pnat (fun _ => i) : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      fun x => fderiv ℝ φ x (Pi.single i 1) :=
  weakDeriv_one_ae_eq_classical_of_repr' hU one_le_two_pnat hφ hrep i

/-- Outside `U`, every derivative of a test function `φ ∈ C_c^∞(U)` vanishes. -/
theorem iteratedFDeriv_eq_zero_of_notMem {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (s : Fin n → Fin d) {x : Fin d → ℝ} (hx : x ∉ U) :
    iteratedFDeriv ℝ n φ x (unitSeq s) = 0 := by
  exact image_eq_zero_of_notMem_tsupport (f := fun x => iteratedFDeriv ℝ n φ x (unitSeq s))
    (x := x) fun h => hx ((FderivCcinfty s hφ).2.1 h)

theorem fderiv_eq_zero_of_notMem {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (i : Fin d)
    {x : Fin d → ℝ} (hx : x ∉ U) : fderiv ℝ φ x (Pi.single i 1) = 0 := by
  have h := iteratedFDeriv_eq_zero_of_notMem hφ (fun _ : Fin 1 => i) hx
  rw [iteratedFDeriv_one_apply] at h
  simpa [unitSeq] using h

/-! ### Norms of the components of a test-function element -/

/-- `‖∂ᵢu‖²_{L²(U)} = ∫ (∂ᵢφ)²` for `u ∈ H²(U)` with representative `φ ∈ C_c^∞(U)`. -/
theorem norm_grad_sq_eq_of_repr {u : WkpU d 2 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    ‖grad u i‖ ^ 2 = ∫ x, (fderiv ℝ φ x (Pi.single i 1)) ^ 2 :=
  norm_sq_eq_integral_of_ae_eq
    ((WkpU.weakDeriv_memLp u 1 one_le_two_pnat (fun _ => i)).coeFn_toLp.trans
      (weakDeriv_one_ae_eq_classical_of_repr hU hφ hrep i))
    (fun _ hx => fderiv_eq_zero_of_notMem hφ i hx)

/-- `‖u‖²_{L²(U)} = ∫ φ²` for `u ∈ H²(U)` with representative `φ ∈ C_c^∞(U)`. -/
theorem norm_toLp_sq_eq_of_repr {u : WkpU d 2 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) :
    ‖WkpU.toLp u‖ ^ 2 = ∫ x, φ x ^ 2 :=
  norm_sq_eq_integral_of_ae_eq ((WkpU.memLp u).coeFn_toLp.trans hrep)
    (fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.1 h))

/-- `‖∂ᵢⱼu‖²_{L²(U)} = ∫ (∂ᵢⱼφ)²` for `u ∈ H²(U)` with representative `φ ∈ C_c^∞(U)`. -/
theorem norm_hess_sq_eq_of_repr {u : WkpU d 2 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i j : Fin d) :
    ‖hess u i j‖ ^ 2 = ∫ x, (iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j))) ^ 2 :=
  norm_sq_eq_integral_of_ae_eq
    ((WkpU.weakDeriv_memLp u 2 le_rfl (pair i j)).coeFn_toLp.trans
      (weakDeriv_two_ae_eq_classical_of_repr hU hφ hrep (pair i j)))
    (fun _ hx => iteratedFDeriv_eq_zero_of_notMem hφ (pair i j) hx)

/-! ### The inequality for test-function representatives -/

/-- **Classical integration by parts**: `∫ (∂ᵢφ)² = −∫ φ ∂ᵢᵢφ` for `φ ∈ C_c^∞(U)`. -/
theorem integral_sq_fderiv_eq_neg {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (i : Fin d) :
    ∫ x, (fderiv ℝ φ x (Pi.single i 1)) ^ 2 =
      - ∫ x, φ x * iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) := by
  obtain ⟨hφc, _, hφs⟩ := id hφ
  have hω : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set ei : Fin d → ℝ := Pi.single i 1
  set φi : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x ei with hφi
  have hφi1 : ContDiff ℝ 1 φi := ((hφs.fderiv_right hω).clm_apply contDiff_const).of_le h1
  have hφic : HasCompactSupport φi := hasCompactSupport_dirDeriv hφc ei
  have h2 : ∀ x, iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) = fderiv ℝ φi x ei := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hφs 1, iteratedFDeriv_one_apply]
    simp [unitSeq, pair, Fin.init, Fin.last, φi, ei]
  have hibp := integral_mul_dirDeriv_eq_neg (μ := volume) isOpen_univ (hφs.of_le h1).contDiffOn hφi1 hφic
    (Set.subset_univ _) ei
  simp_rw [h2]
  rw [hibp, neg_neg]
  congr 1; ext x; simp [φi, sq]

/-- `⟪u, ∂ᵢᵢu⟫_{L²(U)} = ∫ φ ∂ᵢᵢφ` for `u ∈ H²(U)` with representative `φ ∈ C_c^∞(U)`, directly
from the defining identity of the weak second derivative tested against `φ` itself. -/
theorem inner_toLp_hess_eq_of_repr {u : WkpU d 2 2 U hU} {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) (hrep : ⇑u =ᵐ[μU d U] φ) (i : Fin d) :
    inner ℝ (WkpU.toLp u) (hess u i i) = ∫ x, φ x * iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) := by
  have htoLp_ae : (WkpU.toLp u : (Fin d → ℝ) → ℝ) =ᵐ[μU d U] φ :=
    (WkpU.memLp u).coeFn_toLp.trans hrep
  have hhess_ae : (hess u i i : (Fin d → ℝ) → ℝ) =ᵐ[μU d U]
      (WkpU.weakDeriv u 2 le_rfl (pair i i) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp u 2 le_rfl (pair i i)).coeFn_toLp
  have hspec := WeakmultiderivU_spec U u.val (pair i i) (WkpU.hasWeakDeriv u 2 le_rfl (pair i i))
    φ hφ
  rw [L2.inner_def]
  simp_rw [Real.inner_apply]
  calc ∫ x, (WkpU.toLp u : (Fin d → ℝ) → ℝ) x * (hess u i i : (Fin d → ℝ) → ℝ) x ∂μU d U
      = ∫ x, φ x • (WkpU.weakDeriv u 2 le_rfl (pair i i) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        refine integral_congr_ae ?_
        filter_upwards [htoLp_ae, hhess_ae] with x h1 h2
        rw [h1, h2, smul_eq_mul]
    _ = ∫ x, (u.val : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) ∂μU d U := by
        rw [hspec]
        simp only [WkpU.weakDeriv, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_smul]
        rfl
    _ = ∫ x, φ x • iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) ∂μU d U := by
        refine integral_congr_ae (hrep.mono fun x hx => ?_)
        change (u.val : (Fin d → ℝ) → ℝ) x = φ x at hx
        simp only [hx]
    _ = ∫ x, φ x • iteratedFDeriv ℝ 2 φ x (unitSeq (pair i i)) :=
        integral_muU_eq_volume_of_Cc hU hφ _
    _ = _ := by simp_rw [smul_eq_mul]

/-- **`Σᵢ‖∂ᵢu‖² = −⟪u, Δu⟫`** for `u ∈ H²(U)` with a `C_c^∞(U)` representative. -/
theorem sum_norm_grad_sq_eq_neg_inner_of_baseSet {u : WkpU d 2 2 U hU}
    (hu : u ∈ WkpU0.baseSet d 2 2 U hU) :
    ∑ i, ‖grad u i‖ ^ 2 = - inner ℝ (WkpU.toLp u) (weakLaplacian u) := by
  obtain ⟨φ, hφ, hrep⟩ := hu
  rw [weakLaplacian, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_grad_sq_eq_of_repr hφ hrep, integral_sq_fderiv_eq_neg hφ,
    inner_toLp_hess_eq_of_repr hφ hrep]

/-- The inequality `Σᵢ‖∂ᵢu‖² ≤ ‖u‖ ‖Δu‖` for `u ∈ H²(U)` with a `C_c^∞(U)` representative. -/
theorem sum_norm_grad_sq_le_of_baseSet {u : WkpU d 2 2 U hU}
    (hu : u ∈ WkpU0.baseSet d 2 2 U hU) :
    ∑ i, ‖grad u i‖ ^ 2 ≤ ‖WkpU.toLp u‖ * ‖weakLaplacian u‖ := by
  rw [sum_norm_grad_sq_eq_neg_inner_of_baseSet hu]
  calc - inner ℝ (WkpU.toLp u) (weakLaplacian u) ≤ |inner ℝ (WkpU.toLp u) (weakLaplacian u)| := neg_le_abs _
    _ ≤ ‖WkpU.toLp u‖ * ‖weakLaplacian u‖ := abs_real_inner_le_norm _ _

/-! ### Continuity of the components in the `H²` norm -/

theorem continuous_grad (i : Fin d) : Continuous (fun u : WkpU d 2 2 U hU => grad u i) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc ‖grad v i - grad u i‖ = ‖grad (v - u) i‖ := by
        simp only [grad]; exact congrArg norm (WkpU.derivToLp_sub v u 1 one_le_two_pnat _).symm
    _ ≤ ‖v - u‖ := WkpU.norm_derivtoLp_le _ _ _ _
    _ < ε := hv

theorem continuous_hess (i j : Fin d) : Continuous (fun u : WkpU d 2 2 U hU => hess u i j) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc ‖hess v i j - hess u i j‖ = ‖hess (v - u) i j‖ := by
        simp only [hess]; exact congrArg norm (WkpU.derivToLp_sub v u 2 le_rfl (pair i j)).symm
    _ ≤ ‖v - u‖ := WkpU.norm_derivtoLp_le _ _ _ _
    _ < ε := hv

theorem continuous_weakLaplacian : Continuous (fun u : WkpU d 2 2 U hU => weakLaplacian u) :=
  continuous_finsetSum _ fun i _ => continuous_hess i i

theorem continuous_toLp_H2 : Continuous (fun u : WkpU d 2 2 U hU => WkpU.toLp u) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc ‖WkpU.toLp v - WkpU.toLp u‖ = ‖WkpU.toLp (v - u)‖ := by rw [WkpU.toLp_sub]
    _ ≤ ‖v - u‖ := WkpU.norm_toLp_le _
    _ < ε := hv

/-! ### The inequality on `H²₀(U)` -/

/-- **`Σᵢ ‖∂ᵢu‖²_{L²} ≤ ‖u‖_{L²} ‖Δu‖_{L²}` on `H²₀(U)`.** -/
theorem sum_norm_grad_sq_le_norm_mul_norm_laplacian {u : WkpU d 2 2 U hU}
    (hu : u ∈ WkpU0 d 2 2 U hU) :
    ∑ i, ‖grad u i‖ ^ 2 ≤ ‖WkpU.toLp u‖ * ‖weakLaplacian u‖ := by
  have hclosed : IsClosed {v : WkpU d 2 2 U hU |
      ∑ i, ‖grad v i‖ ^ 2 ≤ ‖WkpU.toLp v‖ * ‖weakLaplacian v‖} :=
    isClosed_le
      (continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_grad i)).pow 2)
      ((continuous_norm.comp continuous_toLp_H2).mul
        (continuous_norm.comp continuous_weakLaplacian))
  exact closure_minimal (fun v hv => sum_norm_grad_sq_le_of_baseSet hv) hclosed hu

/-- **Gradient interpolation on `H²₀(U)`**:
`Σᵢ ‖∂ᵢu‖²_{L²} ≤ ‖u‖_{L²} (Σᵢⱼ ‖∂ᵢⱼu‖²_{L²})^{1/2}`, i.e. `∫|Du|² ≤ ‖u‖_{L²} ‖D²u‖_{L²}`. -/
theorem sum_norm_grad_sq_le_norm_mul_sqrt_hess {u : WkpU d 2 2 U hU}
    (hu : u ∈ WkpU0 d 2 2 U hU) :
    ∑ i, ‖grad u i‖ ^ 2 ≤ ‖WkpU.toLp u‖ * Real.sqrt (∑ i, ∑ j, ‖hess u i j‖ ^ 2) := by
  rw [← norm_weakLaplacian_sq hu, Real.sqrt_sq (norm_nonneg _)]
  exact sum_norm_grad_sq_le_norm_mul_norm_laplacian hu

/-! ### Test functions as elements of `H²(U)`, and the classical inequality -/

/-- A test function `φ ∈ C_c^∞(U)` as an element of `H²(U)`. -/
noncomputable def testElemH2 (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    WkpU d 2 2 U hU :=
  ⟨contClass (U := U) hφ.2.2.continuous, mem_W22_of_ae_eq_Cc hU hφ (contClass_coe _)⟩

theorem testElemH2_coe (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    ⇑(testElemH2 hU hφ) =ᵐ[μU d U] φ :=
  contClass_coe hφ.2.2.continuous

theorem testElemH2_mem_baseSet (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testElemH2 hU hφ ∈ WkpU0.baseSet d 2 2 U hU :=
  ⟨φ, hφ, testElemH2_coe hU hφ⟩

theorem testElemH2_mem_WkpU0 (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) :
    testElemH2 hU hφ ∈ WkpU0 d 2 2 U hU := by
  show testElemH2 hU hφ ∈ closure (WkpU0.baseSet d 2 2 U hU)
  exact subset_closure (testElemH2_mem_baseSet hU hφ)

/-- **Classical gradient interpolation for test functions** (sum-of-integrals form):
`Σᵢ ∫ (∂ᵢφ)² ≤ (∫ φ²)^{1/2} (Σᵢⱼ ∫ (∂ᵢⱼφ)²)^{1/2}` for `φ ∈ C_c^∞(U)`. -/
theorem sum_integral_sq_fderiv_le (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    ∑ i, ∫ x, (fderiv ℝ φ x (Pi.single i 1)) ^ 2 ≤
      Real.sqrt (∫ x, φ x ^ 2) *
        Real.sqrt (∑ i, ∑ j, ∫ x, (iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j))) ^ 2) := by
  have h := sum_norm_grad_sq_le_norm_mul_sqrt_hess (testElemH2_mem_WkpU0 hU hφ)
  have hrep := testElemH2_coe hU hφ
  simp_rw [norm_grad_sq_eq_of_repr hφ hrep, norm_hess_sq_eq_of_repr hφ hrep] at h
  rwa [← Real.sqrt_sq (norm_nonneg (WkpU.toLp (testElemH2 hU hφ))),
    norm_toLp_sq_eq_of_repr hφ hrep] at h

theorem integrable_sq_fderiv {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U) (i : Fin d) :
    Integrable (fun x => (fderiv ℝ φ x (Pi.single i 1)) ^ 2) := by
  have h1 : ContDiff ℝ 1 φ := hφ.2.2.of_le (by exact_mod_cast le_top)
  have hc : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (contDiff_dirDeriv (n := 0) h1 _).continuous
  have hcs : HasCompactSupport (fun x => (fderiv ℝ φ x (Pi.single i 1)) ^ 2) :=
    (hasCompactSupport_dirDeriv hφ.1 _).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcont : Continuous (fun x => (fderiv ℝ φ x (Pi.single i 1)) ^ 2) := hc.pow 2
  exact hcont.integrable_of_hasCompactSupport hcs

theorem integrable_sq_iteratedFDeriv {n : ℕ} {φ : (Fin d → ℝ) → ℝ} (hφ : φ ∈ Cc_inftyU d U)
    (s : Fin n → Fin d) :
    Integrable (fun x => (iteratedFDeriv ℝ n φ x (unitSeq s)) ^ 2) := by
  have h := FderivCcinfty s hφ
  have hcs : HasCompactSupport (fun x => (iteratedFDeriv ℝ n φ x (unitSeq s)) ^ 2) :=
    h.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcont : Continuous (fun x => (iteratedFDeriv ℝ n φ x (unitSeq s)) ^ 2) :=
    h.2.2.continuous.pow 2
  exact hcont.integrable_of_hasCompactSupport hcs

/-- **Classical gradient interpolation for test functions** (integral form):
`∫ |Dφ|² ≤ (∫ φ²)^{1/2} (∫ |D²φ|²)^{1/2}` for `φ ∈ C_c^∞(U)`, with
`|Dφ|² = Σᵢ (∂ᵢφ)²` and `|D²φ|² = Σᵢⱼ (∂ᵢⱼφ)²`. -/
theorem integral_sum_sq_fderiv_le (hU : IsOpen U) {φ : (Fin d → ℝ) → ℝ}
    (hφ : φ ∈ Cc_inftyU d U) :
    ∫ x, ∑ i, (fderiv ℝ φ x (Pi.single i 1)) ^ 2 ≤
      Real.sqrt (∫ x, φ x ^ 2) *
        Real.sqrt (∫ x, ∑ i, ∑ j, (iteratedFDeriv ℝ 2 φ x (unitSeq (pair i j))) ^ 2) := by
  rw [integral_finsetSum _ fun i _ => integrable_sq_fderiv hφ i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_sq_iteratedFDeriv hφ (pair i j)]
  simp_rw [integral_finsetSum _ fun j _ => integrable_sq_iteratedFDeriv hφ (pair _ j)]
  exact sum_integral_sq_fderiv_le hU hφ

/-! ### The inequality on all of `H²(ℝᵈ)`, with constant `√d`

Without density of `C_c^∞` in `H²(ℝᵈ)` we can still integrate by parts once in `H¹(ℝᵈ)`
(`Sobolev.inner_derivtoLp_eq_neg`, which needs the density of `C_c^∞` in `H¹(ℝᵈ)` — proved
below from `Sobolev.mem_Wkp0`): `‖∂ᵢu‖² = −⟪u, ∂ᵢᵢu⟫`, since `∂ᵢu ∈ H¹(ℝᵈ)` with
`∂ᵢ(∂ᵢu) = ∂ᵢᵢu`. Summing, `Σᵢ‖∂ᵢu‖² = −⟪u, Δu⟫ ≤ ‖u‖ ‖Δu‖`, and the pointwise bound
`|Δu| ≤ Σᵢ|∂ᵢᵢu|` gives `‖Δu‖ ≤ √d (Σᵢⱼ‖∂ᵢⱼu‖²)^{1/2}`. -/

/-- **Density of `C_c^∞(ℝᵈ)` in `H¹(ℝᵈ)`** in the componentwise form `H1CcDense`. -/
theorem h1CcDense (d : ℕ+) : H1CcDense d := by
  rintro (u : WkpU d 1 2 Set.univ isOpen_univ) ε hε
  have hu : u ∈ closure (WkpU0.baseSet d 1 2 Set.univ isOpen_univ) :=
    mem_Wkp0 (p := 2) (by norm_num) u
  rw [Metric.mem_closure_iff] at hu
  obtain ⟨f, ⟨φ, hφ, hrep⟩, hdist⟩ := hu ε hε
  rw [dist_eq_norm] at hdist
  refine ⟨φ, hφ, ?_, fun i => ?_⟩
  · have h1 : WkpU.toLp f = (memLp_of_mem_Cc_inftyU hφ 2).toLp φ :=
      Lp.ext ((WkpU.memLp f).coeFn_toLp.trans
        (hrep.trans (memLp_of_mem_Cc_inftyU hφ 2).coeFn_toLp.symm))
    rw [← h1, ← WkpU.toLp_sub]
    exact lt_of_le_of_lt (WkpU.norm_toLp_le _) hdist
  · have hn : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl
    have h1 : WkpU.derivtoLp f 1 hn (fun _ => i) =
        (memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ) :=
      Lp.ext ((WkpU.weakDeriv_memLp f 1 hn _).coeFn_toLp.trans
        ((weakDeriv_one_ae_eq_classical_of_repr' isOpen_univ hn hφ hrep i).trans
          (memLp_partialDeriv hφ i 2).coeFn_toLp.symm))
    have key : ‖WkpU.derivtoLp u 1 hn (fun _ => i) -
        (memLp_partialDeriv hφ i 2).toLp (partialDeriv i φ)‖ < ε := by
      rw [← h1, ← WkpU.derivToLp_sub]
      exact lt_of_le_of_lt (WkpU.norm_derivtoLp_le _ _ _ _) hdist
    exact key

/-- Lowering the order: `W^{k₂,p}(U) ⊆ W^{k₁,p}(U)` for `k₁ ≤ k₂`. -/
theorem WkpU.val_mem_of_order_le {k₁ k₂ : ℕ} {p : ℝ≥0∞} (h : k₁ ≤ k₂) (u : WkpU d k₂ p U hU) :
    u.val ∈ WkpU d k₁ p U hU :=
  ⟨u.property.1, fun n hn s => u.property.2 n (le_trans hn h) s⟩

/-- `u ∈ H²(U)` viewed as an element of `H¹(U)`. -/
noncomputable def toH1 (u : WkpU d 2 2 U hU) : WkpU d 1 2 U hU :=
  ⟨u.val, WkpU.val_mem_of_order_le one_le_two u⟩

theorem toLp_toH1 (u : WkpU d 2 2 U hU) : WkpU.toLp (toH1 u) = WkpU.toLp u := rfl

theorem derivtoLp_toH1 (u : WkpU d 2 2 U hU) (hn : ((1 : ℕ+) : ℕ) ≤ 1) (i : Fin d) :
    WkpU.derivtoLp (toH1 u) 1 hn (fun _ => i) = grad u i := rfl

/-- **`∂ⱼ(∂ᵢu) = ∂ᵢⱼu` weakly** for `u ∈ H²(U)`: the first weak partial `∂ᵢu ∈ L²(U)` has the
weak `s`-derivative `∂_{i, s 0} u` (`s : Fin 1 → Fin d`). -/
theorem isWeakMultiDerivU_grad (u : WkpU d 2 2 U hU) (i : Fin d) (s : Fin 1 → Fin d) :
    IsWeakMultiDerivU U s ⟨grad u i, Lp.mem_Lp_locU _⟩ ⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ := by
  intro ψ hψ
  obtain ⟨_, _, hψs⟩ := id hψ
  set ψj : (Fin d → ℝ) → ℝ := fun x => iteratedFDeriv ℝ 1 ψ x (unitSeq s) with hψj_def
  have hψj : ψj ∈ Cc_inftyU d U := FderivCcinfty s hψ
  have hgrad_ae : ((⟨grad u i, Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv u 1 one_le_two_pnat (fun _ => i) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp u 1 one_le_two_pnat (fun _ => i)).coeFn_toLp
  have hhess_ae : ((⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ)
      =ᵐ[μU d U] (WkpU.weakDeriv u 2 le_rfl (pair i (s 0)) : (Fin d → ℝ) → ℝ) :=
    (WkpU.weakDeriv_memLp u 2 le_rfl (pair i (s 0))).coeFn_toLp
  have h1 := WeakmultiderivU_spec U u.val (fun _ : Fin 1 => i)
    (WkpU.hasWeakDeriv u 1 one_le_two_pnat (fun _ => i)) ψj hψj
  have h2 := WeakmultiderivU_spec U u.val (pair i (s 0)) (WkpU.hasWeakDeriv u 2 le_rfl (pair i (s 0))) ψ hψ
  -- the key pointwise identity `∂ᵢ(∂ⱼψ) = ∂_{ij}ψ`
  have hpt : ∀ x, iteratedFDeriv ℝ 1 ψj x (unitSeq (fun _ : Fin 1 => i)) =
      iteratedFDeriv ℝ 2 ψ x (unitSeq (pair i (s 0))) := by
    intro x
    rw [iteratedFDeriv_succ_apply_right' hψs 1, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
    have hψj' : ψj = fun y => fderiv ℝ ψ y (Pi.single (s 0) 1) := by
      funext y; simp [ψj, iteratedFDeriv_one_apply, unitSeq]
    rw [hψj']
    simp [unitSeq, pair, Fin.init, Fin.last]
  calc ∫ x, ((⟨grad u i, Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x •
          iteratedFDeriv ℝ 1 ψ x (unitSeq s) ∂μU d U
      = ∫ x, ψj x • (WkpU.weakDeriv u 1 one_le_two_pnat (fun _ => i) : (Fin d → ℝ) → ℝ) x
          ∂μU d U := by
        refine integral_congr_ae (hgrad_ae.mono fun x hx => ?_)
        simp only [hx, ψj, smul_eq_mul, mul_comm]
    _ = - ∫ x, (u.val : (Fin d → ℝ) → ℝ) x •
          iteratedFDeriv ℝ 1 ψj x (unitSeq (fun _ : Fin 1 => i)) ∂μU d U := by
        rw [h1]; simp only [WkpU.weakDeriv, pow_one, neg_smul, one_smul, neg_neg]; rfl
    _ = - ∫ x, (u.val : (Fin d → ℝ) → ℝ) x • iteratedFDeriv ℝ 2 ψ x (unitSeq (pair i (s 0)))
          ∂μU d U := by
        congr 1; refine integral_congr_ae (.of_forall fun x => ?_); dsimp only; rw [hpt]
    _ = - ∫ x, ψ x • (WkpU.weakDeriv u 2 le_rfl (pair i (s 0)) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [h2]; simp only [WkpU.weakDeriv, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_smul]
        rfl
    _ = (-1 : ℝ) ^ (1 : ℕ) • ∫ x, ψ x •
          ((⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ : Lp_locU d 1 U) : (Fin d → ℝ) → ℝ) x ∂μU d U := by
        rw [pow_one, neg_smul, one_smul]
        congr 1
        refine integral_congr_ae (hhess_ae.mono fun x hx => ?_)
        simp only [hx]

/-- The first weak partial `∂ᵢu` of `u ∈ H²(U)`, as an element of `H¹(U)`. -/
noncomputable def gradElem (u : WkpU d 2 2 U hU) (i : Fin d) : WkpU d 1 2 U hU :=
  ⟨⟨grad u i, Lp.mem_Lp_locU _⟩,
    WkpU.limit_mem (grad u i) (fun n _ s => hess u i (s 0)) (by
      rintro ⟨nv, hpos⟩ hn s ψ hψ
      have h1 : nv = 1 := by
        have h2 : nv ≤ 1 := hn
        omega
      subst h1
      exact isWeakMultiDerivU_grad u i s ψ hψ)⟩

theorem toLp_gradElem (u : WkpU d 2 2 U hU) (i : Fin d) :
    WkpU.toLp (gradElem u i) = grad u i :=
  Lp.ext (WkpU.memLp (gradElem u i)).coeFn_toLp

theorem derivtoLp_gradElem (u : WkpU d 2 2 U hU) (i : Fin d) (hn : ((1 : ℕ+) : ℕ) ≤ 1)
    (s : Fin 1 → Fin d) :
    WkpU.derivtoLp (gradElem u i) 1 hn s = hess u i (s 0) := by
  apply Lp.ext
  refine (WkpU.weakDeriv_memLp (gradElem u i) 1 hn s).coeFn_toLp.trans ?_
  exact WeakmultiderivU_unique hU s (gradElem u i).val (WkpU.hasWeakDeriv (gradElem u i) 1 hn s)
    ⟨hess u i (s 0), Lp.mem_Lp_locU _⟩ (isWeakMultiDerivU_grad u i s)

/-- **`‖∂ᵢu‖²_{L²} = −⟪u, ∂ᵢᵢu⟫_{L²}`** for every `u ∈ H²(ℝᵈ)`. -/
theorem norm_grad_sq_eq_neg_inner (u : WkpU d 2 2 Set.univ isOpen_univ) (i : Fin d) :
    ‖grad u i‖ ^ 2 = - inner ℝ (WkpU.toLp u) (hess u i i) := by
  have hn : ((1 : ℕ+) : ℕ) ≤ 1 := le_rfl
  have h : inner ℝ (WkpU.toLp (toH1 u)) (WkpU.derivtoLp (gradElem u i) 1 hn (fun _ => i)) =
      - inner ℝ (WkpU.derivtoLp (toH1 u) 1 hn (fun _ => i)) (WkpU.toLp (gradElem u i)) :=
    inner_derivtoLp_eq_neg (h1CcDense d) (toH1 u) (gradElem u i) i
  have e1 : WkpU.derivtoLp (gradElem u i) 1 hn (fun _ => i) = hess u i i :=
    derivtoLp_gradElem u i hn (fun _ => i)
  have e2 : WkpU.toLp (gradElem u i) = grad u i := toLp_gradElem u i
  have e3 : WkpU.derivtoLp (toH1 u) 1 hn (fun _ => i) = grad u i := derivtoLp_toH1 u hn i
  have h' : inner ℝ (WkpU.toLp u) (hess u i i) = - inner ℝ (grad u i) (grad u i) :=
    calc inner ℝ (WkpU.toLp u) (hess u i i)
        = inner ℝ (WkpU.toLp (toH1 u)) (WkpU.derivtoLp (gradElem u i) 1 hn (fun _ => i)) := by
          rw [e1, toLp_toH1]
      _ = - inner ℝ (WkpU.derivtoLp (toH1 u) 1 hn (fun _ => i)) (WkpU.toLp (gradElem u i)) := h
      _ = - inner ℝ (grad u i) (grad u i) := by rw [e3, e2]
  rw [← real_inner_self_eq_norm_sq, h', neg_neg]

/-- **`Σᵢ ‖∂ᵢu‖²_{L²} ≤ ‖u‖_{L²} ‖Δu‖_{L²}` on all of `H²(ℝᵈ)`.** -/
theorem sum_norm_grad_sq_le_norm_mul_norm_laplacian_univ (u : WkpU d 2 2 Set.univ isOpen_univ) :
    ∑ i, ‖grad u i‖ ^ 2 ≤ ‖WkpU.toLp u‖ * ‖weakLaplacian u‖ := by
  have hsum : ∑ i, ‖grad u i‖ ^ 2 = - inner ℝ (WkpU.toLp u) (weakLaplacian u) := by
    rw [weakLaplacian, inner_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => norm_grad_sq_eq_neg_inner u i
  rw [hsum]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- **`‖Δu‖_{L²} ≤ √d ‖D²u‖_{L²}`** for `u ∈ H²(U)`. -/
theorem norm_weakLaplacian_le (u : WkpU d 2 2 U hU) :
    ‖weakLaplacian u‖ ≤ Real.sqrt (d : ℕ) * Real.sqrt (∑ i, ∑ j, ‖hess u i j‖ ^ 2) := by
  have hcs : (∑ i, ‖hess u i i‖) ^ 2 ≤ (d : ℕ) * ∑ i, ‖hess u i i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => ‖hess u i i‖)
    simpa using this
  calc ‖weakLaplacian u‖ ≤ ∑ i, ‖hess u i i‖ := norm_sum_le _ _
    _ = Real.sqrt ((∑ i, ‖hess u i i‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℕ) * ∑ i, ∑ j, ‖hess u i j‖ ^ 2) := by
        refine Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
        exact Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (f := fun j => ‖hess u i j‖ ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
    _ = Real.sqrt (d : ℕ) * Real.sqrt (∑ i, ∑ j, ‖hess u i j‖ ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

/-- **Gradient interpolation on all of `H²(ℝᵈ)`**, with constant `C = √d`:
`Σᵢ ‖∂ᵢu‖²_{L²} ≤ √d ‖u‖_{L²} (Σᵢⱼ ‖∂ᵢⱼu‖²_{L²})^{1/2}`. -/
theorem sum_norm_grad_sq_le_sqrt_dim_mul_univ (u : WkpU d 2 2 Set.univ isOpen_univ) :
    ∑ i, ‖grad u i‖ ^ 2 ≤
      Real.sqrt (d : ℕ) * (‖WkpU.toLp u‖ * Real.sqrt (∑ i, ∑ j, ‖hess u i j‖ ^ 2)) := by
  calc ∑ i, ‖grad u i‖ ^ 2 ≤ ‖WkpU.toLp u‖ * ‖weakLaplacian u‖ :=
        sum_norm_grad_sq_le_norm_mul_norm_laplacian_univ u
    _ ≤ ‖WkpU.toLp u‖ * (Real.sqrt (d : ℕ) * Real.sqrt (∑ i, ∑ j, ‖hess u i j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_weakLaplacian_le u) (norm_nonneg _)
    _ = _ := by ring

end Sobolev

import Mathlib.Algebra.Order.Chebyshev
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.DivergenceForm.CaccioppoliInequality
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.TestFunctionPairing
import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.SmoothTestFunctionDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Interior `H²` Estimate for Divergence-Form Elliptic Equations

For `u ∈ C²(U)` solving `Σᵢⱼ (aⁱʲ u_{x_i})_{x_j} = 0` with symmetric, uniformly elliptic
`C¹` coefficients (`μ|ξ|² ≤ ξᵀAξ ≤ μ⁻¹|ξ|²`, `|∂_k aⁱʲ| ≤ L`), and `closedBall y 2 ⊆ U`,

  `∫_{B(y,1)} Σᵢₖ |∂ᵢ∂ₖ u|² ≤ C ∫_{B(y,2)} |Du|²`

with `C = C(d, μ, L)` **independent of `y`, `A` and `u`**.

## Proof architecture (Evans §6.3.1 / the source's argument)

1. `exists_cutoff_family`: a translation-invariant family of smooth cutoffs `η_y`
   (`η_y ≡ 1` on `closedBall y 1`, `tsupport η_y ⊆ ball y 2`, `0 ≤ η_y ≤ 1`, `|Dη_y| ≤ C₀`),
   built from Mathlib's `ContDiffBump`.
2. `pd_flux_eq`, `weak_differentiated_equation`: differentiating the equation.  For every
   `C²` test function `φ` supported in `U`,
   `∫ Σⱼ ∂ⱼφ (Σᵢ aⁱʲ ∂ᵢ∂ₖu + Σᵢ ∂ₖaⁱʲ ∂ᵢu) = 0` — two integrations by parts and the symmetry of
   second derivatives (`PDEResLib.TestFunctionPairing`).
3. The passage from `C²_c` to `C¹_c` test functions (needed because the test function `η² ∂ₖu`
   is only `C¹`) is the *weak divergence-form identity*: `weak_identity_of_C2_tests`, proved by
   mollification (`PDEResLib.SmoothTestFunctionDensity`).  The core
   estimate `interior_H2_estimate_of_dens` takes this passage as a hypothesis `hdens`;
   `interior_H2_estimate_unconditional` discharges it, and `interior_H2_estimate` is the older
   interface (bound `|∂ₖaⁱʲ| ≤ L` on all of `U`, `hdens` as hypothesis) kept for its consumers.
4. `pd_cutoff_mul`: the product rule `∂ⱼ(η² w) = 2η ∂ⱼη w + η² ∂ⱼw`.
5. `Elliptic.setIntegral_ball_sum_sq_le_of_tested_source`: the energy estimate with source term
   `G = (∂ₖA) Du`, and the coefficient bound `|G|² ≤ d² L² |Du|²`; sum over `k`.

## Main declarations

* `pd i f x = Df(x) eᵢ` and its bookkeeping lemmas.
* `exists_cutoff_family`, `pd_cutoff_mul`, `diffFlux`, `pd_flux_eq`,
  `weak_differentiated_equation`, `weak_identity_of_C2_tests`, `interior_H2_estimate_of_dens`,
  `interior_H2_estimate_unconditional`, `interior_H2_estimate`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open PDEResLib.TestFunctionPairing

namespace Elliptic

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Partial derivatives -/

/-- The partial derivative `∂ᵢ f (x) = Df(x) eᵢ`. -/
noncomputable def pd (i : Fin d) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The topological support of `pd i f` is contained in the topological support of `f`. -/
theorem tsupport_pd_subset (i : Fin d) (f : E → ℝ) : tsupport (pd i f) ⊆ tsupport f :=
  tsupport_dirDeriv_subset f _

/-- If `x` lies outside the topological support of `f`, then `pd i f x` vanishes. -/
theorem pd_eq_zero_of_notMem_tsupport {i : Fin d} {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) :
    pd i f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_pd_subset i f h)

/-- If `f` has compact support, then the partial derivative of `f` in direction `i` has compact
support. -/
theorem hasCompactSupport_pd {f : E → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (pd i f) :=
  hasCompactSupport_dirDeriv hf _

/-- If `f` is of differentiability order `n + 1`, then the partial derivative of `f` in direction
`i` is of differentiability order `n`. -/
theorem contDiff_pd {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (n + 1) f) (i : Fin d) :
    ContDiff ℝ n (pd i f) :=
  contDiff_dirDeriv hf _

/-- If `U` is open and `f` is of differentiability order `n + 1` on `U`, then the partial
derivative of `f` in direction `i` is of differentiability order `n` on `U`. -/
theorem contDiffOn_pd_of_isOpen {n : ℕ} {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f U) (i : Fin d) : ContDiffOn ℝ n (pd i f) U :=
  contDiffOn_dirDeriv_of_isOpen hU hf _

/-- If `U` is open and `f` is continuously differentiable on `U`, then `pd i f` is continuous on
`U`. -/
theorem continuousOn_pd_of_isOpen {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin d) : ContinuousOn (pd i f) U :=
  continuousOn_dirDeriv_of_isOpen hU hf _

/-- If `f` is twice continuously differentiable at `x`, then `pd i (pd k f) x` equals `pd k (pd i
f) x`. -/
theorem pd_comm_of_contDiffAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (i k : Fin d) :
    pd i (pd k f) x = pd k (pd i f) x :=
  dirDeriv2_comm_of_contDiffAt hf _ _

/-- If `f` is twice continuously differentiable, then `pd i (pd k f) x` equals `pd k (pd i f) x`.
-/
theorem pd_comm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (i k : Fin d) (x : E) :
    pd i (pd k f) x = pd k (pd i f) x :=
  dirDeriv2_comm hf _ _ x

/-- Integration by parts against a test function supported in `U`, in `∂` notation. -/
theorem integral_mul_pd_eq_neg {U : Set E} (hU : IsOpen U) {g φ : E → ℝ}
    (hg : ContDiffOn ℝ 1 g U) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (k : Fin d) :
    ∫ x, g x * pd k φ x = - ∫ x, pd k g x * φ x :=
  integral_mul_dirDeriv_eq_neg hU hg hφ hφc hφU _

/-! ## Cutoff functions -/

/-- **A translation-invariant family of cutoffs**: for `0 < r < R` there are `C₀ ≥ 0` and
smooth `η_y` (`y ∈ ℝ^d`) with `η_y ≡ 1` on `closedBall y r`, `tsupport η_y ⊆ ball y R`,
`0 ≤ η_y ≤ 1` and `Σᵢ (∂ᵢη_y)² ≤ C₀²` everywhere — with `C₀` independent of `y`. -/
theorem exists_cutoff_family {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (C₀ : ℝ) (η : E → E → ℝ), 0 ≤ C₀ ∧ ∀ y : E,
      ContDiff ℝ ∞ (η y) ∧ HasCompactSupport (η y) ∧ tsupport (η y) ⊆ Metric.ball y R ∧
      (∀ x, η y x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ Metric.closedBall y r, η y x = 1) ∧
      ∀ x, ∑ i, pd i (η y) x ^ 2 ≤ C₀ ^ 2 := by
  let f : ContDiffBump (0 : E) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hf1 : ContDiff ℝ 1 f := contDiff_infty.mp hf 1
  have hfc : HasCompactSupport f := f.hasCompactSupport
  obtain ⟨C, hC⟩ := (hf1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  refine ⟨Real.sqrt d * max C 0, fun y x ↦ f (x - y), by positivity, fun y ↦ ?_⟩
  have hsupp : Function.support (fun x ↦ f (x - y)) ⊆ Metric.closedBall y f.rOut := by
    intro x hx
    have h1 : x - y ∈ Metric.ball (0 : E) f.rOut := f.support_eq ▸ hx
    rw [mem_ball_zero_iff] at h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h1.le
  have hrOut : f.rOut = (r + R) / 2 := rfl
  refine ⟨hf.comp (contDiff_id.sub contDiff_const),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp, ?_,
    fun x ↦ ⟨f.nonneg, f.le_one⟩, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · refine (closure_minimal hsupp Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball ?_)
    rw [hrOut]; linarith
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hx
  · -- the gradient bound, transported by translation
    have hder : ∀ i,
        pd i (fun x ↦ f (x - y)) x = fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
      intro i
      unfold pd
      have h := ((hf1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
      have h' : HasFDerivAt (fun x ↦ f (x - y))
          ((fderiv ℝ f (x - y)).comp (ContinuousLinearMap.id ℝ E)) x := h
      rw [h'.fderiv]
      simp
    have hbound : ∀ i, pd i (fun x ↦ f (x - y)) x ^ 2 ≤ (max C 0) ^ 2 := by
      intro i
      rw [hder i]
      have h1 : ‖fderiv ℝ f (x - y) (EuclideanSpace.single i 1)‖ ≤
          ‖fderiv ℝ f (x - y)‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
      have h2 : |fderiv ℝ f (x - y) (EuclideanSpace.single i 1)| ≤ max C 0 :=
        h1.trans ((hC (x - y)).trans (le_max_left _ _))
      calc fderiv ℝ f (x - y) (EuclideanSpace.single i 1) ^ 2
          = |fderiv ℝ f (x - y) (EuclideanSpace.single i 1)| ^ 2 := (sq_abs _).symm
        _ ≤ (max C 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc ∑ i, pd i (fun x ↦ f (x - y)) x ^ 2 ≤ ∑ _i : Fin d, (max C 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hbound i
      _ = d * (max C 0) ^ 2 := by simp
      _ = (Real.sqrt d * max C 0) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-! ## The product rule for `η² w` -/

/-- `∂ⱼ(η² w) = 2η ∂ⱼη w + η² ∂ⱼw`, valid everywhere when `η` is `C¹` with support in the
open set `U` on which `w` is `C¹`. -/
theorem pd_cutoff_mul {U : Set E} (hU : IsOpen U) {η w : E → ℝ} (hη : ContDiff ℝ 1 η)
    (hηU : tsupport η ⊆ U) (hw : ContDiffOn ℝ 1 w U) (j : Fin d) (x : E) :
    pd j (fun z ↦ η z ^ 2 * w z) x = 2 * η x * pd j η x * w x + η x ^ 2 * pd j w x := by
  by_cases hx : x ∈ U
  · have hηd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
    have hwd : DifferentiableAt ℝ w x :=
      (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    unfold pd
    have h1 : fderiv ℝ (fun z ↦ η z ^ 2 * w z) x = fderiv ℝ (η ^ 2 * w) x := rfl
    rw [h1, fderiv_mul (hηd.pow 2) hwd, fderiv_pow 2 hηd]
    simp
    ring
  · have hx' : x ∉ tsupport η := fun h ↦ hx (hηU h)
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx'
    have hev : (fun z ↦ η z ^ 2 * w z) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with z hz
      simp [hz]
    unfold pd
    rw [hev.fderiv_eq, fderiv_fun_const]
    simp [hη0]

/-! ## Differentiating the equation -/

/-- The flux of the differentiated equation:
`F_k(x)_j = Σᵢ aⁱʲ ∂ᵢ∂ₖu + Σᵢ ∂ₖaⁱʲ ∂ᵢu`, so that `Σⱼ ∂ⱼ (F_k)_j = ∂ₖ (Σⱼ ∂ⱼ(Σᵢ aⁱʲ ∂ᵢu)) = 0`. -/
noncomputable def diffFlux (a : E → Fin d → Fin d → ℝ) (u : E → ℝ) (k : Fin d) (x : E)
    (j : Fin d) : ℝ :=
  ∑ i, a x i j * pd i (pd k u) x + ∑ i, pd k (fun z ↦ a z i j) x * pd i u x

/-- On `U`, `∂ₖ (Σᵢ aⁱʲ ∂ᵢu) = (F_k)_j` (product rule and symmetry of second derivatives). -/
theorem pd_flux_eq {U : Set E} (hU : IsOpen U) {a : E → Fin d → Fin d → ℝ} {u : E → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) (hu : ContDiffOn ℝ 2 u U) (k j : Fin d)
    {x : E} (hx : x ∈ U) :
    pd k (fun z ↦ ∑ i, a z i j * pd i u z) x = diffFlux a u k x j := by
  have hmul : ∀ i, HasFDerivAt (fun z ↦ a z i j * pd i u z)
      (a x i j • fderiv ℝ (pd i u) x + pd i u x • fderiv ℝ (fun z ↦ a z i j) x) x := by
    intro i
    have h1 : DifferentiableAt ℝ (fun z ↦ a z i j) x :=
      ((ha i j).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have h2 : DifferentiableAt ℝ (pd i u) x :=
      ((contDiffOn_pd_of_isOpen (n := 1) hU hu i).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hx)
    exact h1.hasFDerivAt.mul h2.hasFDerivAt
  have hF : HasFDerivAt (fun z ↦ ∑ i, a z i j * pd i u z)
      (∑ i, (a x i j • fderiv ℝ (pd i u) x + pd i u x • fderiv ℝ (fun z ↦ a z i j) x)) x :=
    HasFDerivAt.fun_sum (fun i _ ↦ hmul i)
  have hsym : ∀ i, fderiv ℝ (pd i u) x (EuclideanSpace.single k 1) =
      fderiv ℝ (pd k u) x (EuclideanSpace.single i 1) := fun i ↦
    pd_comm_of_contDiffAt ((hu x hx).contDiffAt (hU.mem_nhds hx)) k i
  show fderiv ℝ (fun z ↦ ∑ i, a z i j * pd i u z) x (EuclideanSpace.single k 1) = _
  rw [hF.fderiv]
  simp only [diffFlux, sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]; rfl
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **The differentiated equation in weak form (smooth test functions).**  If `u ∈ C²(U)` solves
`Σⱼ ∂ⱼ(Σᵢ aⁱʲ ∂ᵢu) = 0` on the open set `U` with `C¹` coefficients, then for every `C²` test
function `φ` compactly supported in `U` and every `k`,
`∫ Σⱼ ∂ⱼφ · (F_k)_j = 0`. -/
theorem weak_differentiated_equation {U : Set E} (hU : IsOpen U) {a : E → Fin d → Fin d → ℝ}
    {u : E → ℝ} (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ U, ∑ j, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x = 0) (k : Fin d)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, ∑ j, pd j φ x * diffFlux a u k x j = 0 := by
  have hFl : ∀ j, ContDiffOn ℝ 1 (fun z ↦ ∑ i, a z i j * pd i u z) U := fun j ↦
    ContDiffOn.sum fun i _ ↦ (ha i j).mul (contDiffOn_pd_of_isOpen (n := 1) hU hu i)
  have hpdφ : ∀ j, ContDiff ℝ 1 (pd j φ) := fun j ↦ contDiff_pd (n := 1) hφ j
  have hpdφc : ∀ j, HasCompactSupport (pd j φ) := fun j ↦ hasCompactSupport_pd hφc j
  have hpdφU : ∀ j, tsupport (pd j φ) ⊆ U := fun j ↦ (tsupport_pd_subset j φ).trans hφU
  -- Step 1: replace the flux by `∂ₖ Fl_j` (they agree on `U`; off `U` the test derivative is 0)
  have h1 : ∫ x, ∑ j, pd j φ x * diffFlux a u k x j =
      ∑ j, ∫ x, pd k (fun z ↦ ∑ i, a z i j * pd i u z) x * pd j φ x := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hx : x ∈ U
      · rw [pd_flux_eq hU ha hu k j hx, mul_comm]
      · rw [pd_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφU h)), zero_mul, mul_zero]
    · intro j _
      exact integrable_mul_of_continuousOn_of_tsupport_subset hU
        (continuousOn_pd_of_isOpen hU (hFl j) k) (hpdφ j).continuous (hpdφc j) (hpdφU j)
  -- Step 2: integrate by parts in direction `k`, use symmetry, integrate by parts in direction `j`
  have h2 : ∀ j, ∫ x, pd k (fun z ↦ ∑ i, a z i j * pd i u z) x * pd j φ x =
      ∫ x, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x * pd k φ x := by
    intro j
    have e1 := integral_mul_pd_eq_neg hU (hFl j) (hpdφ j) (hpdφc j) (hpdφU j) k
    have e2 := integral_mul_pd_eq_neg hU (hFl j) (hpdφ k) (hpdφc k) (hpdφU k) j
    have hsym : ∫ x, (∑ i, a x i j * pd i u x) * pd k (pd j φ) x =
        ∫ x, (∑ i, a x i j * pd i u x) * pd j (pd k φ) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by beta_reduce; rw [pd_comm hφ k j])
    linarith [e1, e2, hsym]
  -- Step 3: sum over `j` and use the equation
  rw [h1]
  simp_rw [h2]
  rw [← integral_finsetSum _ fun j _ ↦ integrable_mul_of_continuousOn_of_tsupport_subset hU
    (continuousOn_pd_of_isOpen hU (hFl j) j) (hpdφ k).continuous (hpdφc k) (hpdφU k)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
  show ∑ j, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x * pd k φ x = 0
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ U
  · rw [heq x hx, zero_mul]
  · rw [pd_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφU h)), mul_zero]

/-! ## The interior `H²` estimate -/

/-- `|G|² ≤ d² L² |Du|²` for `G_j = Σᵢ ∂ₖaⁱʲ ∂ᵢu` with `|∂ₖaⁱʲ| ≤ L`. -/
theorem sum_sq_flux_le {L : ℝ} (b : Fin d → Fin d → ℝ) (v : Fin d → ℝ)
    (hb : ∀ i j, |b i j| ≤ L) :
    ∑ j, (∑ i, b i j * v i) ^ 2 ≤ (d : ℝ) ^ 2 * L ^ 2 * ∑ i, v i ^ 2 := by
  have hj : ∀ j, (∑ i, b i j * v i) ^ 2 ≤ (d : ℝ) * L ^ 2 * ∑ i, v i ^ 2 := by
    intro j
    have h1 : |∑ i, b i j * v i| ≤ L * ∑ i, |v i| := by
      calc |∑ i, b i j * v i| ≤ ∑ i, |b i j * v i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |b i j| * |v i| := by simp_rw [abs_mul]
        _ ≤ ∑ i, L * |v i| := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hb i j) (abs_nonneg _)
        _ = L * ∑ i, |v i| := by rw [Finset.mul_sum]
    have h2 : (∑ i, |v i|) ^ 2 ≤ (d : ℝ) * ∑ i, v i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |v i|)
      simpa [sq_abs] using this
    calc (∑ i, b i j * v i) ^ 2 = |∑ i, b i j * v i| ^ 2 := (sq_abs _).symm
      _ ≤ (L * ∑ i, |v i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = L ^ 2 * (∑ i, |v i|) ^ 2 := by ring
      _ ≤ L ^ 2 * ((d : ℝ) * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (d : ℝ) * L ^ 2 * ∑ i, v i ^ 2 := by ring
  calc ∑ j, (∑ i, b i j * v i) ^ 2 ≤ ∑ _j : Fin d, (d : ℝ) * L ^ 2 * ∑ i, v i ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hj j
    _ = (d : ℝ) ^ 2 * L ^ 2 * ∑ i, v i ^ 2 := by simp; ring

/-- **Interior `H²` estimate** (uniform constant).  For every dimension `d`, ellipticity constant
`μ > 0` and coefficient-derivative bound `L` there is `C > 0` such that: whenever `U ⊆ ℝ^d`
is open, `closedBall y 2 ⊆ U`, `A = (aⁱʲ)` is symmetric on `U` with
`μ|ξ|² ≤ ξᵀAξ ≤ μ⁻¹|ξ|²`, `aⁱʲ ∈ C¹(U)` with `|∂ₖaⁱʲ| ≤ L`, and `u ∈ C²(U)` solves
`Σⱼ ∂ⱼ(Σᵢ aⁱʲ ∂ᵢu) = 0` on `U`, then

  `∫_{B(y,1)} Σᵢₖ (∂ᵢ∂ₖu)² ≤ C ∫_{B(y,2)} Σᵢ (∂ᵢu)²`.

The bound `|∂ₖaⁱʲ| ≤ L` is only required on `B(y,2)` (the source's
`L = max ‖∂ₖaⁱʲ‖_{L^∞(B(y,2))}`).  The hypothesis `hdens` is the *weak divergence-form identity*:
a divergence-free continuous flux tested to zero against all `C²_c(B(y,2))` functions is tested to
zero against all `C¹_c(B(y,2))` functions; it is discharged in `interior_H2_estimate_unconditional`
by `weak_identity_of_C2_tests`. -/
theorem interior_H2_estimate_of_dens {μ L : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set E), IsOpen U → ∀ (y : E), Metric.closedBall y 2 ⊆ U →
      ∀ (a : E → Fin d → Fin d → ℝ) (u : E → ℝ),
      (∀ x ∈ U, ∀ i j, a x i j = a x j i) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ μ⁻¹ * ∑ i, ξ i ^ 2) →
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      (∀ x ∈ Metric.ball y 2, ∀ i j k, |pd k (fun z ↦ a z i j) x| ≤ L) →
      ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, ∑ j, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x = 0) →
      (∀ F : E → Fin d → ℝ, (∀ j, ContinuousOn (fun x ↦ F x j) U) →
        (∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball y 2 →
          ∫ x, ∑ j, pd j φ x * F x j = 0) →
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball y 2 →
          ∫ x, ∑ j, pd j φ x * F x j = 0) →
      ∫ x in Metric.ball y 1, ∑ i, ∑ k, pd i (pd k u) x ^ 2 ≤
        C * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
  obtain ⟨C₀, η, hC₀, hη⟩ := exists_cutoff_family (d := d) (r := 1) (R := 2) one_pos (by norm_num)
  -- the constants of the Caccioppoli estimate with source
  set A : ℝ := 4 * μ⁻¹ ^ 2 * C₀ ^ 2 / μ + C₀ with hA_def
  set B : ℝ := C₀ + 1 / μ with hB_def
  set C' : ℝ := 2 / μ * (A + B * ((d : ℝ) ^ 2 * L ^ 2)) with hC'_def
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC' : 0 ≤ C' := by positivity
  refine ⟨d * C' + 1, by positivity, ?_⟩
  intro U hU y hB2 a u hsymm hell_lower hell_upper ha haL hu heq hdens
  obtain ⟨hηs, hηc, hηsupp, hη01, hη1, hDη⟩ := hη y
  have hB2U : Metric.ball y 2 ⊆ U := Metric.ball_subset_closedBall.trans hB2
  have hB1U : Metric.closedBall y 1 ⊆ U :=
    (Metric.closedBall_subset_closedBall (by norm_num)).trans hB2
  set K := tsupport (η y) with hK_def
  have hK : IsCompact K := hηc
  have hKU : K ⊆ U := hηsupp.trans hB2U
  have hη1' : ContDiff ℝ 1 (η y) := contDiff_infty.mp hηs 1
  have hηcont : Continuous (η y) := hηs.continuous
  have hDηcont : ∀ j, Continuous (pd j (η y)) := fun j ↦ (contDiff_pd (n := 0) hη1' j).continuous
  have hη0 : ∀ x, x ∉ K → η y x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hDη0 : ∀ x, x ∉ K → ∀ j, pd j (η y) x = 0 := fun x hx j ↦ pd_eq_zero_of_notMem_tsupport hx
  -- continuity toolkit on `U`
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hcont_a : ∀ i j, ContinuousOn (fun x ↦ a x i j) U := fun i j ↦ (ha i j).continuousOn
  have hcont_Du : ∀ i, ContinuousOn (pd i u) U := fun i ↦ continuousOn_pd_of_isOpen hU hu1 i
  have hcont_Da : ∀ i j k, ContinuousOn (pd k (fun z ↦ a z i j)) U := fun i j k ↦
    continuousOn_pd_of_isOpen hU (ha i j) k
  -- integrability of `|Du|²` on the big ball
  have hDu2_int : IntegrableOn (fun x ↦ ∑ i, pd i u x ^ 2) (Metric.ball y 2) :=
    ((continuousOn_finsetSum _ fun i _ ↦ (hcont_Du i).pow 2).mono hB2).integrableOn_compact
      (isCompact_closedBall y 2) |>.mono_set Metric.ball_subset_closedBall
  have hI_nn : 0 ≤ ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  /- the estimate for a fixed `k` -/
  have hk : ∀ k : Fin d, ∫ x in Metric.ball y 1, ∑ i, pd i (pd k u) x ^ 2 ≤
      C' * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
    intro k
    set w : E → ℝ := pd k u with hw_def
    have hw : ContDiffOn ℝ 1 w U := contDiffOn_pd_of_isOpen (n := 1) hU hu k
    have hcont_w : ContinuousOn w U := hw.continuousOn
    have hcont_p : ∀ i, ContinuousOn (pd i w) U := fun i ↦ continuousOn_pd_of_isOpen hU hw i
    set G : E → Fin d → ℝ := fun x j ↦ ∑ i, pd k (fun z ↦ a z i j) x * pd i u x with hG_def
    have hcont_G : ∀ j, ContinuousOn (fun x ↦ G x j) U := fun j ↦
      continuousOn_finsetSum _ fun i _ ↦ (hcont_Da i j k).mul (hcont_Du i)
    -- the test function `φ = η² w`
    set φ : E → ℝ := fun z ↦ η y z ^ 2 * w z with hφ_def
    have hφ1 : ContDiff ℝ 1 φ := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ U
      · exact (hη1'.contDiffAt.pow 2).mul ((hw x hx).contDiffAt (hU.mem_nhds hx))
      · have hx' : x ∉ K := fun h ↦ hx (hKU h)
        have hev : (fun _ : E ↦ (0 : ℝ)) =ᶠ[𝓝 x] φ := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with z hz
          simp [hφ_def, hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev.symm
    have hφsupp : Function.support φ ⊆ K := by
      intro z hz
      apply subset_tsupport
      intro h0
      apply hz
      simp [hφ_def, h0]
    have hφc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK hφsupp
    have hφU : tsupport φ ⊆ Metric.ball y 2 :=
      (closure_minimal hφsupp (isClosed_tsupport _)).trans hηsupp
    -- the differentiated weak equation, tested against `φ` (via the density hypothesis)
    have hFcont : ∀ j, ContinuousOn (fun x ↦ diffFlux a u k x j) U := fun j ↦
      (continuousOn_finsetSum _ fun i _ ↦ (hcont_a i j).mul (hcont_p i)).add
        (continuousOn_finsetSum _ fun i _ ↦ (hcont_Da i j k).mul (hcont_Du i))
    have hweak := hdens (fun x j ↦ diffFlux a u k x j) hFcont
      (fun ψ hψ hψc hψU ↦ weak_differentiated_equation hU ha hu heq k hψ hψc (hψU.trans hB2U))
      φ hφ1 hφc hφU
    -- rewrite it into the tested Caccioppoli identity
    have hpdφ : ∀ j x, pd j φ x = 2 * η y x * pd j (η y) x * w x + η y x ^ 2 * pd j w x :=
      fun j x ↦ pd_cutoff_mul hU hη1' hKU hw j x
    have htested : ∫ x in Metric.ball y 2, ∑ j, (2 * η y x * pd j (η y) x * w x +
        η y x ^ 2 * pd j w x) * (∑ i, a x i j * pd i w x + G x j) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rw [← hweak]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpdφ j x]
        rfl
      · intro x hx
        have hx' : x ∉ K := fun h ↦ hx (hηsupp h)
        simp [hη0 x hx', hDη0 x hx']
    -- integrability of the pieces
    have hint : ∀ f : E → ℝ, ContinuousOn f U → (∀ x, x ∉ K → f x = 0) →
        IntegrableOn f (Metric.ball y 2) := fun f hf hf0 ↦
      (integrable_of_continuousOn_of_eq_zero_outside hU hK hKU hf hf0).integrableOn
    have hw2 : IntegrableOn (fun x ↦ w x ^ 2) (Metric.ball y 2) :=
      ((hcont_w.pow 2).mono hB2).integrableOn_compact (isCompact_closedBall y 2)
        |>.mono_set Metric.ball_subset_closedBall
    have hG2 : IntegrableOn (fun x ↦ ∑ j, G x j ^ 2) (Metric.ball y 2) :=
      ((continuousOn_finsetSum _ fun j _ ↦ (hcont_G j).pow 2).mono hB2).integrableOn_compact
        (isCompact_closedBall y 2) |>.mono_set Metric.ball_subset_closedBall
    have hcont_η : ContinuousOn (η y) U := hηcont.continuousOn
    have hcont_Dη : ∀ j, ContinuousOn (pd j (η y)) U := fun j ↦ (hDηcont j).continuousOn
    have hint_quad : IntegrableOn
        (fun x ↦ ∑ i, ∑ j, a x i j * pd i w x * (η y x ^ 2 * pd j w x)) (Metric.ball y 2) :=
      hint _ (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
          ((hcont_a i j).mul (hcont_p i)).mul ((hcont_η.pow 2).mul (hcont_p j)))
        (fun x hx ↦ by simp [hη0 x hx])
    have hint_cross : IntegrableOn
        (fun x ↦ ∑ i, ∑ j, a x i j * pd i w x * (2 * η y x * pd j (η y) x * w x))
        (Metric.ball y 2) :=
      hint _ (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
          ((hcont_a i j).mul (hcont_p i)).mul
            (((continuousOn_const.mul hcont_η).mul (hcont_Dη j)).mul hcont_w))
        (fun x hx ↦ by simp [hη0 x hx])
    have hint_Gcross : IntegrableOn
        (fun x ↦ ∑ j, G x j * (2 * η y x * pd j (η y) x * w x)) (Metric.ball y 2) :=
      hint _ (continuousOn_finsetSum _ fun j _ ↦
          (hcont_G j).mul (((continuousOn_const.mul hcont_η).mul (hcont_Dη j)).mul hcont_w))
        (fun x hx ↦ by simp [hη0 x hx])
    have hint_Gquad : IntegrableOn
        (fun x ↦ ∑ j, G x j * (η y x ^ 2 * pd j w x)) (Metric.ball y 2) :=
      hint _ (continuousOn_finsetSum _ fun j _ ↦ (hcont_G j).mul ((hcont_η.pow 2).mul (hcont_p j)))
        (fun x hx ↦ by simp [hη0 x hx])
    have hint_eta2p2 : IntegrableOn
        (fun x ↦ η y x ^ 2 * ∑ i, pd i w x ^ 2) (Metric.ball y 2) :=
      hint _ ((hcont_η.pow 2).mul (continuousOn_finsetSum _ fun i _ ↦ (hcont_p i).pow 2))
        (fun x hx ↦ by simp [hη0 x hx])
    -- the Caccioppoli inequality with source
    have hcacc := setIntegral_ball_sum_sq_le_of_tested_source (d := d) y (r := 1) (R := 2)
        (by norm_num) a
      (fun x hx ↦ hsymm x (hB2U hx)) μ μ⁻¹ hμ (inv_pos.mpr hμ)
      (fun x hx ↦ hell_lower x (hB2U hx)) (fun x hx ↦ hell_upper x (hB2U hx))
      w (fun x i ↦ pd i w x) G hw2 hG2 (η y) (fun x j ↦ pd j (η y) x) C₀ hC₀ hη01
      (fun x hx ↦ hη1 x (Metric.ball_subset_closedBall hx)) hDη
      hint_quad hint_cross hint_Gcross hint_Gquad hint_eta2p2 htested
    -- bound `∫ w²` and `∫ |G|²` by `∫ |Du|²`
    have hw_le : ∫ x in Metric.ball y 2, w x ^ 2 ≤ ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 :=
      setIntegral_mono_on hw2 hDu2_int Metric.isOpen_ball.measurableSet fun x _ ↦
        Finset.single_le_sum (f := fun i ↦ pd i u x ^ 2) (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ k)
    have hG_le : ∫ x in Metric.ball y 2, ∑ j, G x j ^ 2 ≤
        (d : ℝ) ^ 2 * L ^ 2 * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hG2 (hDu2_int.const_mul _) Metric.isOpen_ball.measurableSet
        fun x hx ↦ ?_
      exact sum_sq_flux_le (fun i j ↦ pd k (fun z ↦ a z i j) x) (fun i ↦ pd i u x)
        fun i j ↦ haL x hx i j k
    calc ∫ x in Metric.ball y 1, ∑ i, pd i (pd k u) x ^ 2
        ≤ 2 / μ * (A * (∫ x in Metric.ball y 2, w x ^ 2) +
            B * (∫ x in Metric.ball y 2, ∑ j, G x j ^ 2)) := hcacc
      _ ≤ 2 / μ * (A * (∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2) +
            B * ((d : ℝ) ^ 2 * L ^ 2 * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2)) := by
          gcongr
      _ = C' * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by rw [hC'_def]; ring
  /- sum over `k` -/
  have hint_k : ∀ k : Fin d, IntegrableOn (fun x ↦ ∑ i, pd i (pd k u) x ^ 2) (Metric.ball y 1) :=
    fun k ↦ ((continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_pd_of_isOpen hU (contDiffOn_pd_of_isOpen (n := 1) hU hu k) i).pow 2).mono
        hB1U).integrableOn_compact (isCompact_closedBall y 1)
      |>.mono_set Metric.ball_subset_closedBall
  have hswap : ∀ x, ∑ i, ∑ k, pd i (pd k u) x ^ 2 = ∑ k, ∑ i, pd i (pd k u) x ^ 2 := fun x ↦
    Finset.sum_comm
  calc ∫ x in Metric.ball y 1, ∑ i, ∑ k, pd i (pd k u) x ^ 2
      = ∑ k, ∫ x in Metric.ball y 1, ∑ i, pd i (pd k u) x ^ 2 := by
        simp_rw [hswap]
        exact integral_finsetSum _ fun k _ ↦ hint_k k
    _ ≤ ∑ _k : Fin d, C' * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hk k
    _ = d * C' * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by simp; ring
    _ ≤ (d * C' + 1) * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
        gcongr; linarith

/-- **The weak divergence-form identity for `C¹` test functions.**  If the continuous flux `F`
on the open set `U` satisfies `∫ Σⱼ ∂ⱼφ Fⱼ = 0` for all `C²` test functions compactly supported
in `U`, the same holds for all `C¹` test functions compactly supported in `U` (mollification;
`PDEResLib.SmoothTestFunctionDensity`). -/
theorem weak_identity_of_C2_tests {U : Set E} (hU : IsOpen U) {F : E → Fin d → ℝ}
    (hF : ∀ j, ContinuousOn (fun x ↦ F x j) U)
    (h : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ∑ j, pd j φ x * F x j = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, ∑ j, pd j φ x * F x j = 0 :=
  PDEResLib.SmoothTestFunctionDensity.integral_sum_dirDeriv_mul_eq_zero_of_forall_smooth
    hU (fun j : Fin d ↦ EuclideanSpace.single j 1) hF
    (fun ψ hψ hψc hψU ↦ h ψ (contDiff_infty.mp hψ 2) hψc hψU) hφ hφc hφU

/-- **Interior `H²` estimate** (uniform constant, no density hypothesis).  For every dimension
`d`, ellipticity constant `μ > 0` and coefficient-derivative bound `L` there is `C > 0` such
that: whenever `U ⊆ ℝ^d` is open, `closedBall y 2 ⊆ U`, `A = (aⁱʲ)` is symmetric on `U` with
`μ|ξ|² ≤ ξᵀAξ ≤ μ⁻¹|ξ|²`, `aⁱʲ ∈ C¹(U)` with `|∂ₖaⁱʲ| ≤ L` on `B(y,2)`, and `u ∈ C²(U)` solves
`Σⱼ ∂ⱼ(Σᵢ aⁱʲ ∂ᵢu) = 0` on `U`, then

  `∫_{B(y,1)} Σᵢₖ (∂ᵢ∂ₖu)² ≤ C ∫_{B(y,2)} Σᵢ (∂ᵢu)²`. -/
theorem interior_H2_estimate_unconditional {μ L : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set E), IsOpen U → ∀ (y : E), Metric.closedBall y 2 ⊆ U →
      ∀ (a : E → Fin d → Fin d → ℝ) (u : E → ℝ),
      (∀ x ∈ U, ∀ i j, a x i j = a x j i) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ μ⁻¹ * ∑ i, ξ i ^ 2) →
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      (∀ x ∈ Metric.ball y 2, ∀ i j k, |pd k (fun z ↦ a z i j) x| ≤ L) →
      ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, ∑ j, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x = 0) →
      ∫ x in Metric.ball y 1, ∑ i, ∑ k, pd i (pd k u) x ^ 2 ≤
        C * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
  obtain ⟨C, hC, h⟩ := interior_H2_estimate_of_dens (d := d) (L := L) hμ
  refine ⟨C, hC, fun U hU y hy a u hsymm hlow hup ha haL hu heq ↦
    h U hU y hy a u hsymm hlow hup ha haL hu heq fun F hF hC2 φ hφ hφc hφU ↦ ?_⟩
  exact weak_identity_of_C2_tests Metric.isOpen_ball
    (fun j ↦ (hF j).mono (Metric.ball_subset_closedBall.trans hy)) hC2 hφ hφc hφU

/-- **Interior `H²` estimate** (uniform constant), older interface: the coefficient bound
`|∂ₖaⁱʲ| ≤ L` is assumed on all of `U` and the weak divergence-form identity `hdens` is taken as
a hypothesis (see `interior_H2_estimate_unconditional` for the version without it). -/
theorem interior_H2_estimate {μ L : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set E), IsOpen U → ∀ (y : E), Metric.closedBall y 2 ⊆ U →
      ∀ (a : E → Fin d → Fin d → ℝ) (u : E → ℝ),
      (∀ x ∈ U, ∀ i j, a x i j = a x j i) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ U, ∀ ξ : Fin d → ℝ, ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ μ⁻¹ * ∑ i, ξ i ^ 2) →
      (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      (∀ x ∈ U, ∀ i j k, |pd k (fun z ↦ a z i j) x| ≤ L) →
      ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, ∑ j, pd j (fun z ↦ ∑ i, a z i j * pd i u z) x = 0) →
      (∀ F : E → Fin d → ℝ, (∀ j, ContinuousOn (fun x ↦ F x j) U) →
        (∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball y 2 →
          ∫ x, ∑ j, pd j φ x * F x j = 0) →
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball y 2 →
          ∫ x, ∑ j, pd j φ x * F x j = 0) →
      ∫ x in Metric.ball y 1, ∑ i, ∑ k, pd i (pd k u) x ^ 2 ≤
        C * ∫ x in Metric.ball y 2, ∑ i, pd i u x ^ 2 := by
  obtain ⟨C, hC, h⟩ := interior_H2_estimate_of_dens (d := d) (L := L) hμ
  exact ⟨C, hC, fun U hU y hy a u hsymm hlow hup ha haL hu heq hdens ↦
    h U hU y hy a u hsymm hlow hup ha
      (fun x hx ↦ haL x (Metric.ball_subset_closedBall.trans hy hx)) hu heq hdens⟩

end Elliptic

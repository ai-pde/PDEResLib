import PDEResLib.ConvexIntegration.Torus.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Calculus of periodic functions on `ℝ^ι`

* Derivatives of periodic functions are periodic (`IsPeriodic.fderiv`, `IsPeriodic.iteratedFDeriv`,
  `IsPeriodic.pd`), hence continuous periodic derivatives are bounded.
* **Scaling of derivatives under dilations**: for `f ∈ C^k` and `λ ∈ ℕ`,
  `D^k (f(λ ·))(x) = λ^k (D^k f)(λ x)` (`iteratedFDeriv_nsmul_apply`), so on the torus
  `‖D^k (f(λ ·))‖_{L^p(𝕋^ι)} = λ^k ‖D^k f‖_{L^p(𝕋^ι)}` (`eLpNorm_iteratedFDeriv_nsmul`) — the
  scaling law (32) of Modena–Székelyhidi for the oscillating/concentrating building blocks.
* The coordinate differential operators on `ℝ^ι`: partial derivatives `pd i f = ∂ᵢ f`, the gradient
  `grad`, the divergence `div F = Σᵢ ∂ᵢ Fᵢ` and the Laplacian `lap f = Σᵢ ∂ᵢ∂ᵢ f`, with their
  smoothness, periodicity, linearity, Leibniz and dilation rules.

The partial derivative `pd i f x = Df(x) eᵢ` agrees definitionally with `PeriodicDivergence.pd` of
`Toolkit/Calculus/DivergenceTheorem/PeriodicDivergenceTheorem.lean` when `ι = Fin (n+1)`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Torus

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Derivatives of periodic functions are periodic -/

/-- If `f` is periodic, then `_root_.iteratedFDeriv ℝ n f` is periodic. -/
theorem IsPeriodic.iteratedFDeriv {f : (ι → ℝ) → E} (hf : IsPeriodic f) (n : ℕ) :
    IsPeriodic (_root_.iteratedFDeriv ℝ n f) := fun m x ↦ by
  rw [← _root_.iteratedFDeriv_comp_add_right n (latticePt m) x]
  congr 1
  funext z
  exact hf m z

omit [Fintype ι] in
/-- If `f` is periodic, then `_root_.fderiv ℝ f` is periodic. -/
theorem IsPeriodic.fderiv {f : (ι → ℝ) → E} (hf : IsPeriodic f) :
    IsPeriodic (_root_.fderiv ℝ f) := fun m x ↦ by
  rw [← _root_.fderiv_comp_add_right (latticePt m)]
  congr 1
  funext z
  exact hf m z

omit [Fintype ι] in
/-- If `f` is periodic, then the map `fun x ↦ _root_.fderiv ℝ f x v` is periodic. -/
theorem IsPeriodic.fderiv_apply {f : (ι → ℝ) → E} (hf : IsPeriodic f) (v : ι → ℝ) :
    IsPeriodic (fun x ↦ _root_.fderiv ℝ f x v) :=
  hf.fderiv.comp' fun L ↦ L v

/-- A periodic `C^n` function has bounded derivatives of every order `k ≤ n`. -/
theorem IsPeriodic.exists_bound_iteratedFDeriv {f : (ι → ℝ) → E} (hf : IsPeriodic f) {k : ℕ}
    {n : WithTop ℕ∞} (hc : ContDiff ℝ n f) (hk : k ≤ n) :
    ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ k f x‖ ≤ C :=
  (hf.iteratedFDeriv k).exists_bound (hc.continuous_iteratedFDeriv hk)

/-! ### Scaling of derivatives under dilations -/

/-- `D^k (f(c ·))(x) = c^k (D^k f)(c x)` for `f ∈ C^k`. -/
theorem iteratedFDeriv_const_smul_apply {f : (ι → ℝ) → E} {k : ℕ} (hf : ContDiff ℝ k f) (c : ℝ)
    (x : ι → ℝ) :
    iteratedFDeriv ℝ k (fun z ↦ f (c • z)) x = c ^ k • iteratedFDeriv ℝ k f (c • x) :=
  congrFun (iteratedFDeriv_comp_const_smul c hf) x

/-- If `f` is of differentiability order `k`, then the norm of `iteratedFDeriv ℝ k (fun z ↦ f (c
• z)) x` equals `|c| ^ k * ‖iteratedFDeriv ℝ k f (c • x)‖`. -/
theorem norm_iteratedFDeriv_const_smul {f : (ι → ℝ) → E} {k : ℕ} (hf : ContDiff ℝ k f) (c : ℝ)
    (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ k (fun z ↦ f (c • z)) x‖ = |c| ^ k * ‖iteratedFDeriv ℝ k f (c • x)‖ := by
  rw [iteratedFDeriv_const_smul_apply hf c x, norm_smul, norm_pow, Real.norm_eq_abs]

/-- `D^k (f(n ·))(x) = n^k (D^k f)(n x)` for `n ∈ ℕ`. -/
theorem iteratedFDeriv_nsmul_apply {f : (ι → ℝ) → E} {k : ℕ} (hf : ContDiff ℝ k f) (n : ℕ)
    (x : ι → ℝ) :
    iteratedFDeriv ℝ k (fun z ↦ f ((n : ℝ) • z)) x
      = (n : ℝ) ^ k • iteratedFDeriv ℝ k f ((n : ℝ) • x) :=
  iteratedFDeriv_const_smul_apply hf n x

/-- **Scaling law on the torus**: `‖D^k (f(n ·))‖_{L^p(𝕋^ι)} = n^k ‖D^k f‖_{L^p(𝕋^ι)}` for periodic
`f ∈ C^k`, `n ∈ ℕ`, `n ≠ 0` and `p < ∞`. -/
theorem eLpNorm_iteratedFDeriv_nsmul {f : (ι → ℝ) → E} (hf : IsPeriodic f) {k : ℕ}
    (hc : ContDiff ℝ k f) {n : ℕ} (hn : n ≠ 0) {p : ENNReal} (hp : p ≠ ⊤) :
    eLpNorm (iteratedFDeriv ℝ k (fun z ↦ f ((n : ℝ) • z))) p (vol ι)
      = (n : ENNReal) ^ k * eLpNorm (iteratedFDeriv ℝ k f) p (vol ι) := by
  have h : iteratedFDeriv ℝ k (fun z ↦ f ((n : ℝ) • z))
      = (n : ℝ) ^ k • fun x ↦ iteratedFDeriv ℝ k f ((n : ℝ) • x) := by
    funext x; exact iteratedFDeriv_nsmul_apply hc n x
  have hs := eLpNorm_const_smul ((n : ℝ) ^ k) (fun x ↦ iteratedFDeriv ℝ k f ((n : ℝ) • x)) p
    (vol ι)
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ k f) (vol ι) :=
    (hc.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
  have hmc : AEStronglyMeasurable (fun x ↦ iteratedFDeriv ℝ k f ((n : ℝ) • x)) (vol ι) :=
    ((hc.continuous_iteratedFDeriv le_rfl).comp (continuous_const_smul _)).aestronglyMeasurable
  have hdilate := eLpNorm_nsmul (hf.iteratedFDeriv k)
    (hc.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable hn hp
  rw [h, hs, hdilate]
  congr 1
  rw [eNorm_pow, Real.eNorm_natCast]

/-! ### Coordinate differential operators on `ℝ^ι` -/

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The partial derivative `∂ᵢ f (x) = Df(x) eᵢ`. -/
noncomputable def pd (i : ι) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

omit [Fintype ι] in
/-- The gradient `∇f = (∂₁ f, …, ∂_d f)` of a scalar function. -/
noncomputable def grad (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ pd i f x

/-- The divergence `div F = Σᵢ ∂ᵢ Fᵢ` of a vector field. -/
noncomputable def div (F : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, pd i (fun y ↦ F y i) x

/-- The Laplacian `Δf = Σᵢ ∂ᵢ∂ᵢ f`. -/
noncomputable def lap (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, pd i (pd i f) x

omit [Fintype ι] in
/-- `pd i f x` equals `fderiv ℝ f x (Pi.single i 1)`. -/
lemma pd_apply (i : ι) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    pd i f x = fderiv ℝ f x (Pi.single i 1) := rfl

omit [Fintype ι] in
/-- `grad f x i` equals `pd i f x`. -/
lemma grad_apply (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : grad f x i = pd i f x := rfl

/-- The Laplacian of `f` equals the divergence of `grad f`. -/
lemma lap_eq_div_grad (f : (ι → ℝ) → ℝ) : lap f = div (grad f) := rfl

section properties

variable {f g : (ι → ℝ) → E}

omit [Fintype ι] in
/-- If `f` is periodic, then `Torus.pd i f` is periodic. -/
theorem IsPeriodic.pd (hf : IsPeriodic f) (i : ι) : IsPeriodic (Torus.pd i f) :=
  hf.fderiv_apply _

omit [Fintype ι] in
/-- If `f` is periodic, then `Torus.grad f` is periodic. -/
theorem IsPeriodic.grad {f : (ι → ℝ) → ℝ} (hf : IsPeriodic f) : IsPeriodic (Torus.grad f) :=
  IsPeriodic.pi fun i ↦ hf.pd i

/-- If `F` is periodic, then `Torus.div F` is periodic. -/
theorem IsPeriodic.div {F : (ι → ℝ) → ι → ℝ} (hF : IsPeriodic F) : IsPeriodic (Torus.div F) :=
  IsPeriodic.sum Finset.univ fun i _ ↦ (hF.apply i).pd i

/-- If `f` is periodic, then `Torus.lap f` is periodic. -/
theorem IsPeriodic.lap {f : (ι → ℝ) → ℝ} (hf : IsPeriodic f) : IsPeriodic (Torus.lap f) :=
  IsPeriodic.sum Finset.univ fun i _ ↦ (hf.pd i).pd i

/-- `∂ᵢ f ∈ C^k` when `f ∈ C^{k+1}`. -/
theorem contDiff_pd {k n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hkn : k + 1 ≤ n) (i : ι) :
    ContDiff ℝ k (pd i f) :=
  (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : ι → ℝ)).contDiff.comp (hf.fderiv_right hkn)

/-- `∂ᵢ f` is smooth when `f` is. -/
theorem contDiff_pd_smooth (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (pd i f) :=
  contDiff_pd hf (by simp) i

/-- `∇f ∈ C^k` when `f ∈ C^{k+1}`. -/
theorem contDiff_grad {f : (ι → ℝ) → ℝ} {k n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hkn : k + 1 ≤ n) :
    ContDiff ℝ k (grad f) :=
  contDiff_pi.2 fun i ↦ contDiff_pd hf hkn i

/-- If `f` is smooth, then the gradient of `f` is smooth. -/
theorem contDiff_grad_smooth {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grad f) :=
  contDiff_pi.2 fun i ↦ contDiff_pd_smooth hf i

/-- If `F` is smooth, then the divergence of `F` is smooth. -/
theorem contDiff_div_smooth {F : (ι → ℝ) → ι → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (div F) :=
  ContDiff.sum fun i _ ↦ contDiff_pd_smooth ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp hF) i

/-- If `f` is smooth, then the Laplacian of `f` is smooth. -/
theorem contDiff_lap_smooth {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun i _ ↦ contDiff_pd_smooth (contDiff_pd_smooth hf i) i

/-- If `f` is of differentiability order `n` and `1 ≤ n`, then the partial derivative of `f` in
direction `i` is continuous. -/
theorem continuous_pd {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (i : ι) :
    Continuous (pd i f) :=
  (contDiff_pd (k := 0) hf (by simpa using hn) i).continuous

omit [Fintype ι] in
/-- If `f` is differentiable and `g` is differentiable, then `pd i` preserves addition. -/
theorem pd_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : ι) :
    pd i (f + g) = pd i f + pd i g := by
  funext x
  simp only [pd, Pi.add_apply]
  rw [fderiv_add (hf x) (hg x)]
  rfl

omit [Fintype ι] in
/-- If `f` is differentiable and `g` is differentiable, then `pd i` preserves subtraction. -/
theorem pd_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : ι) :
    pd i (f - g) = pd i f - pd i g := by
  funext x
  simp only [pd, Pi.sub_apply]
  rw [fderiv_sub (hf x) (hg x)]
  rfl

omit [Fintype ι] in
/-- `pd` commutes with negation. -/
theorem pd_neg (i : ι) : pd i (-f) = -pd i f := by
  funext x
  simp only [pd, Pi.neg_apply]
  rw [fderiv_neg]
  rfl

omit [Fintype ι] in
/-- If `f` is differentiable, then `pd i` preserves scalar multiplication. -/
theorem pd_const_smul (hf : Differentiable ℝ f) (c : ℝ) (i : ι) : pd i (c • f) = c • pd i f := by
  funext x
  simp only [pd, Pi.smul_apply]
  rw [fderiv_const_smul (hf x) c]
  rfl

omit [Fintype ι] in
/-- The partial derivative of `(fun _ : ι → ℝ ↦ a)` in direction `i` vanishes. -/
theorem pd_const (a : E) (i : ι) : pd i (fun _ : ι → ℝ ↦ a) = 0 := by
  funext x
  simp [pd]

omit [Fintype ι] in
/-- If `∀ j ∈ s, Differentiable ℝ (F j)`, then the partial derivative of `(fun x ↦ ∑ j ∈ s, F j
x)` in direction `i` is given pointwise by `fun x ↦ ∑ j ∈ s, pd i (F j) x`. -/
theorem pd_sum {δ : Type*} (s : Finset δ) {F : δ → (ι → ℝ) → E}
    (hF : ∀ j ∈ s, Differentiable ℝ (F j)) (i : ι) :
    pd i (fun x ↦ ∑ j ∈ s, F j x) = fun x ↦ ∑ j ∈ s, pd i (F j) x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_sum (fun j hj ↦ hF j hj x)]
  simp

omit [Fintype ι] in
/-- Leibniz rule for scalar functions. -/
theorem pd_mul [Finite ι] {f g : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : ι) :
    pd i (f * g) = pd i f * g + f * pd i g := by
  have := Fintype.ofFinite ι
  funext x
  simp only [pd, Pi.mul_apply, Pi.add_apply]
  rw [fderiv_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- Leibniz rule for a scalar times a vector-valued function. -/
theorem pd_smul [Finite ι] {φ : (ι → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (hf : Differentiable ℝ f) (i : ι) :
    pd i (fun x ↦ φ x • f x) = fun x ↦ pd i φ x • f x + φ x • pd i f x := by
  have := Fintype.ofFinite ι
  funext x
  simp only [pd]
  rw [fderiv_fun_smul (hφ x) (hf x)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_comm]

omit [Fintype ι] in
/-- `∂ᵢ (f(c ·))(x) = c ∂ᵢ f (c x)`. -/
theorem pd_comp_const_smul [Finite ι] (c : ℝ) (i : ι) :
    pd i (fun z ↦ f (c • z)) = fun x ↦ c • pd i f (c • x) := by
  have := Fintype.ofFinite ι
  funext x
  simp only [pd]
  rw [fderiv_comp_smul]
  simp

end properties

end Torus

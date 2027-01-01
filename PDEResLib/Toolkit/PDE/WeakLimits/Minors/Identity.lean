import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.WeakDeriv
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Minors of a gradient: integration by parts for smooth functions

For functions `ψ₀, …, ψₙ` and vectors `a₀, …, aₙ`, the minor `det (Dψᵢ(aⱼ))ᵢⱼ` of the gradient is a
divergence. Tested with `φ`,
`∫ φ det (Dψ₀, Dψ₁, …, Dψₙ) = -∫ ψ₀ det (Dφ, Dψ₁, …, Dψₙ)`.

## Main definitions

* `PDEResLib.minor L a = det (Lᵢ(aⱼ))ᵢⱼ` for linear forms `Lᵢ` and vectors `aⱼ`.

## Main results

* `PDEResLib.sum_fderiv_minor_eq_zero`: **the cofactors of a gradient are divergence free**:
  `Σⱼ (-1)ʲ ∂_{aⱼ} det (Dψᵢ(aₗ))_{i, l ≠ j} = 0`.
* `PDEResLib.sum_fderiv_mul_minor_eq`: a minor of a gradient is a divergence.
* `PDEResLib.integral_mul_minor_eq_neg`: the integration by parts above, for `ψᵢ ∈ C²(Ω)`.

## Implementation notes

`det (Dψᵢ(aₗ))` is the value on `(aₗ)` of the pull-back of the volume form of `ℝⁿ` by
`(ψ₁, …, ψₙ)`, and the exterior derivative commutes with pull-backs (`extDeriv_pullback`).
-/

open MeasureTheory TopologicalSpace Set
open scoped Distributions

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **minor** `det (Lᵢ(aⱼ))ᵢⱼ` of linear forms `L₀, …, Lₙ₋₁` on the vectors `a₀, …, aₙ₋₁`. -/
def minor {n : ℕ} (L : Fin n → E →L[ℝ] ℝ) (a : Fin n → E) : ℝ :=
  Matrix.det (Matrix.of fun i j ↦ L i (a j))

/-- Expansion of a minor in its first row. -/
theorem minor_succ {n : ℕ} (L : Fin (n + 1) → E →L[ℝ] ℝ) (a : Fin (n + 1) → E) :
    minor L a = ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * L 0 (a j) *
      minor (fun i ↦ L i.succ) (fun l ↦ a (j.succAbove l)) :=
  Matrix.det_succ_row_zero _

/-- The volume form of `ℝⁿ`: `(v₀, …, vₙ₋₁) ↦ det (vⱼ(i))ᵢⱼ`. -/
private def volForm (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating (R := ℝ) (n := Fin n) with
    cont := by
      change Continuous fun v : Fin n → Fin n → ℝ ↦ Matrix.det (Matrix.of v)
      exact Continuous.matrix_det continuous_id }

/-- The value of the volume form is a determinant. -/
private theorem volForm_apply (n : ℕ) (v : Fin n → Fin n → ℝ) :
    volForm n v = Matrix.det (Matrix.of v) := rfl

/-- The minor of a gradient as a value of a differential form. -/
private def minorForm {n : ℕ} (ψ : Fin n → E → ℝ) (x : E) : E [⋀^Fin n]→L[ℝ] ℝ :=
  (volForm n).compContinuousLinearMap (fderiv ℝ (fun y i ↦ ψ i y) x)

/-- The value of `minorForm` is the minor of the gradient. -/
private theorem minorForm_apply {n : ℕ} {ψ : Fin n → E → ℝ} {x : E}
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) x) (a : Fin n → E) :
    minorForm ψ x a = minor (fun i ↦ fderiv ℝ (ψ i) x) a := by
  rw [minorForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, volForm_apply, minor,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
  rw [fderiv_pi hψ]
  rfl

/-- The form is differentiable where the functions are `C²`. -/
private theorem differentiableAt_minorForm {n : ℕ} {ψ : Fin n → E → ℝ} {x : E}
    (hψ : ∀ i, ContDiffAt ℝ 2 (ψ i) x) : DifferentiableAt ℝ (minorForm ψ) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ fun y i ↦ ψ i y) x :=
    ((contDiffAt_pi.2 hψ).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (differentiableAt_const _).continuousAlternatingMapCompContinuousLinearMap h1

/-- **The cofactors of a gradient are divergence free**: for `ψ₁, …, ψₙ` of class `C²` at `x`,
`Σⱼ (-1)ʲ ∂_{aⱼ} det (Dψᵢ(aₗ))_{i, l ≠ j} = 0`. -/
theorem sum_fderiv_minor_eq_zero {n : ℕ} {ψ : Fin n → E → ℝ} {x : E}
    (hψ : ∀ i, ContDiffAt ℝ 2 (ψ i) x) (a : Fin (n + 1) → E) :
    ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * fderiv ℝ (fun y ↦
      minor (fun i ↦ fderiv ℝ (ψ i) y) fun l ↦ a (j.succAbove l)) x (a j) = 0 := by
  have h0 : extDeriv (minorForm ψ) x = 0 := by
    have h1 := extDeriv_pullback (ω := fun _ ↦ volForm n) (f := fun y i ↦ ψ i y) (x := x)
      (r := 2) (differentiableAt_const _) (contDiffAt_pi.2 hψ) (by simp)
    have h2 : extDeriv (fun _ : Fin n → ℝ ↦ volForm n) = 0 := by
      ext y v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [h2] at h1
    simpa using! h1
  have hd := differentiableAt_minorForm hψ
  have h1 := extDeriv_apply hd a
  rw [h0] at h1
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1.symm
  have h2 : (fun y ↦ minor (fun i ↦ fderiv ℝ (ψ i) y) fun l ↦ a (j.succAbove l)) =ᶠ[nhds x]
      fun y ↦ minorForm ψ y (j.removeNth a) := by
    have h3 : ∀ᶠ y in nhds x, ∀ i, ContDiffAt ℝ 2 (ψ i) y :=
      Filter.eventually_all.2 fun i ↦ (hψ i).eventually (by simp)
    filter_upwards [h3] with y hy
    exact (minorForm_apply (fun i ↦ (hy i).differentiableAt two_ne_zero) _).symm
  rw [h2.fderiv_eq, zsmul_eq_mul]
  simp

/-- **A minor of a gradient is a divergence**: for `ψ₀` differentiable and `ψ₁, …, ψₙ` of class
`C²` at `x`, `Σⱼ ∂_{aⱼ} ((-1)ʲ ψ₀ det (Dψᵢ(aₗ))_{i ≥ 1, l ≠ j}) = det (Dψᵢ(aⱼ))`. -/
theorem sum_fderiv_mul_minor_eq {n : ℕ} {ψ : Fin (n + 1) → E → ℝ} {x : E}
    (h0 : DifferentiableAt ℝ (ψ 0) x) (hψ : ∀ i : Fin n, ContDiffAt ℝ 2 (ψ i.succ) x)
    (a : Fin (n + 1) → E) (hm : ∀ j : Fin (n + 1), DifferentiableAt ℝ
      (fun y ↦ minor (fun i : Fin n ↦ fderiv ℝ (ψ i.succ) y) fun l ↦ a (j.succAbove l)) x) :
    ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ (-1) ^ (j : ℕ) * (ψ 0 y *
      minor (fun i : Fin n ↦ fderiv ℝ (ψ i.succ) y) fun l ↦ a (j.succAbove l))) x (a j) =
        minor (fun i ↦ fderiv ℝ (ψ i) x) a := by
  have h (j : Fin (n + 1)) := ((h0.hasFDerivAt.fun_mul (hm j).hasFDerivAt).const_mul
    ((-1 : ℝ) ^ (j : ℕ))).fderiv
  have h1 := congrArg (ψ 0 x * ·) (sum_fderiv_minor_eq_zero hψ a)
  simp only [mul_zero, Finset.mul_sum] at h1
  rw [minor_succ, ← add_zero (∑ j, _ * _ * _), ← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h j]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

/-- The minor of a gradient of `C²` functions is `C¹`. -/
private theorem contDiffOn_minor {n : ℕ} {Ω : Opens E} {ψ : Fin n → E → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) Ω) (a : Fin n → E) :
    ContDiffOn ℝ 1 (fun x ↦ minor (fun i ↦ fderiv ℝ (ψ i) x) a) Ω := by
  simp only [minor, Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ ?_)
  exact ((hψ _).fderiv_of_isOpen Ω.isOpen (by norm_num)).clm_apply contDiffOn_const

/-- **Integration by parts for minors** of smooth functions: for `ψ₀, …, ψₙ ∈ C²(Ω)` and a test
function `φ`, `∫_Ω φ det (Dψ₀, …, Dψₙ) = -∫_Ω det (ψ₀ Dφ, Dψ₁, …, Dψₙ)`, where the minors are taken
on the vectors `a₀, …, aₙ`. -/
theorem integral_mul_minor_eq_neg [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ} {Ω : Opens E} {ψ : Fin (n + 1) → E → ℝ}
    (hψ : ∀ i, ContDiffOn ℝ 2 (ψ i) Ω) (φ : 𝓓(Ω, ℝ)) (a : Fin (n + 1) → E) :
    ∫ x in Ω, φ x * minor (fun i ↦ fderiv ℝ (ψ i) x) a ∂μ =
      -∫ x in Ω, minor (Fin.cons (ψ 0 x • fderiv ℝ φ x) fun i ↦ fderiv ℝ (ψ i.succ) x) a ∂μ := by
  -- the signed cofactors
  let m (j : Fin (n + 1)) (x : E) : ℝ :=
    minor (fun i : Fin n ↦ fderiv ℝ (ψ i.succ) x) fun l ↦ a (j.succAbove l)
  let g (j : Fin (n + 1)) (x : E) : ℝ := (-1) ^ (j : ℕ) * (ψ 0 x * m j x)
  have hm (j) : ContDiffOn ℝ 1 (m j) Ω := contDiffOn_minor (fun i ↦ hψ i.succ) _
  have hg (j) : ContDiffOn ℝ 1 (g j) Ω :=
    contDiffOn_const.mul (((hψ 0).of_le one_le_two).mul (hm j))
  have hdiff {h : E → ℝ} (hh : ContDiffOn ℝ 1 h Ω) {x : E} (hx : x ∈ Ω) : DifferentiableAt ℝ h x :=
    (hh.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have h1 (j) := integral_fderiv_testFunction_smul_eq_neg (μ := μ) (hg j) φ (a j)
  have hi₁ (j) : Integrable (fun x ↦ fderiv ℝ φ x (a j) * g j x) (μ.restrict Ω) :=
    (integrable_fderiv_testFunction_smul φ (a j)
      ((hg j).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).restrict
  have hi₂ (j) : Integrable (fun x ↦ φ x * fderiv ℝ (g j) x (a j)) (μ.restrict Ω) :=
    (TestFunction.integrable_smul φ
      ((((hg j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
        continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet)).restrict
  have h2 : ∫ x in Ω, minor (Fin.cons (ψ 0 x • fderiv ℝ φ x)
      fun i ↦ fderiv ℝ (ψ i.succ) x) a ∂μ =
      ∑ j, ∫ x in Ω, fderiv ℝ φ x (a j) * g j x ∂μ := by
    rw [← integral_finsetSum _ fun j _ ↦ hi₁ j]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [minor_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.cons_zero, Fin.cons_succ, smul_apply, smul_eq_mul, g, m]
    ring
  have h3 : ∫ x in Ω, φ x * minor (fun i ↦ fderiv ℝ (ψ i) x) a ∂μ =
      ∑ j, ∫ x in Ω, φ x * fderiv ℝ (g j) x (a j) ∂μ := by
    rw [← integral_finsetSum _ fun j _ ↦ hi₂ j]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [← Finset.mul_sum, ← sum_fderiv_mul_minor_eq (hdiff ((hψ 0).of_le one_le_two) hx)
      (fun i ↦ (hψ i.succ).contDiffAt (Ω.isOpen.mem_nhds hx)) a fun j ↦ hdiff (hm j) hx]
  rw [h2, h3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h8 := h1 j
  simp only [smul_eq_mul] at h8
  rw [h8, neg_neg]

end PDEResLib

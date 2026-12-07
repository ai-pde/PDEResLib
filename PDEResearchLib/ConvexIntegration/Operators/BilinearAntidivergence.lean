import PDEResearchLib.ConvexIntegration.Operators.Antidivergence
import PDEResearchLib.ConvexIntegration.Torus.Integration
import PDEResearchLib.ConvexIntegration.Torus.SmoothNorms
import Mathlib.Data.Matrix.Mul

/-!
# The bilinear antidivergence (Lemma 2.3 of Modena–Székelyhidi)

For `f` slowly varying and `h` fast oscillating with `∫ h = 0` and `∫ f h = 0`, the vector field

  `bilinearAntidiv f h = f · antidiv h − antidiv (∇f ⬝ antidiv h)`

solves `div (bilinearAntidiv f h) = f h` (`div_bilinearAntidiv`). With `h = g(λ ·)` the scaling
`antidiv (g(λ·)) = λ⁻¹ (antidiv g)(λ·)` makes every term small of order `λ⁻¹`, which is the gain
(24) of the paper (the `L^p` bounds are in `BilinearAntidivergenceBounds.lean`).

Here `∇f ⬝ F = Σᵢ ∂ᵢ f Fᵢ` is `dotProduct (grad f x) (F x)`.
-/

open MeasureTheory Set Filter
open scoped ContDiff

namespace Torus

variable {d : ℕ}

/-! ### Leibniz rules for the divergence -/

/-- If `F` is of differentiability order `n`, then the map `fun y => F y i` is of
differentiability order `n`. -/
theorem contDiff_coord {F : (Fin d → ℝ) → Fin d → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ n F)
    (i : Fin d) : ContDiff ℝ n fun y => F y i :=
  (contDiff_apply ℝ ℝ i).comp hF

/-- If `F` is differentiable, then `fun y => F y i` is differentiable. -/
theorem differentiable_coord {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F) (i : Fin d) :
    Differentiable ℝ fun y => F y i :=
  (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).differentiable.comp hF

/-- If `F` is continuous, then the map `fun y => F y i` is continuous. -/
theorem continuous_coord {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Continuous F) (i : Fin d) :
    Continuous fun y => F y i :=
  (continuous_apply i).comp hF

/-- If `F` is differentiable and `G` is differentiable, then `div` preserves subtraction. -/
theorem div_sub {F G : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) : div (F - G) = div F - div G := by
  funext x
  simp only [div, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => F y i - G y i) = (fun y => F y i) - fun y => G y i := rfl
  rw [this, pd_sub (differentiable_coord hF i) (differentiable_coord hG i)]
  rfl

/-- `div (f F) = ∇f ⬝ F + f div F`. -/
theorem div_smul {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} (hf : Differentiable ℝ f)
    (hF : Differentiable ℝ F) :
    div (fun x => f x • F x) = fun x => dotProduct (grad f x) (F x) + f x * div F x := by
  funext x
  simp only [div, dotProduct, grad_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun y => (f y • F y) i) = f * fun y => F y i := by funext y; simp
  rw [this, pd_mul hf (differentiable_coord hF i)]
  rfl

/-- Assume `f` is of differentiability order `m`, `n + 1 ≤ m`, and `F` is of differentiability
order `n`. Then the map `fun x => dotProduct (grad f x) (F x)` is of differentiability order `n`.
-/
theorem contDiff_dotProduct_grad {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    {m n : WithTop ℕ∞} (hf : ContDiff ℝ m f) (hmn : n + 1 ≤ m) (hF : ContDiff ℝ n F) :
    ContDiff ℝ n fun x => dotProduct (grad f x) (F x) := by
  simp only [dotProduct, grad_apply]
  exact ContDiff.sum fun i _ => (contDiff_pd hf hmn i).mul (contDiff_coord hF i)

/-- If `f` is continuously differentiable and `F` is continuous, then the map `fun x => dotProduct
(grad f x) (F x)` is continuous. -/
theorem continuous_dotProduct_grad {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hf : ContDiff ℝ 1 f) (hF : Continuous F) :
    Continuous fun x => dotProduct (grad f x) (F x) := by
  simp only [dotProduct, grad_apply]
  exact continuous_finsetSum _ fun i _ => (continuous_pd hf le_rfl i).mul (continuous_coord hF i)

/-- If `f` is periodic and `F` is periodic, then the map `fun x => dotProduct (Torus.grad f x) (F
x)` is periodic. -/
theorem IsPeriodic.dotProduct_grad {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hf : IsPeriodic f) (hF : IsPeriodic F) :
    IsPeriodic fun x => dotProduct (Torus.grad f x) (F x) := fun m x => by
  simp only [dotProduct, grad_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [(hf.pd i) m x, hF m x]

/-- `∫ ∇f ⬝ F = − ∫ f div F` for periodic `C¹` `f`, `F`. -/
theorem integral_dotProduct_grad {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hfp : IsPeriodic f) (hFp : IsPeriodic F) :
    ∫ x, dotProduct (grad f x) (F x) ∂(vol (Fin (n + 1)))
      = - ∫ x, f x * div F x ∂(vol (Fin (n + 1))) := by
  rw [integral_mul_div hf hF hfp hFp, neg_neg]
  rfl

/-! ### The bilinear antidivergence -/

/-- `bilinearAntidiv f h = f · antidiv h − antidiv (∇f ⬝ antidiv h)`. -/
noncomputable def bilinearAntidiv (f h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  f x • antidiv h x - antidiv (fun y => dotProduct (grad f y) (antidiv h y)) x

section properties

variable {f h : (Fin d → ℝ) → ℝ}

/-- Assume `f` is periodic, `f` is continuously differentiable, `h` is periodic, and `h` is
continuous. Then `Torus.bilinearAntidiv f h` is periodic. -/
theorem IsPeriodic.bilinearAntidiv (hf : IsPeriodic f) (hfc : ContDiff ℝ 1 f) (hh : IsPeriodic h)
    (hhc : Continuous h) : IsPeriodic (Torus.bilinearAntidiv f h) := by
  have hcont : Continuous fun y => dotProduct (Torus.grad f y) (Torus.antidiv h y) :=
    continuous_dotProduct_grad hfc (continuous_antidiv hhc)
  have h1 : IsPeriodic fun x => f x • Torus.antidiv h x := fun m x => by
    simp only
    rw [hf m x, (hh.antidiv hhc) m x]
  exact h1.sub ((hf.dotProduct_grad (hh.antidiv hhc)).antidiv hcont)

/-- If `f` is of differentiability order `(n : WithTop ℕ∞) + 1` and `h` is of differentiability
order `n`, then `bilinearAntidiv f h` is of differentiability order `n`. -/
theorem contDiff_bilinearAntidiv {n : ℕ} (hfc : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f)
    (hhc : ContDiff ℝ n h) : ContDiff ℝ n (bilinearAntidiv f h) :=
  ((hfc.of_le le_self_add).smul (contDiff_antidiv hhc)).sub
    (contDiff_antidiv (contDiff_dotProduct_grad hfc le_rfl (contDiff_antidiv hhc)))

/-- If `f` is smooth and `h` is smooth, then `bilinearAntidiv f h` is smooth. -/
theorem contDiff_bilinearAntidiv_smooth (hfc : ContDiff ℝ ∞ f) (hhc : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (bilinearAntidiv f h) :=
  contDiff_infty.2 fun n => contDiff_bilinearAntidiv (hfc.of_le (by exact_mod_cast le_top))
    (hhc.of_le (by exact_mod_cast le_top))

/-- If `f` is continuously differentiable and `h` is continuous, then `bilinearAntidiv f h` is
continuous. -/
theorem continuous_bilinearAntidiv (hfc : ContDiff ℝ 1 f) (hhc : Continuous h) :
    Continuous (bilinearAntidiv f h) :=
  (hfc.continuous.smul (continuous_antidiv hhc)).sub
    (continuous_antidiv (continuous_dotProduct_grad hfc (continuous_antidiv hhc)))

end properties

/-- **The bilinear antidivergence equation**: `div (bilinearAntidiv f h) = f h` when `∫ h = 0` and
`∫ f h = 0` (`f ∈ C²`, `h ∈ C¹`, both periodic). -/
theorem div_bilinearAntidiv {n : ℕ} {f h : (Fin (n + 1) → ℝ) → ℝ} (hf : IsPeriodic f)
    (hfc : ContDiff ℝ 2 f) (hh : IsPeriodic h) (hhc : ContDiff ℝ 1 h)
    (hh0 : ∫ x, h x ∂(vol (Fin (n + 1))) = 0) (hfh : ∫ x, f x * h x ∂(vol (Fin (n + 1))) = 0) :
    div (bilinearAntidiv f h) = fun x => f x * h x := by
  have hfc1 : ContDiff ℝ 1 f := hfc.of_le (by norm_num)
  have hR : IsPeriodic (antidiv h) := hh.antidiv hhc.continuous
  have hRc : ContDiff ℝ 1 (antidiv h) := contDiff_antidiv hhc
  set w := fun y => dotProduct (grad f y) (antidiv h y) with hwdef
  have hw : IsPeriodic w := hf.dotProduct_grad hR
  have hwc : ContDiff ℝ 1 w := contDiff_dotProduct_grad hfc (by norm_num) hRc
  have hw0 : ∫ x, w x ∂(vol (Fin (n + 1))) = 0 := by
    simp only [hwdef]
    rw [integral_dotProduct_grad hfc1 hRc hf hR, div_antidiv_of_integral_eq_zero hh hhc hh0, hfh,
      neg_zero]
  have hfd : Differentiable ℝ f := hfc1.differentiable one_ne_zero
  have hRd : Differentiable ℝ (antidiv h) := hRc.differentiable one_ne_zero
  show div ((fun x => f x • antidiv h x) - antidiv w) = _
  rw [div_sub (F := fun x => f x • antidiv h x) (hfd.smul hRd)
    ((contDiff_antidiv hwc).differentiable one_ne_zero), div_smul hfd hRd,
    div_antidiv_of_integral_eq_zero hw hwc hw0, div_antidiv_of_integral_eq_zero hh hhc hh0]
  funext x
  simp [hwdef]

/-! ### Zero data -/

section zero

variable {d : ℕ}

/-- `bilinearAntidiv (fun _ => (0 : ℝ)) h` is given pointwise by `fun _ => 0`. -/
theorem bilinearAntidiv_zero_fun (h : (Fin d → ℝ) → ℝ) :
    bilinearAntidiv (fun _ => (0 : ℝ)) h = fun _ => 0 := by
  funext x
  have hg : (fun y => dotProduct (grad (fun _ : Fin d → ℝ => (0 : ℝ)) y) (antidiv h y))
      = fun _ => 0 := by
    funext y
    have : grad (fun _ : Fin d → ℝ => (0 : ℝ)) y = 0 := by
      funext i; simp [grad_apply, pd_const]
    simp [this]
  simp [bilinearAntidiv, hg, antidiv_zero_fun]

end zero

end Torus

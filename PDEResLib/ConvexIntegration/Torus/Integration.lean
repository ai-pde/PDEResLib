import PDEResLib.ConvexIntegration.Torus.Calculus
import PDEResLib.Toolkit.Calculus.DivergenceTheorem.PeriodicDivergenceTheorem

/-!
# Integration by parts on the torus `𝕋^{n+1}`

The divergence theorem on the torus and its consequences, for `C¹`/`C²` periodic functions on
`ℝ^{n+1} = Fin (n+1) → ℝ` (the dimension type `Fin (n+1)` is forced by Mathlib's divergence theorem
on boxes; the library's `PeriodicDivergence.integral_divergence_eq_zero` is the underlying tool).

* `Torus.integral_div_eq_zero`: `∫_{𝕋} div F = 0` for a `C¹` periodic vector field `F`;
* `Torus.integral_pd_eq_zero`: `∫_{𝕋} ∂ᵢ f = 0`;
* `Torus.integral_mul_pd`: `∫_{𝕋} f ∂ᵢ g = − ∫_{𝕋} (∂ᵢ f) g`;
* `Torus.integral_mul_div`: `∫_{𝕋} f div F = − ∫_{𝕋} ∇f · F`;
* `Torus.integral_lap_eq_zero`, `Torus.integral_mul_lap`: `∫_{𝕋} Δf = 0` and
  `∫_{𝕋} g Δf = − ∫_{𝕋} ∇g · ∇f`.

All integrals are with respect to `vol (Fin (n+1)) = volume.restrict (cube _)`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Torus

variable {ι : Type*} [DecidableEq ι]

/-- `latticePt (Pi.single i (1 : ℤ))` equals `Pi.single i 1`. -/
lemma latticePt_single (i : ι) : latticePt (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [latticePt, h]

variable {n : ℕ}

/-- A `ℤ^{n+1}`-periodic function is `1`-periodic in every coordinate. -/
theorem IsPeriodic.isUnitPeriodic {α : Type*} {f : (Fin (n + 1) → ℝ) → α} (hf : IsPeriodic f) :
    PeriodicDivergence.IsUnitPeriodic f := fun x i => by
  rw [← latticePt_single i]; exact hf _ _

/-- `pd` agrees with the library's `PeriodicDivergence.pd`. -/
lemma pd_eq_periodicDivergence_pd (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → ℝ) :
    pd i f = PeriodicDivergence.pd i f := rfl

/-- The Laplacian of `f` equals `PeriodicDivergence.lap f`. -/
lemma lap_eq_periodicDivergence_lap (f : (Fin (n + 1) → ℝ) → ℝ) : lap f = PeriodicDivergence.lap f := rfl

section divergence

variable {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}

/-- The coordinate expression of the divergence through the full derivative. -/
lemma sum_fderiv_single_eq_div (hF : Differentiable ℝ F) (x : (Fin (n + 1) → ℝ)) :
    ∑ i, fderiv ℝ F x (Pi.single i 1) i = div F x := by
  unfold div pd
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_pi (differentiableAt_pi.1 (hF x))]
  simp

/-- If `F` is continuously differentiable, then the divergence of `F` is continuous. -/
lemma continuous_div (hF : ContDiff ℝ 1 F) : Continuous (div F) :=
  continuous_finsetSum _ fun i _ => continuous_pd ((contDiff_apply ℝ (fun _ => ℝ) i).comp hF) le_rfl i

/-- **Divergence theorem on the torus**: `∫_{𝕋} div F = 0` for a `C¹` periodic vector field. -/
theorem integral_div_eq_zero (hF : ContDiff ℝ 1 F) (hper : IsPeriodic F) :
    ∫ x, div F x ∂(vol (Fin (n + 1))) = 0 := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcont : Continuous fun x => ∑ i, fderiv ℝ F x (Pi.single i 1) i := by
    simp_rw [sum_fderiv_single_eq_div hFd]; exact continuous_div hF
  have h := PeriodicDivergence.integral_divergence_eq_zero F (fderiv ℝ F) hF.continuous
    (fun x => (hFd x).hasFDerivAt) hper.isUnitPeriodic hcont
  simp_rw [sum_fderiv_single_eq_div hFd] at h
  rwa [vol, setIntegral_cube_eq_Icc]

end divergence

section parts

variable {f g : (Fin (n + 1) → ℝ) → ℝ}

/-- If `f` is differentiable, then the partial derivative of `fun y => f y * c` in direction `i`
is given pointwise by `fun x => pd i f x * c`. -/
lemma pd_mul_const (hf : Differentiable ℝ f) (c : ℝ) (i : Fin (n + 1)) :
    pd i (fun y => f y * c) = fun x => pd i f x * c := by
  funext x
  simp only [pd]
  rw [fderiv_mul_const (hf x)]
  simp [mul_comm]

/-- `∫_{𝕋} ∂ᵢ f = 0` for `C¹` periodic `f`. -/
theorem integral_pd_eq_zero (hf : ContDiff ℝ 1 f) (hper : IsPeriodic f) (i : Fin (n + 1)) :
    ∫ x, pd i f x ∂(vol (Fin (n + 1))) = 0 := by
  -- the vector field `f eᵢ`
  set F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => f x • Pi.single i (1 : ℝ) with hF
  have hFc : ContDiff ℝ 1 F := hf.smul contDiff_const
  have hFp : IsPeriodic F := fun m x => by simp only [hF, hper m x]
  have hdiv : div F = pd i f := by
    funext x
    unfold div
    have : ∀ j, pd j (fun y => F y j) x = pd j f x * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j := by
      intro j
      have : (fun y => F y j) = fun y => f y * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j := by
        funext y; simp [hF]
      rw [this, pd_mul_const (hf.differentiable one_ne_zero)]
    simp_rw [this]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← hdiv]
  exact integral_div_eq_zero hFc hFp

/-- **Integration by parts**: `∫_{𝕋} f ∂ᵢ g = − ∫_{𝕋} (∂ᵢ f) g` for `C¹` periodic `f, g`. -/
theorem integral_mul_pd (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfp : IsPeriodic f)
    (hgp : IsPeriodic g) (i : Fin (n + 1)) :
    ∫ x, f x * pd i g x ∂(vol (Fin (n + 1))) = - ∫ x, pd i f x * g x ∂(vol (Fin (n + 1))) := by
  have h := integral_pd_eq_zero (f := f * g) (hf.mul hg) (hfp.mul hgp) i
  rw [pd_mul (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero)] at h
  have h1 : Integrable (fun x => pd i f x * g x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous ((continuous_pd hf le_rfl i).mul hg.continuous)
  have h2 : Integrable (fun x => f x * pd i g x) (vol (Fin (n + 1))) :=
    integrable_vol_of_continuous (hf.continuous.mul (continuous_pd hg le_rfl i))
  have : ∫ x, (pd i f * g + f * pd i g) x ∂(vol (Fin (n + 1)))
      = ∫ x, pd i f x * g x ∂(vol (Fin (n + 1))) + ∫ x, f x * pd i g x ∂(vol (Fin (n + 1))) := by
    simp only [Pi.add_apply, Pi.mul_apply]
    exact integral_add h1 h2
  rw [this] at h
  linarith

/-- `∫_{𝕋} f div F = − ∫_{𝕋} ∇f · F` for `C¹` periodic `f` and `F`. -/
theorem integral_mul_div {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F)
    (hfp : IsPeriodic f) (hFp : IsPeriodic F) :
    ∫ x, f x * div F x ∂(vol (Fin (n + 1)))
      = - ∫ x, ∑ i, pd i f x * F x i ∂(vol (Fin (n + 1))) := by
  have hFi : ∀ i, ContDiff ℝ 1 fun y => F y i := fun i => (contDiff_apply ℝ (fun _ => ℝ) i).comp hF
  have hFip : ∀ i, IsPeriodic fun y => F y i := fun i => hFp.apply i
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable (fun x => f x * pd i (fun y => F y i) x) (vol (Fin (n + 1))) := fun i _ =>
    integrable_vol_of_continuous (hf.continuous.mul (continuous_pd (hFi i) le_rfl i))
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable (fun x => pd i f x * F x i) (vol (Fin (n + 1))) := fun i _ =>
    integrable_vol_of_continuous
      ((continuous_pd hf le_rfl i).mul ((continuous_apply i).comp hF.continuous))
  simp_rw [div, Finset.mul_sum]
  rw [integral_finsetSum _ h1, integral_finsetSum _ h2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_mul_pd hf (hFi i) hfp (hFip i) i

/-- `∫_{𝕋} Δf = 0` for `C²` periodic `f`. -/
theorem integral_lap_eq_zero (hf : ContDiff ℝ 2 f) (hper : IsPeriodic f) :
    ∫ x, lap f x ∂(vol (Fin (n + 1))) = 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      Integrable (fun x => pd i (pd i f) x) (vol (Fin (n + 1))) := fun i _ =>
    integrable_vol_of_continuous (continuous_pd (contDiff_pd (k := 1) hf (by norm_num) i) le_rfl i)
  unfold lap
  rw [integral_finsetSum _ h]
  exact Finset.sum_eq_zero fun i _ =>
    integral_pd_eq_zero (contDiff_pd (k := 1) hf (by norm_num) i) (hper.pd i) i

/-- `∫_{𝕋} g Δf = − ∫_{𝕋} ∇g · ∇f` for `C²` periodic `f` and `C¹` periodic `g`. -/
theorem integral_mul_lap (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hfp : IsPeriodic f)
    (hgp : IsPeriodic g) :
    ∫ x, g x * lap f x ∂(vol (Fin (n + 1)))
      = - ∫ x, ∑ i, pd i g x * pd i f x ∂(vol (Fin (n + 1))) := by
  have := integral_mul_div hg (contDiff_grad hf (by norm_num)) hgp hfp.grad
  exact this

end parts

end Torus

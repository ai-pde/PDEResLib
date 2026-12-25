import PDE.Basics.Heat.HeatMaximumPrincipleND
import PDE.Basics.Laplace.FundamentalSolutionND

/-!
# Calculus rules for the Laplacian on `ℝⁿ`

Rules for the project Laplacian `Heat.laplacian u x = tr (D(∇u)(x))` on
`E n = EuclideanSpace ℝ (Fin n)`:

* `fderiv_apply_eq_inner_gradient`: `Df(x) v = ⟪∇f(x), v⟫`;
* `gradient_mul`: gradient of a product (see `gradient_const_mul_scalar` for constant multiples);
* `laplacian_mul_of_differentiable`, `laplacian_mul`: the product rule
  `Δ(fg) = f Δg + 2 ⟪∇f, ∇g⟫ + g Δf`;
* `laplacian_const_mul`: `Δ(c f) = c Δf`;
* `gradient_comp_smul`, `laplacian_comp_smul`: dilations `Δ(u(c •))(x) = c² Δu(c • x)`;
* `gradient_comp_add_const`, `laplacian_comp_add_const`: translations.

The dilation/translation rules are unconditional (they hold with the junk value `0` at
non-differentiable points); the product rule needs `f` to be `C²` at `x` and `g` differentiable
near `x` with `∇g` differentiable at `x` (in particular for `f, g` both `C²` at `x`).
-/

open InnerProductSpace Filter Topology

namespace Heat

variable {n : ℕ}

/-- `Df(x) v = ⟪∇f(x), v⟫`. -/
lemma fderiv_apply_eq_inner_gradient (f : E n → ℝ) (x v : E n) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
  unfold gradient
  rw [toDual_symm_apply]

/-- Gradient of a product. -/
lemma gradient_mul {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  unfold gradient
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv, map_add, map_smul, map_smul]

lemma trace_clm_add (A B : E n →L[ℝ] E n) :
    LinearMap.trace ℝ (E n) ((A + B : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      LinearMap.trace ℝ (E n) (A : E n →ₗ[ℝ] E n) + LinearMap.trace ℝ (E n) (B : E n →ₗ[ℝ] E n) := by
  rw [ContinuousLinearMap.toLinearMap_add, map_add]

lemma trace_clm_smul (c : ℝ) (A : E n →L[ℝ] E n) :
    LinearMap.trace ℝ (E n) ((c • A : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      c * LinearMap.trace ℝ (E n) (A : E n →ₗ[ℝ] E n) := by
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

lemma trace_clm_smulRight (L : E n →L[ℝ] ℝ) (v : E n) :
    LinearMap.trace ℝ (E n) ((L.smulRight v : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = L v := by
  rw [show ((L.smulRight v : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
    LinearMap.smulRight (L : E n →ₗ[ℝ] ℝ) v from rfl, LinearMap.trace_smulRight]
  rfl

/-- **Product rule for the Laplacian** (weak hypotheses): `f` is `C²` at `x`, `g` is
differentiable near `x` and `∇g` is differentiable at `x`. -/
theorem laplacian_mul_of_differentiable {f g : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x)
    (hg₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) (hg₂ : DifferentiableAt ℝ (gradient g) x) :
    laplacian (fun y => f y * g y) x =
      f x * laplacian g x + 2 * ⟪gradient f x, gradient g x⟫_ℝ + g x * laplacian f x := by
  unfold laplacian div_field
  have hf₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hf₂ : DifferentiableAt ℝ (gradient f) x := differentiableAt_gradient_of_contDiffAt n f x hf
  have hev : gradient (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • gradient g y + g y • gradient f y := by
    filter_upwards [hf₁, hg₁] with y hfy hgy
    exact gradient_mul hfy hgy
  rw [hev.fderiv_eq]
  have hfx : HasFDerivAt f (fderiv ℝ f x) x := hf₁.self_of_nhds.hasFDerivAt
  have hgx : HasFDerivAt g (fderiv ℝ g x) x := hg₁.self_of_nhds.hasFDerivAt
  have h1 : HasFDerivAt (fun y => f y • gradient g y)
      (f x • fderiv ℝ (gradient g) x + (fderiv ℝ f x).smulRight (gradient g x)) x :=
    hfx.smul hg₂.hasFDerivAt
  have h2 : HasFDerivAt (fun y => g y • gradient f y)
      (g x • fderiv ℝ (gradient f) x + (fderiv ℝ g x).smulRight (gradient f x)) x :=
    hgx.smul hf₂.hasFDerivAt
  have h3 : HasFDerivAt (fun y => f y • gradient g y + g y • gradient f y)
      ((f x • fderiv ℝ (gradient g) x + (fderiv ℝ f x).smulRight (gradient g x)) +
        (g x • fderiv ℝ (gradient f) x + (fderiv ℝ g x).smulRight (gradient f x))) x :=
    h1.add h2
  rw [h3.fderiv, trace_clm_add, trace_clm_add, trace_clm_add, trace_clm_smul, trace_clm_smul,
    trace_clm_smulRight, trace_clm_smulRight, fderiv_apply_eq_inner_gradient,
    fderiv_apply_eq_inner_gradient, real_inner_comm (gradient f x)]
  ring

/-- **Product rule for the Laplacian**: `Δ(fg) = f Δg + 2⟪∇f, ∇g⟫ + g Δf` for `f, g` `C²` at `x`. -/
theorem laplacian_mul {f g : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y * g y) x =
      f x * laplacian g x + 2 * ⟪gradient f x, gradient g x⟫_ℝ + g x * laplacian f x :=
  laplacian_mul_of_differentiable hf
    ((hg.eventually (by decide)).mono fun y hy => hy.differentiableAt (by norm_num))
    (differentiableAt_gradient_of_contDiffAt n g x hg)

/-- `Δ(c f) = c Δf` for `f` `C²` at `x`. -/
theorem laplacian_const_mul (c : ℝ) {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) :
    laplacian (fun y => c * f y) x = c * laplacian f x := by
  unfold laplacian div_field
  have hf₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hf₂ : DifferentiableAt ℝ (gradient f) x := differentiableAt_gradient_of_contDiffAt n f x hf
  have hev : gradient (fun y => c * f y) =ᶠ[𝓝 x] fun y => c • gradient f y := by
    filter_upwards [hf₁] with y hfy
    exact gradient_const_mul_scalar n hfy
  have h : HasFDerivAt (fun y => c • gradient f y) (c • fderiv ℝ (gradient f) x) x :=
    hf₂.hasFDerivAt.const_smul c
  rw [hev.fderiv_eq, h.fderiv, trace_clm_smul]

/-- Gradient of a dilation: `∇(u(c •))(x) = c • ∇u(c • x)` (unconditional). -/
lemma gradient_comp_smul (u : E n → ℝ) {c : ℝ} (hc : c ≠ 0) (x : E n) :
    gradient (fun y => u (c • y)) x = c • gradient u (c • x) := by
  have h := Laplace.gradient_comp_smul_sub u hc 0 x
  simpa only [sub_zero] using h

/-- **Dilation rule**: `Δ(u(c •))(x) = c² Δu(c • x)` (unconditional). -/
theorem laplacian_comp_smul (u : E n → ℝ) {c : ℝ} (hc : c ≠ 0) (x : E n) :
    laplacian (fun y => u (c • y)) x = c ^ 2 * laplacian u (c • x) := by
  have h := Laplace.laplacian_comp_smul_sub u hc 0 x
  simpa only [sub_zero] using h

/-- Gradient of a translate (unconditional). -/
lemma gradient_comp_add_const (u : E n → ℝ) (v x : E n) :
    gradient (fun y => u (y + v)) x = gradient u (x + v) := by
  have h := Laplace.gradient_comp_smul_sub u one_ne_zero (-v) x
  simpa only [one_smul, sub_neg_eq_add] using h

/-- **Translation rule**: `Δ(u(· + v))(x) = Δu(x + v)` (unconditional). -/
theorem laplacian_comp_add_const (u : E n → ℝ) (v x : E n) :
    laplacian (fun y => u (y + v)) x = laplacian u (x + v) := by
  have h := Laplace.laplacian_comp_smul_sub u one_ne_zero (-v) x
  simpa only [one_smul, sub_neg_eq_add, one_pow, one_mul] using h

end Heat

import PDEResearchLib.KineticTheory.Landau.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Symmetries of the Landau collision operator

The Landau operator `Q(f, g) = ∇ · (A[f] ∇g − g b[f])` (`KineticTheory.Landau.collision`) is
covariant under the velocity dilations, translations and amplitude scalings used in the
self-similar ansatz of Bedrossian–Chen–Gualdani–Ji–Vicol–Yang (arXiv 2602.05981, §2.1):

* **dilations**: for `l > 0` and `f_l(v) = f(l v)`,
  `Q(f_l, g_l)(v) = l^{−(γ+d)} Q(f, g)(l v)`; for `d = 3` this is the paper's
  `Q(f_l, f_l)(v) = l^{−(γ+3)} Q(f, f)(l v)`.
  Indeed `Φ` is homogeneous of degree `γ + 2` and `∇ · Φ` of degree `γ + 1`, so the change of
  variables `v⋆ ↦ l v⋆` gives `A[f_l](v) = l^{−d−γ−2} A[f](l v)` and
  `b[f_l](v) = l^{−d−γ−1} b[f](l v)`; with `∇g_l(v) = l ∇g(l v)` the flux scales by
  `l^{−d−γ−1}` and its divergence by `l^{−d−γ}`.
* **translations**: `Q(f(· + a), g(· + a))(v) = Q(f, g)(v + a)`;
* **amplitudes**: `Q(a f, b g) = a b Q(f, g)`.

All three identities hold **unconditionally** — for arbitrary functions `f g` and every
`γ ∈ ℝ` — because the Bochner integral, `fderiv` and the divergence used to define `Q` obey
the corresponding change-of-variables rules exactly, also in the degenerate cases (a
non-integrable integrand has integral `0`, a non-differentiable function has derivative `0`,
and both properties are invariant under these symmetries).

## Main statements

* `kernel_smul_left`, `kernelDiv_smul_left`: homogeneity of `Φ` and `∇ · Φ`;
* `diffMatrix_comp_smul`, `drift_comp_smul`: scaling of `A[f]` and `b[f]`;
* `collision_comp_smul`: `Q(f_l, g_l)(v) = l^{−(γ+d)} Q(f, g)(l v)`;
* `collision_comp_smul_three`: the case `d = 3` (paper §2.1);
* `collision_comp_add_right`: translation invariance;
* `collision_const_mul`: `Q(a f, b g) = a b Q(f, g)`.
-/

open MeasureTheory Real Module

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### The kernel -/

/-- If `c ≠ 0`, then `perpProj (c • z) w` equals `perpProj z w`. -/
theorem perpProj_smul_left {c : ℝ} (hc : c ≠ 0) (z w : Vel d) :
    perpProj (c • z) w = perpProj z w := by
  by_cases hz : z = 0
  · subst hz; simp
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [perpProj, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul]
  congr 2
  field_simp

/-- `perpProj` preserves scalar multiplication in the second argument. -/
theorem perpProj_smul_right (a : ℝ) (z w : Vel d) :
    perpProj z (a • w) = a • perpProj z w := by
  simp only [perpProj, real_inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

/-- `kernel` preserves scalar multiplication in the second argument. -/
theorem kernel_smul_right (γ a : ℝ) (z w : Vel d) :
    kernel γ z (a • w) = a • kernel γ z w := by
  simp only [kernel, perpProj_smul_right, smul_comm a]

/-- `Φ` is homogeneous of degree `γ + 2`. -/
theorem kernel_smul_left (γ : ℝ) {l : ℝ} (hl : 0 < l) (z w : Vel d) :
    kernel γ (l • z) w = l ^ (γ + 2) • kernel γ z w := by
  simp only [kernel, perpProj_smul_left hl.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hl,
    mul_rpow hl.le (norm_nonneg z), smul_smul]

/-- `∇ · Φ` is homogeneous of degree `γ + 1`. -/
theorem kernelDiv_smul_left (γ : ℝ) {l : ℝ} (hl : 0 < l) (z : Vel d) :
    kernelDiv γ (l • z) = l ^ (γ + 1) • kernelDiv γ z := by
  simp only [kernelDiv, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
    mul_rpow hl.le (norm_nonneg z), smul_smul, rpow_add_one hl.ne']
  congr 1
  ring

/-! ### Divergence and gradient under the symmetries -/

/-- `divergence (fun x => c • F x) v` equals `c * divergence F v`. -/
theorem divergence_const_smul (c : ℝ) (F : Vel d → Vel d) (v : Vel d) :
    divergence (fun x => c • F x) v = c * divergence F v := by
  have h : fderiv ℝ (fun x => c • F x) v = c • fderiv ℝ F v := by
    rw [show (fun x => c • F x) = c • F from rfl, fderiv_const_smul_field]; rfl
  simp only [divergence, h, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- `divergence (fun x => F (l • x)) v` equals `l * divergence F (l • v)`. -/
theorem divergence_comp_smul (l : ℝ) (F : Vel d → Vel d) (v : Vel d) :
    divergence (fun x => F (l • x)) v = l * divergence F (l • v) := by
  have h : fderiv ℝ (fun x => F (l • x)) v = l • fderiv ℝ F (l • v) := fderiv_comp_smul l
  simp only [divergence, h, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- `divergence (fun x => F (x + a)) v` equals `divergence F (v + a)`. -/
theorem divergence_comp_add_right (a : Vel d) (F : Vel d → Vel d) (v : Vel d) :
    divergence (fun x => F (x + a)) v = divergence F (v + a) := by
  simp only [divergence, fderiv_comp_add_right]

/-- The gradient of `fun x => c * g x` at `v` equals `c • gradient g v`. -/
theorem gradient_const_mul (c : ℝ) (g : Vel d → ℝ) (v : Vel d) :
    gradient (fun x => c * g x) v = c • gradient g v := by
  have h : fderiv ℝ (fun x => c * g x) v = c • fderiv ℝ g v := by
    rw [show (fun x => c * g x) = c • g from rfl, fderiv_const_smul_field]; rfl
  simp only [gradient, h, map_smul]

/-- The gradient of `fun x => g (l • x)` at `v` equals `l • gradient g (l • v)`. -/
theorem gradient_comp_smul (l : ℝ) (g : Vel d → ℝ) (v : Vel d) :
    gradient (fun x => g (l • x)) v = l • gradient g (l • v) := by
  have h : fderiv ℝ (fun x => g (l • x)) v = l • fderiv ℝ g (l • v) := fderiv_comp_smul l
  simp only [gradient, h, map_smul]

/-- The gradient of `fun x => g (x + a)` at `v` equals the gradient of `g` at `v + a`. -/
theorem gradient_comp_add_right (a : Vel d) (g : Vel d → ℝ) (v : Vel d) :
    gradient (fun x => g (x + a)) v = gradient g (v + a) := by
  simp only [gradient, fderiv_comp_add_right]

/-- `diffMatrix` preserves scalar multiplication in the second argument. -/
theorem diffMatrix_smul_right (γ : ℝ) (f : Vel d → ℝ) (v : Vel d) (a : ℝ) (w : Vel d) :
    diffMatrix γ f v (a • w) = a • diffMatrix γ f v w := by
  simp only [diffMatrix, kernel_smul_right, smul_comm (f _) a, integral_smul]

/-! ### Dilations -/

/-- `A[f_l](v) = l^{−d} l^{−(γ+2)} A[f](l v)` for `f_l = f(l ·)`. -/
theorem diffMatrix_comp_smul (γ : ℝ) {l : ℝ} (hl : 0 < l) (f : Vel d → ℝ) (v w : Vel d) :
    diffMatrix γ (fun x => f (l • x)) v w =
      ((l ^ d)⁻¹ * l⁻¹ ^ (γ + 2)) • diffMatrix γ f (l • v) w := by
  have key : ∀ vs : Vel d, f (l • vs) • kernel γ (v - vs) w =
      l⁻¹ ^ (γ + 2) • (f (l • vs) • kernel γ (l • v - l • vs) w) := by
    intro vs
    have : v - vs = l⁻¹ • (l • v - l • vs) := by
      rw [← smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [this, kernel_smul_left γ (inv_pos.2 hl), smul_comm]
  simp only [diffMatrix, key]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun y => l⁻¹ ^ (γ + 2) • (f y • kernel γ (l • v - y) w)) l (hR := hl.le),
    integral_smul, smul_smul, finrank_euclideanSpace_fin]

/-- `b[f_l](v) = l^{−d} l^{−(γ+1)} b[f](l v)` for `f_l = f(l ·)`. -/
theorem drift_comp_smul (γ : ℝ) {l : ℝ} (hl : 0 < l) (f : Vel d → ℝ) (v : Vel d) :
    drift γ (fun x => f (l • x)) v = ((l ^ d)⁻¹ * l⁻¹ ^ (γ + 1)) • drift γ f (l • v) := by
  have key : ∀ vs : Vel d, f (l • vs) • kernelDiv γ (v - vs) =
      l⁻¹ ^ (γ + 1) • (f (l • vs) • kernelDiv γ (l • v - l • vs)) := by
    intro vs
    have : v - vs = l⁻¹ • (l • v - l • vs) := by
      rw [← smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [this, kernelDiv_smul_left γ (inv_pos.2 hl), smul_comm]
  simp only [drift, key]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun y => l⁻¹ ^ (γ + 1) • (f y • kernelDiv γ (l • v - y))) l (hR := hl.le),
    integral_smul, smul_smul, finrank_euclideanSpace_fin]

/-- **Scaling of the Landau operator.** For `l > 0`, `f_l(v) = f(l v)`, `g_l(v) = g(l v)`:
`Q(f_l, g_l)(v) = l^{−(γ+d)} Q(f, g)(l v)`. No regularity or integrability is needed. -/
theorem collision_comp_smul (γ : ℝ) {l : ℝ} (hl : 0 < l) (f g : Vel d → ℝ) (v : Vel d) :
    collision γ (fun x => f (l • x)) (fun x => g (l • x)) v =
      l ^ (-(γ + d)) * collision γ f g (l • v) := by
  set c : ℝ := (l ^ d)⁻¹ * l⁻¹ ^ (γ + 1) with hc
  have hA : l * ((l ^ d)⁻¹ * l⁻¹ ^ (γ + 2)) = c := by
    rw [hc, show γ + 2 = (γ + 1) + 1 by ring, rpow_add_one (inv_pos.2 hl).ne']
    field_simp
  have hflux : (fun x => diffMatrix γ (fun y => f (l • y)) x (gradient (fun y => g (l • y)) x)
      - g (l • x) • drift γ (fun y => f (l • y)) x) =
      fun x => c • (fun y => diffMatrix γ f y (gradient g y) - g y • drift γ f y) (l • x) := by
    funext x
    rw [gradient_comp_smul, diffMatrix_smul_right, diffMatrix_comp_smul γ hl,
      drift_comp_smul γ hl, smul_sub, smul_smul, hA, smul_comm (g (l • x))]
  have hcl : c * l = l ^ (-(γ + d)) := by
    rw [hc, rpow_neg hl.le, rpow_add hl, rpow_natCast, inv_rpow hl.le, rpow_add_one hl.ne']
    field_simp
  rw [collision, hflux, divergence_const_smul,
    divergence_comp_smul l (fun y => diffMatrix γ f y (gradient g y) - g y • drift γ f y),
    ← mul_assoc, hcl, collision]

/-- **Scaling of the Landau operator in `ℝ³`** (arXiv 2602.05981, §2.1):
`Q(f_l, f_l)(v) = l^{−(γ+3)} Q(f, f)(l v)` with `f_l(v) = f(l v)`, `l > 0`. -/
theorem collision_comp_smul_three (γ : ℝ) {l : ℝ} (hl : 0 < l) (f : Vel 3 → ℝ) (v : Vel 3) :
    collision γ (fun x => f (l • x)) (fun x => f (l • x)) v =
      l ^ (-(γ + 3)) * collision γ f f (l • v) := by
  rw [collision_comp_smul γ hl]; norm_num

/-! ### Translations -/

/-- `diffMatrix γ (fun x => f (x + a)) v w` equals `diffMatrix γ f (v + a) w`. -/
theorem diffMatrix_comp_add_right (γ : ℝ) (f : Vel d → ℝ) (a v w : Vel d) :
    diffMatrix γ (fun x => f (x + a)) v w = diffMatrix γ f (v + a) w := by
  have key : ∀ vs : Vel d, f (vs + a) • kernel γ (v - vs) w =
      (fun y => f y • kernel γ (v + a - y) w) (vs + a) := by
    intro vs; simp only [add_sub_add_right_eq_sub]
  simp only [diffMatrix, key]
  exact integral_add_right_eq_self (fun y => f y • kernel γ (v + a - y) w) a

/-- `drift γ (fun x => f (x + a)) v` equals `drift γ f (v + a)`. -/
theorem drift_comp_add_right (γ : ℝ) (f : Vel d → ℝ) (a v : Vel d) :
    drift γ (fun x => f (x + a)) v = drift γ f (v + a) := by
  have key : ∀ vs : Vel d, f (vs + a) • kernelDiv γ (v - vs) =
      (fun y => f y • kernelDiv γ (v + a - y)) (vs + a) := by
    intro vs; simp only [add_sub_add_right_eq_sub]
  simp only [drift, key]
  exact integral_add_right_eq_self (fun y => f y • kernelDiv γ (v + a - y)) a

/-- **Translation invariance**: `Q(f(· + a), g(· + a))(v) = Q(f, g)(v + a)`. -/
theorem collision_comp_add_right (γ : ℝ) (f g : Vel d → ℝ) (a v : Vel d) :
    collision γ (fun x => f (x + a)) (fun x => g (x + a)) v = collision γ f g (v + a) := by
  have hflux : (fun x => diffMatrix γ (fun y => f (y + a)) x (gradient (fun y => g (y + a)) x)
      - g (x + a) • drift γ (fun y => f (y + a)) x) =
      fun x => (fun y => diffMatrix γ f y (gradient g y) - g y • drift γ f y) (x + a) := by
    funext x
    rw [gradient_comp_add_right, diffMatrix_comp_add_right, drift_comp_add_right]
  rw [collision, hflux,
    divergence_comp_add_right a (fun y => diffMatrix γ f y (gradient g y) - g y • drift γ f y),
    collision]

/-! ### Amplitudes -/

/-- `diffMatrix γ (fun x => a * f x) v w` equals `a • diffMatrix γ f v w`. -/
theorem diffMatrix_const_mul (γ a : ℝ) (f : Vel d → ℝ) (v w : Vel d) :
    diffMatrix γ (fun x => a * f x) v w = a • diffMatrix γ f v w := by
  simp only [diffMatrix, mul_smul, integral_smul]

/-- `drift γ (fun x => a * f x) v` equals `a • drift γ f v`. -/
theorem drift_const_mul (γ a : ℝ) (f : Vel d → ℝ) (v : Vel d) :
    drift γ (fun x => a * f x) v = a • drift γ f v := by
  simp only [drift, mul_smul, integral_smul]

/-- **Amplitude scaling**: `Q(a f, b g) = a b Q(f, g)`. -/
theorem collision_const_mul (γ a b : ℝ) (f g : Vel d → ℝ) (v : Vel d) :
    collision γ (fun x => a * f x) (fun x => b * g x) v = a * b * collision γ f g v := by
  have hflux : (fun x => diffMatrix γ (fun y => a * f y) x (gradient (fun y => b * g y) x)
      - (b * g x) • drift γ (fun y => a * f y) x) =
      fun x => (a * b) • (diffMatrix γ f x (gradient g x) - g x • drift γ f x) := by
    funext x
    rw [gradient_const_mul, diffMatrix_smul_right, diffMatrix_const_mul, drift_const_mul,
      smul_sub, smul_smul, smul_smul, smul_smul, mul_comm b a, mul_comm (b * g x) a,
      mul_assoc]
  rw [collision, hflux, divergence_const_smul, collision]

end KineticTheory.Landau

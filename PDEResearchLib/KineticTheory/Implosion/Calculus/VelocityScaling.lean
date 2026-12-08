import PDEResearchLib.KineticTheory.Foundations.MaxwellianMoments
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Velocity scaling: the affine change of variables `V = u + c W` and scaling transfer

Generic tool for velocity space `Vel d = EuclideanSpace ℝ (Fin d)`. In the kinetic implosion
(BCGJVY, arXiv 2602.05981) every estimate on the local Maxwellian `M(s, X, ·)` is obtained from the
corresponding estimate at the reference Gaussian `µ` by the change of variables
`V = Ū + C̄_s V̊` (BCGJVY (2.15)–(2.17)). This file provides that change of variables once and for
all, and a **transfer principle** turning a reference inequality into a local one.

## Conventions

* `resc u c f := fun W => f (u + c • W)` (the "rescaled" or "reference-frame" function `f̊`);
  `toRef u c V := c⁻¹ • (V − u)` (the normalized variable `V̊`). For `c ≠ 0`,
  `resc u c f (toRef u c V) = f V` (`resc_toRef`) and `toRef u c (u + c • W) = W`
  (`toRef_add_smul`).
* Powers of the scale `c` in homogeneity statements are **real** powers `c ^ (p : ℝ)` (`rpow`),
  since the exponents involve `γ`; natural powers appear only in the Jacobian `c ^ d`. Convert with
  `Real.rpow_natCast`.
* Everything is pointwise and `rfl`-friendly: `resc_apply`, `resc_add`, `resc_mul`, ... are `rfl`.

## Main statements

* Change of variables: `integral_eq_smul_integral_resc` (`∫ F = c^d • ∫ resc u c F`), its real form
  `integral_eq_mul_integral_resc`, `integral_comp_toRef` (`∫ F(V̊) dV = c^d ∫ F`), and the
  lintegral versions `lintegral_eq_mul_lintegral_resc`, `lintegral_resc`,
  `lintegral_weighted_sq_eq` (`∫⁻ w f² = c^d ∫⁻ (resc w)(resc f)²`).
* Derivatives: `fderiv_resc` (`D[f(u + c·)](W) = c • Df(u + cW)`), `norm_fderiv_resc`,
  `gradient_resc`, `iteratedFDeriv_resc` (`Dᵏ[f(u + c·)](W) = cᵏ • Dᵏf(u + cW)`, no smoothness
  needed), `norm_iteratedFDeriv_resc`, `contDiff_resc`.
* Gaussians: `maxwellian_resc` (`M_{ρ,u,c²θ}(u + cW) = c^{−d} M_{ρ,0,θ}(W)`),
  `sqrt_maxwellian_resc`, `maxwellian_resc_sqrt` (`c = √θ`, to the standard Gaussian).
* **Transfer principle.** `ScaleHomogeneous S R c p Φ Φr` (real-valued) and
  `ScaleHomogeneousENN S R c p Φ Φr` (`ℝ≥0∞`-valued) say: for `x` in the class `S`,
  `Φ x = c^p · Φr (R x)` with `R : α → β` the rescaling (typically `resc u c`, or a slice of a
  phase-space function followed by `resc`). Closure: `const_mul`, `mul`, `add`, `neg`, `sub`, `abs`,
  `sqrt`, `comp` (precomposition with an operator commuting with the rescaling, e.g. `P_m`), `mono`,
  `congr`, `deg_congr`, `ScaleHomogeneousENN.toReal`, `ScaleHomogeneousENN.mul`, `.add`.
  Transfer: `ScaleHomogeneous.transfer_le` (`Φr ≤ K Ψr` on the reference class ⇒
  `Φ x ≤ K c^{p−q} Ψ x`), `transfer_le_of_deg_eq` (same degrees: `Φ x ≤ K Ψ x`),
  `ScaleHomogeneousENN.transfer_le`.
* Generic instances: `scaleHomogeneous_integral` (degree `d`), `scaleHomogeneousENN_lintegral`,
  `scaleHomogeneousENN_weightedL2` (weight `w(u + cW) = c^a wr(W)` ⇒ degree `d + a`).

## How to use (worked mini-example)

To prove a local estimate `Φ_{u,c}(f) ≤ K' Ψ_{u,c}(f)` from the reference one `Φ(f) ≤ K Ψ(f)`:

1. prove (or find) the homogeneity of each side, e.g.
   `hΦ : ScaleHomogeneous IsGood (resc u c) c p Φloc Φref`, usually by one `funext`/`rw` with
   `integral_eq_mul_integral_resc` and the pointwise scaling of the integrand;
2. build composite functionals with the closure lemmas (`hΦ.mul hΨ hc`, `(hΨ.comp hP)`, ...);
3. conclude with `hΦ.transfer_le hc hΨ href hx hRx` (`Φloc x ≤ K * c^(p−q) * Ψloc x`).

```
-- ∫ f² is homogeneous of degree d, so (e.g.) a reference bound ∫ g² ≤ K ∫ w g² transfers:
example (hc : 0 < c) : ScaleHomogeneous (fun _ => True) (resc u c) c d
    (fun f : Vel d → ℝ => ∫ V, f V ^ 2) (fun g => ∫ W, g W ^ 2) :=
  fun f _ => by
    dsimp only; rw [integral_eq_mul_integral_resc hc u, Real.rpow_natCast]; rfl
```

The framework instance (`d = 3`, `u = Ū(X)`, `c = C̄_s(s, X)`, `L_M`, `N`, `P_M`, `‖·‖_σ`) is in
`KineticTheory/Implosion/Calculus/ScalingTransfer.lean`.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace KineticTheory.Implosion.VelScaling

variable {d : ℕ}

/-! ### The affine maps and the rescaling -/

section Maps

variable {E F : Type*}

/-- The normalized variable `V̊ = c⁻¹ (V − u)`. -/
def toRef (u : Vel d) (c : ℝ) (V : Vel d) : Vel d := c⁻¹ • (V - u)

/-- The rescaled function `f̊ = f(u + c ·)`. -/
def resc (u : Vel d) (c : ℝ) (f : Vel d → E) : Vel d → E := fun W => f (u + c • W)

variable {u : Vel d} {c : ℝ}

/-- `resc u c f W` equals `f (u + c • W)`. -/
@[simp] theorem resc_apply (f : Vel d → E) (W : Vel d) : resc u c f W = f (u + c • W) := rfl

/-- If `c ≠ 0`, then `u + c • toRef u c V` equals `V`. -/
theorem add_smul_toRef (hc : c ≠ 0) (V : Vel d) : u + c • toRef u c V = V := by
  rw [toRef, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]

/-- If `c ≠ 0`, then `toRef u c (u + c • W)` equals `W`. -/
@[simp] theorem toRef_add_smul (hc : c ≠ 0) (W : Vel d) : toRef u c (u + c • W) = W := by
  rw [toRef, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `f̊(V̊) = f(V)`. -/
@[simp] theorem resc_toRef (hc : c ≠ 0) (f : Vel d → E) (V : Vel d) :
    resc u c f (toRef u c V) = f V := by
  rw [resc_apply, add_smul_toRef hc]

/-- `(f ∘ toRef)̊ = f`. -/
@[simp] theorem resc_comp_toRef (hc : c ≠ 0) (f : Vel d → E) :
    resc u c (fun V => f (toRef u c V)) = f :=
  funext fun W => by rw [resc_apply, toRef_add_smul hc]

/-- `resc (0 : Vel d) 1 f` equals `f`. -/
@[simp] theorem resc_zero_one (f : Vel d → E) : resc (0 : Vel d) 1 f = f :=
  funext fun W => by simp

/-- `resc u c` preserves addition. -/
theorem resc_add [Add E] (f g : Vel d → E) : resc u c (f + g) = resc u c f + resc u c g := rfl

/-- `resc u c (f * g)` equals `resc u c f * resc u c g`. -/
theorem resc_mul [Mul E] (f g : Vel d → E) : resc u c (f * g) = resc u c f * resc u c g := rfl

end Maps

/-! ### Change of variables in integrals -/

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}

/-- `∫ F(V) dV = c^d • ∫ F(u + c W) dW` for `c > 0`. -/
theorem integral_eq_smul_integral_resc (hc : 0 < c) (u : Vel d) (F : Vel d → E) :
    ∫ V, F V = c ^ d • ∫ W, resc u c F W := by
  have h := Measure.integral_comp_smul (volume : Measure (Vel d)) (fun y => F (u + y)) c
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hc] at h
  simp only [resc_apply]
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_smul,
    integral_add_left_eq_self (fun v => F v) u]

/-- Real-valued form: `∫ F(V) dV = c^d ∫ F(u + c W) dW`. -/
theorem integral_eq_mul_integral_resc (hc : 0 < c) (u : Vel d) (F : Vel d → ℝ) :
    ∫ V, F V = c ^ d * ∫ W, resc u c F W :=
  integral_eq_smul_integral_resc hc u F

/-- `∫ F(V̊) dV = c^d • ∫ F`, `V̊ = c⁻¹(V − u)`. -/
theorem integral_comp_toRef (hc : 0 < c) (u : Vel d) (F : Vel d → E) :
    ∫ V, F (toRef u c V) = c ^ d • ∫ W, F W := by
  rw [integral_eq_smul_integral_resc hc u, resc_comp_toRef hc.ne']

/-- `∫⁻ G(u + c W) dW = c^{−d} ∫⁻ G` for `c > 0`. -/
theorem lintegral_resc (hc : 0 < c) (u : Vel d) (G : Vel d → ℝ≥0∞) :
    ∫⁻ W, resc u c G W = ENNReal.ofReal ((c ^ d)⁻¹) * ∫⁻ V, G V := by
  let e : Vel d ≃ᵐ Vel d := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have he : (Measure.map e volume : Measure (Vel d)) = Measure.map (c • ·) volume := rfl
  have h1 : ∫⁻ W, G (u + c • W) = ∫⁻ y, G (u + y) ∂(Measure.map e volume) :=
    (lintegral_map_equiv (fun y => G (u + y)) e).symm
  simp only [resc_apply]
  rw [h1, he, Measure.map_addHaar_smul volume hc.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun y => G y) u, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity)]
  rfl

/-- `∫⁻ G(V) dV = c^d ∫⁻ G(u + c W) dW` for `c > 0`. -/
theorem lintegral_eq_mul_lintegral_resc (hc : 0 < c) (u : Vel d) (G : Vel d → ℝ≥0∞) :
    ∫⁻ V, G V = ENNReal.ofReal (c ^ d) * ∫⁻ W, resc u c G W := by
  rw [lintegral_resc hc u, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- `∫⁻ G(V̊) dV = c^d ∫⁻ G`. -/
theorem lintegral_comp_toRef (hc : 0 < c) (u : Vel d) (G : Vel d → ℝ≥0∞) :
    ∫⁻ V, G (toRef u c V) = ENNReal.ofReal (c ^ d) * ∫⁻ W, G W := by
  rw [lintegral_eq_mul_lintegral_resc hc u, resc_comp_toRef hc.ne']

/-- Weighted `L²`: `∫⁻ w f² dV = c^d ∫⁻ w(u + c·) f(u + c·)²`. -/
theorem lintegral_weighted_sq_eq (hc : 0 < c) (u : Vel d) (w f : Vel d → ℝ) :
    ∫⁻ V, ENNReal.ofReal (w V * f V ^ 2) =
      ENNReal.ofReal (c ^ d) * ∫⁻ W, ENNReal.ofReal (resc u c w W * resc u c f W ^ 2) :=
  lintegral_eq_mul_lintegral_resc hc u _

end Integrals

/-! ### Derivatives -/

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Vel d} {c : ℝ}

/-- `D[f(u + c ·)](W) = c • Df(u + c W)`. -/
theorem fderiv_resc (f : Vel d → F) (W : Vel d) :
    fderiv ℝ (resc u c f) W = c • fderiv ℝ f (u + c • W) := by
  have h : fderiv ℝ (fun W => f (u + c • W)) W = c • fderiv ℝ (fun y => f (u + y)) (c • W) :=
    fderiv_comp_smul (f := fun y => f (u + y)) c
  rw [show resc u c f = fun W => f (u + c • W) from rfl, h, fderiv_comp_add_left]

/-- The norm of `fderiv ℝ (resc u c f) W` equals `|c| * ‖fderiv ℝ f (u + c • W)‖`. -/
theorem norm_fderiv_resc (f : Vel d → F) (W : Vel d) :
    ‖fderiv ℝ (resc u c f) W‖ = |c| * ‖fderiv ℝ f (u + c • W)‖ := by
  rw [fderiv_resc, norm_smul, Real.norm_eq_abs]

/-- `∇[f(u + c ·)](W) = c • ∇f(u + c W)`. -/
theorem gradient_resc (f : Vel d → ℝ) (W : Vel d) :
    gradient (resc u c f) W = c • gradient f (u + c • W) := by
  rw [gradient, fderiv_resc, map_smul, gradient]

/-- `Dᵏ[f(u + c ·)](W) = cᵏ • Dᵏf(u + c W)` (no smoothness needed). -/
theorem iteratedFDeriv_resc (hc : c ≠ 0) (f : Vel d → F) (k : ℕ) (W : Vel d) :
    iteratedFDeriv ℝ k (resc u c f) W = c ^ k • iteratedFDeriv ℝ k f (u + c • W) := by
  let e : Vel d ≃L[ℝ] Vel d := (LinearEquiv.smulOfNeZero ℝ (Vel d) c hc).toContinuousLinearEquiv
  have h1 : resc u c f = (fun y => f (u + y)) ∘ e := rfl
  have h2 := e.iteratedFDerivWithin_comp_right (fun y => f (u + y)) uniqueDiffOn_univ
    (Set.mem_univ (e W)) k
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h2
  rw [h1, h2, iteratedFDeriv_comp_add_left]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply]
  have hm : (fun i => (e : Vel d →L[ℝ] Vel d) (m i)) = fun i => c • m i := rfl
  rw [hm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- If `c ≠ 0`, then the norm of `iteratedFDeriv ℝ k (resc u c f) W` equals `|c| ^ k *
‖iteratedFDeriv ℝ k f (u + c • W)‖`. -/
theorem norm_iteratedFDeriv_resc (hc : c ≠ 0) (f : Vel d → F) (k : ℕ) (W : Vel d) :
    ‖iteratedFDeriv ℝ k (resc u c f) W‖ = |c| ^ k * ‖iteratedFDeriv ℝ k f (u + c • W)‖ := by
  rw [iteratedFDeriv_resc hc, norm_smul, norm_pow, Real.norm_eq_abs]

/-- If `f` is of differentiability order `n`, then `resc u c f` is of differentiability order `n`.
-/
theorem contDiff_resc {n : WithTop ℕ∞} {f : Vel d → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (resc u c f) :=
  hf.comp (contDiff_const.add (contDiff_id.const_smul c))

end Derivatives

/-! ### Gaussians -/

section Gaussians

variable {u : Vel d} {c θ : ℝ}

/-- `M_{ρ,u,c²θ}(u + c W) = c^{−d} M_{ρ,0,θ}(W)`. -/
theorem maxwellian_resc (hc : 0 < c) (hθ : 0 < θ) (ρ : ℝ) :
    resc u c (maxwellian ρ u (c ^ 2 * θ)) = fun W => (c ^ d)⁻¹ * maxwellian ρ 0 θ W := by
  funext W
  simp only [resc_apply, maxwellian, add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hp : (2 * π * (c ^ 2 * θ)) ^ (-(d : ℝ) / 2) = (c ^ d)⁻¹ * (2 * π * θ) ^ (-(d : ℝ) / 2) := by
    rw [show 2 * π * (c ^ 2 * θ) = c ^ 2 * (2 * π * θ) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c 2,
      ← Real.rpow_mul hc.le, ← Real.rpow_natCast c d, ← Real.rpow_neg hc.le]
    congr 2; push_cast; ring
  have he : -(c ^ 2 * ‖W‖ ^ 2) / (2 * (c ^ 2 * θ)) = -‖W‖ ^ 2 / (2 * θ) := by
    field_simp
  rw [hp, he]; ring

/-- `M_{ρ,u,c²θ}^{1/2}(u + c W) = c^{−d/2} M_{ρ,0,θ}^{1/2}(W)`. -/
theorem sqrt_maxwellian_resc (hc : 0 < c) (hθ : 0 < θ) (ρ : ℝ) :
    resc u c (fun V => √(maxwellian ρ u (c ^ 2 * θ) V)) =
      fun W => (√(c ^ d))⁻¹ * √(maxwellian ρ 0 θ W) := by
  funext W
  have h := congrFun (maxwellian_resc (u := u) (d := d) hc hθ ρ) W
  simp only [resc_apply] at h ⊢
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_inv]

/-- With `c = √θ`: `M_{ρ,u,θ}(u + √θ W) = ρ θ^{−d/2} μ(W)`, `μ = M_{1,0,1}`. -/
theorem maxwellian_resc_sqrt (hθ : 0 < θ) (ρ : ℝ) :
    resc u √θ (maxwellian ρ u θ) = fun W => ρ * θ ^ (-(d : ℝ) / 2) * stdMaxwellian d W :=
  funext fun W => maxwellian_add_smul hθ W

end Gaussians

/-! ### The transfer principle -/

section Transfer

variable {α β α' β' : Type*} {S : α → Prop} {R : α → β} {c p q : ℝ} {Φ Ψ : α → ℝ}
  {Φr Ψr : β → ℝ}

/-- **Scale homogeneity.** On the class `S`, the functional `Φ` is `c^p` times the reference
functional `Φr` evaluated at the rescaled input: `Φ x = c^p Φr (R x)`. Typically
`R = resc u c` (`α = β = Vel d → ℝ`), or `R g = resc u c (g X)` for phase-space `g`. -/
def ScaleHomogeneous (S : α → Prop) (R : α → β) (c p : ℝ) (Φ : α → ℝ) (Φr : β → ℝ) : Prop :=
  ∀ x, S x → Φ x = c ^ p * Φr (R x)

/-- The `ℝ≥0∞`-valued version: `Φ x = ofReal (c^p) * Φr (R x)` on `S`. -/
def ScaleHomogeneousENN (S : α → Prop) (R : α → β) (c p : ℝ) (Φ : α → ℝ≥0∞)
    (Φr : β → ℝ≥0∞) : Prop :=
  ∀ x, S x → Φ x = ENNReal.ofReal (c ^ p) * Φr (R x)

namespace ScaleHomogeneous

/-- Assume `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`
and `∀ x, S' x → S x`. Then `Φ` on `S'` scales with exponent `p` into `Φr` under the rescaling `R`
with factor `c`. -/
theorem mono {S' : α → Prop} (h : ScaleHomogeneous S R c p Φ Φr) (hS : ∀ x, S' x → S x) :
    ScaleHomogeneous S' R c p Φ Φr := fun x hx => h x (hS x hx)

/-- Assume `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`
and `∀ x, S x → Φ' x = Φ x`. Then `Φ'` on `S` scales with exponent `p` into `Φr` under the
rescaling `R` with factor `c`. -/
theorem congr {Φ' : α → ℝ} (h : ScaleHomogeneous S R c p Φ Φr) (hΦ : ∀ x, S x → Φ' x = Φ x) :
    ScaleHomogeneous S R c p Φ' Φr := fun x hx => (hΦ x hx).trans (h x hx)

/-- If `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c` and
`p = p'`, then `Φ` on `S` scales with exponent `p'` into `Φr` under the rescaling `R` with factor
`c`. -/
theorem deg_congr {p' : ℝ} (h : ScaleHomogeneous S R c p Φ Φr) (hp : p = p') :
    ScaleHomogeneous S R c p' Φ Φr := hp ▸ h

/-- If `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`, then
the map `fun x => a * Φ x` on `S` scales with exponent `p` into the map `fun y => a * Φr y` under
the rescaling `R` with factor `c`. -/
theorem const_mul (h : ScaleHomogeneous S R c p Φ Φr) (a : ℝ) :
    ScaleHomogeneous S R c p (fun x => a * Φ x) (fun y => a * Φr y) := fun x hx => by
  dsimp only; rw [h x hx]; ring

/-- If `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`, then
the map `fun x => -Φ x` on `S` scales with exponent `p` into the map `fun y => -Φr y` under the
rescaling `R` with factor `c`. -/
theorem neg (h : ScaleHomogeneous S R c p Φ Φr) :
    ScaleHomogeneous S R c p (fun x => -Φ x) (fun y => -Φr y) := fun x hx => by
  dsimp only; rw [h x hx]; ring

/-- Assume `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`
and `Ψ` on `S` scales with exponent `p` into `Ψr` under the rescaling `R` with factor `c`. Then
the map `fun x => Φ x + Ψ x` on `S` scales with exponent `p` into the map `fun y => Φr y + Ψr y`
under the rescaling `R` with factor `c`. -/
theorem add (hΦ : ScaleHomogeneous S R c p Φ Φr) (hΨ : ScaleHomogeneous S R c p Ψ Ψr) :
    ScaleHomogeneous S R c p (fun x => Φ x + Ψ x) (fun y => Φr y + Ψr y) := fun x hx => by
  dsimp only; rw [hΦ x hx, hΨ x hx]; ring

/-- Assume `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with factor `c`
and `Ψ` on `S` scales with exponent `p` into `Ψr` under the rescaling `R` with factor `c`. Then
the map `fun x => Φ x - Ψ x` on `S` scales with exponent `p` into the map `fun y => Φr y - Ψr y`
under the rescaling `R` with factor `c`. -/
theorem sub (hΦ : ScaleHomogeneous S R c p Φ Φr) (hΨ : ScaleHomogeneous S R c p Ψ Ψr) :
    ScaleHomogeneous S R c p (fun x => Φ x - Ψ x) (fun y => Φr y - Ψr y) := fun x hx => by
  dsimp only; rw [hΦ x hx, hΨ x hx]; ring

/-- Degrees add under products. -/
theorem mul (hc : 0 < c) (hΦ : ScaleHomogeneous S R c p Φ Φr)
    (hΨ : ScaleHomogeneous S R c q Ψ Ψr) :
    ScaleHomogeneous S R c (p + q) (fun x => Φ x * Ψ x) (fun y => Φr y * Ψr y) :=
  fun x hx => by dsimp only; rw [hΦ x hx, hΨ x hx, Real.rpow_add hc]; ring

/-- If `0 < c` and `Φ` on `S` scales with exponent `p` into `Φr` under the rescaling `R` with
factor `c`, then the map `fun x => |Φ x|` on `S` scales with exponent `p` into the map `fun y =>
|Φr y|` under the rescaling `R` with factor `c`. -/
theorem abs (hc : 0 < c) (h : ScaleHomogeneous S R c p Φ Φr) :
    ScaleHomogeneous S R c p (fun x => |Φ x|) (fun y => |Φr y|) := fun x hx => by
  dsimp only; rw [h x hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc p)]

/-- Square roots halve the degree. -/
theorem sqrt (hc : 0 < c) (h : ScaleHomogeneous S R c p Φ Φr) :
    ScaleHomogeneous S R c (p / 2) (fun x => √(Φ x)) (fun y => √(Φr y)) := fun x hx => by
  dsimp only; rw [h x hx, Real.sqrt_mul (Real.rpow_pos_of_pos hc p).le, Real.sqrt_eq_rpow (c ^ p),
    ← Real.rpow_mul hc.le]
  ring_nf

/-- Precomposition with operators commuting with the rescaling (`R' (P x) = Pr (R x)`), e.g. the
projections `P_M`, `P_m`, or taking a slice. -/
theorem comp {S' : α' → Prop} {R' : α' → β'} {Φ' : α' → ℝ} {Φr' : β' → ℝ} {P : α → α'}
    {Pr : β → β'} (h : ScaleHomogeneous S' R' c p Φ' Φr')
    (hP : ∀ x, S x → S' (P x) ∧ R' (P x) = Pr (R x)) :
    ScaleHomogeneous S R c p (fun x => Φ' (P x)) (fun y => Φr' (Pr y)) := fun x hx => by
  dsimp only; rw [h _ (hP x hx).1, (hP x hx).2]

/-- **Transfer principle.** If `Φr ≤ K Ψr` on the reference class `Sr`, and `Φ`, `Ψ` are
homogeneous of degrees `p`, `q`, then `Φ x ≤ K c^{p−q} Ψ x` whenever `x ∈ S`, `R x ∈ Sr`. -/
theorem transfer_le (hc : 0 < c) (hΦ : ScaleHomogeneous S R c p Φ Φr)
    (hΨ : ScaleHomogeneous S R c q Ψ Ψr) {Sr : β → Prop} {K : ℝ}
    (href : ∀ y, Sr y → Φr y ≤ K * Ψr y) {x : α} (hx : S x) (hRx : Sr (R x)) :
    Φ x ≤ K * c ^ (p - q) * Ψ x := by
  rw [hΦ x hx, hΨ x hx]
  have hpq : c ^ (p - q) * c ^ q = c ^ p := by rw [← Real.rpow_add hc]; ring_nf
  calc c ^ p * Φr (R x) ≤ c ^ p * (K * Ψr (R x)) :=
        mul_le_mul_of_nonneg_left (href _ hRx) (Real.rpow_pos_of_pos hc p).le
    _ = K * c ^ (p - q) * (c ^ q * Ψr (R x)) := by rw [← hpq]; ring

/-- The transfer principle for equal degrees: `Φ x ≤ K Ψ x`. -/
theorem transfer_le_of_deg_eq (hc : 0 < c) (hΦ : ScaleHomogeneous S R c p Φ Φr)
    (hΨ : ScaleHomogeneous S R c p Ψ Ψr) {Sr : β → Prop} {K : ℝ}
    (href : ∀ y, Sr y → Φr y ≤ K * Ψr y) {x : α} (hx : S x) (hRx : Sr (R x)) :
    Φ x ≤ K * Ψ x := by
  simpa using hΦ.transfer_le hc hΨ href hx hRx

end ScaleHomogeneous

namespace ScaleHomogeneousENN

variable {Φ Ψ : α → ℝ≥0∞} {Φr Ψr : β → ℝ≥0∞}

/-- Assume the extended-real functional `Φ` on `S` scales with exponent `p` into `Φr` under `R`
with factor `c` and `∀ x, S' x → S x`. Then the extended-real functional `Φ` on `S'` scales with
exponent `p` into `Φr` under `R` with factor `c`. -/
theorem mono {S' : α → Prop} (h : ScaleHomogeneousENN S R c p Φ Φr) (hS : ∀ x, S' x → S x) :
    ScaleHomogeneousENN S' R c p Φ Φr := fun x hx => h x (hS x hx)

/-- Assume the extended-real functional `Φ` on `S` scales with exponent `p` into `Φr` under `R`
with factor `c` and `p = p'`. Then the extended-real functional `Φ` on `S` scales with exponent
`p'` into `Φr` under `R` with factor `c`. -/
theorem deg_congr {p' : ℝ} (h : ScaleHomogeneousENN S R c p Φ Φr) (hp : p = p') :
    ScaleHomogeneousENN S R c p' Φ Φr := hp ▸ h

/-- Multiplication by a fixed extended nonnegative real preserves the scaling exponent of a
homogeneous functional. -/
theorem const_mul (h : ScaleHomogeneousENN S R c p Φ Φr) (a : ℝ≥0∞) :
    ScaleHomogeneousENN S R c p (fun x => a * Φ x) (fun y => a * Φr y) := fun x hx => by
  dsimp only; rw [h x hx, mul_left_comm]

/-- Adding extended-real functionals with the same scaling exponent preserves that exponent. -/
theorem add (hΦ : ScaleHomogeneousENN S R c p Φ Φr) (hΨ : ScaleHomogeneousENN S R c p Ψ Ψr) :
    ScaleHomogeneousENN S R c p (fun x => Φ x + Ψ x) (fun y => Φr y + Ψr y) := fun x hx => by
  dsimp only; rw [hΦ x hx, hΨ x hx, mul_add]

/-- Multiplying scale-homogeneous extended-real functionals adds their scaling exponents. -/
theorem mul (hc : 0 < c) (hΦ : ScaleHomogeneousENN S R c p Φ Φr)
    (hΨ : ScaleHomogeneousENN S R c q Ψ Ψr) :
    ScaleHomogeneousENN S R c (p + q) (fun x => Φ x * Ψ x) (fun y => Φr y * Ψr y) :=
  fun x hx => by
    dsimp only; rw [hΦ x hx, hΨ x hx, Real.rpow_add hc,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc p).le]
    ring

/-- Real parts. -/
theorem toReal (hc : 0 < c) (h : ScaleHomogeneousENN S R c p Φ Φr) :
    ScaleHomogeneous S R c p (fun x => (Φ x).toReal) (fun y => (Φr y).toReal) := fun x hx => by
  dsimp only; rw [h x hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hc p).le]

/-- Composition with a map intertwining the two rescalings preserves the scaling exponent of an
extended nonnegative real functional. -/
theorem comp {S' : α' → Prop} {R' : α' → β'} {Φ' : α' → ℝ≥0∞} {Φr' : β' → ℝ≥0∞}
    {P : α → α'} {Pr : β → β'} (h : ScaleHomogeneousENN S' R' c p Φ' Φr')
    (hP : ∀ x, S x → S' (P x) ∧ R' (P x) = Pr (R x)) :
    ScaleHomogeneousENN S R c p (fun x => Φ' (P x)) (fun y => Φr' (Pr y)) := fun x hx => by
  dsimp only; rw [h _ (hP x hx).1, (hP x hx).2]

/-- **Transfer principle** (`ℝ≥0∞`): `Φr ≤ K Ψr` on `Sr` ⇒ `Φ x ≤ K c^{p−q} Ψ x`. -/
theorem transfer_le (hc : 0 < c) (hΦ : ScaleHomogeneousENN S R c p Φ Φr)
    (hΨ : ScaleHomogeneousENN S R c q Ψ Ψr) {Sr : β → Prop} {K : ℝ≥0∞}
    (href : ∀ y, Sr y → Φr y ≤ K * Ψr y) {x : α} (hx : S x) (hRx : Sr (R x)) :
    Φ x ≤ K * ENNReal.ofReal (c ^ (p - q)) * Ψ x := by
  rw [hΦ x hx, hΨ x hx]
  have hpq : ENNReal.ofReal (c ^ (p - q)) * ENNReal.ofReal (c ^ q) = ENNReal.ofReal (c ^ p) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc _).le, ← Real.rpow_add hc]; ring_nf
  calc ENNReal.ofReal (c ^ p) * Φr (R x) ≤ ENNReal.ofReal (c ^ p) * (K * Ψr (R x)) :=
        mul_le_mul' le_rfl (href _ hRx)
    _ = K * ENNReal.ofReal (c ^ (p - q)) * (ENNReal.ofReal (c ^ q) * Ψr (R x)) := by
        rw [← hpq]; ring

end ScaleHomogeneousENN

/-! ### Generic instances -/

variable {c : ℝ}

/-- `F ↦ ∫ F` is homogeneous of degree `d` under `resc u c`. -/
theorem scaleHomogeneous_integral (hc : 0 < c) (u : Vel d) :
    ScaleHomogeneous (fun _ => True) (resc u c) c d (fun F : Vel d → ℝ => ∫ V, F V)
      (fun F => ∫ W, F W) := fun F _ => by
  rw [Real.rpow_natCast]; exact integral_eq_mul_integral_resc hc u F

/-- `G ↦ ∫⁻ G` is homogeneous of degree `d` under `resc u c`. -/
theorem scaleHomogeneousENN_lintegral (hc : 0 < c) (u : Vel d) :
    ScaleHomogeneousENN (fun _ => True) (resc u c) c d (fun G : Vel d → ℝ≥0∞ => ∫⁻ V, G V)
      (fun G => ∫⁻ W, G W) := fun G _ => by
  rw [Real.rpow_natCast]; exact lintegral_eq_mul_lintegral_resc hc u G

/-- Weighted `L²`: if the weight scales as `w(u + c W) = c^a wr(W)`, then
`f ↦ ∫⁻ w f²` is homogeneous of degree `d + a` with reference `g ↦ ∫⁻ wr g²`. -/
theorem scaleHomogeneousENN_weightedL2 (hc : 0 < c) (u : Vel d) {w wr : Vel d → ℝ} {a : ℝ}
    (hw : ∀ W, w (u + c • W) = c ^ a * wr W) :
    ScaleHomogeneousENN (fun _ => True) (resc u c) c (d + a)
      (fun f => ∫⁻ V, ENNReal.ofReal (w V * f V ^ 2))
      (fun g => ∫⁻ W, ENNReal.ofReal (wr W * g W ^ 2)) := fun f _ => by
  dsimp only
  rw [lintegral_weighted_sq_eq hc u, Real.rpow_add hc, Real.rpow_natCast,
    ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun W => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc a).le, resc_apply, resc_apply, hw]
  ring_nf

end Transfer

end KineticTheory.Implosion.VelScaling

end

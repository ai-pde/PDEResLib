import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Pucci
import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Viscosity solutions and the Pucci classes

On `ℝᵈ = EuclideanSpace ℝ (Fin d)` (the engine's `euclidean d` geometry), for an open set `Ω`:

* `hessian φ x` — the matrix of second partial derivatives `∂ᵢ∂ⱼφ(x)`;
* `IsViscositySub G Ω u` — **`G(D²u, x) ≥ 0` in the viscosity sense**: `u` is continuous on `Ω`, and
  whenever a function `φ`, `C²` at `x₀ ∈ Ω`, touches `u` from above at `x₀` (`u ≤ φ` near `x₀`,
  `u x₀ = φ x₀`), `G(D²φ(x₀), x₀) ≥ 0`; `IsViscositySuper G Ω u` likewise with `φ` touching from
  below and `G(D²φ(x₀), x₀) ≤ 0`;
* the **Pucci classes** (Caffarelli–Cabré, Chapter 2) for `0 < λ ≤ Λ` and a right-hand side `f`:
  `S̲(λ, Λ, f)` = viscosity subsolutions of `𝓜⁺(D²u) = f` (`IsPucciSub`),
  `S̄(λ, Λ, f)` = viscosity supersolutions of `𝓜⁻(D²u) = f` (`IsPucciSuper`),
  `S(λ, Λ, f) = S̲ ∩ S̄`. Every viscosity solution of a uniformly elliptic linear or fully nonlinear
  equation with ellipticity constants `λ, Λ` lies in the corresponding class.

## Main statements

* `isPucciSuper_neg_iff` — `u ∈ S̄(λ, Λ, f) ↔ −u ∈ S̲(λ, Λ, −f)`;
* `IsPucciSub.affine` — `a u + b ∈ S̲(λ, Λ, a f)` for `a ≥ 0` (and likewise for `S̄`);
* `isViscositySuper_iff_neg` — supersolutions and subsolutions of the dual equation;
* `IsViscositySub.eventually_exists_nonneg` — the key step of the stability of subsolutions of
  general equations `G_k(D²u_k, x) ≥ 0` under locally uniform convergence of `u_k`;
* `IsPucciSub.of_tendstoUniformlyOn` — **stability**: uniform limits of subsolutions with uniformly
  converging right-hand sides are subsolutions.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 2.
-/

open Metric Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The matrix of second partial derivatives `∂ᵢ∂ⱼφ(x)`. -/
def hessian (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
    (EuclideanSpace.single i 1)

/-- `G(D²u, x) ≥ 0` in the viscosity sense on `Ω`. -/
def IsViscositySub (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    u x₀ = φ x₀ → (∀ᶠ x in 𝓝 x₀, u x ≤ φ x) → 0 ≤ G (hessian φ x₀) x₀

/-- `G(D²u, x) ≤ 0` in the viscosity sense on `Ω`. -/
def IsViscositySuper (G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    u x₀ = φ x₀ → (∀ᶠ x in 𝓝 x₀, φ x ≤ u x) → G (hessian φ x₀) x₀ ≤ 0

/-- `u ∈ S̲(λ, Λ, f)` on `Ω`: `𝓜⁺(D²u) ≥ f` in the viscosity sense. -/
def IsPucciSub (lam Lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySub (fun M x ↦ pucciPlus lam Lam M - f x) Ω u

/-- `u ∈ S̄(λ, Λ, f)` on `Ω`: `𝓜⁻(D²u) ≤ f` in the viscosity sense. -/
def IsPucciSuper (lam Lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySuper (fun M x ↦ pucciMinus lam Lam M - f x) Ω u

/-! ### Calculus helpers: second-order Taylor expansion and the second-order necessary condition -/

/-- If `a ≤ b + C ε` for all `ε > 0`, then `a ≤ b`. -/
theorem le_of_forall_pos_le_add_const_mul {a b C : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + C * ε) :
    a ≤ b := by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ b + C * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the quadratic form `y ↦ B (y - x₀) (y - x₀)` is `B (y - x₀) + Bᵀ (y - x₀)`. -/
theorem hasFDerivAt_bilin_sub (B : E →L[ℝ] E →L[ℝ] ℝ) (x₀ y : E) :
    HasFDerivAt (fun y ↦ B (y - x₀) (y - x₀)) (B (y - x₀) + B.flip (y - x₀)) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀
  exact (B.hasFDerivAt_of_bilinear h h).congr_fderiv (by ext v; simp)

/-- **Second-order Taylor expansion** (Peano remainder) of a function that is `C²` at `x₀`:
`φ(x) = φ(x₀) + Dφ(x₀)(x - x₀) + ½ D²φ(x₀)(x - x₀, x - x₀) + o(‖x - x₀‖²)`. -/
theorem isLittleO_taylor_two {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) :
    (fun x ↦ φ x - φ x₀ - fderiv ℝ φ x₀ (x - x₀) -
      (1 / 2) * fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
  set L := fderiv ℝ φ x₀
  set B := fderiv ℝ (fderiv ℝ φ) x₀
  have hsymm : B.flip = B := by
    ext v w; exact (hφ.isSymmSndFDerivAt (by simp)) w v
  have hB : HasFDerivAt (fderiv ℝ φ) B x₀ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Asymptotics.isLittleO_iff.mp hB.isLittleO hc).and hdiff)
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx
  -- mean value inequality on `closedBall x₀ ‖x - x₀‖`, where the derivative is `O(c ‖x - x₀‖)`
  set s := closedBall x₀ ‖x - x₀‖
  have hs : s ⊆ ball x₀ δ := closedBall_subset_ball (by rwa [← dist_eq_norm])
  have hg : ∀ y ∈ s, HasFDerivWithinAt (fun x ↦ φ x - φ x₀ - L (x - x₀) -
      (1 / 2) * B (x - x₀) (x - x₀)) (fderiv ℝ φ y - L - B (y - x₀)) s y := by
    intro y hy
    have h1 := (((hball y (hs hy)).2.hasFDerivAt.sub_const (φ x₀)).sub
      (L.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀))).sub
      ((hasFDerivAt_bilin_sub B x₀ y).const_mul (1 / 2))
    refine (h1.congr_fderiv ?_).hasFDerivWithinAt
    rw [hsymm]
    ext v
    simp
    ring
  have hbound : ∀ y ∈ s, ‖fderiv ℝ φ y - L - B (y - x₀)‖ ≤ c * ‖x - x₀‖ := fun y hy ↦
    (hball y (hs hy)).1.trans <|
      mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hy) hc.le
  have := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbound
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm x x₀).le)
  simpa [pow_two, mul_assoc] using this

/-- **Second-order necessary condition**: at a local minimum `x₀` of a function that is `C²` at
`x₀`, `D²φ(x₀)(v, v) ≥ 0`. -/
theorem fderiv_fderiv_self_nonneg_of_isLocalMin {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmin : IsLocalMin φ x₀) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ φ) x₀ v v := by
  refine le_of_forall_pos_le_add_const_mul (C := 2 * ‖v‖ ^ 2) fun c hc ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 x₀ (by simp))
  -- test along `x₀ + t v` for a small `t ≠ 0`
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hlim.eventually ((Asymptotics.isLittleO_iff.1
    (isLittleO_taylor_two hφ) hc).and hmin)).and self_mem_nhdsWithin).exists
  have ht2 : 0 < t ^ 2 := pow_two_pos_of_ne_zero ht
  simp only [add_sub_cancel_left, hmin.fderiv_eq_zero, map_smul, zero_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, norm_smul, norm_pow, norm_mul, Real.norm_eq_abs,
    mul_pow, sq_abs] at h1
  refine nonneg_of_mul_nonneg_right ?_ ht2
  linarith [(le_abs_self _).trans h1]

/-- **A quadratic majorant.** If `φ` is `C²` at `x₀` and `η > 0`, then near `x₀`
`φ(x) + η ‖x - x₀‖² ≤ φ(x₀) + Dφ(x₀)(x - x₀) + ½ (D²φ(x₀) + 4η ⟪·, ·⟫)(x - x₀, x - x₀)`. -/
theorem eventually_add_sq_le_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) {J : E →L[ℝ] E →L[ℝ] ℝ}
    (hJ : ∀ a b, J a b = ⟪a, b⟫) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, φ x + η * ‖x - x₀‖ ^ 2 ≤ φ x₀ + fderiv ℝ φ x₀ (x - x₀) +
      1 / 2 * (fderiv ℝ (fderiv ℝ φ) x₀ + (4 * η) • J) (x - x₀) (x - x₀) := by
  filter_upwards [Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hφ) hη] with x hx
  rw [norm_pow, norm_norm, Real.norm_eq_abs] at hx
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
    real_inner_self_eq_norm_sq]
  linarith [(le_abs_self _).trans hx]

end Taylor

/-! ### Hessians -/

section Hessian

/-- `D²(cφ + b) = c D²φ` (no differentiability needed). -/
theorem hessian_const_mul_add (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y ↦ c * φ y + b) x = c • hessian φ x := by
  ext i j
  have h1 : fderiv ℝ (fun y ↦ c * φ y + b) = fun y ↦ c • fderiv ℝ φ y := by
    funext y
    rw [fderiv_add_const]
    exact congrFun (fderiv_const_smul_field c (f := φ)) y
  have h2 : (fun y ↦ (c • fderiv ℝ φ y) (EuclideanSpace.single j 1)) =
      c • fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1) := rfl
  simp only [hessian, h1, h2, fderiv_const_smul_field, Matrix.smul_apply]
  rfl

/-- `D²(-φ) = -D²φ`. -/
theorem hessian_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y ↦ -φ y) x = -hessian φ x := by
  simpa using hessian_const_mul_add φ (-1) 0 x

/-- Hessian of `φ` composed with the affine map `y ↦ c y + w`: `D²[φ(c · + w)](x) = c² D²φ(c x + w)`
(no differentiability needed). -/
theorem hessian_comp_smul_add (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (w x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y ↦ φ (c • y + w)) x = c ^ 2 • hessian φ (c • x + w) := by
  have key : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      fderiv ℝ (fun y ↦ g (c • y + w)) = fun y ↦ c • fderiv ℝ g (c • y + w) := by
    intro g; funext y
    exact (fderiv_comp_smul (f := fun z ↦ g (z + w)) c).trans (by rw [fderiv_comp_add_right])
  ext i j
  have h2 : (fun y ↦ (c • fderiv ℝ φ (c • y + w)) (EuclideanSpace.single j 1)) =
      c • fun y ↦ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) (c • y + w) := rfl
  simp only [hessian, Matrix.smul_apply, smul_eq_mul]
  rw [key φ, h2, fderiv_const_smul_field,
    key (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1))]
  simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  ring

/-- Adding an affine function does not change the Hessian (of a function differentiable near `x`).
-/
theorem hessian_add_affine {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    hessian (fun y ↦ φ y + (L y + c)) x = hessian φ x := by
  ext i j
  have h : (fun y ↦ fderiv ℝ (fun y ↦ φ y + (L y + c)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1) + L (EuclideanSpace.single j 1) := by
    filter_upwards [hφ] with y hy
    have h' : HasFDerivAt (fun y ↦ φ y + (L y + c)) (fderiv ℝ φ y + L) y :=
      hy.hasFDerivAt.add (L.hasFDerivAt.add_const c)
    rw [h'.fderiv]
    rfl
  simp only [hessian]
  rw [h.fderiv_eq, fderiv_add_const]

/-- Where `Dφ` is differentiable, `D²φ(x)ᵢⱼ = D²φ(x)(eᵢ, eⱼ)`. -/
theorem hessian_apply_of_differentiableAt {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : DifferentiableAt ℝ (fderiv ℝ φ) x) (i j : Fin d) :
    hessian φ x i j = fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  have := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x
    h.hasFDerivAt
  simp only [hessian]
  rw [show (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) =
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ φ from rfl,
    this.fderiv]
  rfl

/-- Hessian of the quadratic polynomial `x ↦ c + L (x - x₀) + Q (x - x₀) (x - x₀)`:
`D²ᵢⱼ = Q(eᵢ, eⱼ) + Q(eⱼ, eᵢ)` everywhere. -/
theorem hessian_quadratic (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessian (fun x ↦ c + L (x - x₀) + Q (x - x₀) (x - x₀)) y i j =
      Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        Q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have h1 (z) := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const x₀
  have hD : ∀ z, HasFDerivAt (fun x ↦ c + L (x - x₀) + Q (x - x₀) (x - x₀))
      (L + (Q (z - x₀) + Q.flip (z - x₀))) z := fun z ↦
    (((L.hasFDerivAt.comp z (h1 z)).const_add c).add (hasFDerivAt_bilin_sub Q x₀ z)).congr_fderiv
      (by ext; simp)
  have hD2 : HasFDerivAt (fun z ↦ (L + (Q (z - x₀) + Q.flip (z - x₀))) (EuclideanSpace.single j 1))
      (Q.flip (EuclideanSpace.single j 1) + Q (EuclideanSpace.single j 1)) y :=
    ((((Q.flip (EuclideanSpace.single j 1)).hasFDerivAt.comp y (h1 y)).add
      ((Q (EuclideanSpace.single j 1)).hasFDerivAt.comp y (h1 y))).const_add
        (L (EuclideanSpace.single j 1))).congr_fderiv (by ext; simp)
  simp only [hessian, funext fun z ↦ (hD z).fderiv]
  rw [hD2.fderiv]
  simp [add_comm]

end Hessian

variable {lam Lam : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- At a local minimum of a `C²` function, `𝓜⁺(D²φ) ≥ λ Δφ ≥ 0`. -/
theorem pucciPlus_hessian_nonneg_of_isLocalMin (hl : 0 ≤ lam) (hlL : lam ≤ Lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmin : IsLocalMin φ x₀) : 0 ≤ pucciPlus lam Lam (hessian φ x₀) := by
  have hB : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine le_trans ?_ (trace_mul_le_pucciPlus hl (smul_one_mem_ellipticSet hlL))
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  refine mul_nonneg hl (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Matrix.diag_apply, hessian_apply_of_differentiableAt hB]
  exact fderiv_fderiv_self_nonneg_of_isLocalMin hφ hmin _

/-- A function is a viscosity supersolution if and only if its negative is a subsolution of the dual
equation. -/
theorem isViscositySuper_iff_neg
    {G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsViscositySuper G Ω u ↔ IsViscositySub (fun M x ↦ -G (-M) x) Ω fun x ↦ -u x := by
  constructor
  · refine fun hu ↦ ⟨hu.1.neg, fun x hx φ hφ he hle ↦ ?_⟩
    have h := hu.2 x hx (fun y ↦ -φ y) hφ.neg (by simp [← he]) (hle.mono fun y hy ↦ by linarith)
    dsimp only at h ⊢
    rw [hessian_neg] at h
    linarith
  · refine fun hu ↦ ⟨by simpa using hu.1.neg, fun x hx φ hφ he hle ↦ ?_⟩
    have h := hu.2 x hx (fun y ↦ -φ y) hφ.neg (by simpa using he) (by simpa using hle)
    dsimp only at h
    rw [hessian_neg, neg_neg] at h
    linarith

/-- `u ∈ S̄(λ, Λ, f) ↔ −u ∈ S̲(λ, Λ, −f)`. -/
theorem isPucciSuper_neg_iff :
    IsPucciSuper lam Lam f Ω u ↔ IsPucciSub lam Lam (fun x ↦ -f x) Ω (fun x ↦ -u x) := by
  unfold IsPucciSuper IsPucciSub
  rw [isViscositySuper_iff_neg]
  simp only [pucciMinus_eq_neg_pucciPlus, neg_neg, neg_sub, sub_neg_eq_add, add_comm]

/-- **Affine changes of variables** in a viscosity subsolution, with a multiple and a constant. -/
theorem IsViscositySub.comp_affine_add
    {G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsViscositySub G Ω u)
    (z : EuclideanSpace ℝ (Fin d)) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (b : ℝ) :
    IsViscositySub (fun M x ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) + b := by
  refine ⟨(continuousOn_const.mul (hu.1.comp (f := fun x ↦ z + r • x) (by fun_prop)
    fun _ hx ↦ hx)).add continuousOn_const, fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  have hA0 : r⁻¹ • (z + r • x₀) + -(r⁻¹ • z) = x₀ := by simp [smul_smul, hr.ne']
  have h := hu.2 _ hx₀ (fun y ↦ c⁻¹ * φ (r⁻¹ • y + -(r⁻¹ • z)) + -(c⁻¹ * b))
    ((contDiffAt_const.mul (ContDiffAt.comp (f := fun y ↦ r⁻¹ • y + -(r⁻¹ • z)) _ (by rwa [hA0])
      (by fun_prop))).add contDiffAt_const) (by
      rw [hA0, ← he, mul_add, inv_mul_cancel_left₀ hc.ne', add_neg_cancel_right])
    ((((by fun_prop : Continuous fun y ↦ r⁻¹ • y + -(r⁻¹ • z)).tendsto' _ _ hA0).eventually
      hle).mono fun y hy ↦ by
      have hA : z + r • (r⁻¹ • y + -(r⁻¹ • z)) = y := by simp [smul_smul, hr.ne']
      simp only [hA] at hy
      rw [← mul_neg, ← mul_add, le_inv_mul_iff₀ hc]
      linarith)
  rw [hessian_const_mul_add (fun y ↦ φ (r⁻¹ • y + -(r⁻¹ • z))), hessian_comp_smul_add, hA0,
    smul_smul, inv_pow, ← mul_inv] at h
  exact mul_nonneg (by positivity) h

/-- A nonnegative affine change of a Pucci subsolution scales the forcing by its slope. -/
theorem IsPucciSub.affine (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSub lam Lam f Ω u)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsPucciSub lam Lam (fun x ↦ a * f x) Ω (fun x ↦ a * u x + b) := by
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0`: `φ ≥ b = φ(x₀)` near `x₀`, so `x₀` is a local minimum of `φ`
    simp only [IsPucciSub, zero_mul, zero_add, sub_zero]
    exact ⟨continuousOn_const, fun x₀ _ φ hφ he hle ↦
      pucciPlus_hessian_nonneg_of_isLocalMin hl.le hlL hφ (hle.mono fun x hx ↦ he ▸ hx)⟩
  · simpa [IsPucciSub, mul_sub, pucciPlus_smul (inv_nonneg.2 ha.le), mul_inv_cancel_left₀ ha.ne']
      using IsViscositySub.comp_affine_add hu 0 ha one_pos b

/-- A nonnegative affine change of a Pucci supersolution scales the forcing by its slope. -/
theorem IsPucciSuper.affine (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSuper lam Lam f Ω u)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsPucciSuper lam Lam (fun x ↦ a * f x) Ω (fun x ↦ a * u x + b) := by
  rw [isPucciSuper_neg_iff] at hu ⊢
  convert hu.affine hl hlL ha (-b) using 2 <;> ring

/-- **Almost maximum points.** Let `u ≤ P - q` on a compact set `K`, with `u(x₀) ≥ P(x₀)` at a point
`x₀ ∈ K`. If `|u - v| < m / 2` on `K`, then `v - P` has its maximum over `K` at a point at which
`q < m`. -/
theorem exists_forall_sub_le_and_lt {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {x₀ : X} (hx₀ : x₀ ∈ K) {u v P q : X → ℝ} {m : ℝ}
    (hc : ContinuousOn (fun x ↦ v x - P x) K) (hle : ∀ x ∈ K, u x ≤ P x - q x)
    (h₀ : P x₀ ≤ u x₀) (h : ∀ x ∈ K, |u x - v x| < m / 2) :
    ∃ y ∈ K, q y < m ∧ ∀ x ∈ K, v x - P x ≤ v y - P y := by
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hc
  have h1 : v x₀ - P x₀ ≤ v y - P y := hmax hx₀
  exact ⟨y, hy, by linarith [(abs_lt.1 (h x₀ hx₀)).2, (abs_lt.1 (h y hy)).1, hle y hy],
    fun x hx ↦ hmax hx⟩

/-- **The key step of stability.** Let `G_k(D²u_k, x) ≥ 0` in the viscosity sense, where `u_k → u`
locally uniformly, and let `φ`, which is `C²` at `x₀`, touch `u` from above at `x₀`. Then, for every
`ε > 0` and for all large `k`, the inequality `0 ≤ G_k(D²φ(x₀) + 4ε I, x)` holds at a point `x` of a
given neighbourhood of `x₀`. The proof replaces `φ` by a quadratic polynomial which touches `u`
strictly from above at `x₀`. -/
theorem IsViscositySub.eventually_exists_nonneg (hΩ : IsOpen Ω) {ι : Type*} {l : Filter ι}
    {Gs : ι → Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {us : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hus : ∀ k, IsViscositySub (Gs k) Ω (us k))
    (hu : TendstoLocallyUniformlyOn us u l Ω) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀) (he : u x₀ = φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, u x ≤ φ x) {ε : ℝ} (hε : 0 < ε) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : V ∈ 𝓝 x₀) :
    ∀ᶠ k in l, ∃ x ∈ V ∩ Ω, 0 ≤ Gs k (hessian φ x₀ + (4 * ε) • 1) x := by
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
    ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((eventually_add_sq_le_quadratic hφ hJ hε).and hle).and (inter_mem hV (hΩ.mem_nhds hx₀)))
  have hKΩ : closedBall x₀ R ⊆ Ω := fun z hz ↦ (hball hz).2.2
  have hK := isCompact_closedBall x₀ R
  have hη : 0 < ε * R ^ 2 / 2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hu _ hKΩ hK) _ hη] with k hk
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ φ x₀ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ φ) x₀ + (4 * ε) • J := ⟨_, rfl⟩
  rw [← hL, ← hQ] at hball
  obtain ⟨x, hxK, hx, hmax⟩ := exists_forall_sub_le_and_lt (u := u) (v := us k)
    (P := fun z ↦ φ x₀ + L (z - x₀) + 1 / 2 * Q (z - x₀) (z - x₀))
    (q := fun z ↦ ε * ‖z - x₀‖ ^ 2) hK (mem_closedBall_self hR.le)
    (((hus k).1.mono hKΩ).sub (by fun_prop)) (fun z hz ↦ by linarith [(hball hz).1.1,
      (hball hz).1.2]) (by simp [he]) hk
  have hxR : x ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hR.le (lt_of_mul_lt_mul_left hx hε.le)
  refine ⟨x, (hball hxK).2, ?_⟩
  -- the polynomial, with a constant added, touches `uₖ` from above at `x`
  obtain ⟨c, hc⟩ : ∃ c, c = us k x - L (x - x₀) - 1 / 2 * Q (x - x₀) (x - x₀) := ⟨_, rfl⟩
  have key := (hus k).2 x (hKΩ hxK) (fun z ↦ c + L (z - x₀) + ((1 / 2 : ℝ) • Q) (z - x₀) (z - x₀))
    (by fun_prop) (by simp only [hc, smul_apply, smul_eq_mul]; ring) (by
      filter_upwards [isOpen_ball.mem_nhds hxR] with z hz
      have := hmax z (ball_subset_closedBall hz)
      simp only [smul_apply, smul_eq_mul]
      linarith)
  convert key using 2
  ext i j
  rw [hessian_quadratic, hQ]
  simp only [Matrix.add_apply, hessian_apply_of_differentiableAt
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero), add_apply, smul_apply,
    smul_eq_mul, hJ, Matrix.smul_apply, Matrix.one_apply, EuclideanSpace.inner_single_left,
    PiLp.single_apply, map_one, one_mul, @eq_comm _ j i,
    (hφ.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

/-- Key step of **stability**: if `uₙ ∈ S̲(λ, Λ, fₙ)` converge uniformly to `u` and `fₙ → f`
uniformly with `f` continuous, and `φ` (`C²` at `x₀`) touches `u` from above at `x₀`, then
`f(x₀) ≤ 𝓜⁺(D²φ(x₀) + 4η I) + θ` for all `η, θ > 0`. The proof replaces `φ` by the quadratic
`P = φ(x₀) + Dφ(x₀)(x - x₀) + ½ D²φ(x₀)(x - x₀)² + 2η|x - x₀|²` (Taylor), which touches `u` strictly
from above at `x₀`; then `uₙ - P` has an interior maximum on a small closed ball for large `n`. -/
theorem le_pucciPlus_of_tendstoUniformlyOn (hΩ : IsOpen Ω)
    {us fs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hus : ∀ n, IsPucciSub lam Lam (fs n) Ω (us n))
    (hu : TendstoUniformlyOn us u atTop Ω) (hf : TendstoUniformlyOn fs f atTop Ω)
    (hfc : ContinuousOn f Ω) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffAt ℝ 2 φ x₀) (he : u x₀ = φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, u x ≤ φ x) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) :
    f x₀ ≤ pucciPlus lam Lam (hessian φ x₀ + (4 * η) • 1) + θ := by
  obtain ⟨n, hn, x, hx, h⟩ := ((Metric.tendstoUniformlyOn_iff.1 hf _ (half_pos hθ)).and
    (IsViscositySub.eventually_exists_nonneg hΩ hus hu.tendstoLocallyUniformlyOn hx₀ hφ he hle hη
      (Metric.tendsto_nhds.1 (hfc.continuousAt (hΩ.mem_nhds hx₀)) _ (half_pos hθ)))).exists
  have h1 : dist (f x) (f x₀) < θ / 2 := hx.1
  have h2 := hn x hx.2
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith

/-- **Stability** under uniform convergence. -/
theorem IsPucciSub.of_tendstoUniformlyOn (hl : 0 < lam) (hlL : lam ≤ Lam) (hΩ : IsOpen Ω)
    {us fs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hus : ∀ n, IsPucciSub lam Lam (fs n) Ω (us n))
    (hu : TendstoUniformlyOn us u atTop Ω) (hf : TendstoUniformlyOn fs f atTop Ω)
    (hfc : ContinuousOn f Ω) :
    IsPucciSub lam Lam f Ω u := by
  refine ⟨hu.continuousOn (Frequently.of_forall fun n ↦ (hus n).1),
    fun x₀ hx₀ φ hφ he hle ↦ sub_nonneg.2 (le_of_forall_pos_le_add_const_mul
      (C := 4 * pucciPlus lam Lam (1 : Matrix (Fin d) (Fin d) ℝ) + 1) fun ε hε ↦ ?_)⟩
  have h1 := le_pucciPlus_of_tendstoUniformlyOn hΩ hus hu hf hfc hx₀ hφ he hle hε hε
  have h2 := pucciPlus_add_le hl.le hlL (M := hessian φ x₀)
    (N := (4 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
  rw [pucciPlus_smul (by positivity)] at h2
  linarith

end EllipticRegularity

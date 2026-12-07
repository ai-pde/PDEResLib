import PDEResearchLib.EllipticRegularity.Elliptic.Viscosity.Pucci
import PDEResearchLib.EllipticRegularity.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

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
* `IsPucciSub.rescale` — **scaling**: `u ∈ S̲(λ, Λ, f)` in `B_r(z)` gives
  `u(z + r ·) ∈ S̲(λ, Λ, r² f(z + r ·))` in `B_1` (and likewise for `S̄`);
* `IsPucciSub.of_tendstoUniformlyOn` — **stability**: uniform limits of subsolutions with uniformly
  converging right-hand sides are subsolutions.
-/

open Metric Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The matrix of second partial derivatives `∂ᵢ∂ⱼφ(x)`. -/
def hessian (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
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
  IsViscositySub (fun M x => pucciPlus lam Lam M - f x) Ω u

/-- `u ∈ S̄(λ, Λ, f)` on `Ω`: `𝓜⁻(D²u) ≤ f` in the viscosity sense. -/
def IsPucciSuper (lam Lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySuper (fun M x => pucciMinus lam Lam M - f x) Ω u

/-! ### Calculus helpers: second-order Taylor expansion and the second-order necessary condition -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the quadratic form `y ↦ B (y - x₀) (y - x₀)` is `B (y - x₀) + Bᵀ (y - x₀)`. -/
theorem hasFDerivAt_bilin_sub (B : E →L[ℝ] E →L[ℝ] ℝ) (x₀ y : E) :
    HasFDerivAt (fun y => B (y - x₀) (y - x₀)) (B (y - x₀) + B.flip (y - x₀)) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀
  exact (B.hasFDerivAt_of_bilinear h h).congr_fderiv (by ext v; simp)

/-- **Second-order Taylor expansion** (Peano remainder) of a function that is `C²` at `x₀`:
`φ(x) = φ(x₀) + Dφ(x₀)(x - x₀) + ½ D²φ(x₀)(x - x₀, x - x₀) + o(‖x - x₀‖²)`. -/
theorem isLittleO_taylor_two {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀) :
    (fun x => φ x - φ x₀ - fderiv ℝ φ x₀ (x - x₀) -
      (1 / 2) * fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀) (x - x₀)) =o[𝓝 x₀] fun x => ‖x - x₀‖ ^ 2 := by
  set L := fderiv ℝ φ x₀
  set B := fderiv ℝ (fderiv ℝ φ) x₀
  have hsymm : B.flip = B := by
    ext v w; exact (hφ.isSymmSndFDerivAt (by simp)) w v
  have hB : HasFDerivAt (fderiv ℝ φ) B x₀ :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdiff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Asymptotics.isLittleO_iff.mp hB.isLittleO hc).and hdiff)
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx
  -- mean value inequality on `closedBall x₀ ‖x - x₀‖`, where the derivative is `O(c ‖x - x₀‖)`
  set s := closedBall x₀ ‖x - x₀‖
  have hs : s ⊆ ball x₀ δ := closedBall_subset_ball (by rwa [← dist_eq_norm])
  have hg : ∀ y ∈ s, HasFDerivWithinAt (fun x => φ x - φ x₀ - L (x - x₀) -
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
  have hbound : ∀ y ∈ s, ‖fderiv ℝ φ y - L - B (y - x₀)‖ ≤ c * ‖x - x₀‖ := fun y hy =>
    (hball y (hs hy)).1.trans <|
      mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hy) hc.le
  have := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbound
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm x x₀).le)
  simpa [pow_two, mul_assoc] using this

/-- **Second-order necessary condition**: at a local minimum `x₀` of a function that is `C²` at
`x₀`, `D²φ(x₀)(v, v) ≥ 0`. -/
theorem fderiv_fderiv_self_nonneg_of_isLocalMin {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmin : IsLocalMin φ x₀) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ φ) x₀ v v := by
  set q := fderiv ℝ (fderiv ℝ φ) x₀ v v
  by_contra hq
  push Not at hq
  set c := -q / (4 * (‖v‖ ^ 2 + 1))
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have hcv : c * ‖v‖ ^ 2 ≤ -q / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ‖v‖]
  have hT := Asymptotics.isLittleO_iff.mp (isLittleO_taylor_two hφ) hc
  have hlim : Tendsto (fun t : ℝ => x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) := by
    have hcont : Continuous fun t : ℝ => x₀ + t • v := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 x₀ (by simp))
  -- test along `x₀ + t v` for a small `t ≠ 0`
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((hlim.eventually (hT.and hmin)).and self_mem_nhdsWithin).exists
  have ht2 : 0 < t ^ 2 := pow_two_pos_of_ne_zero (by simpa using ht)
  simp only [add_sub_cancel_left, hmin.fderiv_eq_zero, map_smul, zero_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 * ‖v‖ ^ 2)] at h1
  have := (le_abs_self _).trans h1
  nlinarith [mul_le_mul_of_nonneg_left hcv ht2.le, mul_pos ht2 (neg_pos.mpr hq)]

end Taylor

/-! ### Hessians -/

section Hessian

/-- `D²(cφ + b) = c D²φ` (no differentiability needed). -/
theorem hessian_const_mul_add (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y => c * φ y + b) x = c • hessian φ x := by
  ext i j
  have h1 : fderiv ℝ (fun y => c * φ y + b) = fun y => c • fderiv ℝ φ y := by
    funext y
    rw [fderiv_add_const]
    exact congrFun (fderiv_const_smul_field c (f := φ)) y
  have h2 : (fun y => (c • fderiv ℝ φ y) (EuclideanSpace.single j 1)) =
      c • fun y => fderiv ℝ φ y (EuclideanSpace.single j 1) := rfl
  simp only [hessian, h1, h2, fderiv_const_smul_field, Matrix.smul_apply]
  rfl

/-- `D²(-φ) = -D²φ`. -/
theorem hessian_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y => -φ y) x = -hessian φ x := by
  simpa using hessian_const_mul_add φ (-1) 0 x

/-- Hessian of `φ` composed with the affine map `y ↦ c y + w`: `D²[φ(c · + w)](x) = c² D²φ(c x + w)`
(no differentiability needed). -/
theorem hessian_comp_smul_add (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (w x : EuclideanSpace ℝ (Fin d)) :
    hessian (fun y => φ (c • y + w)) x = c ^ 2 • hessian φ (c • x + w) := by
  have key : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      fderiv ℝ (fun y => g (c • y + w)) = fun y => c • fderiv ℝ g (c • y + w) := by
    intro g; funext y
    exact (fderiv_comp_smul (f := fun z => g (z + w)) c).trans (by rw [fderiv_comp_add_right])
  ext i j
  have h2 : (fun y => (c • fderiv ℝ φ (c • y + w)) (EuclideanSpace.single j 1)) =
      c • fun y => (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1)) (c • y + w) := rfl
  simp only [hessian, Matrix.smul_apply, smul_eq_mul]
  rw [key φ, h2, fderiv_const_smul_field,
    key (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))]
  simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
  ring

/-- Adding an affine function does not change the Hessian (of a function differentiable near `x`). -/
theorem hessian_add_affine {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    hessian (fun y => φ y + (L y + c)) x = hessian φ x := by
  ext i j
  have h : (fun y => fderiv ℝ (fun y => φ y + (L y + c)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ φ y (EuclideanSpace.single j 1) + L (EuclideanSpace.single j 1) := by
    filter_upwards [hφ] with y hy
    have h' : HasFDerivAt (fun y => φ y + (L y + c)) (fderiv ℝ φ y + L) y :=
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
  rw [show (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) =
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ φ from rfl,
    this.fderiv]
  rfl

/-- Hessian of the quadratic polynomial `x ↦ c + L (x - x₀) + Q (x - x₀) (x - x₀)`:
`D²ᵢⱼ = Q(eᵢ, eⱼ) + Q(eⱼ, eᵢ)` everywhere. -/
theorem hessian_quadratic (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessian (fun x => c + L (x - x₀) + Q (x - x₀) (x - x₀)) y i j =
      Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        Q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  set e := EuclideanSpace.single j (1 : ℝ)
  have hD : ∀ z, HasFDerivAt (fun x => c + L (x - x₀) + Q (x - x₀) (x - x₀))
      (L + (Q (z - x₀) + Q.flip (z - x₀))) z := by
    intro z
    have := ((L.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x₀)).const_add c).add
      (hasFDerivAt_bilin_sub Q x₀ z)
    exact this.congr_fderiv (by ext; simp)
  have hD2 : HasFDerivAt (fun z => (L + (Q (z - x₀) + Q.flip (z - x₀))) e)
      (Q.flip e + Q e) y := by
    have h1 := (Q.flip e).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀)
    have h2 := (Q e).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₀)
    refine (((h1.add h2).const_add (L e)).congr_fderiv (by ext; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp
  simp only [hessian, funext fun z => (hD z).fderiv]
  rw [hD2.fderiv]
  simp [e, add_comm]

end Hessian

variable {lam Lam : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- At a local minimum of a `C²` function, `𝓜⁺(D²φ) ≥ λ Δφ ≥ 0`. -/
theorem pucciPlus_hessian_nonneg_of_isLocalMin (hl : 0 < lam) (hlL : lam ≤ Lam)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmin : IsLocalMin φ x₀) : 0 ≤ pucciPlus lam Lam (hessian φ x₀) := by
  have hB : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine le_trans ?_ (trace_mul_le_pucciPlus hl (smul_one_mem_ellipticSet hlL))
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  refine mul_nonneg hl.le (Finset.sum_nonneg fun i _ => ?_)
  rw [Matrix.diag_apply, hessian_apply_of_differentiableAt hB]
  exact fderiv_fderiv_self_nonneg_of_isLocalMin hφ hmin _

/-- `u ∈ S̄(λ, Λ, f) ↔ −u ∈ S̲(λ, Λ, −f)`. -/
theorem isPucciSuper_neg_iff :
    IsPucciSuper lam Lam f Ω u ↔ IsPucciSub lam Lam (fun x => -f x) Ω (fun x => -u x) := by
  unfold IsPucciSuper IsPucciSub IsViscositySuper IsViscositySub
  constructor
  · rintro ⟨hc, hu⟩
    refine ⟨hc.neg, fun x₀ hx₀ φ hφ he hle => ?_⟩
    have := hu x₀ hx₀ (fun x => -φ x) hφ.neg (by simp [← he])
      (hle.mono fun x hx => by linarith)
    dsimp only at this ⊢
    rw [hessian_neg, pucciMinus_eq_neg_pucciPlus, neg_neg] at this
    linarith
  · rintro ⟨hc, hu⟩
    refine ⟨hc.neg.congr fun x _ => by simp, fun x₀ hx₀ φ hφ he hle => ?_⟩
    have := hu x₀ hx₀ (fun x => -φ x) hφ.neg (by simp [he]) (hle.mono fun x hx => by simpa using hx)
    dsimp only at this ⊢
    rw [hessian_neg] at this
    rw [pucciMinus_eq_neg_pucciPlus]
    linarith

/-- A nonnegative affine change of a Pucci subsolution scales the forcing by its slope. -/
theorem IsPucciSub.affine (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSub lam Lam f Ω u)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsPucciSub lam Lam (fun x => a * f x) Ω (fun x => a * u x + b) := by
  unfold IsPucciSub IsViscositySub at *
  refine ⟨(continuousOn_const.mul hu.1).add continuousOn_const, fun x₀ hx₀ φ hφ he hle => ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0`: `φ ≥ b = φ(x₀)` near `x₀`, so `x₀` is a local minimum of `φ`
    simp only [zero_mul, zero_add, sub_zero] at he hle ⊢
    exact pucciPlus_hessian_nonneg_of_isLocalMin hl hlL hφ (hle.mono fun x hx => he ▸ hx)
  · -- `a > 0`: `ψ = (φ - b) / a` touches `u` from above at `x₀`
    have h := hu.2 x₀ hx₀ (fun x => a⁻¹ * φ x + -(a⁻¹ * b))
      ((contDiffAt_const.mul hφ).add contDiffAt_const) (by rw [← he]; field_simp; ring)
      (hle.mono fun x hx => by
        have := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ha.le)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
        linarith)
    dsimp only at h ⊢
    rw [hessian_const_mul_add, pucciPlus_smul (inv_nonneg.mpr ha.le)] at h
    have := mul_nonneg ha.le h
    rwa [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this

/-- A nonnegative affine change of a Pucci supersolution scales the forcing by its slope. -/
theorem IsPucciSuper.affine (hl : 0 < lam) (hlL : lam ≤ Lam) (hu : IsPucciSuper lam Lam f Ω u)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsPucciSuper lam Lam (fun x => a * f x) Ω (fun x => a * u x + b) := by
  rw [isPucciSuper_neg_iff] at hu ⊢
  convert hu.affine hl hlL ha (-b) using 2 <;> ring

/-- **Scaling** of the class `S̲`. -/
theorem IsPucciSub.rescale {z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hu : IsPucciSub lam Lam f (ball z r) u) :
    IsPucciSub lam Lam (fun x => r ^ 2 * f (z + r • x)) (ball 0 1) (fun x => u (z + r • x)) := by
  unfold IsPucciSub IsViscositySub at *
  have hmaps : Set.MapsTo (fun x => z + r • x) (ball 0 1) (ball z r) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  refine ⟨hu.1.comp (by fun_prop : Continuous fun x => z + r • x).continuousOn hmaps,
    fun x₀ hx₀ φ hφ he hle => ?_⟩
  -- `ψ(y) = φ((y - z) / r)` touches `u` from above at `z + r x₀`
  have hA : ∀ y, z + r • (r⁻¹ • y + -(r⁻¹ • z)) = y := fun y => by
    simp [smul_add, smul_smul, hr.ne']
  have hA0 : r⁻¹ • (z + r • x₀) + -(r⁻¹ • z) = x₀ := by
    simp [smul_add, smul_smul, hr.ne']
  have hAc : Continuous fun y => r⁻¹ • y + -(r⁻¹ • z) := by fun_prop
  have hφ' : ContDiffAt ℝ 2 φ (r⁻¹ • (z + r • x₀) + -(r⁻¹ • z)) := by rwa [hA0]
  have hψ : ContDiffAt ℝ 2 (fun y => φ (r⁻¹ • y + -(r⁻¹ • z))) (z + r • x₀) :=
    ContDiffAt.comp (f := fun y => r⁻¹ • y + -(r⁻¹ • z)) _ hφ' (by fun_prop)
  have hlim : Tendsto (fun y => r⁻¹ • y + -(r⁻¹ • z)) (𝓝 (z + r • x₀)) (𝓝 x₀) :=
    hAc.tendsto' _ _ hA0
  have h := hu.2 _ (hmaps hx₀) _ hψ (by simp only [hA0]; exact he)
    ((hlim.eventually hle).mono fun y hy => by simpa only [hA] using hy)
  dsimp only at h ⊢
  rw [hessian_comp_smul_add, hA0, pucciPlus_smul (by positivity)] at h
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2) h
  rwa [mul_sub, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul] at this

/-- **Scaling** of the class `S̄`. -/
theorem IsPucciSuper.rescale {z : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (hu : IsPucciSuper lam Lam f (ball z r) u) :
    IsPucciSuper lam Lam (fun x => r ^ 2 * f (z + r • x)) (ball 0 1) (fun x => u (z + r • x)) := by
  rw [isPucciSuper_neg_iff] at hu ⊢
  convert hu.rescale hr using 2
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
  set L := fderiv ℝ φ x₀
  set B := fderiv ℝ (fderiv ℝ φ) x₀
  have hB : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : ∀ v w, B v w = B w v := hφ.isSymmSndFDerivAt (by simp)
  -- the quadratic test function `P = c + L (x - x₀) + Q (x - x₀) (x - x₀)`
  set Q : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • B + (2 * η) •
      @id (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (innerSL ℝ)
  have hQ : ∀ v, Q v v = (1 / 2) * B v v + 2 * η * ‖v‖ ^ 2 := fun v => by
    simp only [Q, add_apply, smul_apply, smul_eq_mul, id, ← real_inner_self_eq_norm_sq]
    rfl
  have hHP : ∀ c y, hessian (fun x => c + L (x - x₀) + Q (x - x₀) (x - x₀)) y =
      hessian φ x₀ + (4 * η) • 1 := by
    intro c y
    ext i j
    rw [hessian_quadratic]
    simp only [Matrix.add_apply, hessian_apply_of_differentiableAt hB]
    simp only [Q, add_apply, smul_apply, smul_eq_mul, id]
    rw [hsymm (EuclideanSpace.single j 1)]
    erw [innerSL_apply_apply, innerSL_apply_apply]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp only [map_one, one_mul, @eq_comm _ j i]
    ring
  -- localization: on `ball x₀ δ`, `u ≤ P - η |x - x₀|²`, `x ∈ Ω` and `|f x - f x₀| < θ / 2`
  let P := fun x => φ x₀ + L (x - x₀) + Q (x - x₀) (x - x₀)
  have hPc : Continuous P := by fun_prop
  have hfx : ∀ᶠ x in 𝓝 x₀, dist (f x) (f x₀) < θ / 2 :=
    Metric.tendsto_nhds.mp (hfc.continuousAt (hΩ.mem_nhds hx₀)) _ (half_pos hθ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Asymptotics.isLittleO_iff.mp (isLittleO_taylor_two hφ) hη).and
      (hle.and ((hΩ.eventually_mem hx₀).and hfx)))
  have hup : ∀ x ∈ ball x₀ δ, u x ≤ P x - η * ‖x - x₀‖ ^ 2 := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := hball x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x - x₀‖ ^ 2)] at h1
    have := (le_abs_self _).trans h1
    simp only [P, hQ]
    linarith
  set ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hK : closedBall x₀ ρ ⊆ ball x₀ δ := closedBall_subset_ball (half_lt_self hδ)
  have hKΩ : closedBall x₀ ρ ⊆ Ω := fun x hx => (hball x (hK hx)).2.2.1
  -- choose `n` with `|uₙ - u| < ηρ²/4` and `|fₙ - f| < θ / 2` on `Ω`
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu _
    (by positivity : 0 < η * ρ ^ 2 / 4)).and (Metric.tendstoUniformlyOn_iff.mp hf _
      (half_pos hθ))).exists
  -- `uₙ - P` attains its maximum over `closedBall x₀ ρ` at some `xₙ`, which is interior
  obtain ⟨xn, hxnK, hmax⟩ := (isCompact_closedBall x₀ ρ).exists_isMaxOn
    (nonempty_closedBall.mpr hρ.le) (((hus n).1.mono hKΩ).sub hPc.continuousOn)
  have hxn : xn ∈ ball x₀ ρ := by
    have h1 : us n x₀ - P x₀ ≤ us n xn - P xn := hmax (mem_closedBall_self hρ.le)
    have h2 := hn1 x₀ hx₀
    have h3 := hn1 xn (hKΩ hxnK)
    have h4 := hup xn (hK hxnK)
    have hP0 : P x₀ = φ x₀ := by simp [P]
    rw [Real.dist_eq, abs_lt] at h2 h3
    rw [mem_ball, dist_eq_norm]
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self hρ.le hcon) hη.le]
  have hxnΩ := hKΩ (ball_subset_closedBall hxn)
  -- `P + (uₙ(xₙ) - P(xₙ))` touches `uₙ` from above at `xₙ`
  have key := (hus n).2 xn hxnΩ
    (fun x => (φ x₀ + (us n xn - P xn)) + L (x - x₀) + Q (x - x₀) (x - x₀)) (by fun_prop)
    (by simp only [P]; ring)
    (by
      filter_upwards [isOpen_ball.mem_nhds hxn] with x hx
      have : us n x - P x ≤ us n xn - P xn := hmax (ball_subset_closedBall hx)
      simp only [P] at this ⊢
      linarith)
  dsimp only at key
  rw [hHP] at key
  have h5 := hn2 xn hxnΩ
  have h6 := (hball xn (hK (ball_subset_closedBall hxn))).2.2.2
  rw [Real.dist_eq, abs_lt] at h5 h6
  linarith

/-- **Stability** under uniform convergence. -/
theorem IsPucciSub.of_tendstoUniformlyOn (hl : 0 < lam) (hlL : lam ≤ Lam) (hΩ : IsOpen Ω)
    {us fs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hus : ∀ n, IsPucciSub lam Lam (fs n) Ω (us n))
    (hu : TendstoUniformlyOn us u atTop Ω) (hf : TendstoUniformlyOn fs f atTop Ω)
    (hfc : ContinuousOn f Ω) :
    IsPucciSub lam Lam f Ω u := by
  refine ⟨hu.continuousOn (Frequently.of_forall fun n => (hus n).1),
    fun x₀ hx₀ φ hφ he hle => ?_⟩
  dsimp only
  rw [sub_nonneg]
  -- let `η, θ → 0` in `f(x₀) ≤ 𝓜⁺(D²φ(x₀) + 4η I) + θ ≤ 𝓜⁺(D²φ(x₀)) + 4η 𝓜⁺(I) + θ`
  refine le_of_forall_sub_le fun ε hε => ?_
  set C := |pucciPlus lam Lam (1 : Matrix (Fin d) (Fin d) ℝ)| + 1
  have hC : 0 < C := by positivity
  have hη : 0 < ε / (8 * C) := by positivity
  have h1 := le_pucciPlus_of_tendstoUniformlyOn hΩ hus hu hf hfc hx₀ hφ he hle hη (half_pos hε)
  have h2 := (pucciPlus_add_le hl hlL (M := hessian φ x₀)
    (N := (4 * (ε / (8 * C))) • (1 : Matrix (Fin d) (Fin d) ℝ)))
  rw [pucciPlus_smul (by positivity)] at h2
  have h3 : 4 * (ε / (8 * C)) * pucciPlus lam Lam (1 : Matrix (Fin d) (Fin d) ℝ) ≤ ε / 2 := by
    calc _ ≤ 4 * (ε / (8 * C)) * C :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity)
      _ = ε / 2 := by field_simp; ring
  linarith

end EllipticRegularity

import PDEResLib.EllipticRegularity.Elliptic.Viscosity.MeasureEstimate
import PDEResLib.EllipticRegularity.Parabolic.HigherRegularity.HolderClasses

/-!
# Viscosity solutions of parabolic equations and the parabolic Pucci classes

For a function `G(M, z)` of a matrix and a point `z = (t, x)` of the space-time, the inequalities
`G(D²u, z) − ∂ₜu ≥ 0` and `≤ 0` in the viscosity sense. The parabolic Pucci classes contain the
sub- and supersolutions of all equations `∂ₜu = tr(A(z) D²u) − f` with measurable coefficients
between `λ I` and `Λ I`.

## Main definitions

* `IsParabolicViscositySub G U u`, `IsParabolicViscositySuper G U u`.
* `IsParabolicPucciSub λ Λ f U u`: `𝓜⁺(D²u) − ∂ₜu ≥ f`.
* `IsParabolicPucciSuper λ Λ f U u`: `𝓜⁻(D²u) − ∂ₜu ≤ f`.

## Main results

* `IsParabolicViscositySuper.comp_affine`: parabolic affine changes of variables.
* `isParabolicPucciSuper_neg_iff`, `IsParabolicPucciSuper.affine`,
  `IsParabolicPucciSuper.comp_affine`: the operations on the classes.
* `IsParabolicPucciSuper.add_contDiff`: the sum of a supersolution and a smooth function.

## Implementation notes

A test function touches `u` at `z₀ = (t₀, x₀)` near `z₀` at the times `t ≤ t₀` only. The future does
not influence the solution, and in this form the classes make sense up to the final time of a
cylinder `(t₁, t₂] × Ω`.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I*, Communications on
  Pure and Applied Mathematics 45 (1992), 27–76.
* C. Imbert, L. Silvestre, *An introduction to fully nonlinear parabolic equations*, in: An
  Introduction to the Kähler–Ricci Flow, Springer, 2013.
-/

open Metric Filter Topology Set

noncomputable section

namespace EllipticRegularity.Parabolic

variable {d : ℕ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- The matrix of the second derivatives in space, `∂ᵢ∂ⱼφ(t, x)`. -/
def spaceHessian (φ : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) : Matrix (Fin d) (Fin d) ℝ :=
  hessian (fun x ↦ φ (z.1, x)) z.2

/-- `G(D²u, z) − ∂ₜu ≥ 0` in the viscosity sense on `U`. -/
def IsParabolicViscositySub (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d))
    (u : ℝ × (𝔼 d) → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ z₀ ∈ U, ∀ φ : ℝ × (𝔼 d) → ℝ, ContDiffAt ℝ 2 φ z₀ → u z₀ = φ z₀ →
    (∀ᶠ z in 𝓝 z₀, z.1 ≤ z₀.1 → u z ≤ φ z) → timeDeriv φ z₀ ≤ G (spaceHessian φ z₀) z₀

/-- `G(D²u, z) − ∂ₜu ≤ 0` in the viscosity sense on `U`. -/
def IsParabolicViscositySuper (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d))
    (u : ℝ × (𝔼 d) → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ z₀ ∈ U, ∀ φ : ℝ × (𝔼 d) → ℝ, ContDiffAt ℝ 2 φ z₀ → u z₀ = φ z₀ →
    (∀ᶠ z in 𝓝 z₀, z.1 ≤ z₀.1 → φ z ≤ u z) → G (spaceHessian φ z₀) z₀ ≤ timeDeriv φ z₀

/-- `𝓜⁺(D²u) − ∂ₜu ≥ f` on `U` in the viscosity sense. -/
def IsParabolicPucciSub (lam Lam : ℝ) (f : ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d))
    (u : ℝ × (𝔼 d) → ℝ) : Prop :=
  IsParabolicViscositySub (fun M z ↦ pucciPlus lam Lam M - f z) U u

/-- `𝓜⁻(D²u) − ∂ₜu ≤ f` on `U` in the viscosity sense. -/
def IsParabolicPucciSuper (lam Lam : ℝ) (f : ℝ × (𝔼 d) → ℝ) (U : Set (ℝ × 𝔼 d))
    (u : ℝ × (𝔼 d) → ℝ) : Prop :=
  IsParabolicViscositySuper (fun M z ↦ pucciMinus lam Lam M - f z) U u

variable {lam Lam : ℝ} {G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ} {f g u φ ψ : ℝ × (𝔼 d) → ℝ}
  {U V : Set (ℝ × 𝔼 d)} {z : ℝ × 𝔼 d}

/-! ### Derivatives of test functions -/

/-- `D²(aφ + b) = a D²φ` in space. -/
theorem spaceHessian_const_mul_add (φ : ℝ × (𝔼 d) → ℝ) (a b : ℝ) (z : ℝ × 𝔼 d) :
    spaceHessian (fun y ↦ a * φ y + b) z = a • spaceHessian φ z :=
  hessian_const_mul_add _ _ _ _

/-- `D²(−φ) = −D²φ` in space. -/
theorem spaceHessian_neg (φ : ℝ × (𝔼 d) → ℝ) (z : ℝ × 𝔼 d) :
    spaceHessian (fun y ↦ -φ y) z = -spaceHessian φ z :=
  hessian_neg _ _

/-- `D²(ψ + φ) = D²ψ + D²φ` in space. -/
theorem spaceHessian_add (hψ : ContDiffAt ℝ 2 ψ z) (hφ : ContDiffAt ℝ 2 φ z) :
    spaceHessian (fun y ↦ ψ y + φ y) z = spaceHessian ψ z + spaceHessian φ z := by
  have h1 := hessian_sub (contDiffAt_slice hψ) (contDiffAt_slice hφ).neg
  simp only [sub_neg_eq_add] at h1
  rw [spaceHessian, h1, hessian_neg, sub_neg_eq_add]
  rfl

/-- The time derivative of `aφ + b`. -/
theorem timeDeriv_const_mul_add (φ : ℝ × (𝔼 d) → ℝ) (a b : ℝ) (z : ℝ × 𝔼 d) :
    timeDeriv (fun y ↦ a * φ y + b) z = a * timeDeriv φ z := by
  simp only [timeDeriv]
  rw [deriv_add_const, deriv_const_mul_field]

/-- The time derivative of a sum. -/
theorem timeDeriv_add (hψ : ContDiffAt ℝ 2 ψ z) (hφ : ContDiffAt ℝ 2 φ z) :
    timeDeriv (fun y ↦ ψ y + φ y) z = timeDeriv ψ z + timeDeriv φ z :=
  deriv_fun_add ((contDiffAt_slice_time hψ).differentiableAt two_ne_zero)
    ((contDiffAt_slice_time hφ).differentiableAt two_ne_zero)

/-! ### Operations on the classes -/

/-- Restriction of a supersolution to a smaller set. -/
theorem IsParabolicViscositySuper.mono (hu : IsParabolicViscositySuper G U u) (h : V ⊆ U) :
    IsParabolicViscositySuper G V u :=
  ⟨hu.1.mono h, fun z hz ↦ hu.2 z (h hz)⟩

/-- Restriction of a subsolution to a smaller set. -/
theorem IsParabolicViscositySub.mono (hu : IsParabolicViscositySub G U u) (h : V ⊆ U) :
    IsParabolicViscositySub G V u :=
  ⟨hu.1.mono h, fun z hz ↦ hu.2 z (h hz)⟩

/-- The class of supersolutions grows with `f`. -/
theorem IsParabolicPucciSuper.mono_rhs (hu : IsParabolicPucciSuper lam Lam f U u)
    (hfg : ∀ z ∈ U, f z ≤ g z) : IsParabolicPucciSuper lam Lam g U u :=
  ⟨hu.1, fun z hz φ hφ he hle ↦ by
    have h1 := hu.2 z hz φ hφ he hle
    dsimp only at h1 ⊢
    linarith [hfg z hz]⟩

/-- A function is a viscosity supersolution if and only if its negative is a subsolution of the dual
equation. -/
theorem isParabolicViscositySuper_iff_neg :
    IsParabolicViscositySuper G U u ↔
      IsParabolicViscositySub (fun M z ↦ -G (-M) z) U fun z ↦ -u z := by
  have hd : ∀ φ : ℝ × (𝔼 d) → ℝ, ∀ z, timeDeriv (fun y ↦ -φ y) z = -timeDeriv φ z := fun φ z ↦ by
    simpa using timeDeriv_const_mul_add φ (-1) 0 z
  constructor
  · refine fun hu ↦ ⟨hu.1.neg, fun z hz φ hφ he hle ↦ ?_⟩
    have h := hu.2 z hz (fun y ↦ -φ y) hφ.neg (by simp [← he])
      (hle.mono fun y hy ht ↦ by linarith [hy ht])
    rw [spaceHessian_neg, hd] at h
    dsimp only
    linarith
  · refine fun hu ↦ ⟨by simpa using hu.1.neg, fun z hz φ hφ he hle ↦ ?_⟩
    have h := hu.2 z hz (fun y ↦ -φ y) hφ.neg (by simpa using he) (by simpa using hle)
    dsimp only at h
    rw [spaceHessian_neg, neg_neg, hd] at h
    linarith

/-- A function is a viscosity subsolution if and only if its negative is a supersolution of the dual
equation. -/
theorem isParabolicViscositySub_iff_neg :
    IsParabolicViscositySub G U u ↔
      IsParabolicViscositySuper (fun M z ↦ -G (-M) z) U fun z ↦ -u z := by
  simp only [isParabolicViscositySuper_iff_neg, neg_neg]

/-- `−u` is a supersolution for `f` if and only if `u` is a subsolution for `−f`. -/
theorem isParabolicPucciSuper_neg_iff :
    IsParabolicPucciSuper lam Lam f U u ↔
      IsParabolicPucciSub lam Lam (fun z ↦ -f z) U (fun z ↦ -u z) := by
  unfold IsParabolicPucciSuper IsParabolicPucciSub
  rw [isParabolicViscositySuper_iff_neg]
  simp only [pucciMinus_eq_neg_pucciPlus, neg_neg, neg_sub, sub_neg_eq_add, add_comm]

/-- `u` is a subsolution for `f` if and only if `−u` is a supersolution for `−f`. -/
theorem isParabolicPucciSub_neg_iff :
    IsParabolicPucciSub lam Lam f U u ↔
      IsParabolicPucciSuper lam Lam (fun z ↦ -f z) U (fun z ↦ -u z) := by
  rw [isParabolicPucciSuper_neg_iff]
  simp only [neg_neg]

/-- The **parabolic affine map** `(t, x) ↦ (t₀ + r² t, x₀ + r x)`. -/
def parabolicMap (z₀ : ℝ × 𝔼 d) (r : ℝ) (z : ℝ × 𝔼 d) : ℝ × 𝔼 d :=
  (z₀.1 + r ^ 2 * z.1, z₀.2 + r • z.2)

/-- The parabolic affine map is smooth. -/
theorem contDiff_parabolicMap (z₀ : ℝ × 𝔼 d) (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (parabolicMap z₀ r) := by
  unfold parabolicMap
  fun_prop

/-- The parabolic affine map with scale `1` is a translation. -/
theorem parabolicMap_one (z₀ : ℝ × 𝔼 d) : parabolicMap z₀ 1 = (· + z₀) := by
  ext z <;> simp [parabolicMap, add_comm]

/-- The inverse of a parabolic affine map: `(t, x)` is the image of `((t − t₀)/r², (x − x₀)/r)`. -/
theorem parabolicMap_div_smul (z₀ z : ℝ × 𝔼 d) {r : ℝ} (hr : r ≠ 0) :
    parabolicMap z₀ r ((z.1 - z₀.1) / r ^ 2, r⁻¹ • (z.2 - z₀.2)) = z := by
  ext1
  · simp only [parabolicMap]
    field_simp
    ring
  · simp [parabolicMap, smul_smul, hr]

/-- The preimage of a cylinder `(s, t] × B_ρ` under a parabolic affine map. -/
theorem preimage_parabolicMap_Ioc_prod_ball (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) (a b ρ : ℝ)
    (x : 𝔼 d) :
    parabolicMap z₀ r ⁻¹'
      (Ioc (z₀.1 + r ^ 2 * a) (z₀.1 + r ^ 2 * b) ×ˢ ball (z₀.2 + r • x) (r * ρ)) =
      Ioc a b ×ˢ ball x ρ := by
  have hr2 : 0 < r ^ 2 := by positivity
  ext z
  simp [parabolicMap, dist_smul₀, abs_of_pos hr, hr, hr2]

/-- The preimage of a closed cylinder `[s, t] × B̄_ρ` under a parabolic affine map. -/
theorem preimage_parabolicMap_Icc_prod_closedBall (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r) (a b ρ : ℝ)
    (x : 𝔼 d) :
    parabolicMap z₀ r ⁻¹'
      (Icc (z₀.1 + r ^ 2 * a) (z₀.1 + r ^ 2 * b) ×ˢ closedBall (z₀.2 + r • x) (r * ρ)) =
      Icc a b ×ˢ closedBall x ρ := by
  have hr2 : 0 < r ^ 2 := by positivity
  ext z
  simp [parabolicMap, dist_smul₀, abs_of_pos hr, hr, hr2]

/-- `D²[φ ∘ F] = r² (D²φ) ∘ F` in space for a parabolic affine map `F` with the scale `r`. -/
theorem spaceHessian_comp_parabolicMap (φ : ℝ × (𝔼 d) → ℝ) (z₀ : ℝ × 𝔼 d) (r : ℝ) (z : ℝ × 𝔼 d) :
    spaceHessian (fun y ↦ φ (parabolicMap z₀ r y)) z =
      r ^ 2 • spaceHessian φ (parabolicMap z₀ r z) := by
  have h := hessian_comp_smul_add (fun x ↦ φ (z₀.1 + r ^ 2 * z.1, x)) r z₀.2 z.2
  simp only [add_comm _ z₀.2] at h
  exact h

/-- `∂ₜ[φ ∘ F] = r² (∂ₜφ) ∘ F` for a parabolic affine map `F` with the scale `r`. -/
theorem timeDeriv_comp_parabolicMap (φ : ℝ × (𝔼 d) → ℝ) (z₀ : ℝ × 𝔼 d) (r : ℝ) (z : ℝ × 𝔼 d) :
    timeDeriv (fun y ↦ φ (parabolicMap z₀ r y)) z =
      r ^ 2 * timeDeriv φ (parabolicMap z₀ r z) := by
  refine (deriv_comp_mul_left (r ^ 2) (fun s ↦ φ (z₀.1 + s, z₀.2 + r • z.2)) z.1).trans ?_
  rw [deriv_comp_const_add (f := fun s ↦ φ (s, z₀.2 + r • z.2))]
  rfl

/-- **Parabolic affine changes of variables** in a viscosity supersolution, with a multiple and a
constant. -/
theorem IsParabolicViscositySuper.comp_affine_add (hu : IsParabolicViscositySuper G U u)
    (z₀ : ℝ × 𝔼 d) {c r : ℝ} (hc0 : 0 < c) (hr : 0 < r) (b : ℝ) :
    IsParabolicViscositySuper
      (fun M z ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (parabolicMap z₀ r z))
      (parabolicMap z₀ r ⁻¹' U) (fun z ↦ c * u (parabolicMap z₀ r z) + b) := by
  refine ⟨(continuousOn_const.mul (hu.1.comp (contDiff_parabolicMap z₀ r
    (n := 0)).continuous.continuousOn fun _ hz ↦ hz)).add continuousOn_const,
    fun z hz φ hφ he hle ↦ ?_⟩
  -- the inverse map
  obtain ⟨T, hT⟩ : ∃ T : ℝ × (𝔼 d) → ℝ × 𝔼 d,
    T = parabolicMap (-(r⁻¹ ^ 2 * z₀.1), -(r⁻¹ • z₀.2)) r⁻¹ := ⟨_, rfl⟩
  have hTs : ContDiff ℝ 2 T := hT ▸ contDiff_parabolicMap _ _
  obtain ⟨hTm, hmT⟩ : (∀ y, parabolicMap z₀ r (T y) = y) ∧ ∀ y, T (parabolicMap z₀ r y) = y := by
    constructor <;> refine fun y ↦ Prod.ext ?_ ?_ <;>
      simp [hT, parabolicMap, mul_add, smul_smul, hr.ne']
  have h1 := hu.2 _ hz (fun y ↦ c⁻¹ * φ (T y) + -(c⁻¹ * b))
    ((contDiffAt_const.mul (ContDiffAt.comp _ (by rwa [hmT]) hTs.contDiffAt)).add
      contDiffAt_const) (by
      rw [hmT, ← he, mul_add, inv_mul_cancel_left₀ hc0.ne', add_neg_cancel_right])
    (((hTs.continuous.tendsto' _ _ (hmT z)).eventually hle).mono fun y hy h ↦ by
      have h3 := hy (by
        rw [← hmT z]
        simp only [hT, parabolicMap] at h ⊢
        gcongr)
      simp only [hTm] at h3
      rw [← mul_neg, ← mul_add, inv_mul_le_iff₀ hc0]
      linarith)
  rw [spaceHessian_const_mul_add, timeDeriv_const_mul_add, hT, spaceHessian_comp_parabolicMap,
    timeDeriv_comp_parabolicMap, ← hT, hmT, smul_smul, ← mul_assoc, inv_pow, ← mul_inv,
    inv_mul_eq_div, le_div_iff₀' (by positivity)] at h1
  exact h1

/-- **Parabolic affine changes of variables** in a viscosity supersolution, with a multiple. -/
theorem IsParabolicViscositySuper.comp_affine (hu : IsParabolicViscositySuper G U u)
    (z₀ : ℝ × 𝔼 d) {c r : ℝ} (hc0 : 0 < c) (hr : 0 < r) :
    IsParabolicViscositySuper
      (fun M z ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (parabolicMap z₀ r z))
      (parabolicMap z₀ r ⁻¹' U) (fun z ↦ c * u (parabolicMap z₀ r z)) := by
  simpa using hu.comp_affine_add z₀ hc0 hr 0

/-- Multiplication by a positive number and addition of a constant. -/
theorem IsParabolicPucciSuper.affine (hu : IsParabolicPucciSuper lam Lam f U u) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    IsParabolicPucciSuper lam Lam (fun z ↦ a * f z) U (fun z ↦ a * u z + b) := by
  simpa [IsParabolicPucciSuper, parabolicMap_one, mul_sub, pucciMinus_smul (inv_nonneg.2 ha.le),
    mul_inv_cancel_left₀ ha.ne'] using
    IsParabolicViscositySuper.comp_affine_add hu 0 ha one_pos b

/-- Multiplication by a positive number and addition of a constant. -/
theorem IsParabolicPucciSub.affine (hu : IsParabolicPucciSub lam Lam f U u) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    IsParabolicPucciSub lam Lam (fun z ↦ a * f z) U (fun z ↦ a * u z + b) := by
  rw [isParabolicPucciSub_neg_iff] at hu ⊢
  convert hu.affine ha (-b) using 2 <;> ring

/-- **Parabolic affine changes of variables** for supersolutions of the Pucci inequality. -/
theorem IsParabolicPucciSuper.comp_affine (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r)
    (hu : IsParabolicPucciSuper lam Lam f U u) :
    IsParabolicPucciSuper lam Lam (fun z ↦ r ^ 2 * f (parabolicMap z₀ r z))
      (parabolicMap z₀ r ⁻¹' U) (fun z ↦ u (parabolicMap z₀ r z)) := by
  have h1 := IsParabolicViscositySuper.comp_affine hu z₀ one_pos hr
  have h2 : r ^ 2 ≠ 0 := by positivity
  rw [IsParabolicPucciSuper]
  simpa only [one_mul, mul_sub, pucciMinus_smul (inv_nonneg.2 (sq_nonneg r)),
    mul_inv_cancel_left₀ h2] using h1

/-- **Parabolic affine changes of variables** for subsolutions. -/
theorem IsParabolicPucciSub.comp_affine (z₀ : ℝ × 𝔼 d) {r : ℝ} (hr : 0 < r)
    (hu : IsParabolicPucciSub lam Lam f U u) :
    IsParabolicPucciSub lam Lam (fun z ↦ r ^ 2 * f (parabolicMap z₀ r z))
      (parabolicMap z₀ r ⁻¹' U) (fun z ↦ u (parabolicMap z₀ r z)) := by
  rw [isParabolicPucciSub_neg_iff] at hu ⊢
  convert hu.comp_affine z₀ hr using 2
  ring

/-- **The sum of a supersolution and a smooth function.** -/
theorem IsParabolicPucciSuper.add_contDiff (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hu : IsParabolicPucciSuper lam Lam f U u) (hφ : ∀ z ∈ U, ContDiffAt ℝ 2 φ z) :
    IsParabolicPucciSuper lam Lam
      (fun z ↦ f z + (pucciPlus lam Lam (spaceHessian φ z) - timeDeriv φ z)) U
      (fun z ↦ u z + φ z) := by
  refine ⟨hu.1.add fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt,
    fun z hz ψ hψ he hle ↦ ?_⟩
  have hφz := hφ z hz
  have h1 := hu.2 z hz (fun y ↦ ψ y + -φ y) (hψ.add hφz.neg) (by linarith)
    (hle.mono fun y hy h ↦ by linarith [hy h])
  dsimp only at h1 ⊢
  have ht : timeDeriv (fun y ↦ -φ y) z = -timeDeriv φ z := deriv.fun_neg
  rw [spaceHessian_add hψ hφz.neg, spaceHessian_neg, timeDeriv_add hψ hφz.neg, ht] at h1
  have h2 := pucciMinus_add_le hl hlL (M := spaceHessian ψ z + -spaceHessian φ z)
    (N := spaceHessian φ z)
  rw [neg_add_cancel_right] at h2
  linarith

end EllipticRegularity.Parabolic

import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Difference

/-!
# Fully nonlinear parabolic equations with operators depending on the point
 Viscosity solutions of `G(D²u, z) − ∂ₜu = 0`, where the operator may depend on the point `z = (t,
x)` of the space-time. The equation `F(D²u) − ∂ₜu = f` is the case `G(M, z) = F(M) − f(z)`.

## Main definitions

* `IsParabolicOperatorSolution G U u`: viscosity solutions of `G(D²u, z) − ∂ₜu = 0` in `U`.

## Main results

* `IsParabolicOperatorSolution.comp_affine`: parabolic changes of variables and multiples.
* `IsParabolicOperatorSolution.sub_parabPoly`: subtraction of a polynomial of parabolic degree two.
* `IsParabolicOperatorSolution.isParabolicPucciSub`,
  `IsParabolicOperatorSolution.isParabolicPucciSuper`: the Pucci inequalities.
* `isPastJet_of_contDiffAt`: the past jets given by test functions.
* `IsParabolicOperatorSolution.eq_of_abs_sub_parabPoly_le`: the equation holds for the polynomials
  of parabolic degree two which approximate the solution.

## References

* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: II*, Comm. Pure Appl.
  Math. 45 (1992), 141–178.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The space `ℝᵈ`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {lam Lam : ℝ} {G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ}
  {u φ : ℝ × (𝔼 d) → ℝ} {U V : Set (ℝ × 𝔼 d)} {z : ℝ × 𝔼 d}

/-- The function `u` is a **viscosity solution** of `G(D²u, z) − ∂ₜu = 0` in `U`. -/
structure IsParabolicOperatorSolution (G : Matrix (Fin d) (Fin d) ℝ → ℝ × (𝔼 d) → ℝ)
    (U : Set (ℝ × 𝔼 d)) (u : ℝ × (𝔼 d) → ℝ) : Prop where
  /-- The inequality `G(D²u, z) − ∂ₜu ≥ 0`. -/
  sub : IsParabolicViscositySub G U u
  /-- The inequality `G(D²u, z) − ∂ₜu ≤ 0`. -/
  super : IsParabolicViscositySuper G U u

/-- The equation `F(D²u) − ∂ₜu = f` as an equation with an operator depending on the point. -/
theorem isParabolicViscositySolution_iff_isParabolicOperatorSolution
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} {f : ℝ × (𝔼 d) → ℝ} :
    IsParabolicViscositySolution F f U u ↔
      IsParabolicOperatorSolution (fun M z ↦ F M - f z) U u :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Subtraction of a polynomial of parabolic degree two from a viscosity subsolution. -/
theorem IsParabolicViscositySub.sub_parabPoly (hu : IsParabolicViscositySub G U u) (z : ℝ × 𝔼 d)
    (c : ℝ) (l : (𝔼 d) →L[ℝ] ℝ) (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (a : ℝ) :
    IsParabolicViscositySub (fun M y ↦ G (M + symmMatrix B) y - a) U
      fun y ↦ u y - parabPoly z c l B a y := by
  refine ⟨hu.1.sub continuous_parabPoly.continuousOn, fun y hy φ hφ he hle ↦ ?_⟩
  have hP : ContDiffAt ℝ 2 (parabPoly z c l B a) y := contDiff_parabPoly.contDiffAt
  have h1 := hu.2 y hy (fun w ↦ φ w + parabPoly z c l B a w) (hφ.add hP) (by linarith)
    (hle.mono fun w hw ht ↦ by linarith [hw ht])
  rw [timeDeriv_add hφ hP, spaceHessian_add hφ hP, timeDeriv_parabPoly,
    spaceHessian_parabPoly] at h1
  dsimp only
  linarith

/-- A viscosity subsolution satisfies the Pucci inequality with the right-hand side `−G(0, z)`. -/
theorem IsParabolicViscositySub.isParabolicPucciSub_of_elliptic
    (hu : IsParabolicViscositySub G U u)
    (hG : ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ G M z) :
    IsParabolicPucciSub lam Lam (fun z ↦ -G 0 z) U u := by
  refine ⟨hu.1, fun z hz φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 z hz φ hφ he hle
  dsimp only
  rw [spaceHessian_eq_symmMatrix hφ] at h1 ⊢
  have h2 := (hG z hz).sub_le_pucciPlus
    (isSymm_symmMatrix (spaceFDeriv (spaceFDeriv φ) z)) isSymm_zero
  rw [sub_zero] at h2
  linarith

/-! ### Jets of test functions and of approximating polynomials -/

/-- **The past jet given by a test function**: if `u` is touched from above at `z`, at the earlier
times, by a function `φ` of class `C²`, then the derivatives of `φ` are a past jet of `u`. -/
theorem isPastJet_of_contDiffAt (hφ : ContDiffAt ℝ 2 φ z) (h0 : u z = φ z)
    (hle : ∀ᶠ y in 𝓝 z, y.1 ≤ z.1 → u y ≤ φ y) :
    IsPastJet u z (timeDeriv φ z) (spaceFDeriv φ z) (spaceFDeriv (spaceFDeriv φ) z) := by
  have hd := hφ.differentiableAt two_ne_zero
  have h1 : HasTaylorTwoAt φ (fderiv ℝ φ z) (fderiv ℝ (fderiv ℝ φ) z) z := isLittleO_taylor_two hφ
  rw [timeDeriv_eq_fderiv hd, spaceFDeriv_eq_fderiv hd]
  intro ε hε
  filter_upwards [isPastJet_of_hasTaylorTwoAt_prod (u := u) (c := 0) h1 (by rw [h0, sub_zero])
    (by simpa only [sub_zero] using hle) ε hε] with y hy hyz
  rw [spaceFDeriv_spaceFDeriv_apply hφ]
  exact hy hyz

/-- An approximation by a polynomial of parabolic degree two, with an error of higher order, gives
a past jet. -/
theorem isPastJet_of_le_parabPoly {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, y.1 ≤ z.1 →
      u y ≤ parabPoly z (u z) l B a y + ε * ((z.1 - y.1) + ‖y.2 - z.2‖ ^ 2)) :
    IsPastJet u z a l B := fun ε hε ↦ (h ε hε).mono fun y hy ht ↦ by
  have h1 := hy ht
  simp only [parabPoly, quadPoly] at h1
  linarith

namespace IsParabolicOperatorSolution

/-- A viscosity solution is a solution in every smaller set. -/
theorem mono (hu : IsParabolicOperatorSolution G U u) (h : V ⊆ U) :
    IsParabolicOperatorSolution G V u := ⟨hu.sub.mono h, hu.super.mono h⟩

/-- **A parabolic affine change of variables** in a viscosity solution, with a multiple. -/
theorem comp_affine (hu : IsParabolicOperatorSolution G U u) (z₀ : ℝ × 𝔼 d) {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) :
    IsParabolicOperatorSolution
      (fun M z ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (parabolicMap z₀ r z))
      (parabolicMap z₀ r ⁻¹' U) fun z ↦ c * u (parabolicMap z₀ r z) := by
  refine ⟨?_, hu.super.comp_affine z₀ hc hr⟩
  have h1 : IsParabolicViscositySuper (fun M z ↦ -G (-M) z) U fun z ↦ -u z :=
    isParabolicViscositySuper_iff_neg.2 (by simpa only [neg_neg] using hu.sub)
  have h2 := isParabolicViscositySuper_iff_neg.1 (h1.comp_affine z₀ hc hr)
  simpa only [mul_neg, smul_neg, neg_neg] using h2

/-- **Subtraction of a polynomial of parabolic degree two** from a viscosity solution. -/
theorem sub_parabPoly (hu : IsParabolicOperatorSolution G U u) (z : ℝ × 𝔼 d) (c : ℝ)
    (l : (𝔼 d) →L[ℝ] ℝ) (B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ) (a : ℝ) :
    IsParabolicOperatorSolution (fun M y ↦ G (M + symmMatrix B) y - a) U
      fun y ↦ u y - parabPoly z c l B a y := by
  refine ⟨hu.sub.sub_parabPoly z c l B a, isParabolicViscositySuper_iff_neg.2 ?_⟩
  have h1 := (isParabolicViscositySuper_iff_neg.1 hu.super).sub_parabPoly z (-c) (-l) (-B) (-a)
  have h2 : ∀ M : Matrix (Fin d) (Fin d) ℝ, -(M + symmMatrix (-B)) = -M + symmMatrix B :=
    fun M ↦ by rw [symmMatrix_neg, neg_add, neg_neg]
  have h3 : (fun y ↦ -(u y - parabPoly z c l B a y)) =
      fun y ↦ -u y - parabPoly z (-c) (-l) (-B) (-a) y := by
    ext y
    simp only [parabPoly, quadPoly, _root_.neg_apply]
    ring
  simp only [h2] at h1
  rw [h3]
  convert h1 using 3
  ring

/-- The upper Pucci inequality for a solution. -/
theorem isParabolicPucciSub (hu : IsParabolicOperatorSolution G U u)
    (hG : ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ G M z) :
    IsParabolicPucciSub lam Lam (fun z ↦ -G 0 z) U u :=
  hu.sub.isParabolicPucciSub_of_elliptic hG

/-- The lower Pucci inequality for a solution. -/
theorem isParabolicPucciSuper (hu : IsParabolicOperatorSolution G U u)
    (hG : ∀ z ∈ U, IsUniformlyElliptic lam Lam fun M ↦ G M z) :
    IsParabolicPucciSuper lam Lam (fun z ↦ -G 0 z) U u := by
  rw [isParabolicPucciSuper_neg_iff]
  simpa only [neg_zero] using
    (isParabolicViscositySuper_iff_neg.1 hu.super).isParabolicPucciSub_of_elliptic
      fun z hz ↦ (hG z hz).neg_comp_neg

/-- **The equation for the approximating polynomials**: if a solution is approximated near `z`, at
the earlier times, by a polynomial of parabolic degree two with an error of higher order, then the
derivatives of the polynomial satisfy the equation at `z`. -/
theorem eq_of_abs_sub_parabPoly_le (hu : IsParabolicOperatorSolution G U u)
    (hG : IsUniformlyElliptic lam Lam fun M ↦ G M z) (hlL : lam ≤ Lam) (hz : z ∈ U)
    {l : (𝔼 d) →L[ℝ] ℝ} {B : (𝔼 d) →L[ℝ] (𝔼 d) →L[ℝ] ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, y.1 ≤ z.1 →
      |u y - parabPoly z (u z) l B a y| ≤ ε * ((z.1 - y.1) + ‖y.2 - z.2‖ ^ 2)) :
    G (symmMatrix B) z = a := by
  refine le_antisymm ?_ (hu.sub.le_of_isPastJet hG hlL hz (isPastJet_of_le_parabPoly fun ε hε ↦
    (h ε hε).mono fun y hy ht ↦ by linarith [(abs_le.1 (hy ht)).2]))
  have h1 : IsPastJet (fun y ↦ -u y) z (-a) (-l) (-B) :=
    isPastJet_of_le_parabPoly fun ε hε ↦ (h ε hε).mono fun y hy ht ↦ by
      have h2 := (abs_le.1 (hy ht)).1
      simp only [parabPoly, quadPoly, _root_.neg_apply] at h2 ⊢
      linarith
  have h2 := (isParabolicViscositySuper_iff_neg.1 hu.super).le_of_isPastJet hG.neg_comp_neg hlL hz
    h1
  rw [symmMatrix_neg, neg_neg] at h2
  linarith

end IsParabolicOperatorSolution

end EllipticRegularity.Parabolic

import PDEResLib.EllipticRegularity.Parabolic.FullyNonlinear.Difference

/-!
# Fully nonlinear parabolic equations with operators depending on the point
 Viscosity solutions of `G(D²u, z) − ∂ₜu = 0`, where the operator may depend on the point `z = (t,
x)` of the space-time. The equation `F(D²u) − ∂ₜu = f` is the case `G(M, z) = F(M) − f(z)`.

## Main definitions

* `IsParabolicOperatorSolution G U u`: viscosity solutions of `G(D²u, z) − ∂ₜu = 0` in `U`.

## Main results

* `isParabolicViscositySuper_iff_neg`: supersolutions and subsolutions of the dual equation.
* `IsParabolicOperatorSolution.comp_affine`: parabolic changes of variables and multiples.
* `IsParabolicOperatorSolution.sub_parabPoly`: subtraction of a polynomial of parabolic degree two.
* `IsParabolicOperatorSolution.isParabolicPucciSub`,
  `IsParabolicOperatorSolution.isParabolicPucciSuper`: the Pucci inequalities.
* `isPastJet_of_contDiffAt`: the past jets given by test functions.
* `IsParabolicOperatorSolution.eq_of_abs_sub_parabPoly_le`: the equation holds for the polynomials
  of parabolic degree two which approximate the solution.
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
  intro ε hε
  set A := fderiv ℝ (fderiv ℝ φ) z with hA
  have hη : 0 < min 1 (ε / (2 * (‖A‖ + 1))) := by positivity
  filter_upwards [hle, Asymptotics.isLittleO_iff.1 (isLittleO_taylor_two hφ) (half_pos hε),
    ball_mem_nhds z hη] with y h1 h2 h3 ht
  rw [mem_ball, dist_eq_norm, lt_min_iff] at h3
  obtain ⟨h3, h4⟩ := h3
  have hdiff := hφ.differentiableAt two_ne_zero
  rw [timeDeriv_eq_fderiv hdiff, spaceFDeriv_eq_fderiv hdiff, spaceFDeriv_spaceFDeriv_apply hφ, h0,
    ← hA]
  rw [← hA] at h2
  set t := y.1 - z.1 with htd
  set x := y.2 - z.2 with hx
  have ht0 : t ≤ 0 := by linarith
  have hyz : y - z = t • ((1, 0) : ℝ × 𝔼 d) + (0, x) := by
    ext1 <;> simp [htd, hx]
  have hn1 : |t| ≤ ‖y - z‖ := norm_fst_le (y - z)
  have hn2 : ‖x‖ ≤ ‖y - z‖ := norm_snd_le (y - z)
  have h5 : fderiv ℝ φ z (y - z) = t * fderiv ℝ φ z (1, 0) + fderiv ℝ φ z (0, x) := by
    rw [hyz, map_add, map_smul, smul_eq_mul]
  have h6 : A (y - z) (y - z) = A (0, x) (0, x) + t * (A (1, 0) (y - z) + A (0, x) (1, 0)) := by
    have h7 : A (y - z) (y - z) = t * A (1, 0) (y - z) + A (0, x) (y - z) := by
      conv_lhs => rw [show A (y - z) = t • A (1, 0) + A (0, x) by rw [← map_smul, ← map_add, ← hyz]]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h8 : A (0, x) (y - z) = t * A (0, x) (1, 0) + A (0, x) (0, x) := by
      conv_lhs => rw [hyz, map_add, map_smul, smul_eq_mul]
    rw [h7, h8]
    ring
  have hunit : ‖((1, 0) : ℝ × 𝔼 d)‖ = 1 := by simp [Prod.norm_def]
  have hx0 : ‖((0, x) : ℝ × 𝔼 d)‖ = ‖x‖ := by simp [Prod.norm_def]
  have h7 : |A (1, 0) (y - z) + A (0, x) (1, 0)| ≤ 2 * ‖A‖ * ‖y - z‖ := by
    have h8 := A.le_opNorm₂ (1, 0) (y - z)
    have h9 := A.le_opNorm₂ (0, x) (1, 0)
    rw [Real.norm_eq_abs, hunit] at h8 h9
    rw [hx0] at h9
    have h10 : ‖A‖ * ‖x‖ ≤ ‖A‖ * ‖y - z‖ := mul_le_mul_of_nonneg_left hn2 A.opNorm_nonneg
    refine (abs_add_le _ _).trans ?_
    linarith
  have h8 : 2 * ‖A‖ * ‖y - z‖ ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at h4
    linarith [norm_nonneg (y - z)]
  have h9 : t * (A (1, 0) (y - z) + A (0, x) (1, 0)) ≤ ε * (z.1 - y.1) := by
    have h10 : -(A (1, 0) (y - z) + A (0, x) (1, 0)) ≤ ε :=
      (neg_le_abs _).trans (h7.trans h8)
    have h11 := mul_le_mul_of_nonneg_left h10 (neg_nonneg.2 ht0)
    linarith
  have h10 : ‖y - z‖ ^ 2 ≤ (z.1 - y.1) + ‖x‖ ^ 2 := by
    rcases le_total ‖(y - z).1‖ ‖(y - z).2‖ with h | h
    · have h11 : ‖y - z‖ = ‖x‖ := max_eq_right h
      rw [h11]
      linarith
    · have h11 : ‖y - z‖ = |t| := max_eq_left h
      have h12 : |t| ^ 2 ≤ |t| := by
        rw [h11] at h3
        nlinarith [abs_nonneg t]
      rw [h11]
      rw [abs_of_nonpos ht0] at h12 ⊢
      nlinarith [sq_nonneg ‖x‖]
  have h11 := (le_abs_self _).trans h2
  rw [norm_pow, norm_norm] at h11
  have h12 := h1 ht
  have h13 : fderiv ℝ φ z ((0, x) : ℝ × 𝔼 d) =
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ (𝔼 d))) x := rfl
  rw [← h13]
  have h14 := mul_le_mul_of_nonneg_left h10 (half_pos hε).le
  have h15 : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
  linarith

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

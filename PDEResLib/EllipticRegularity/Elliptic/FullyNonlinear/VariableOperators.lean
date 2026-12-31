import PDEResLib.EllipticRegularity.Elliptic.FullyNonlinear.Concave
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic
import PDEResLib.EllipticRegularity.Elliptic.Viscosity.MeasureEstimate

/-!
# Fully nonlinear equations with operators depending on the point

Viscosity solutions of `G(D²u, x) = 0`. The operator `G` may depend on the point `x`; the equation
`F(D²u) = f` is the case `G(M, x) = F(M) − f(x)`. The class of these equations is invariant under
affine changes of variables, multiples and the subtraction of quadratic polynomials.

## Main definitions

* `IsOperatorSolution G Ω u`: viscosity solutions of `G(D²u, x) = 0` in `Ω`.
* `IsConcaveOperator lam Lam G Ω`: uniformly elliptic concave operators, continuous in `x`.

## Main results

* `isViscositySuper_iff_neg`: supersolutions and subsolutions of the dual equation.
* `IsOperatorSolution.comp_affine`: affine changes of variables and multiples.
* `IsOperatorSolution.sub_quadPoly`: subtraction of a quadratic polynomial.
* `IsOperatorSolution.eq_zero_of_contDiffAt`: the equation where the solution is of class `C²`.
* `IsConcaveOperator.comp`: the class of operators is invariant under these changes.
* `IsOperatorSolution.isPucciSub`, `IsOperatorSolution.isPucciSuper`: the Pucci inequalities.
-/

open Matrix Metric Filter Topology PDEResLib Set
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}
  {G : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The function `u` is a **viscosity solution** of `G(D²u, x) = 0` in `Ω`. -/
structure IsOperatorSolution (G : Matrix (Fin d) (Fin d) ℝ → E → ℝ) (Ω : Set E) (u : E → ℝ) :
    Prop where
  /-- The inequality `G(D²u, x) ≥ 0`. -/
  sub : IsViscositySub G Ω u
  /-- The inequality `G(D²u, x) ≤ 0`. -/
  super : IsViscositySuper G Ω u

/-- A function is a viscosity supersolution if and only if its negative is a subsolution of the dual
equation. -/
theorem isViscositySuper_iff_neg :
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

/-- **An affine change of variables** in a viscosity subsolution, with a multiple. -/
theorem IsViscositySub.comp_affine (hu : IsViscositySub G Ω u) (z : E) {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) :
    IsViscositySub (fun M x ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) := by
  have hmaps : MapsTo (fun x ↦ z + r • x) ((fun x ↦ z + r • x) ⁻¹' Ω) Ω := fun _ hx ↦ hx
  refine ⟨continuousOn_const.mul (hu.1.comp (by fun_prop) hmaps), fun x₀ hx₀ φ hφ he hle ↦ ?_⟩
  have hA : ∀ y, z + r • (r⁻¹ • y + -(r⁻¹ • z)) = y := fun y ↦ by
    simp [smul_add, smul_smul, hr.ne']
  have hA0 : r⁻¹ • (z + r • x₀) + -(r⁻¹ • z) = x₀ := by
    simp [smul_add, smul_smul, hr.ne']
  have hAc : Continuous fun y ↦ r⁻¹ • y + -(r⁻¹ • z) := by fun_prop
  have hφ' : ContDiffAt ℝ 2 φ (r⁻¹ • (z + r • x₀) + -(r⁻¹ • z)) := by rwa [hA0]
  have hψ : ContDiffAt ℝ 2 (fun y ↦ c⁻¹ * φ (r⁻¹ • y + -(r⁻¹ • z)) + 0) (z + r • x₀) :=
    (contDiffAt_const.mul (ContDiffAt.comp (f := fun y ↦ r⁻¹ • y + -(r⁻¹ • z)) _ hφ'
      (by fun_prop))).add contDiffAt_const
  have hlim : Tendsto (fun y ↦ r⁻¹ • y + -(r⁻¹ • z)) (𝓝 (z + r • x₀)) (𝓝 x₀) :=
    hAc.tendsto' _ _ hA0
  have h := hu.2 _ (hmaps hx₀) _ hψ
    (by simp only [hA0, add_zero] at he ⊢; rw [← he, inv_mul_cancel_left₀ hc.ne'])
    ((hlim.eventually hle).mono fun y hy ↦ by
      simp only [hA, add_zero] at hy ⊢
      rwa [le_inv_mul_iff₀ hc])
  rw [hessian_const_mul_add (fun y ↦ φ (r⁻¹ • y + -(r⁻¹ • z))), hessian_comp_smul_add, hA0,
    smul_smul, inv_pow, ← mul_inv] at h
  exact mul_nonneg (by positivity) h

/-- The Hessian of a quadratic polynomial. -/
theorem hessian_quadPoly (z : E) (c : ℝ) (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    hessian (quadPoly z c l B) x = symmMatrix B := by
  rw [← hessian_quadratic_half c l B z x]
  rfl

/-- Subtraction of a quadratic polynomial from a viscosity subsolution. -/
theorem IsViscositySub.sub_quadPoly (hu : IsViscositySub G Ω u) (z : E) (c : ℝ) (l : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsViscositySub (fun M x ↦ G (M + symmMatrix B) x) Ω fun x ↦ u x - quadPoly z c l B x := by
  refine ⟨hu.1.sub continuous_quadPoly.continuousOn, fun x hx φ hφ he hle ↦ ?_⟩
  have hP : ContDiffAt ℝ 2 (quadPoly z c l B) x := contDiff_quadPoly.contDiffAt
  have h1 := hu.2 x hx (fun y ↦ φ y + quadPoly z c l B y) (hφ.add hP) (by linarith)
    (hle.mono fun y hy ↦ by linarith)
  have h2 : hessian φ x = hessian (fun y ↦ φ y + quadPoly z c l B y) x -
      hessian (quadPoly z c l B) x := by
    rw [← hessian_sub (hφ.add hP) hP]
    simp
  rw [hessian_quadPoly] at h2
  dsimp only
  rwa [h2, sub_add_cancel]

/-- A viscosity subsolution satisfies the Pucci inequality with the right-hand side `−G(0, x)`. -/
theorem IsViscositySub.isPucciSub_of_elliptic (hu : IsViscositySub G Ω u)
    (hG : ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ G M x) :
    IsPucciSub lam Lam (fun x ↦ -G 0 x) Ω u := by
  refine ⟨hu.1, fun x hx φ hφ he hle ↦ ?_⟩
  have h1 := hu.2 x hx φ hφ he hle
  dsimp only
  rw [hessian_eq_symmMatrix hφ] at h1 ⊢
  have h2 := (hG x hx).sub_le_pucciPlus (isSymm_symmMatrix (fderiv ℝ (fderiv ℝ φ) x)) isSymm_zero
  rw [sub_zero] at h2
  linarith

namespace IsOperatorSolution

/-- A viscosity solution is a solution in every smaller set. -/
theorem mono (hu : IsOperatorSolution G Ω u) (h : Ω' ⊆ Ω) : IsOperatorSolution G Ω' u :=
  ⟨⟨hu.sub.1.mono h, fun x hx ↦ hu.sub.2 x (h hx)⟩,
    ⟨hu.super.1.mono h, fun x hx ↦ hu.super.2 x (h hx)⟩⟩

/-- **An affine change of variables** in a viscosity solution, with a multiple. -/
theorem comp_affine (hu : IsOperatorSolution G Ω u) (z : E) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    IsOperatorSolution (fun M x ↦ c * r ^ 2 * G ((c * r ^ 2)⁻¹ • M) (z + r • x))
      ((fun x ↦ z + r • x) ⁻¹' Ω) fun x ↦ c * u (z + r • x) := by
  refine ⟨hu.sub.comp_affine z hc hr, isViscositySuper_iff_neg.2 ?_⟩
  simpa only [mul_neg, smul_neg] using (isViscositySuper_iff_neg.1 hu.super).comp_affine z hc hr

/-- **Subtraction of a quadratic polynomial** from a viscosity solution gives a solution for the
shifted operator. -/
theorem sub_quadPoly (hu : IsOperatorSolution G Ω u) (z : E) (c : ℝ) (l : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsOperatorSolution (fun M x ↦ G (M + symmMatrix B) x) Ω fun x ↦ u x - quadPoly z c l B x := by
  refine ⟨hu.sub.sub_quadPoly z c l B, isViscositySuper_iff_neg.2 ?_⟩
  have h1 := (isViscositySuper_iff_neg.1 hu.super).sub_quadPoly z (-c) (-l) (-B)
  have h2 : ∀ M : Matrix (Fin d) (Fin d) ℝ, -(M + symmMatrix (-B)) = -M + symmMatrix B :=
    fun M ↦ by rw [symmMatrix_neg, neg_add, neg_neg]
  have h3 : (fun x ↦ -(u x - quadPoly z c l B x)) =
      fun x ↦ -u x - quadPoly z (-c) (-l) (-B) x := by
    ext x
    simp only [quadPoly, _root_.neg_apply]
    ring
  simp only [h2] at h1
  rwa [h3]

/-- The upper Pucci inequality for a solution. -/
theorem isPucciSub (hu : IsOperatorSolution G Ω u)
    (hG : ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ G M x) :
    IsPucciSub lam Lam (fun x ↦ -G 0 x) Ω u :=
  hu.sub.isPucciSub_of_elliptic hG

/-- The lower Pucci inequality for a solution. -/
theorem isPucciSuper (hu : IsOperatorSolution G Ω u)
    (hG : ∀ x ∈ Ω, IsUniformlyElliptic lam Lam fun M ↦ G M x) :
    IsPucciSuper lam Lam (fun x ↦ -G 0 x) Ω u := by
  rw [isPucciSuper_neg_iff]
  simpa only [neg_zero] using (isViscositySuper_iff_neg.1 hu.super).isPucciSub_of_elliptic
    fun x hx ↦ (hG x hx).neg_comp_neg

/-- A viscosity solution satisfies the equation in the classical sense at every point where it is
of class `C²`. -/
theorem eq_zero_of_contDiffAt (hu : IsOperatorSolution G Ω u) {x : E} (hx : x ∈ Ω)
    (h : ContDiffAt ℝ 2 u x) : G (hessian u x) x = 0 :=
  le_antisymm (hu.super.2 x hx u h rfl (Eventually.of_forall fun _ ↦ le_rfl))
    (hu.sub.2 x hx u h rfl (Eventually.of_forall fun _ ↦ le_rfl))

end IsOperatorSolution

/-! ### Concave operators -/

/-- The shifted operator `M ↦ F(M + N)` is uniformly elliptic. -/
theorem IsUniformlyElliptic.comp_add_right (hF : IsUniformlyElliptic lam Lam F)
    {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsSymm) :
    IsUniformlyElliptic lam Lam fun M ↦ F (M + N) := fun M M' hM hM' ↦ by
  have h1 := hF (M + N) M' (hM.add hN) hM'
  rwa [add_right_comm] at h1

/-- The operator `M ↦ c F(c⁻¹ M)` is concave if `F` is. -/
theorem concaveOn_mul_comp_smul
    (h : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} fun M ↦ c * F (c⁻¹ • M) := by
  refine ⟨h.1, fun M hM N hN a b ha hb hab ↦ ?_⟩
  have h1 := h.2 (x := c⁻¹ • M) (hM.smul _) (y := c⁻¹ • N) (hN.smul _) ha hb hab
  rw [smul_comm a, smul_comm b, ← smul_add] at h1
  simp only [smul_eq_mul] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  linarith

/-- The shifted operator `M ↦ F(M + N)` is concave if `F` is. -/
theorem concaveOn_comp_add_right
    (h : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} F) {N : Matrix (Fin d) (Fin d) ℝ}
    (hN : N.IsSymm) : ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} fun M ↦ F (M + N) := by
  refine ⟨h.1, fun M hM M' hM' a b ha hb hab ↦ ?_⟩
  have h1 := h.2 (Matrix.IsSymm.add hM hN) (Matrix.IsSymm.add hM' hN) ha hb hab
  have h2 : a • (M + N) + b • (M' + N) = a • M + b • M' + N := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rwa [h2] at h1

/-- The operators `G(·, x)`, `x ∈ S`, are **uniformly elliptic and concave**, and they depend
continuously on the point `x` of a topological space. -/
structure IsConcaveOperator {X : Type*} [TopologicalSpace X] (lam Lam : ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ → X → ℝ) (S : Set X) : Prop where
  /-- The operators are uniformly elliptic with the same constants. -/
  elliptic : ∀ x ∈ S, IsUniformlyElliptic lam Lam fun M ↦ G M x
  /-- The operators are concave on the symmetric matrices. -/
  concave : ∀ x ∈ S, ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsSymm} fun M ↦ G M x
  /-- The operators depend continuously on the point. -/
  continuousOn : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → ContinuousOn (G M) S

section Transformations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {H : Matrix (Fin d) (Fin d) ℝ → X → ℝ} {S : Set X} {T : Set Y}

/-- **A shift, a multiple and a change of variables** in a family of concave operators. -/
theorem IsConcaveOperator.comp (hH : IsConcaveOperator lam Lam H S)
    {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsSymm) {c : ℝ} (hc : 0 < c) {g : Y → X}
    (hg : ContinuousOn g T) (h : MapsTo g T S) :
    IsConcaveOperator lam Lam (fun M y ↦ c * H (c⁻¹ • M + N) (g y)) T where
  elliptic := fun y hy ↦ IsUniformlyElliptic.mul_comp_smul (F := fun M ↦ H (M + N) (g y))
    ((hH.elliptic _ (h hy)).comp_add_right hN) hc
  concave := fun y hy ↦ concaveOn_mul_comp_smul (F := fun M ↦ H (M + N) (g y))
    (concaveOn_comp_add_right (F := fun M ↦ H M (g y)) (hH.concave _ (h hy)) hN) hc
  continuousOn := fun _ hM ↦ continuousOn_const.mul
    ((hH.continuousOn _ ((hM.smul _).add hN)).comp hg h)

/-- Subtraction of a constant from a family of concave operators. -/
theorem IsConcaveOperator.sub_const (hH : IsConcaveOperator lam Lam H S) (a : ℝ) :
    IsConcaveOperator lam Lam (fun M x ↦ H M x - a) S where
  elliptic := fun x hx P Q hP hQ ↦ by
    have h1 := hH.elliptic x hx P Q hP hQ
    dsimp only at h1 ⊢
    linarith
  concave := fun x hx ↦ (hH.concave x hx).add_const (-a)
  continuousOn := fun M hM ↦ (hH.continuousOn M hM).sub continuousOn_const

end Transformations

end EllipticRegularity

import PDEResLib.EllipticRegularity.Elliptic.Viscosity.Solutions
import PDEResLib.Toolkit.Calculus.Convex.Alexandrov

/-!
# Fully nonlinear elliptic operators

A function `F` on symmetric matrices is uniformly elliptic with the constants `λ ≤ Λ` if
`F (M + N) ≤ F M + 𝓜⁺ N` for all symmetric `M`, `N`, where `𝓜⁺` is the Pucci maximal operator. This
file contains the elementary properties of such operators, and the fact that a viscosity solution
satisfies the equation at every point where it has a second-order Taylor expansion.

## Main definitions

* `IsUniformlyElliptic lam Lam F`: uniform ellipticity.
* `symmMatrix Q`: the matrix of the symmetric part of a bilinear form `Q`.

## Main results

* `IsUniformlyElliptic.pucciMinus_le_sub`, `IsUniformlyElliptic.sub_le_pucciPlus`:
  `𝓜⁻ (M - N) ≤ F M - F N ≤ 𝓜⁺ (M - N)`.
* `IsViscositySub.le_of_hasTaylorTwoAt`: the equation holds where there is a second-order expansion.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 2.
-/

open Matrix Metric Filter Topology PDEResLib
open scoped RealInnerProductSpace

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ} {F : Matrix (Fin d) (Fin d) ℝ → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Uniform ellipticity**: `F (M + N) ≤ F M + 𝓜⁺ N` for all symmetric matrices `M` and `N`. -/
def IsUniformlyElliptic (lam Lam : ℝ) (F : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ∀ M N : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → N.IsSymm → F (M + N) ≤ F M + pucciPlus lam Lam N

namespace IsUniformlyElliptic

variable (hF : IsUniformlyElliptic lam Lam F) {M N : Matrix (Fin d) (Fin d) ℝ}

include hF

/-- The upper bound `F M - F N ≤ 𝓜⁺ (M - N)`. -/
theorem sub_le_pucciPlus (hM : M.IsSymm) (hN : N.IsSymm) :
    F M - F N ≤ pucciPlus lam Lam (M - N) := by
  have h := hF N (M - N) hN (hM.sub hN)
  rw [add_sub_cancel] at h
  linarith

/-- The lower bound `𝓜⁻ (M - N) ≤ F M - F N`. -/
theorem pucciMinus_le_sub (hM : M.IsSymm) (hN : N.IsSymm) :
    pucciMinus lam Lam (M - N) ≤ F M - F N := by
  have h := hF.sub_le_pucciPlus hN hM
  rw [pucciMinus_eq_neg_pucciPlus, neg_sub]
  linarith

/-- The operator `M ↦ -F (-M)` is uniformly elliptic with the same constants. -/
theorem neg_comp_neg : IsUniformlyElliptic lam Lam fun M ↦ -F (-M) := by
  intro M N hM hN
  have h := hF (-(M + N)) N (hM.add hN).neg hN
  rw [neg_add, neg_add_cancel_right] at h
  dsimp only
  rw [neg_add]
  linarith

/-- Adding a multiple `t ≥ 0` of the identity increases `F` by at most `Λ d t`. -/
theorem add_smul_one_le (hlL : lam ≤ Lam) (hM : M.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    F (M + t • 1) ≤ F M + Lam * d * t := by
  refine (hF M (t • 1) hM (isSymm_one.smul t)).trans ?_
  have h := (pucciPlus_le_of_posSemidef hlL
    ((PosSemidef.one (n := Fin d) (R := ℝ)).smul ht)).1
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
  linarith

end IsUniformlyElliptic

/-- The Pucci maximal operator is uniformly elliptic. -/
theorem isUniformlyElliptic_pucciPlus (hl : 0 ≤ lam) (hlL : lam ≤ Lam) :
    IsUniformlyElliptic lam Lam (pucciPlus (d := d) lam Lam) :=
  fun _ _ _ _ ↦ pucciPlus_add_le hl hlL

/-- The matrix `(Q eᵢ eⱼ + Q eⱼ eᵢ) / 2` of the symmetric part of a bilinear form `Q`. -/
def symmMatrix (Q : E →L[ℝ] E →L[ℝ] ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    Q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) / 2

/-- The matrix of the symmetric part is symmetric. -/
theorem isSymm_symmMatrix (Q : E →L[ℝ] E →L[ℝ] ℝ) : (symmMatrix Q).IsSymm := by
  ext i j
  simp only [symmMatrix, transpose_apply, of_apply]
  ring

/-- The matrix of the symmetric part of a sum. -/
theorem symmMatrix_add (Q Q' : E →L[ℝ] E →L[ℝ] ℝ) :
    symmMatrix (Q + Q') = symmMatrix Q + symmMatrix Q' := by
  ext i j
  simp only [symmMatrix, of_apply, Matrix.add_apply, _root_.add_apply]
  ring

/-- The matrix of the symmetric part of a negative. -/
theorem symmMatrix_neg (Q : E →L[ℝ] E →L[ℝ] ℝ) : symmMatrix (-Q) = -symmMatrix Q := by
  ext i j
  simp only [symmMatrix, of_apply, Matrix.neg_apply, _root_.neg_apply]
  ring

/-- The matrix of a difference of quadratic forms. -/
theorem symmMatrix_sub (Q Q' : E →L[ℝ] E →L[ℝ] ℝ) :
    symmMatrix (Q - Q') = symmMatrix Q - symmMatrix Q' := by
  have h : Q - Q' = Q + -Q' := by
    ext a b
    simp only [_root_.sub_apply, _root_.add_apply, _root_.neg_apply]
    ring
  rw [h, symmMatrix_add, symmMatrix_neg, ← sub_eq_add_neg]

/-- The matrix of a multiple of a quadratic form. -/
theorem symmMatrix_smul (a : ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) :
    symmMatrix (a • Q) = a • symmMatrix Q := by
  ext i j
  simp only [symmMatrix, Matrix.of_apply, Matrix.smul_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The matrix of the zero form. -/
theorem symmMatrix_zero : symmMatrix (0 : E →L[ℝ] E →L[ℝ] ℝ) = 0 := by
  ext i j
  simp [symmMatrix]

/-- The matrix of the scalar product is the identity. -/
theorem symmMatrix_innerSL {J : E →L[ℝ] E →L[ℝ] ℝ} (hJ : ∀ a b, J a b = ⟪a, b⟫) :
    symmMatrix J = 1 := by
  ext i j
  simp only [symmMatrix, of_apply, hJ, EuclideanSpace.inner_single_left,
    PiLp.single_apply, Matrix.one_apply, conj_trivial, one_mul]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

/-- Adding a multiple of the scalar product adds a multiple of the identity. -/
theorem symmMatrix_add_smul {J : E →L[ℝ] E →L[ℝ] ℝ} (hJ : ∀ a b, J a b = ⟪a, b⟫)
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ) : symmMatrix (Q + t • J) = symmMatrix Q + t • 1 := by
  rw [symmMatrix_add, ← symmMatrix_innerSL hJ]
  congr 1
  ext i j
  simp only [symmMatrix, of_apply, Matrix.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The quadratic form of the matrix of the symmetric part. -/
theorem dotProduct_symmMatrix_mulVec (Q : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ symmMatrix Q *ᵥ v = Q (WithLp.toLp 2 v) (WithLp.toLp 2 v) := by
  have hv : WithLp.toLp 2 v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : Q (WithLp.toLp 2 v) (WithLp.toLp 2 v) = ∑ i, ∑ j,
      v i * v j * Q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [hv]
    simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : Q (WithLp.toLp 2 v) (WithLp.toLp 2 v) = ∑ i, ∑ j,
      v i * v j * Q (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h3 : v ⬝ᵥ symmMatrix Q *ᵥ v = (Q (WithLp.toLp 2 v) (WithLp.toLp 2 v) +
      Q (WithLp.toLp 2 v) (WithLp.toLp 2 v)) / 2 := by
    conv_rhs => rw [h1]
    conv_rhs => enter [1, 2]; rw [← h1, h2]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    simp only [dotProduct, mulVec, symmMatrix, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h3]
  ring

/-- The symmetric part of a nonnegative bilinear form is positive semidefinite. -/
theorem posSemidef_symmMatrix {Q : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ v, 0 ≤ Q v v) :
    (symmMatrix Q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_symmMatrix Q) fun v ↦ ?_
  rw [star_trivial, dotProduct_symmMatrix_mulVec]
  exact h _

/-- The Hessian of a function which is `C²` at `x` is the matrix of its second derivative. -/
theorem hessian_eq_symmMatrix {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    hessian φ x = symmMatrix (fderiv ℝ (fderiv ℝ φ) x) := by
  have hB : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext i j
  rw [hessian_apply_of_differentiableAt hB, symmMatrix, of_apply,
    (hφ.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  ring

/-- The Hessian of the quadratic polynomial `c + L (y - x) + ½ Q (y - x) (y - x)`. -/
theorem hessian_quadratic_half (c : ℝ) (L : E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    hessian (fun z ↦ c + L (z - x) + 1 / 2 * Q (z - x) (z - x)) y = symmMatrix Q := by
  ext i j
  have h := hessian_quadratic c L ((1 / 2 : ℝ) • Q) x y i j
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [h, symmMatrix, of_apply]
  ring

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {f u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `F(D²u) ≤ f` in the viscosity sense means that `-u` satisfies `F̃(D²(-u)) ≥ -f` with
`F̃ M = -F (-M)`. -/
theorem IsViscositySuper.neg (hu : IsViscositySuper (fun M x ↦ F M - f x) Ω u) :
    IsViscositySub (fun M x ↦ -F (-M) - -f x) Ω fun x ↦ -u x := by
  refine ⟨hu.1.neg, fun x hx φ hφ he hle ↦ ?_⟩
  have h := hu.2 x hx (fun y ↦ -φ y) hφ.neg (by simp [← he])
    (hle.mono fun y hy ↦ by linarith)
  dsimp only at h ⊢
  rw [hessian_neg] at h
  linarith

/-- A viscosity subsolution satisfies the inequality `f x ≤ F` at every quadratic polynomial which
touches it from above at `x` up to an arbitrarily small multiple of `‖· - x‖²`. -/
theorem IsViscositySub.le_of_eventually_le (hF : IsUniformlyElliptic lam Lam F) (hlL : lam ≤ Lam)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) {x : E} (hx : x ∈ Ω) {L : E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ t : ℝ, 0 < t → ∀ᶠ z in 𝓝 x,
      u z ≤ u x + L (z - x) + 1 / 2 * Q (z - x) (z - x) + t * ‖z - x‖ ^ 2) :
    f x ≤ F (symmMatrix Q) := by
  obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b, J a b = ⟪a, b⟫ := ⟨innerSL ℝ, fun _ _ ↦ rfl⟩
  have key : ∀ t : ℝ, 0 < t → f x ≤ F (symmMatrix Q) + Lam * d * t := by
    intro t ht
    have h1 := hu.2 x hx (fun z ↦ u x + L (z - x) + 1 / 2 * (Q + t • J) (z - x) (z - x))
      (by fun_prop) (by simp) (by
        filter_upwards [h (t / 2) (half_pos ht)] with z hz
        simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJ,
          real_inner_self_eq_norm_sq]
        linarith)
    dsimp only at h1
    rw [hessian_quadratic_half, symmMatrix_add_smul hJ] at h1
    linarith [hF.add_smul_one_le hlL (isSymm_symmMatrix Q) ht.le]
  have hlim : Tendsto (fun t : ℝ ↦ F (symmMatrix Q) + Lam * d * t) (𝓝[>] 0)
      (𝓝 (F (symmMatrix Q))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)

/-- **A viscosity subsolution satisfies the equation at every point where it has a second-order
Taylor expansion.** -/
theorem IsViscositySub.le_of_hasTaylorTwoAt (hF : IsUniformlyElliptic lam Lam F) (hlL : lam ≤ Lam)
    (hu : IsViscositySub (fun M x ↦ F M - f x) Ω u) {x : E} (hx : x ∈ Ω) {L : E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] ℝ} (h : HasTaylorTwoAt u L Q x) : f x ≤ F (symmMatrix Q) := by
  refine hu.le_of_eventually_le hF hlL hx (L := L) fun t ht ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.1 h ht] with z hz
  rw [norm_pow, norm_norm, Real.norm_eq_abs] at hz
  linarith [(le_abs_self _).trans hz]

end EllipticRegularity

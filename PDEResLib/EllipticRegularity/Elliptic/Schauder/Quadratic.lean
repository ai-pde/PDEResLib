import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Campanato
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Polynomials of degree two on Euclidean balls

The space of polynomials of degree at most two is an approximation space of order `2` on Euclidean
balls, so Campanato's lemma applies to it. The coefficients of a polynomial are bounded by its
average.

## Main definitions

* `quadPoly z c l B`: the polynomial `y ↦ c + ℓ (y − z) + B(y − z, y − z)/2`.
* `quadraticSpace d hs`: the approximation space of polynomials of degree at most two.

## Main results

* `quadPoly_eq_quadPoly`: change of the center.
* `mem_quadraticSpace`: the elements of the space are the polynomials `quadPoly z c l B`.
* `coeff_le_of_abs_quadPoly_le`: the coefficients of a polynomial are bounded by its supremum.
* `exists_quadratic_coeff_le`: on a ball `B_r(z)`, the numbers `|c|`, `r ‖ℓ‖` and `r² ‖B‖` are
  bounded by the average.

## References

* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa, 1964.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-- The polynomial `y ↦ c + ℓ (y − z) + B(y − z, y − z)/2`. -/
def quadPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) (c : ℝ) (l : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) : ℝ :=
  c + l (y - z) + 1 / 2 * B (y - z) (y - z)

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {c : ℝ} {l : E →L[ℝ] ℝ}
  {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- **Change of the center** of a polynomial of degree two. The quadratic part does not change. -/
theorem quadPoly_eq_quadPoly (hB : ∀ v w, B v w = B w v) (w : E) :
    quadPoly z c l B = quadPoly w (quadPoly z c l B w) (l + B (w - z)) B := by
  ext y
  have h1 : y - z = (y - w) + (w - z) := by abel
  simp only [quadPoly]
  rw [h1]
  simp only [map_add, add_apply]
  rw [hB (y - w) (w - z)]
  ring

/-- Polynomials of degree two are continuous. -/
theorem continuous_quadPoly : Continuous (quadPoly z c l B) := by
  unfold quadPoly
  fun_prop

/-- Polynomials of degree two are smooth. -/
theorem contDiff_quadPoly {n : WithTop ℕ∞} : ContDiff ℝ n (quadPoly z c l B) := by
  unfold quadPoly
  fun_prop

/-- The difference of two polynomials with the same center. -/
theorem quadPoly_sub (c' : ℝ) (l' : E →L[ℝ] ℝ) (B' : E →L[ℝ] E →L[ℝ] ℝ) :
    quadPoly z c l B - quadPoly z c' l' B' = quadPoly z (c - c') (l - l') (B - B') := by
  ext y
  simp only [quadPoly, Pi.sub_apply, sub_apply]
  ring

/-- The sum of two polynomials with the same center. -/
theorem quadPoly_add (c' : ℝ) (l' : E →L[ℝ] ℝ) (B' : E →L[ℝ] E →L[ℝ] ℝ) :
    quadPoly z c l B + quadPoly z c' l' B' = quadPoly z (c + c') (l + l') (B + B') := by
  ext y
  simp only [quadPoly, Pi.add_apply, add_apply]
  ring

/-- The size of a polynomial of degree two on the ball `B_r(z)`. -/
theorem abs_quadPoly_le {r : ℝ} {y : E} (hy : ‖y - z‖ ≤ r) :
    |quadPoly z c l B y| ≤ |c| + ‖l‖ * r + 1 / 2 * (‖B‖ * r ^ 2) := by
  have h1 : |l (y - z)| ≤ ‖l‖ * r := (l.le_opNorm _).trans (by gcongr)
  have h2 : |B (y - z) (y - z)| ≤ ‖B‖ * r ^ 2 := by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [pow_two, ← mul_assoc]
    have hr : 0 ≤ r := (norm_nonneg _).trans hy
    gcongr
  calc |quadPoly z c l B y| ≤ |c| + |l (y - z)| + |1 / 2 * B (y - z) (y - z)| :=
        abs_add_three _ _ _
    _ ≤ _ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr

/-- **The coefficients of a polynomial of degree two** are bounded by its supremum over a ball. -/
theorem coeff_le_of_abs_quadPoly_le {z : E} {c A r : ℝ} {l : E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) (hr : 0 < r) (h : ∀ y, ‖y - z‖ ≤ r → |quadPoly z c l B y| ≤ A) :
    |c| ≤ A ∧ r * ‖l‖ ≤ A ∧ r ^ 2 * ‖B‖ ≤ 8 * A := by
  have h0 : |c| ≤ A := by simpa [quadPoly] using h z (by simpa using hr.le)
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  have h1 : ∀ v : E, ‖v‖ ≤ r → |l v| ≤ A ∧ |B v v| ≤ 4 * A := fun v hv ↦ by
    have h2 := abs_le.1 (h (z + v) (by simpa using hv))
    have h3 := abs_le.1 (h (z + -v) (by simpa using hv))
    have h4 := abs_le.1 h0
    simp only [quadPoly, add_sub_cancel_left, map_neg, neg_apply, neg_neg] at h2 h3
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨h0, ?_, ?_⟩
  · rw [← le_div_iff₀' hr]
    refine l.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
    have h2 := (h1 (r • v) (by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le])).1
    rwa [map_smul, smul_eq_mul, abs_mul, abs_of_pos hr, ← le_div_iff₀' hr] at h2
  -- polarization
  · rw [← le_div_iff₀' (by positivity)]
    refine B.opNorm_le_of_unit_norm (by positivity) fun v hv ↦
      (B v).opNorm_le_of_unit_norm (by positivity) fun w hw ↦ ?_
    have h2 : ∀ x : E, ‖x‖ ≤ 1 + 1 → ‖(r / 2) • x‖ ≤ r := fun x hx ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have h3 := (h1 _ (h2 _ (norm_add_le_of_le hv.le hw.le))).2
    have h4 := (h1 _ (h2 _ (norm_sub_le_of_le hv.le hw.le))).2
    have h5 : r ^ 2 * B v w = B ((r / 2) • (v + w)) ((r / 2) • (v + w)) -
        B ((r / 2) • (v - w)) ((r / 2) • (v - w)) := by
      simp only [map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul, hB w v]
      ring
    rw [le_div_iff₀' (by positivity), Real.norm_eq_abs, ← abs_of_pos (pow_pos hr 2), ← abs_mul, h5]
    exact (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

/-- The differential of a polynomial of degree two. -/
theorem hasFDerivAt_quadPoly (hB : ∀ v w, B v w = B w v) (y : E) :
    HasFDerivAt (quadPoly z c l B) (l + B (y - z)) y := by
  have h2 : HasFDerivAt (fun w ↦ w - z) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const z
  have h3 := (B.hasFDerivAt.comp y h2).clm_apply h2
  refine (((l.hasFDerivAt.comp y h2).const_add c).add
    (h3.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    smul_eq_mul]
  rw [hB v (y - z)]
  ring

/-- The second differential of a polynomial of degree two. -/
theorem fderiv_fderiv_quadPoly (hB : ∀ v w, B v w = B w v) (y : E) :
    fderiv ℝ (fderiv ℝ (quadPoly z c l B)) y = B := by
  rw [funext fun y ↦ (hasFDerivAt_quadPoly (z := z) (c := c) (l := l) hB y).fderiv]
  exact ((B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)).const_add l).fderiv.trans
    (by ext; rfl)

end Basic

variable {d : ℕ}

/-- The linear subspaces of a normed space. This abbreviation fixes the additive structure as the
one of the normed group, so that the norm of a subspace of a space of operators is found. -/
abbrev NormedSubmodule (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Type _ :=
  Submodule ℝ W

/-- The space of symmetric bilinear forms. -/
def symmBilin (d : ℕ) :
    NormedSubmodule (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) where
  carrier := {B | ∀ v w, B v w = B w v}
  add_mem' h h' v w := by simp only [add_apply, h v w, h' v w]
  zero_mem' _ _ := rfl
  smul_mem' a B h v w := by simp only [smul_apply, h v w]

/-- The coefficients `(c, ℓ, B)` of the polynomials of degree at most two. -/
abbrev QuadCoeff (d : ℕ) : Type :=
  ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × symmBilin d

/-- The polynomial `x ↦ c + ℓ x + B(x, x)/2` with the coefficients `(c, ℓ, B)`. -/
def quadFun (d : ℕ) : QuadCoeff d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) → ℝ where
  toFun v := quadPoly 0 v.1 v.2.1 v.2.2.1
  map_add' v w := (quadPoly_add _ _ _).symm
  map_smul' a v := by
    ext x
    simp only [quadPoly, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_apply, smul_eq_mul,
      Pi.smul_apply, RingHom.id_apply]
    ring

/-- Polynomials of degree two are bounded on the unit ball. -/
theorem memLp_quadFun (s : ℝ≥0∞) (v : QuadCoeff d) :
    MemLp (quadFun d v) s ((euclidean d).avgMeasure (euclidean d).origin 1) := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := euclidean d)
    (euclidean d).origin one_pos
  refine MemLp.of_bound (continuous_quadPoly (z := 0)).aestronglyMeasurable
    (|v.1| + ‖v.2.1‖ * 1 + 1 / 2 * (‖v.2.2.1‖ * 1 ^ 2)) ?_
  rw [CylinderGeometry.ae_avgMeasure_iff _ one_pos]
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  refine abs_quadPoly_le ?_
  rw [sub_zero]
  exact (mem_ball_zero_iff.1 hx).le

/-- A polynomial of degree two which vanishes almost everywhere in the unit ball is zero. -/
theorem eq_zero_of_quadFun_ae_eq_zero (v : QuadCoeff d)
    (h : quadFun d v =ᵐ[(euclidean d).avgMeasure (euclidean d).origin 1] 0) : v = 0 := by
  have h1 : quadFun d v =ᵐ[volume.restrict (ball 0 1)] 0 :=
    (CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) _ one_pos).1 h
  have h2 : EqOn (quadFun d v) 0 (ball 0 1) :=
    Measure.eqOn_open_of_ae_eq h1 isOpen_ball (continuous_quadPoly (z := 0)).continuousOn
      continuousOn_const
  obtain ⟨c, l, B, hB⟩ := v
  obtain ⟨h3, h4, h5⟩ := coeff_le_of_abs_quadPoly_le (z := 0) (A := 0) hB one_half_pos
    fun y hy ↦ (abs_nonpos_iff.2 (h2 (mem_ball_iff_norm.2 (hy.trans_lt one_half_lt_one))) :
      |quadPoly 0 c l B y| ≤ 0)
  obtain rfl : c = 0 := abs_nonpos_iff.1 h3
  obtain rfl : l = 0 := norm_le_zero_iff.1 (by linarith)
  obtain rfl : B = 0 := by
    ext v w
    have h6 := B.le_opNorm₂ v w
    rw [le_antisymm (by linarith) (norm_nonneg B), zero_mul, zero_mul] at h6
    exact norm_le_zero_iff.1 h6
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext rfl))

/-- The composition of a polynomial of degree two with `y ↦ z + r y`. -/
theorem quadFun_comp_map (v : QuadCoeff d) (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    quadFun d v ∘ (euclidean d).map z r =
      quadFun d (quadPoly 0 v.1 v.2.1 v.2.2.1 z, r • (v.2.1 + v.2.2.1 z), r ^ 2 • v.2.2) := by
  ext y
  change quadPoly 0 v.1 v.2.1 v.2.2.1 (z + r • y) = _
  rw [quadPoly_eq_quadPoly v.2.2.2 z]
  simp only [quadFun, LinearMap.coe_mk, AddHom.coe_mk, quadPoly, sub_zero, add_sub_cancel_left,
    map_smul, smul_apply, add_apply, smul_eq_mul, Submodule.coe_smul, sub_self, map_zero]
  ring

/-- The norm of the coefficients. -/
theorem norm_quadCoeff (v : QuadCoeff d) :
    ‖v‖ = max |v.1| (max ‖v.2.1‖ ‖v.2.2.1‖) := rfl

/-- The norm of a multiple of a symmetric bilinear form. -/
theorem norm_smul_symmBilin (a : ℝ) (B : symmBilin d) : ‖(a • B).1‖ = |a| * ‖B.1‖ :=
  @norm_smul ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) _ _ _
    NormedSpace.toNormSMulClass a B.1

/-- The growth of the coefficients under a dilation. -/
theorem norm_quadCoeff_le (v : QuadCoeff d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖v‖ ≤ r ^ (-2 : ℝ) * ‖((v.1, r • v.2.1, r ^ 2 • v.2.2) : QuadCoeff d)‖ := by
  have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have h2 : r ^ (-2 : ℝ) = r⁻¹ ^ 2 := by rw [Real.rpow_neg hr.le, Real.rpow_two, inv_pow]
  have h3 : r⁻¹ ^ 2 * r = r⁻¹ := by field_simp
  have h4 : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp
  rw [norm_quadCoeff, norm_quadCoeff, h2]
  dsimp only
  rw [norm_smul_symmBilin, norm_smul, Real.norm_of_nonneg hr.le, abs_of_nonneg (sq_nonneg r),
    mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity),
    ← mul_assoc, ← mul_assoc, h3, h4, one_mul]
  exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1))
    (max_le_max (le_mul_of_one_le_left (norm_nonneg _) h1) le_rfl)

/-- The composition of a polynomial of degree two with a dilation. -/
theorem quadFun_comp_map_origin (v : QuadCoeff d) (r : ℝ) :
    quadFun d v ∘ (euclidean d).map (euclidean d).origin r =
      quadFun d (v.1, r • v.2.1, r ^ 2 • v.2.2) := by
  rw [quadFun_comp_map]
  change quadFun d (quadPoly 0 v.1 v.2.1 v.2.2.1 0, r • (v.2.1 + v.2.2.1 0), _) = _
  rw [map_zero, add_zero]
  simp only [quadPoly, sub_zero, map_zero, mul_zero, add_zero]

/-- The **approximation space of polynomials of degree at most two** on Euclidean balls. -/
def quadraticSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) : ApproximationSpace (euclidean d) s 2 :=
  ApproximationSpace.ofLinearMap hs (quadFun d) (memLp_quadFun s) eq_zero_of_quadFun_ae_eq_zero
    (fun v z r _ ↦ ⟨_, quadFun_comp_map v z r⟩)
    fun v r hr hr1 ↦ ⟨_, quadFun_comp_map_origin v r, norm_quadCoeff_le v hr hr1⟩

/-- The elements of `quadraticSpace` are the polynomials `quadPoly z c l B` with symmetric `B`, for
any center `z`. -/
theorem mem_quadraticSpace {s : ℝ≥0∞} {hs : 1 ≤ s} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (z : EuclideanSpace ℝ (Fin d)) :
    p ∈ (quadraticSpace d hs).carrier ↔
      ∃ c l B, (∀ v w, B v w = B w v) ∧ p = quadPoly z c l B := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, _, v.2.2.2, quadPoly_eq_quadPoly v.2.2.2 z⟩
  · rintro ⟨c, l, B, hB, rfl⟩
    exact ⟨(_, _, ⟨B, hB⟩), (quadPoly_eq_quadPoly hB 0).symm⟩

/-- On a ball `B_r(z)` the coefficients of `quadPoly z c l B` are bounded by its average. -/
theorem exists_quadratic_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (r c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      (∀ v w, B v w = B w v) →
      ENNReal.ofReal (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) ≤ ENNReal.ofReal K *
        eLpNorm (quadPoly z c l B) s ((euclidean d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_equiv_eLpNorm (V := QuadCoeff d) hs (quadFun d)
    (memLp_quadFun s) fun v ↦ eq_zero_of_quadFun_ae_eq_zero v
  refine ⟨K, hK0, fun z r c l B hr hB ↦ ?_⟩
  set v : QuadCoeff d := (c, r • l, r ^ 2 • ⟨B, hB⟩) with hv
  have h1 := (hK v).1
  have h2 : quadFun d v = quadPoly z c l B ∘ (euclidean d).map z r := by
    ext y
    change quadPoly 0 c (r • l) (r ^ 2 • B) y = quadPoly z c l B (z + r • y)
    simp only [quadPoly, sub_zero, add_sub_cancel_left, map_smul, smul_apply, smul_eq_mul]
    ring
  have h3 : ‖v‖ = max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖)) := by
    rw [norm_quadCoeff, hv]
    dsimp only
    rw [norm_smul_symmBilin, norm_smul, Real.norm_of_nonneg hr.le, abs_of_nonneg (sq_nonneg r)]
  rwa [h2, CylinderGeometry.eLpNorm_comp_map s z hr one_pos, mul_one, h3] at h1

end EllipticRegularity

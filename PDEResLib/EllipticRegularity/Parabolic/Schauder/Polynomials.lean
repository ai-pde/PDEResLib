import PDEResLib.EllipticRegularity.Elliptic.Schauder.Affine
import PDEResLib.EllipticRegularity.Elliptic.Schauder.Quadratic

/-!
# Polynomials of parabolic degree two

The polynomials `c + ℓ(x − x₀) + B(x − x₀, x − x₀)/2 + a (t − t₀)` of the space-time have the
parabolic degree two, since the time counts twice. They form an approximation space of order `2` on
parabolic cylinders, so Campanato's lemma applies to them. The polynomials of parabolic degree one
are the affine functions of the space variable, which are constant in time.

## Main definitions

* `parabPoly z c l B a`: the polynomial with the center `z = (t₀, x₀)`.
* `parabolicQuadraticSpace d hs`: the approximation space.
* `parabolicAffineSpace d hs`: the approximation space of the affine functions of the space
  variable.

## Main results

* `parabPoly_eq_parabPoly`: change of the center.
* `mem_parabolicQuadraticSpace`: the elements of the space.
* `mem_parabolicAffineSpace`, `exists_parabolic_affine_coeff_le`: the same for affine functions.
* `exists_parabolic_coeff_le`: on a cylinder `Q_r(z)`, the numbers `|c|`, `r ‖ℓ‖`, `r² ‖B‖` and
  `r² |a|` are bounded by the average.
-/

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace EllipticRegularity.Parabolic

/-- The polynomial `(t, x) ↦ c + ℓ(x − x₀) + B(x − x₀, x − x₀)/2 + a (t − t₀)`, `z = (t₀, x₀)`. -/
def parabPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℝ × E) (c : ℝ)
    (l : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (y : ℝ × E) : ℝ :=
  quadPoly z.2 c l B y.2 + a * (y.1 - z.1)

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℝ × E} {c : ℝ} {l : E →L[ℝ] ℝ}
  {B : E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ}

/-- **Change of the center** of a polynomial of parabolic degree two. -/
theorem parabPoly_eq_parabPoly (hB : ∀ v w, B v w = B w v) (w : ℝ × E) :
    parabPoly z c l B a = parabPoly w (parabPoly z c l B a w) (l + B (w.2 - z.2)) B a := by
  ext y
  simp only [parabPoly]
  rw [congrFun (quadPoly_eq_quadPoly (c := c) (l := l) hB w.2) y.2]
  simp only [quadPoly]
  ring

/-- Polynomials of parabolic degree two are smooth. -/
theorem contDiff_parabPoly {n : WithTop ℕ∞} : ContDiff ℝ n (parabPoly z c l B a) :=
  (contDiff_quadPoly.comp contDiff_snd).add (contDiff_const.mul (contDiff_fst.sub contDiff_const))

/-- Polynomials of parabolic degree two are continuous. -/
theorem continuous_parabPoly : Continuous (parabPoly z c l B a) :=
  (contDiff_parabPoly (n := 0)).continuous

/-- The difference of two polynomials with the same center. -/
theorem parabPoly_sub (c' : ℝ) (l' : E →L[ℝ] ℝ) (B' : E →L[ℝ] E →L[ℝ] ℝ) (a' : ℝ) :
    parabPoly z c l B a - parabPoly z c' l' B' a' =
      parabPoly z (c - c') (l - l') (B - B') (a - a') := by
  ext y
  simp only [parabPoly, Pi.sub_apply, ← quadPoly_sub]
  ring

/-- The sum of two polynomials with the same center. -/
theorem parabPoly_add (c' : ℝ) (l' : E →L[ℝ] ℝ) (B' : E →L[ℝ] E →L[ℝ] ℝ) (a' : ℝ) :
    parabPoly z c l B a + parabPoly z c' l' B' a' =
      parabPoly z (c + c') (l + l') (B + B') (a + a') := by
  ext y
  simp only [parabPoly, Pi.add_apply, ← quadPoly_add]
  ring

/-- The size of a polynomial on a cylinder of radius `r`. -/
theorem abs_parabPoly_le {r : ℝ} {y : ℝ × E} (ht : |y.1 - z.1| ≤ r ^ 2) (hx : ‖y.2 - z.2‖ ≤ r) :
    |parabPoly z c l B a y| ≤ |c| + ‖l‖ * r + 1 / 2 * (‖B‖ * r ^ 2) + |a| * r ^ 2 := by
  refine (abs_add_le _ _).trans (add_le_add (abs_quadPoly_le hx) ?_)
  rw [abs_mul]
  gcongr

end Basic

variable {d : ℕ}

/-- The coefficients `((c, ℓ, B), a)` of the polynomials of parabolic degree at most two. -/
abbrev ParabCoeff (d : ℕ) : Type := QuadCoeff d × ℝ

/-- The polynomial with the center zero and the coefficients `((c, ℓ, B), a)`. -/
def parabFun (d : ℕ) : ParabCoeff d →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin d) → ℝ where
  toFun v := parabPoly 0 v.1.1 v.1.2.1 v.1.2.2.1 v.2
  map_add' v w := (parabPoly_add _ _ _ _).symm
  map_smul' b v := by
    ext x
    have h1 := congrFun ((quadFun d).map_smul b v.1) x.2
    change parabPoly 0 (b • v.1).1 (b • v.1).2.1 (b • v.1).2.2.1 (b * v.2) x =
      b * parabPoly 0 v.1.1 v.1.2.1 v.1.2.2.1 v.2 x
    change quadPoly 0 (b • v.1).1 (b • v.1).2.1 (b • v.1).2.2.1 x.2 =
      b * quadPoly 0 v.1.1 v.1.2.1 v.1.2.2.1 x.2 at h1
    simp only [parabPoly, Prod.snd_zero, h1]
    ring

/-- The value of the polynomial with given coefficients. -/
theorem parabFun_apply (v : ParabCoeff d) (y : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabFun d v y = quadFun d v.1 y.2 + v.2 * y.1 := by
  change quadPoly 0 _ _ _ y.2 + v.2 * (y.1 - 0) = _
  rw [sub_zero]
  rfl

/-- The polynomials are bounded on the unit cylinder. -/
theorem memLp_parabFun (s : ℝ≥0∞) (v : ParabCoeff d) :
    MemLp (parabFun d v) s ((parabolic d).avgMeasure (parabolic d).origin 1) := by
  have := CylinderGeometry.isProbabilityMeasure_avgMeasure (G := parabolic d)
    (parabolic d).origin one_pos
  refine MemLp.of_bound (continuous_parabPoly (z := 0)).aestronglyMeasurable
    (|v.1.1| + ‖v.1.2.1‖ * 1 + 1 / 2 * (‖v.1.2.2.1‖ * 1 ^ 2) + |v.2| * 1 ^ 2) ?_
  rw [CylinderGeometry.ae_avgMeasure_iff _ one_pos]
  filter_upwards [ae_restrict_mem ((parabolic d).measurableSet_cyl _ _)] with x hx
  obtain ⟨h1, h2⟩ : x.1 ∈ Ioc ((0 : ℝ) - 1 ^ 2) 0 ∧ x.2 ∈ ball 0 1 := hx
  refine abs_parabPoly_le ?_ ?_
  · rw [Prod.fst_zero, sub_zero, abs_le]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rw [Prod.snd_zero, sub_zero]
    exact (mem_ball_zero_iff.1 h2).le

/-- A polynomial which vanishes almost everywhere in the unit cylinder is zero. -/
theorem eq_zero_of_parabFun_ae_eq_zero (v : ParabCoeff d)
    (h : parabFun d v =ᵐ[(parabolic d).avgMeasure (parabolic d).origin 1] 0) : v = 0 := by
  have h1 : parabFun d v =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ ball 0 1)] 0 := by
    have h2 := (CylinderGeometry.ae_avgMeasure_iff (G := parabolic d) _ one_pos).1 h
    refine ae_restrict_of_ae_restrict_of_subset ?_ h2
    rintro y ⟨h3, h4⟩
    exact ⟨⟨by simpa [parabolic] using h3.1, h3.2.le⟩, h4⟩
  have h2 : EqOn (parabFun d v) 0 (Ioo (-1) 0 ×ˢ ball 0 1) :=
    Measure.eqOn_open_of_ae_eq h1 (isOpen_Ioo.prod isOpen_ball)
      (continuous_parabPoly (z := 0)).continuousOn continuousOn_const
  have h3 : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      quadFun d v.1 x + v.2 * t = 0 := fun t ht x hx ↦ by
    rw [← parabFun_apply v (t, x)]
    exact h2 ⟨ht, hx⟩
  have ha : v.2 = 0 := by
    have h4 := h3 (-1 / 2) (by norm_num) 0 (mem_ball_self one_pos)
    have h5 := h3 (-1 / 4) (by norm_num) 0 (mem_ball_self one_pos)
    linarith
  have hq : v.1 = 0 := by
    refine eq_zero_of_quadFun_ae_eq_zero v.1 ?_
    refine (CylinderGeometry.ae_avgMeasure_iff (G := euclidean d) _ one_pos).2 ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx ↦ ?_)
    simpa [ha] using h3 (-1 / 2) (by norm_num) x hx
  exact Prod.ext hq ha

/-- The composition of a polynomial with a translation and dilation. -/
theorem parabFun_comp_map (v : ParabCoeff d) (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    parabFun d v ∘ (parabolic d).map z r =
      parabFun d ((parabPoly 0 v.1.1 v.1.2.1 v.1.2.2.1 v.2 z, r • (v.1.2.1 + v.1.2.2.1 z.2),
        r ^ 2 • v.1.2.2), r ^ 2 * v.2) := by
  ext y
  change parabFun d v (z.1 + r ^ 2 * y.1, z.2 + r • y.2) = _
  rw [parabFun_apply, parabFun_apply]
  have h1 := congrFun (quadFun_comp_map v.1 z.2 r) y.2
  change quadFun d v.1 (z.2 + r • y.2) = _ at h1
  rw [h1]
  simp only [quadFun, LinearMap.coe_mk, AddHom.coe_mk, parabPoly, quadPoly, Prod.snd_zero,
    Prod.fst_zero, sub_zero]
  ring

/-- The composition of a polynomial with a dilation. -/
theorem parabFun_comp_map_origin (v : ParabCoeff d) (r : ℝ) :
    parabFun d v ∘ (parabolic d).map (parabolic d).origin r =
      parabFun d ((v.1.1, r • v.1.2.1, r ^ 2 • v.1.2.2), r ^ 2 * v.2) := by
  rw [parabFun_comp_map]
  change parabFun d ((parabPoly 0 _ _ _ _ 0, r • (v.1.2.1 + v.1.2.2.1 0), _), _) = _
  rw [map_zero, add_zero]
  simp only [parabPoly, quadPoly, sub_self, map_zero, mul_zero, add_zero]

/-- The growth of the coefficients under a dilation. -/
theorem norm_parabCoeff_le (v : ParabCoeff d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖v‖ ≤ r ^ (-2 : ℝ) *
      ‖(((v.1.1, r • v.1.2.1, r ^ 2 • v.1.2.2), r ^ 2 * v.2) : ParabCoeff d)‖ := by
  have h2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  change max ‖v.1‖ ‖v.2‖ ≤ r ^ (-2 : ℝ) *
    max ‖((v.1.1, r • v.1.2.1, r ^ 2 • v.1.2.2) : QuadCoeff d)‖ ‖r ^ 2 * v.2‖
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le_max (norm_quadCoeff_le v.1 hr hr1) (le_of_eq ?_)
  rw [h2, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ 2),
    inv_mul_cancel_left₀ (by positivity)]

/-- The **approximation space of polynomials of parabolic degree at most two**. -/
def parabolicQuadraticSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (parabolic d) s 2 :=
  ApproximationSpace.ofLinearMap hs (parabFun d) (memLp_parabFun s) eq_zero_of_parabFun_ae_eq_zero
    (fun v z r _ ↦ ⟨_, parabFun_comp_map v z r⟩)
    fun v r hr hr1 ↦ ⟨_, parabFun_comp_map_origin v r, norm_parabCoeff_le v hr hr1⟩

/-- The elements of `parabolicQuadraticSpace` are the polynomials `parabPoly z c l B a` with
symmetric `B`, for any center `z`. -/
theorem mem_parabolicQuadraticSpace {s : ℝ≥0∞} {hs : 1 ≤ s}
    {p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    p ∈ (parabolicQuadraticSpace d hs).carrier ↔
      ∃ c l B a, (∀ v w, B v w = B w v) ∧ p = parabPoly z c l B a := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, _, _, v.1.2.2.2, parabPoly_eq_parabPoly v.1.2.2.2 z⟩
  · rintro ⟨c, l, B, a, hB, rfl⟩
    exact ⟨((_, _, ⟨B, hB⟩), a), (parabPoly_eq_parabPoly hB 0).symm⟩

/-- On a cylinder `Q_r(z)` the coefficients of `parabPoly z c l B a` are bounded by its average. -/
theorem exists_parabolic_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r c a : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      (∀ v w, B v w = B w v) →
      ENNReal.ofReal (max (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) (r ^ 2 * |a|)) ≤
        ENNReal.ofReal K * eLpNorm (parabPoly z c l B a) s ((parabolic d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_equiv_eLpNorm (V := ParabCoeff d) hs (parabFun d)
    (memLp_parabFun s) fun v ↦ eq_zero_of_parabFun_ae_eq_zero v
  refine ⟨K, hK0, fun z r c a l B hr hB ↦ ?_⟩
  set v : ParabCoeff d := ((c, r • l, r ^ 2 • ⟨B, hB⟩), r ^ 2 * a) with hv
  have h1 := (hK v).1
  have h2 : parabFun d v = parabPoly z c l B a ∘ (parabolic d).map z r := by
    ext y
    change parabPoly 0 c (r • l) (r ^ 2 • B) (r ^ 2 * a) y =
      parabPoly z c l B a (z.1 + r ^ 2 * y.1, z.2 + r • y.2)
    simp only [parabPoly, quadPoly, Prod.snd_zero, Prod.fst_zero, sub_zero, add_sub_cancel_left,
      map_smul, smul_apply, smul_eq_mul]
    ring
  have h3 : ‖v‖ = max (max |c| (max (r * ‖l‖) (r ^ 2 * ‖B‖))) (r ^ 2 * |a|) := by
    rw [Prod.norm_def, norm_quadCoeff, hv]
    dsimp only
    rw [norm_smul_symmBilin, norm_smul, Real.norm_of_nonneg hr.le, abs_of_nonneg (sq_nonneg r),
      norm_mul, Real.norm_of_nonneg (sq_nonneg r), Real.norm_eq_abs]
  rwa [h2, CylinderGeometry.eLpNorm_comp_map s z hr one_pos, mul_one, h3] at h1

/-! ### Affine functions of the space variable -/

/-- The function `(t, x) ↦ c + ℓ x` with the coefficients `(c, ℓ)`. -/
def spaceAffineFun (d : ℕ) : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →ₗ[ℝ]
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  LinearMap.funLeft ℝ ℝ Prod.snd ∘ₗ affineFun d

/-- Affine functions of the space variable as polynomials of parabolic degree two. -/
theorem spaceAffineFun_eq_parabFun (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    spaceAffineFun d v = parabFun d ((v.1, v.2, 0), 0) := by
  ext y
  change v.1 + v.2 y.2 = parabPoly 0 v.1 v.2 0 0 y
  simp [parabPoly, quadPoly]

/-- The composition of an affine function of the space variable with a translation and dilation. -/
theorem spaceAffineFun_comp_map (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    spaceAffineFun d v ∘ (parabolic d).map z r =
      spaceAffineFun d (v.1 + v.2 z.2, r • v.2) := by
  ext y
  exact congrFun (affineFun_comp_map v z.2 r) y.2

/-- The **approximation space of affine functions of the space variable** on parabolic cylinders. -/
def parabolicAffineSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (parabolic d) s 1 :=
  ApproximationSpace.ofLinearMap hs (spaceAffineFun d)
    (fun v ↦ by
      rw [spaceAffineFun_eq_parabFun]
      exact memLp_parabFun s _)
    (fun v h ↦ by
      rw [spaceAffineFun_eq_parabFun] at h
      have h1 := eq_zero_of_parabFun_ae_eq_zero _ h
      exact Prod.ext (congrArg (fun w ↦ w.1.1) h1) (congrArg (fun w ↦ w.1.2.1) h1))
    (fun v z r _ ↦ ⟨_, spaceAffineFun_comp_map v z r⟩)
    fun v r hr hr1 ↦ ⟨_, spaceAffineFun_comp_map v _ r, by
      change ‖v‖ ≤ r ^ (-1 : ℝ) * ‖(v.1 + v.2 0, r • v.2)‖
      rw [map_zero, add_zero]
      exact norm_affineCoeff_le v.1 v.2 hr hr1⟩

/-- The elements of `parabolicAffineSpace` are the functions `(t, x) ↦ c + ℓ (x − x₀)`, for any
center `(t₀, x₀)`. -/
theorem mem_parabolicAffineSpace {s : ℝ≥0∞} {hs : 1 ≤ s}
    {p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    p ∈ (parabolicAffineSpace d hs).carrier ↔ ∃ (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      p = fun y ↦ c + l (y.2 - z.2) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v.1 + v.2 z.2, v.2, ?_⟩
    ext y
    change v.1 + v.2 y.2 = _
    rw [map_sub]
    ring
  · rintro ⟨c, l, rfl⟩
    refine ⟨(c - l z.2, l), ?_⟩
    ext y
    change c - l z.2 + l y.2 = _
    rw [map_sub]
    ring

/-- On a cylinder `Q_r(z)`, `z = (t₀, x₀)`, the coefficients of `(t, x) ↦ c + ℓ (x − x₀)` are
bounded by its average. -/
theorem exists_parabolic_affine_coeff_le (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℝ × EuclideanSpace ℝ (Fin d)) (r c : ℝ)
      (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      ENNReal.ofReal (max |c| (r * ‖l‖)) ≤ ENNReal.ofReal K *
        eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ c + l (y.2 - z.2)) s
          ((parabolic d).avgMeasure z r) := by
  obtain ⟨K, hK0, hK⟩ := exists_parabolic_coeff_le d hs
  refine ⟨K, hK0, fun z r c l hr ↦ ?_⟩
  have h1 := hK z r c 0 l 0 hr fun v w ↦ rfl
  have h2 : parabPoly z c l 0 0 = fun y ↦ c + l (y.2 - z.2) := by
    ext y
    simp [parabPoly, quadPoly]
  rw [h2] at h1
  refine (ENNReal.ofReal_le_ofReal ?_).trans h1
  exact max_le ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

end EllipticRegularity.Parabolic

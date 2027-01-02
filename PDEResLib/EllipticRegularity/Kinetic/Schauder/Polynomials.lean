import PDEResLib.EllipticRegularity.Kinetic.Schauder.TaylorApproximation
import PDEResLib.EllipticRegularity.Parabolic.Schauder.Polynomials

/-!
# Polynomials of kinetic degree two

In the kinetic scaling `(r² t, r³ x, r v)`, the variables `v`, `t`, `x` have the degrees one, two
and three. A polynomial of degree two is a polynomial of parabolic degree two in `(t, v)`, which is
constant in `x`.

## Main definitions

* `kinPoly z c l B a`: the polynomial `c + l(v − v₀) + B(v − v₀, v − v₀)/2 + a (t − t₀)`.
* `kineticQuadraticSpace`, `kineticAffineSpace`: the approximation spaces.

## Main results

* `kolmogorovOp_kinPoly`: the operator applied to a polynomial.
* `exists_kinPoly_coeff_le`: the coefficients are bounded by the size on a cylinder.
* `exists_kinPoly_coeff_sub_le`: comparison of the coefficients at two points.
-/

open MeasureTheory Filter Metric Set EllipticRegularity.Parabolic
open scoped Topology ENNReal

noncomputable section

namespace EllipticRegularity.Kinetic

variable {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The **polynomial of kinetic degree two** with the center `z = (t₀, x₀, v₀)`, which is
`c + l(v − v₀) + B(v − v₀, v − v₀)/2 + a (t − t₀)`. The variable `x` has the degree three. -/
def kinPoly (z : Phase d) (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (a : ℝ) (y : Phase d) :
    ℝ :=
  parabPoly (z.1, z.2.2) c l B a (y.1, y.2.2)

variable {z : Phase d} {c a : ℝ} {l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}

/-- Polynomials of kinetic degree two are smooth. -/
theorem contDiff_kinPoly {n : WithTop ℕ∞} : ContDiff ℝ n (kinPoly z c l B a) :=
  contDiff_parabPoly.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

/-- The sum of two polynomials with the same center. -/
theorem kinPoly_add (c' : ℝ) (l' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (B' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (a' : ℝ) :
    kinPoly z c l B a + kinPoly z c' l' B' a' =
      kinPoly z (c + c') (l + l') (B + B') (a + a') :=
  funext fun y ↦ congrFun (parabPoly_add c' l' B' a') (y.1, y.2.2)

/-- The difference of two polynomials with the same center. -/
theorem kinPoly_sub (c' : ℝ) (l' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (B' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (a' : ℝ) :
    kinPoly z c l B a - kinPoly z c' l' B' a' =
      kinPoly z (c - c') (l - l') (B - B') (a - a') :=
  funext fun y ↦ congrFun (parabPoly_sub c' l' B' a') (y.1, y.2.2)

/-- The bound of a polynomial on a cylinder by its coefficients. -/
theorem abs_kinPoly_le {r : ℝ} {y : Phase d} (hy : y ∈ cyl z r) :
    |kinPoly z c l B a y| ≤ |c| + ‖l‖ * r + 1 / 2 * (‖B‖ * r ^ 2) + |a| * r ^ 2 := by
  obtain ⟨h1, h2, -, h4⟩ := mem_cyl.1 hy
  exact abs_parabPoly_le (abs_le.2 ⟨by linarith, by nlinarith⟩) h4.le

/-- A polynomial with the center `z` in the coordinates of the unit cylinder. -/
theorem kinPoly_comp_map {s : ℝ} (hs : s ≠ 0) (y : Phase d) :
    kinPoly z c (s⁻¹ • l) ((s ^ 2)⁻¹ • B) ((s ^ 2)⁻¹ * a) ((kinetic d).map z s y) =
      parabPoly 0 c l B a (y.1, y.2.2) := by
  simp [kinPoly, parabPoly, quadPoly, kinetic]
  field_simp

/-- The Kolmogorov operator of a polynomial. -/
theorem kolmogorovOp_kinPoly (hB : ∀ v w, B v w = B w v) (y : Phase d) :
    kolmogorovOp A (kinPoly z c l B a) y = a - hessianTrace A B := by
  have h1 : flowDeriv (kinPoly z c l B a) y = a := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add y.1).sub_const z.1).const_mul a
    exact ((h.const_add (quadPoly z.2.2 c l B y.2.2)).deriv).trans (mul_one a)
  have h2 : vFDeriv (kinPoly z c l B a) = fun w ↦ fderiv ℝ (quadPoly z.2.2 c l B) w.2.2 :=
    funext fun w ↦ fderiv_add_const _
  rw [kolmogorovOp, h1, h2]
  exact congrArg (a - hessianTrace A ·) (fderiv_fderiv_quadPoly hB y.2.2)

/-! ### Bounds almost everywhere and everywhere -/

/-- The points of a cylinder are limits of interior points. -/
theorem cyl_subset_closure_interior (z : Phase d) (r : ℝ) :
    cyl z r ⊆ closure (interior (cyl z r)) := by
  have hO : IsOpen {q : Phase d | z.1 - r ^ 2 < q.1 ∧
      ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧ ‖q.2.2 - z.2.2‖ < r} := by
    simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  intro y hy
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
  refine closure_mono (interior_maximal ?_ (hO.inter (isOpen_Iio.preimage continuous_fst)))
    (hO.inter_closure ⟨⟨h1, h3, h4⟩, (closure_setOf_fst_lt z.1).ge h2⟩)
  exact fun q ⟨⟨k1, k3, k4⟩, k2⟩ ↦ mem_cyl.2 ⟨k1, le_of_lt k2, k3, k4⟩

/-- **Essential and pointwise bounds** on a cylinder agree for continuous functions. -/
theorem forall_cyl_abs_le_iff_ae {w : Phase d → ℝ} {r X : ℝ} (hw : ContinuousOn w (cyl z r)) :
    (∀ᵐ y ∂volume.restrict (cyl z r), |w y| ≤ X) ↔ ∀ y ∈ cyl z r, |w y| ≤ X := by
  refine ⟨fun h y hy ↦ ?_, ae_restrict_of_forall_mem (measurableSet_cyl z r)⟩
  have h1 : (fun y ↦ max |w y| X) =ᵐ[volume.restrict (cyl z r)] fun _ ↦ X :=
    h.mono fun y hy ↦ max_eq_right hy
  exact max_eq_right_iff.1 (Measure.eqOn_of_ae_eq h1 (hw.abs.sup continuousOn_const)
    continuousOn_const (cyl_subset_closure_interior z r) hy)

/-- The norm in `L^∞` of the normalized measure of a cylinder, for continuous functions. -/
theorem eLpNorm_top_avgMeasure_cyl_le_iff {w : Phase d → ℝ} {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X)
    (hw : ContinuousOn w (cyl z r)) :
    eLpNorm w ⊤ ((kinetic d).avgMeasure z r) ≤ ENNReal.ofReal X ↔ ∀ y ∈ cyl z r, |w y| ≤ X := by
  have hm := (kinetic d).aestronglyMeasurable_avgMeasure (r := r)
    (hw.aestronglyMeasurable (μ := volume) (measurableSet_cyl z r))
  rw [← forall_cyl_abs_le_iff_ae hw, ← (kinetic d).ae_avgMeasure_iff z hr, eLpNorm_exponent_top hm]
  refine ⟨fun h ↦ ?_, fun h ↦ eLpNormEssSup_le_of_ae_bound h⟩
  filter_upwards [ae_le_eLpNormEssSup (f := w)] with y hy
  simpa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hX] using hy.trans h

/-! ### The approximation space -/

/-- The polynomials of kinetic degree two, parametrized by their coefficients. -/
def kinFun (d : ℕ) : ParabCoeff d →ₗ[ℝ] Phase d → ℝ where
  toFun v y := parabFun d v (y.1, y.2.2)
  map_add' v w := by rw [map_add]; rfl
  map_smul' b v := by rw [map_smul]; rfl

/-- Continuous functions belong to `L^s` of the normalized measure of a bounded cylinder. -/
theorem memLp_avgMeasure_of_continuous {G : CylinderGeometry (Phase d) volume} {w : Phase d → ℝ}
    (hw : Continuous w) {r : ℝ} (hr : 0 < r) (hb : Bornology.IsBounded (G.cyl z r)) (s : ℝ≥0∞) :
    MemLp w s (G.avgMeasure z r) := by
  have := G.isProbabilityMeasure_avgMeasure z hr
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  refine .of_bound hw.aestronglyMeasurable C ((G.ae_avgMeasure_iff z hr).2 ?_)
  filter_upwards [ae_restrict_mem (G.measurableSet_cyl z r)] with y hy
    using hC y (subset_closure hy)

/-- The polynomials are bounded on the unit cylinder. -/
private theorem memLp_kinFun (s : ℝ≥0∞) (v : ParabCoeff d) :
    MemLp (kinFun d v) s ((kinetic d).avgMeasure (kinetic d).origin 1) := by
  refine memLp_avgMeasure_of_continuous (contDiff_kinPoly (n := 0) (z := 0)).continuous one_pos
    ((isBounded_ball (x := 0) (r := 2)).subset fun y (hy : y ∈ cyl 0 1) ↦ ?_) s
  obtain ⟨h1, h2, h3, h4⟩ := mem_cyl.1 hy
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at h1 h2 h3 h4
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A polynomial is determined by its values on the unit cylinder. -/
private theorem eq_zero_of_kinFun_ae_eq_zero (v : ParabCoeff d)
    (h : kinFun d v =ᵐ[(kinetic d).avgMeasure (kinetic d).origin 1] 0) : v = 0 := by
  have h1 := Measure.eqOn_of_ae_eq ((CylinderGeometry.ae_avgMeasure_iff _ one_pos).1 h)
    (contDiff_kinPoly (n := 0) (z := 0)).continuous.continuousOn continuousOn_const
    (cyl_subset_closure_interior 0 1)
  refine eq_zero_of_parabFun_ae_eq_zero v ((CylinderGeometry.ae_avgMeasure_iff _ one_pos).2 ?_)
  filter_upwards [ae_restrict_mem ((parabolic d).measurableSet_cyl _ _)] with q hq
  exact h1 (x := (q.1, 0, q.2)) (mem_cyl_zero_of_mem_cylinder hq)

/-- The composition of a polynomial with a Galilean scaling. -/
private theorem kinFun_comp_map (v : ParabCoeff d) (z : Phase d) (r : ℝ) :
    ∃ w, kinFun d v ∘ (kinetic d).map z r = kinFun d w :=
  ⟨((parabPoly 0 v.1.1 v.1.2.1 v.1.2.2.val v.2 (z.1, z.2.2), r • (v.1.2.1 + v.1.2.2.val z.2.2),
    r ^ 2 • v.1.2.2), r ^ 2 * v.2), funext fun y ↦
      congrFun (parabFun_comp_map v (z.1, z.2.2) r) (y.1, y.2.2)⟩

/-- The growth of the coefficients under a dilation. -/
private theorem kinFun_comp_map_origin (v : ParabCoeff d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ w, kinFun d v ∘ (kinetic d).map (kinetic d).origin r = kinFun d w ∧
      ‖v‖ ≤ r ^ (-2 : ℝ) * ‖w‖ :=
  ⟨((v.1.1, r • v.1.2.1, r ^ 2 • v.1.2.2), r ^ 2 * v.2), funext fun y ↦
    congrFun (parabFun_comp_map_origin v r) (y.1, y.2.2),
    norm_parabCoeff_le v hr hr1⟩

/-- The **approximation space of polynomials of kinetic degree two**. -/
def kineticQuadraticSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (kinetic d) s 2 := by
  refine ApproximationSpace.ofLinearMap (V := ParabCoeff d) hs (kinFun d) ?_ ?_ ?_ ?_
  exacts [memLp_kinFun s, eq_zero_of_kinFun_ae_eq_zero, fun v z r _ ↦ kinFun_comp_map v z r,
    fun v _ hr hr1 ↦ kinFun_comp_map_origin v hr hr1]

/-- The elements of the space are the polynomials with a symmetric `B`, for any center `z`. -/
theorem mem_kineticQuadraticSpace {s : ℝ≥0∞} {hs : 1 ≤ s} {p : Phase d → ℝ} (z : Phase d) :
    p ∈ (kineticQuadraticSpace d hs).carrier ↔
      ∃ c l B a, (∀ v w, B v w = B w v) ∧ p = kinPoly z c l B a := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, _, _, v.1.2.2.property, funext fun y ↦
      congrFun (parabPoly_eq_parabPoly v.1.2.2.property (z.1, z.2.2)) (y.1, y.2.2)⟩
  · rintro ⟨c, l, B, a, hB, rfl⟩
    exact ⟨((parabPoly (z.1, z.2.2) c l B a 0, l + B (0 - z.2.2), ⟨B, hB⟩), a),
      funext fun y ↦ (congrFun (parabPoly_eq_parabPoly hB 0) (y.1, y.2.2)).symm⟩

/-- The affine functions `c + l(v)` of the velocity. -/
def velocityAffineFun (d : ℕ) :
    ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →ₗ[ℝ] Phase d → ℝ where
  toFun v y := spaceAffineFun d v (y.1, y.2.2)
  map_add' v w := by rw [map_add]; rfl
  map_smul' b v := by rw [map_smul]; rfl

/-- Affine functions of the velocity as polynomials of kinetic degree two. -/
private theorem velocityAffineFun_eq_kinFun (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) :
    velocityAffineFun d v = kinFun d ((v.1, v.2, 0), 0) :=
  funext fun y ↦ congrFun (spaceAffineFun_eq_parabFun v) (y.1, y.2.2)

/-- An affine function of the velocity is determined by its values on the unit cylinder. -/
theorem eq_zero_of_velocityAffineFun_ae_eq_zero (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (h : velocityAffineFun d v =ᵐ[volume.restrict (cyl 0 1)] 0) : v = 0 := by
  have h1 := eq_zero_of_kinFun_ae_eq_zero _ (velocityAffineFun_eq_kinFun v ▸
    ((kinetic d).ae_avgMeasure_iff 0 one_pos).2 h)
  exact Prod.ext (congrArg (fun w ↦ w.1.1) h1) (congrArg (fun w ↦ w.1.2.1) h1)

/-- The composition of an affine function of the velocity with a Galilean scaling. -/
theorem velocityAffineFun_comp_map (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
    (z : Phase d) (r : ℝ) : velocityAffineFun d v ∘ (kinetic d).map z r =
      velocityAffineFun d (v.1 + v.2 z.2.2, r • v.2) :=
  funext fun y ↦ congrFun (spaceAffineFun_comp_map v (z.1, z.2.2) r) (y.1, y.2.2)

/-- The growth of the coefficients of an affine function of the velocity under a dilation. -/
theorem velocityAffineFun_comp_map_zero (v : ℝ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ w, velocityAffineFun d v ∘ (kinetic d).map 0 r = velocityAffineFun d w ∧
      ‖v‖ ≤ r ^ (-1 : ℝ) * ‖w‖ := by
  refine ⟨_, velocityAffineFun_comp_map v 0 r, ?_⟩
  simpa using norm_affineCoeff_le v.1 v.2 hr hr1

/-- The **approximation space of affine functions of the velocity** on kinetic cylinders. -/
def kineticAffineSpace (d : ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    ApproximationSpace (kinetic d) s 1 :=
  ApproximationSpace.ofLinearMap hs (velocityAffineFun d)
    (fun v ↦ velocityAffineFun_eq_kinFun v ▸ memLp_kinFun s _)
    (fun v h ↦ eq_zero_of_velocityAffineFun_ae_eq_zero v
      (((kinetic d).ae_avgMeasure_iff 0 one_pos).1 h))
    (fun v z r _ ↦ ⟨_, velocityAffineFun_comp_map v z r⟩)
    fun v _ hr hr1 ↦ velocityAffineFun_comp_map_zero v hr hr1

/-- Polynomials of degree one. -/
theorem kinPoly_zero_zero (z : Phase d) (c : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    kinPoly z c l 0 0 = fun y ↦ c + l (y.2.2 - z.2.2) := by
  ext y
  simp [kinPoly, parabPoly, quadPoly]

/-- The elements of the space are the functions `c + l(v − v₀)`, for any center `z`. -/
theorem mem_kineticAffineSpace {s : ℝ≥0∞} {hs : 1 ≤ s} {p : Phase d → ℝ} (z : Phase d) :
    p ∈ (kineticAffineSpace d hs).carrier ↔ ∃ c l, p = kinPoly z c l 0 0 := by
  simp only [kinPoly_zero_zero]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨c, l, h⟩ := (mem_parabolicAffineSpace (hs := hs) (z.1, z.2.2)).1 ⟨v, rfl⟩
    exact ⟨c, l, funext fun y ↦ congrFun h (y.1, y.2.2)⟩
  · rintro ⟨c, l, rfl⟩
    obtain ⟨v, h⟩ := (mem_parabolicAffineSpace (hs := hs) (z.1, z.2.2)).2 ⟨c, l, rfl⟩
    exact ⟨v, funext fun y ↦ congrFun h (y.1, y.2.2)⟩

/-- **The coefficients of a polynomial of kinetic degree two** are bounded by its size on a
cylinder. -/
theorem exists_kinPoly_coeff_le (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Phase d) (r N c a : ℝ) (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), 0 < r →
      (∀ v v', B v v' = B v' v) → (∀ y ∈ cyl z r, |kinPoly z c l B a y| ≤ N) →
      |c| ≤ K * N ∧ r * ‖l‖ ≤ K * N ∧ r ^ 2 * ‖B‖ ≤ K * N ∧ r ^ 2 * |a| ≤ K * N := by
  obtain ⟨K, hK, h⟩ := exists_parabolic_coeff_le d (s := ⊤) le_top
  refine ⟨K, hK, fun z r N c a l B hr hB hN ↦ ?_⟩
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (self_mem_cyl z hr))
  have h1 : eLpNorm (parabPoly (z.1, z.2.2) c l B a) ⊤ ((parabolic d).avgMeasure (z.1, z.2.2) r) ≤
      ENNReal.ofReal N := by
    refine CylinderGeometry.eLpNorm_avgMeasure_le_of_ae_bound (G := parabolic d) hr
      continuous_parabPoly.aestronglyMeasurable
      (ae_restrict_of_forall_mem ((parabolic d).measurableSet_cyl _ _) fun q hq ↦ ?_)
    obtain ⟨⟨h2, h3⟩, h4⟩ : q ∈ cylinder (z.1, z.2.2) r := hq
    refine hN (q.1, z.2.1 + (q.1 - z.1) • z.2.2, q.2) (mem_cyl.2 ⟨h2, h3, ?_, ?_⟩)
    · simpa using pow_pos hr 3
    · exact mem_ball_iff_norm.1 h4
  have h2 := (h (z.1, z.2.2) r c a l B hr hB).trans (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  simpa only [max_le_iff, and_assoc] using h2

/-- **Comparison of the coefficients at two points.** If polynomials with the centers `z` and
`w ∈ Q_r(z)` approximate `f` on `Q_{2r}(z)` and on `Q_r(w)` with the errors `M` and `M'`, then the
differences of their first and second-order coefficients are bounded by `M + M'`. -/
theorem exists_kinPoly_coeff_sub_le (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z w : Phase d) (r M M' c a c' a' : ℝ) (f : Phase d → ℝ)
      (l l' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (B B' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      w ∈ cyl z r → (∀ v v', B v v' = B v' v) → (∀ v v', B' v v' = B' v' v) →
      (∀ y ∈ cyl z (2 * r), |f y - kinPoly z c l B a y| ≤ M) →
      (∀ y ∈ cyl w r, |f y - kinPoly w c' l' B' a' y| ≤ M') →
      r * ‖l + B (w.2.2 - z.2.2) - l'‖ ≤ K * (M + M') ∧ r ^ 2 * ‖B - B'‖ ≤ K * (M + M') := by
  obtain ⟨K, hK, h⟩ := exists_kinPoly_coeff_le d
  refine ⟨K, hK, fun z w r M M' c a c' a' f l l' B B' hw hB hB' hz hw' ↦ ?_⟩
  have hr : 0 < r := (norm_nonneg _).trans_lt (mem_cyl.1 hw).2.2.2
  have h1 : kinPoly z c l B a = kinPoly w (kinPoly z c l B a w) (l + B (w.2.2 - z.2.2)) B a :=
    funext fun y ↦ congrFun (parabPoly_eq_parabPoly hB (w.1, w.2.2)) (y.1, y.2.2)
  have h2 := h w r (M + M') (kinPoly z c l B a w - c') (a - a') (l + B (w.2.2 - z.2.2) - l')
    (B - B') hr (fun v v' ↦ by simp only [sub_apply, hB v v', hB' v v']) fun y hy ↦ by
      rw [← kinPoly_sub, ← h1, Pi.sub_apply]
      refine (abs_sub_le _ (f y) _).trans (add_le_add ?_ (hw' y hy))
      rw [abs_sub_comm]
      exact hz y (cyl_subset_cyl_two_mul hw hy)
  exact ⟨h2.2.1, h2.2.2.1⟩

end EllipticRegularity.Kinetic

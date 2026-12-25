import PDE.Background.CalculusMeasureTheory.GraphHausdorffMeasure.R3HausdorffNormalization

/-!
# THE AREA FORMULA FOR A C1 GRAPH OVER ℝ² AND THE AREA OF THE SPHERE

EVERY THEOREM IS FULLY PROVEN -- no sorries, no axioms beyond Mathlib.
This module (with its imports) provides the whole planar development, namespace
`GraphAreaFull`:
* `R3GraphMeasureBasic` : the setup (`E2`, `E3`, `graphMap`, `graph`, `jac`, `closedSquare`)
  and the area formula, derived from the ℝᵐ version (`GeneralizedGraphFull.area_formula` in
  `RnGraphHausdorffMeasure`, specialized to `m = 2`);
* `R3HausdorffNormalization` : the isodiametric inequality via Steiner symmetrization
  (paper Thm 4.1) and the identification mu_H[2] = (4/pi) volume on the plane
  (paper Thm 5.1), resolving Mathlib's `proof_wanted` normalization constant in dimension 2;
* this file : the area of the sphere.

Headline results:
* `area_formula` : the paper's Theorem 1.1,
    mu_HE[2] (Graph f U) = integral over U of sqrt(1 + |Df|^2);
* `sphere_area_unit` : mu_HE[2] (sphere 0 1) = 4 pi;
* `sphere_area` : mu_HE[2] (sphere x r) = 4 pi r^2;
* `sphere_hausdorffMeasure_unit` : mu_H[2] (sphere 0 1) = 16.
-/

noncomputable section

open MeasureTheory Measure Module Matrix Set
open scoped RealInnerProductSpace ENNReal NNReal Real

namespace GraphAreaFull

/-
# Application: the area of the sphere is 4π

    μHE[2] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4π,

`μHE[2]` being the geometrically-normalized (= the paper's ℋ²)
2-dimensional Hausdorff measure.  In the raw gauge normalization this
reads `μH[2](S²) = 16` (end of the file; that one statement — and only
that one — depends on the π/4 normalization constant of
`GraphArea.Normalization`).

Strategy: split the sphere into the two open hemispherical caps and the
equator.  Each open cap is an isometric copy of the graph of
`z ↦ √(1 − |z|²)` over the *open* unit disk — C¹ there, gradient blows
up at the boundary but the area integral `∫_D (1−|z|²)^{-1/2} = 2π`
converges, and `area_formula` holds for arbitrary open `U` with no
boundedness assumptions precisely so that this needs no extra argument.
The equator is a Lipschitz circle, hence `μHE[2]`-null.
-/




/-- Euclidean ℝ³ in its standard `EuclideanSpace` form. -/
abbrev E3' : Type := EuclideanSpace ℝ (Fin 3)

/-! ## The explicit isometry `E3 ≃ E3'`

Needed because the graph machinery lives on the ℓ²-product
`E3 = WithLp 2 (E2 × ℝ)` while the sphere naturally lives in
`EuclideanSpace ℝ (Fin 3)`.  Coordinates must be tracked explicitly
(an abstract isometry would not identify the caps with graphs), so we
build it from the concatenated orthonormal basis. -/

/-- The standard orthonormal basis of `ℝ` (as a 1-element family). -/
def onbR : OrthonormalBasis (Fin 1) ℝ ℝ :=
  (Module.Basis.singleton (Fin 1) ℝ).toOrthonormalBasis (by
    constructor
    · intro i
      simp [Module.Basis.singleton_apply]
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij)

@[simp] lemma onbR_apply (i : Fin 1) : onbR i = 1 := by
  have h1 : onbR.toBasis = Module.Basis.singleton (Fin 1) ℝ :=
    Module.Basis.toBasis_toOrthonormalBasis _ _
  have h2 : onbR.toBasis i = Module.Basis.singleton (Fin 1) ℝ i := by rw [h1]
  rw [OrthonormalBasis.coe_toBasis] at h2
  rw [h2, Module.Basis.singleton_apply]

/-- The coordinate isometry `E3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`,
`(z, t) ↦ (z 0, z 1, t)`: concatenate the standard bases of `E2` and
`ℝ` (`OrthonormalBasis.prod`) and take coordinates
(`OrthonormalBasis.repr`, the content of paper Lem 6.2). -/
def toE3' : E3 ≃ₗᵢ[ℝ] E3' :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).prod onbR).reindex finSumFinEquiv).repr

/-- `toE3'` in coordinates. -/
@[simp] lemma toE3'_apply (z : E2) (t : ℝ) :
    toE3' (WithLp.toLp 2 (z, t)) = WithLp.toLp 2 ![z 0, z 1, t] := by
  -- Inner products against the concatenated basis compute coordinates.
  have hsplit : ∀ (a : E2) (s : ℝ) (b : E2) (u : ℝ),
      (inner ℝ (WithLp.toLp 2 (a, s) : E3) (WithLp.toLp 2 (b, u)) : ℝ)
        = inner ℝ a b + u * s := fun a s b u => rfl
  have hip : ∀ (m : Fin 2) (x : E2),
      (inner ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ) m) x : ℝ) = x m :=
    fun m x => ((EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply x m).symm
  apply PiLp.ext
  intro i
  show (((EuclideanSpace.basisFun (Fin 2) ℝ).prod onbR).reindex
      finSumFinEquiv).repr (WithLp.toLp 2 (z, t)) i = _
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.reindex_apply]
  fin_cases i
  · have h0 : finSumFinEquiv.symm (⟨0, by norm_num⟩ : Fin (2 + 1)) = Sum.inl 0 := by decide
    rw [h0, OrthonormalBasis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl]
    show (inner ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) z + t * 0 : ℝ) = z 0
    rw [hip 0 z]
    ring
  · have h1 : finSumFinEquiv.symm (⟨1, by norm_num⟩ : Fin (2 + 1)) = Sum.inl 1 := by decide
    rw [h1, OrthonormalBasis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl]
    show (inner ℝ ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) z + t * 0 : ℝ) = z 1
    rw [hip 1 z]
    ring
  · have h2 : finSumFinEquiv.symm (⟨2, by norm_num⟩ : Fin (2 + 1)) = Sum.inr 0 := by decide
    rw [h2, OrthonormalBasis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr]
    show (inner ℝ (0 : E2) z + t * onbR 0 : ℝ) = t
    rw [inner_zero_left, onbR_apply]
    ring

/-! ## The cap as a graph -/

/-- The open unit disk in the plane. -/
def unitDisk : Set E2 := Metric.ball 0 1

lemma isOpen_unitDisk : IsOpen unitDisk := Metric.isOpen_ball

/-- The hemisphere function `f(z) = √(1 − |z|²)`. -/
def capFun (z : E2) : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)

/-- `capFun` is C¹ on the *open* disk (the gradient blows up at the
boundary, which is why the main theorem was proved for arbitrary open
`U` with possibly-unbounded gradient). -/
lemma contDiffOn_capFun : ContDiffOn ℝ 1 capFun unitDisk := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hz1 : ‖z‖ < 1 := by simpa [unitDisk] using hz
  have hne : (1 : ℝ) - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  exact (Real.contDiffAt_sqrt hne).comp z
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt)

/-- The derivative of the hemisphere function on the open disk:
`∇f(z) = -z/√(1-|z|²)` as a continuous linear functional. -/
lemma hasFDerivAt_capFun {z : E2} (hz : z ∈ unitDisk) :
    HasFDerivAt capFun ((-(1 / Real.sqrt (1 - ‖z‖ ^ 2))) • innerSL ℝ z) z := by
  have hz1 : ‖z‖ < 1 := by simpa [unitDisk] using hz
  have hpos : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hspos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasFDerivAt (fun w : E2 => ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ z) z := by
    simpa using (hasFDerivAt_id z).norm_sq
  have hg : HasFDerivAt (fun w : E2 => 1 - ‖w‖ ^ 2) (-((2 : ℕ) • innerSL ℝ z)) z :=
    h1.const_sub 1
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hg
  have heq : (1 / (2 * Real.sqrt (1 - ‖z‖ ^ 2))) • (-((2 : ℕ) • innerSL ℝ z))
      = (-(1 / Real.sqrt (1 - ‖z‖ ^ 2))) • innerSL ℝ z := by
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  rw [heq] at h2
  exact h2

/-- The Jacobian of the hemisphere graph:
`J(z) = √(1 + |∇f|²) = 1/√(1 − |z|²)` on the open disk. -/
lemma jac_capFun {z : E2} (hz : z ∈ unitDisk) :
    jac capFun z = 1 / Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := by simpa [unitDisk] using hz
  have hpos : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hspos : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hderiv := (hasFDerivAt_capFun hz).fderiv
  have hnorm : ‖fderiv ℝ capFun z‖ = ‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [hderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    ring
  unfold jac
  rw [hnorm]
  have hkey : 1 + (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2
      = (1 / Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 := by
    have hs2 : Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
    field_simp
    linarith
  rw [hkey, Real.sqrt_sq (by positivity)]

/-- The (improper, but ℝ≥0∞-valued) cap area integral:
`∫_D (1 − |z|²)^{-1/2} dz = 2π`, by polar coordinates and the
fundamental theorem of calculus for the improper integral
`∫₀¹ r(1−r²)^{-1/2} dr = 1`. -/
lemma lintegral_jac_capFun :
    ∫⁻ z in unitDisk, ENNReal.ofReal (jac capFun z)
      = ENNReal.ofReal (2 * Real.pi) := by
  -- Step 0: the elementary 1-D improper integral `∫₀¹ r/√(1-r²) dr = 1`,
  -- by the fundamental theorem of calculus with antiderivative `-√(1-r²)`.
  have hderiv : ∀ r ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => -Real.sqrt (1 - t ^ 2))
        (r / Real.sqrt (1 - r ^ 2)) r := by
    intro r hr
    have hpos : (0:ℝ) < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hspos := Real.sqrt_pos.mpr hpos
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_sub 1)
    have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp r h1
    have h3 := h2.neg
    have heq : -(1 / (2 * Real.sqrt (1 - r ^ 2)) * -(2 * r))
        = r / Real.sqrt (1 - r ^ 2) := by
      field_simp
    simpa only [Function.comp_def, Pi.neg_def, heq] using h3
  have hcont : ContinuousOn (fun t : ℝ => -Real.sqrt (1 - t ^ 2)) (Set.Icc 0 1) := by
    fun_prop
  have hnonneg : ∀ r ∈ Set.Ioo (0:ℝ) 1, 0 ≤ r / Real.sqrt (1 - r ^ 2) := by
    intro r hr
    exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
  have hIoo : IntegrableOn (fun r : ℝ => r / Real.sqrt (1 - r ^ 2))
      (Set.Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg).mono_set
      Set.Ioo_subset_Ioc_self
  have hval : ∫ r in (0:ℝ)..1, r / Real.sqrt (1 - r ^ 2) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
      (fun x hx => (hderiv x hx).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hIoo)]
    norm_num
  have hr_int : ∫⁻ r in Set.Ioo (0:ℝ) 1,
      ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) = 1 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIoo
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnonneg))]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, hval, ENNReal.ofReal_one]
  -- Step 1: replace the integrand by its explicit form on the disk.
  have hcong : ∫⁻ z in unitDisk, ENNReal.ofReal (jac capFun z)
      = ∫⁻ z in unitDisk, ENNReal.ofReal (1 / Real.sqrt (1 - ‖z‖ ^ 2)) := by
    refine setLIntegral_congr_fun isOpen_unitDisk.measurableSet ?_
    intro z hz
    exact congrArg ENNReal.ofReal (jac_capFun hz)
  -- Step 2: transport to `ℝ × ℝ` by the volume-preserving coordinate map.
  set Fm : (ℝ × ℝ) ≃ᵐ E2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) with hFmdef
  have hFm : MeasurePreserving Fm volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        (volume : Measure (ℝ × ℝ)) volume := by
      have h := measurePreserving_finTwoArrow (volume : Measure ℝ)
      rw [← volume_pi, ← volume_eq_prod] at h
      exact h.symm
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp h1
  have hnormsq : ∀ p : ℝ × ℝ, ‖(Fm p : E2)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    intro p
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hpre : Fm ⁻¹' unitDisk = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
    ext p
    simp only [Set.mem_preimage, unitDisk, Metric.mem_ball, dist_zero_right,
      Set.mem_setOf_eq]
    constructor
    · intro h
      have h2 : ‖(Fm p : E2)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (Fm p : E2)]
      rw [hnormsq] at h2
      exact h2
    · intro h
      nlinarith [norm_nonneg (Fm p : E2), hnormsq p]
  have hDmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [hcong, ← hFm.setLIntegral_comp_preimage_emb Fm.measurableEmbedding, hpre]
  have hcong2 : ∫⁻ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1},
      ENNReal.ofReal (1 / Real.sqrt (1 - ‖(Fm p : E2)‖ ^ 2))
      = ∫⁻ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1},
        ENNReal.ofReal (1 / Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2))) := by
    refine setLIntegral_congr_fun hDmeas ?_
    intro p _
    exact congrArg (fun t : ℝ => ENNReal.ofReal (1 / Real.sqrt (1 - t))) (hnormsq p)
  rw [hcong2]
  -- Step 3: polar coordinates.
  rw [← lintegral_indicator hDmeas, ← lintegral_comp_polarCoord_symm]
  have htarget_eq : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}.indicator
        (fun q => ENNReal.ofReal (1 / Real.sqrt (1 - (q.1 ^ 2 + q.2 ^ 2))))
        (polarCoord.symm p))
      = ∫⁻ p in polarCoord.target,
        (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q => ENNReal.ofReal (q.1 / Real.sqrt (1 - q.1 ^ 2))) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro p hp
    have hp1 : (0:ℝ) < p.1 := hp.1
    have hsymm : polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have h := Real.sin_sq_add_cos_sq p.2
      nlinarith [h]
    by_cases hlt : p.1 < 1
    · have hm1 : ((p.1 * Real.cos p.2, p.1 * Real.sin p.2) : ℝ × ℝ)
          ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
        show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 < 1
        rw [hsq]
        nlinarith
      have hm2 : p ∈ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨hp1, hlt⟩, hp.2⟩
      simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hsymm,
        smul_eq_mul]
      rw [← ENNReal.ofReal_mul hp1.le]
      congr 1
      rw [hsq, mul_one_div]
    · have hm1 : ((p.1 * Real.cos p.2, p.1 * Real.sin p.2) : ℝ × ℝ)
          ∉ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
        intro hmem
        rw [Set.mem_setOf_eq, hsq] at hmem
        exact hlt (by nlinarith)
      have hm2 : p ∉ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        intro hmem
        exact hlt hmem.1.2
      simp only [hsymm, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
        smul_zero]
  rw [htarget_eq, setLIntegral_indicator (by measurability)]
  have hint : (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) ∩ polarCoord.target
      = Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    apply Set.inter_eq_left.mpr
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  rw [hint]
  -- Step 4: Fubini for the product set; the angular integral contributes 2π.
  have hmeas1 : Measurable fun r : ℝ => ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) := by
    measurability
  rw [volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by measurability)]
  calc ∫⁻ r in Set.Ioo (0:ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2))
      = ∫⁻ r in Set.Ioo (0:ℝ) 1,
          ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)) * ENNReal.ofReal (2 * Real.pi) := by
        refine lintegral_congr fun r => ?_
        rw [setLIntegral_const, Real.volume_Ioo]
        congr 2
        ring
    _ = (∫⁻ r in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (r / Real.sqrt (1 - r ^ 2)))
          * ENNReal.ofReal (2 * Real.pi) := lintegral_mul_const _ hmeas1
    _ = ENNReal.ofReal (2 * Real.pi) := by rw [hr_int, one_mul]

/-! ## Splitting the sphere -/

/-- The open upper hemispherical cap. -/
def upperCap : Set E3' := {ω | ‖ω‖ = 1 ∧ 0 < ω 2}

/-- The open lower hemispherical cap. -/
def lowerCap : Set E3' := {ω | ‖ω‖ = 1 ∧ ω 2 < 0}

/-- The equator. -/
def equator : Set E3' := {ω | ‖ω‖ = 1 ∧ ω 2 = 0}

/-- The sphere splits into the two open caps and the equator
(trichotomy on the last coordinate). -/
lemma sphere_eq_union :
    Metric.sphere (0 : E3') 1 = upperCap ∪ lowerCap ∪ equator := by
  ext ω
  simp only [mem_sphere_zero_iff_norm, upperCap, lowerCap, equator,
    Set.mem_union, Set.mem_setOf_eq]
  constructor
  · intro h
    rcases lt_trichotomy (ω 2) 0 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr ⟨h, h2⟩
    · exact Or.inl (Or.inl ⟨h, h2⟩)
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h

lemma upperCap_disjoint_lowerCap : Disjoint upperCap lowerCap := by
  rw [Set.disjoint_left]
  rintro ω ⟨-, h⟩ ⟨-, h'⟩
  exact absurd h (asymm h')

/-- The lower cap is Borel: intersection of the (closed) unit sphere
with an open half-space. -/
lemma measurableSet_lowerCap : MeasurableSet lowerCap := by
  have hset : lowerCap = Metric.sphere (0 : E3') 1 ∩ {ω : E3' | ω 2 < 0} := by
    ext ω
    simp [lowerCap]
  have hm : Measurable fun ω : E3' => ω 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable :
      Measurable fun ω : E3' => ω 2)
  rw [hset]
  exact Metric.isClosed_sphere.measurableSet.inter (measurableSet_lt hm measurable_const)

/-- The upper cap is exactly the image of the graph of `capFun` over
the open disk under the coordinate isometry. -/
lemma image_graph_capFun : toE3' '' graph capFun unitDisk = upperCap := by
  ext ω
  constructor
  · rintro ⟨-, ⟨z, hz, rfl⟩, rfl⟩
    have hz1 : ‖z‖ < 1 := by simpa [unitDisk] using hz
    have hpos : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have himg : toE3' (graphMap capFun z)
        = WithLp.toLp 2 ![z 0, z 1, capFun z] := toE3'_apply z (capFun z)
    rw [himg]
    constructor
    · -- unit norm
      have hsq : ‖(WithLp.toLp 2 ![z 0, z 1, capFun z] : E3')‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hz2 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hcap2 : capFun z ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
        show z 0 ^ 2 + z 1 ^ 2 + capFun z ^ 2 = 1
        linarith
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    · -- positive height
      show (0 : ℝ) < _
      have : (WithLp.toLp 2 ![z 0, z 1, capFun z] : E3') 2 = capFun z := rfl
      rw [this]
      exact Real.sqrt_pos.mpr hpos
  · rintro ⟨hn, hpos⟩
    set z : E2 := WithLp.toLp 2 ![ω 0, ω 1] with hzdef
    have hz0 : z 0 = ω 0 := rfl
    have hz1 : z 1 = ω 1 := rfl
    have hsum : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hn
      simp only [one_pow] at h
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
      exact h
    have hznorm : ‖z‖ ^ 2 = 1 - ω 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz0, hz1]
      linarith
    have hzball : z ∈ unitDisk := by
      rw [unitDisk, Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg z, pow_pos hpos 2]
    have hcap : capFun z = ω 2 := by
      rw [capFun, hznorm, show (1 : ℝ) - (1 - ω 2 ^ 2) = ω 2 ^ 2 by ring,
        Real.sqrt_sq hpos.le]
    refine ⟨graphMap capFun z, ⟨z, hzball, rfl⟩, ?_⟩
    rw [show graphMap capFun z = WithLp.toLp 2 (z, capFun z) from rfl,
      toE3'_apply, hz0, hz1, hcap]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

/-- The equator is `μHE[2]`-null: it is contained in the image of the
compact interval `[-π, π]` under the Lipschitz circle curve
`θ ↦ (cos θ, sin θ, 0)`. -/
lemma equator_null : μHE[2] equator = 0 := by
  set γ : ℝ → E3' := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] with hγdef
  -- The circle curve is √2-Lipschitz (coordinatewise 1-Lipschitz).
  have hlip : LipschitzWith (⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ : ℝ≥0) γ := by
    apply LipschitzWith.of_dist_le_mul
    intro θ θ'
    have hc : dist (Real.cos θ) (Real.cos θ') ≤ dist θ θ' := by
      simpa using Real.lipschitzWith_cos.dist_le_mul θ θ'
    have hs : dist (Real.sin θ) (Real.sin θ') ≤ dist θ θ' := by
      simpa using Real.lipschitzWith_sin.dist_le_mul θ θ'
    rw [hγdef, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have hcoord0 : dist ((WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3') 0)
        ((WithLp.toLp 2 ![Real.cos θ', Real.sin θ', 0] : E3') 0)
        = dist (Real.cos θ) (Real.cos θ') := rfl
    have hcoord1 : dist ((WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3') 1)
        ((WithLp.toLp 2 ![Real.cos θ', Real.sin θ', 0] : E3') 1)
        = dist (Real.sin θ) (Real.sin θ') := rfl
    have hcoord2 : dist ((WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : E3') 2)
        ((WithLp.toLp 2 ![Real.cos θ', Real.sin θ', 0] : E3') 2) = 0 := by
      show dist (0 : ℝ) 0 = 0
      simp
    rw [hcoord0, hcoord1, hcoord2]
    have hb : dist (Real.cos θ) (Real.cos θ') ^ 2 + dist (Real.sin θ) (Real.sin θ') ^ 2
        + (0:ℝ) ^ 2 ≤ 2 * dist θ θ' ^ 2 := by
      nlinarith [(dist_nonneg : (0:ℝ) ≤ dist (Real.cos θ) (Real.cos θ')),
        (dist_nonneg : (0:ℝ) ≤ dist (Real.sin θ) (Real.sin θ')),
        (dist_nonneg : (0:ℝ) ≤ dist θ θ')]
    calc Real.sqrt (dist (Real.cos θ) (Real.cos θ') ^ 2
          + dist (Real.sin θ) (Real.sin θ') ^ 2 + (0:ℝ) ^ 2)
        ≤ Real.sqrt (2 * dist θ θ' ^ 2) := Real.sqrt_le_sqrt hb
      _ = Real.sqrt 2 * dist θ θ' := by
          rw [show (2:ℝ) * dist θ θ' ^ 2 = (Real.sqrt 2 * dist θ θ') ^ 2 by
            linear_combination (-(dist θ θ' ^ 2))
              * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
          exact Real.sqrt_sq (by positivity)
  -- Every equator point is `γ (arg)` of the corresponding complex number.
  have hsub : equator ⊆ γ '' Set.Icc (-Real.pi) Real.pi := by
    rintro ω ⟨hn, h2⟩
    have hsum : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hn
      simp only [one_pow] at h
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
      exact h
    set c : ℂ := ⟨ω 0, ω 1⟩ with hcdef
    have hnormc : ‖c‖ = 1 := by
      have h1 : ‖c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        linear_combination hsum - ω 2 * h2
      rw [← Real.sqrt_sq (norm_nonneg c), h1, Real.sqrt_one]
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnormc
      norm_num at hnormc
    refine ⟨Complex.arg c, ⟨(Complex.neg_pi_lt_arg c).le, Complex.arg_le_pi c⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · show Real.cos (Complex.arg c) = ω 0
      rw [Complex.cos_arg hc0, hnormc]
      simp [hcdef]
    · show Real.sin (Complex.arg c) = ω 1
      rw [Complex.sin_arg, hnormc]
      simp [hcdef]
    · show (0 : ℝ) = ω 2
      exact h2.symm
  refine measure_mono_null hsub (euclideanHausdorff_two_image_null
    hlip.lipschitzOnWith ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- The two caps have equal area: the reflection
`ω ↦ (ω 0, ω 1, −(ω 2))` is a linear isometry of `E3'` exchanging
them. -/
lemma measure_lowerCap_eq_upperCap : μHE[2] lowerCap = μHE[2] upperCap := by
  -- The reflection in the third coordinate.
  set ρ : E3' ≃ₗᵢ[ℝ] E3' := LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = 2 then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ) with hρdef
  have hρ2 : ∀ ω : E3', ρ ω 2 = -(ω 2) := by
    intro ω
    rw [hρdef, LinearIsometryEquiv.piLpCongrRight_apply]
    simp
  have hρ01 : ∀ (ω : E3') (i : Fin 3), i ≠ 2 → ρ ω i = ω i := by
    intro ω i hi
    rw [hρdef, LinearIsometryEquiv.piLpCongrRight_apply]
    simp [hi]
  have himg : ρ '' upperCap = lowerCap := by
    ext ω
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      refine ⟨by rw [LinearIsometryEquiv.norm_map]; exact hw1, ?_⟩
      rw [hρ2]
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨ρ ω, ⟨?_, ?_⟩, ?_⟩
      · rw [LinearIsometryEquiv.norm_map]; exact h1
      · rw [hρ2]; linarith
      · -- ρ is an involution
        apply PiLp.ext
        intro i
        by_cases hi : i = 2
        · subst hi; rw [hρ2, hρ2]; ring
        · rw [hρ01 _ _ hi, hρ01 _ _ hi]
  rw [← himg, ρ.isometry.euclideanHausdorffMeasure_image]

/-! ## The main computation -/

/-- **The area of the unit sphere is 4π** (in the paper's / geometric
normalization ℋ² = `μHE[2]`).

The assembly below is *complete*: every remaining gap is in the
supporting lemmas above. -/
theorem sphere_area_unit :
    μHE[2] (Metric.sphere (0 : E3') 1) = ENNReal.ofReal (4 * Real.pi) := by
  have hsplit : μHE[2] (Metric.sphere (0 : E3') 1)
      = μHE[2] upperCap + μHE[2] lowerCap := by
    rw [sphere_eq_union]
    exact measure_split_two upperCap_disjoint_lowerCap measurableSet_lowerCap
      equator_null
  have hupper : μHE[2] upperCap = ENNReal.ofReal (2 * Real.pi) := by
    rw [← image_graph_capFun,
      area_formula_of_isometry isOpen_unitDisk contDiffOn_capFun
        toE3'.isometry]
    exact lintegral_jac_capFun
  have hlower : μHE[2] lowerCap = ENNReal.ofReal (2 * Real.pi) := by
    rw [measure_lowerCap_eq_upperCap, hupper]
  rw [hsplit, hupper, hlower,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The sphere of radius `r` has area `4πr²`: rescale by the homothety
centered at `x` (which multiplies `μHE[2]` by `r²`) and translate. -/
theorem sphere_area (x : E3') {r : ℝ} (hr : 0 < r) :
    μHE[2] (Metric.sphere x r) = ENNReal.ofReal (4 * Real.pi * r ^ 2) := by
  -- `sphere x r` is the homothety image of `sphere x 1`.
  have himg : Metric.sphere x r = AffineMap.homothety x r '' Metric.sphere x 1 := by
    ext ω
    simp only [Metric.mem_sphere, Set.mem_image]
    constructor
    · intro h
      refine ⟨AffineMap.homothety x r⁻¹ ω, ?_, ?_⟩
      · rw [AffineMap.homothety_apply, dist_eq_norm]
        simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, h]
        field_simp
      · rw [AffineMap.homothety_apply, AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
    · rintro ⟨y, hy, rfl⟩
      rw [AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, ← dist_eq_norm, hy, mul_one]
  -- `sphere x 1` is a translate of the unit sphere.
  have htrans : Metric.sphere x 1 = (fun w : E3' => x + w) '' Metric.sphere 0 1 := by
    ext ω
    simp only [Metric.mem_sphere, Set.mem_image]
    constructor
    · intro h
      refine ⟨ω - x, ?_, by rw [add_comm, sub_add_cancel]⟩
      rw [dist_zero_right, ← dist_eq_norm]
      exact h
    · rintro ⟨w, hw, rfl⟩
      rw [dist_eq_norm]
      simpa using hw
  have hiso : Isometry (fun w : E3' => x + w) :=
    Isometry.of_dist_eq fun a b => dist_add_left x a b
  rw [himg, MeasureTheory.euclideanHausdorffMeasure_homothety_image 2 x hr.ne',
    htrans, hiso.euclideanHausdorffMeasure_image, sphere_area_unit]
  -- `‖r‖₊² • 4π = 4πr²` in `ℝ≥0∞`.
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow, ← enorm_eq_nnnorm,
    Real.enorm_eq_ofReal_abs, abs_of_pos hr,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The same statement in Mathlib's raw gauge normalization:
`μH[2](S²) = 16` — the `π/4` of `euclideanHausdorffMeasure_two_eq`
(paper §§4–5) exactly cancels the `4π`.  Unlike everything above, this
depends on the normalization constant (`GraphArea.Normalization`). -/
theorem sphere_hausdorffMeasure_unit :
    μH[2] (Metric.sphere (0 : E3') 1) = 16 := by
  have h := sphere_area_unit
  rw [euclideanHausdorffMeasure_two_eq, Measure.smul_apply, smul_eq_mul] at h
  have hne : ENNReal.ofReal (Real.pi / 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h16 : ENNReal.ofReal (Real.pi / 4) * 16 = ENNReal.ofReal (4 * Real.pi) := by
    rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp (h.trans h16.symm)

end GraphAreaFull

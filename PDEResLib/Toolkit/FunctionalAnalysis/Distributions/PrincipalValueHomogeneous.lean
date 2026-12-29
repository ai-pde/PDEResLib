import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.HomogeneousDistributions
import PDEResLib.Toolkit.MeasureTheory.Integrals.PolarCoordinates

/-!
# Principal value of a homogeneous kernel of degree `−d` with vanishing spherical mean

Let `E` be a real normed space of dimension `d ≥ 1` with an additive Haar measure `volume`, and let
`f : E → ℝ` be continuous on `E ∖ {0}`, homogeneous of degree `−d`
(`f (r • x) = r^{−d} f x` for `r > 0`, `x ≠ 0`) and with vanishing spherical mean
`∫_{S} f dσ = 0`, where `σ = volume.toSphere` is Mathlib's surface measure on the unit sphere
(`σ s = d · volume ((0,1) • s)`, which is the usual surface measure up to normalisation).

Main results (namespace `Distrib.PVHomogeneous`):

* `integrable_of_toSphere_mul` — integrability in polar coordinates for product functions
  `G (r u) = g u h r` (the integral identity is
  `PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi`);
* `setIntegral_abs_annulus` — identity (2): `∫_{ε<|x|≤a} |f| = (∫_S |f|) log (a/ε)`;
* `setIntegral_annulus_eq_zero` — identity (3): `∫_{ε<|x|≤a} f = 0`;
* `not_integrableAtFilter_nhds_zero` — if `f ≠ 0` somewhere off the origin, `f` is not locally
  integrable near `0`;
* `tendsto_truncated` — existence of the principal value
  `lim_{ε↓0} ∫_{|x|>ε} f φ = pvValue f φ` for every test function `φ`;
* `pvDist f … : Dist E` — the principal-value distribution `⟨PV f, φ⟩`, with the continuity
  estimate `abs_pvDist_le` (a seminorm estimate on test functions supported in `closedBall 0 K`),
  `pvDist_apply_of_notMem_tsupport` (agreement with `f` away from the origin) and
  `isHomogeneous_pvDist` (homogeneity of degree `−d`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Distrib.PVHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

local notation "dim" => Module.finrank ℝ

/-! ### Polar coordinates for product functions -/

/-- Integrability in polar coordinates for product functions. -/
theorem integrable_of_toSphere_mul (G : E → ℝ) (g : sphere (0 : E) 1 → ℝ) (h : ℝ → ℝ)
    (hG : ∀ (u : sphere (0 : E) 1) (r : ℝ), 0 < r → G (r • (u : E)) = g u * h r)
    (hg : Integrable g (volume : Measure E).toSphere)
    (hh : IntegrableOn (fun r : ℝ ↦ r ^ (dim E - 1) * h r) (Ioi (0 : ℝ))) :
    Integrable G (volume : Measure E) := by
  have hh' : Integrable (fun r : Ioi (0 : ℝ) ↦ h r.val) (Measure.volumeIoiPow (dim E - 1)) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi] at hh
    simp only [Measure.volumeIoiPow]
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hh.congr (Eventually.of_forall fun r ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (pow_nonneg r.property.out.le _)]
  have hprod : Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g p.1 * h p.2.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (dim E - 1))) :=
    hg.mul_prod hh'
  rw [← (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)] at hprod
  rw [← restrict_compl_singleton (μ := (volume : Measure E)) 0, ← IntegrableOn,
    integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  set p := homeomorphUnitSphereProd E x with hp
  have h1 : (p.2.val • (p.1 : E)) = (x : E) := by
    have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
    rwa [homeomorphUnitSphereProd_symm_apply_coe] at this
  have := hG p.1 p.2.val p.2.property
  rw [h1] at this
  exact this.symm

/-! ### Homogeneous functions of degree `−d` -/

/-- The set `{x | ε < ‖x‖ ≤ a}` (an annulus). -/
def annulus (ε a : ℝ) : Set E := {x : E | ε < ‖x‖ ∧ ‖x‖ ≤ a}

omit [FiniteDimensional ℝ E] [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedSpace ℝ E] in
/-- `annulus (E := E) ε a` is measurable. -/
theorem measurableSet_annulus (ε a : ℝ) : MeasurableSet (annulus (E := E) ε a) := by
  unfold annulus
  rw [ofPred_and]
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

omit [FiniteDimensional ℝ E] [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedSpace ℝ E] in
/-- `{x : E | ε < ‖x‖}` is measurable. -/
theorem measurableSet_gtNorm (ε : ℝ) : MeasurableSet {x : E | ε < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ E] [MeasureSpace E] in
/-- `(u : E)` is nonzero. -/
theorem sphere_coe_ne_zero (u : sphere (0 : E) 1) : (u : E) ≠ 0 :=
  ne_zero_of_mem_sphere one_ne_zero u

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- If `0 ≤ r`, then the norm of `r • (u : E)` equals `r`. -/
theorem norm_smul_sphere (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • (u : E)‖ = r := by
  rw [norm_smul_of_nonneg hr, mem_sphere_zero_iff_norm.mp u.property, mul_one]

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- The radial factor: `r^{d−1} · r^{−d} = r⁻¹` for `r > 0`. -/
theorem pow_mul_rpow_neg_dim {r : ℝ} (hr : 0 < r) :
    r ^ (dim E - 1) * r ^ (-(dim E : ℝ)) = r⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k, dim E = k + 1 :=
    ⟨dim E - 1, (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))).symm⟩
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, hk, Nat.add_sub_cancel, pow_succ]
  field_simp

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- Homogeneity evaluated at a point of the unit sphere: `F (r • u) = r^{−d} F u`. -/
theorem hom_smul_sphere {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x)
    (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    F (r • (u : E)) = r ^ (-(dim E : ℝ)) * F u :=
  hhom r hr u (sphere_coe_ne_zero u)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- `|F|` is homogeneous of degree `−d` whenever `F` is. -/
theorem abs_hom {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x) :
    ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → |F (r • x)| = r ^ (-(dim E : ℝ)) * |F x| := by
  intro r hr x hx
  rw [hhom r hr x hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ E] [MeasureSpace E] in
/-- The restriction of `F` to the unit sphere is continuous. -/
theorem continuous_sphereRestrict {F : E → ℝ} (hfc : ContinuousOn F {0}ᶜ) :
    Continuous (fun u : sphere (0 : E) 1 ↦ F u) :=
  hfc.comp_continuous continuous_subtypeVal fun u ↦ sphere_coe_ne_zero u

omit [Nontrivial E] in
/-- The restriction of `F` to the unit sphere is integrable for the surface measure. -/
theorem integrable_sphereRestrict {F : E → ℝ} (hfc : ContinuousOn F {0}ᶜ) :
    Integrable (fun u : sphere (0 : E) 1 ↦ F u) (volume : Measure E).toSphere :=
  integrableOn_univ.mp
    ((continuous_sphereRestrict hfc).continuousOn.integrableOn_compact isCompact_univ)

omit [Nontrivial E] in
/-- A function continuous away from `0` is integrable on the unit sphere. -/
theorem integrable_abs_sphereRestrict {F : E → ℝ} (hfc : ContinuousOn F {0}ᶜ) :
    Integrable (fun u : sphere (0 : E) 1 ↦ |F u|) (volume : Measure E).toSphere :=
  (integrable_sphereRestrict hfc).abs

/-- A function continuous off the origin is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_of_continuousOn_compl_zero {F : E → ℝ}
    (hfc : ContinuousOn F {0}ᶜ) : AEStronglyMeasurable F (volume : Measure E) := by
  have := hfc.aestronglyMeasurable (μ := (volume : Measure E))
    (measurableSet_singleton (0 : E)).compl
  rwa [restrict_compl_singleton] at this

/-- **Identity (2)/(3) in general form**: for `F` homogeneous of degree `−d` and `0 < ε ≤ a`,
`∫_{ε<|x|≤a} F = (∫_S F dσ) · log (a/ε)`. -/
theorem setIntegral_annulus_of_hom {F : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → F (r • x) = r ^ (-(dim E : ℝ)) * F x)
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε ≤ a) :
    ∫ x in annulus ε a, F x =
      (∫ u : sphere (0 : E) 1, F u ∂(volume : Measure E).toSphere) * Real.log (a / ε) := by
  have ha : 0 < a := lt_of_lt_of_le hε hεa
  rw [← integral_indicator (measurableSet_annulus ε a)]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume ((annulus ε a).indicator F)
    (fun u ↦ F u) ((Ioc ε a).indicator fun r ↦ r ^ (-(dim E : ℝ)))]
  · congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) * (Ioc ε a).indicator (fun r ↦ r ^ (-(dim E : ℝ))) r
        = ∫ r in Ioi (0 : ℝ), (Ioc ε a).indicator (fun r ↦ r⁻¹) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioc ε a
          · simp only [indicator_of_mem hmem]
            exact pow_mul_rpow_neg_dim hr'
          · simp [indicator_of_notMem hmem]
      _ = ∫ r in Ioc ε a, r⁻¹ := by
          have hI : Ioi (0 : ℝ) ∩ Ioc ε a = Ioc ε a :=
            inter_eq_right.mpr fun r hr ↦ lt_trans hε hr.1
          rw [setIntegral_indicator measurableSet_Ioc, hI]
      _ = Real.log (a / ε) := by
          rw [← intervalIntegral.integral_of_le hεa, integral_inv_of_pos hε ha]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioc ε a
    · have hx : r • (u : E) ∈ annulus ε a := by
        change ε < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ a
        rw [hn]; exact hmem
      rw [indicator_of_mem hx, indicator_of_mem hmem, hom_smul_sphere hhom u hr, mul_comm]
    · have hx : r • (u : E) ∉ annulus ε a := by
        change ¬ (ε < ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ a)
        rw [hn]; exact hmem
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-- **Identity (2)**: `∫_{ε<|x|≤a} |f| = (∫_S |f| dσ) · log (a/ε)`. -/
theorem setIntegral_abs_annulus {f : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε ≤ a) :
    ∫ x in annulus ε a, |f x| =
      (∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * Real.log (a / ε) :=
  setIntegral_annulus_of_hom (F := fun x ↦ |f x|) (abs_hom hhom) hε hεa

/-- **Identity (3)**: under the zero-mean assumption, `∫_{ε<|x|≤a} f = 0`. -/
theorem setIntegral_annulus_eq_zero {f : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    {ε a : ℝ} (hε : 0 < ε) (hεa : ε ≤ a) :
    ∫ x in annulus ε a, f x = 0 := by
  rw [setIntegral_annulus_of_hom hhom hε hεa, hmean, zero_mul]

/-- The dominating function `|f x| ‖x‖` is integrable on `closedBall 0 a`, with
`∫_{|x|≤a} |f x| ‖x‖ = (∫_S |f| dσ) · a` (identity (6)). -/
theorem integrableOn_abs_mul_norm_closedBall {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (a : ℝ) :
    IntegrableOn (fun x : E ↦ |f x| * ‖x‖) (closedBall 0 a) := by
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine integrable_of_toSphere_mul _ (fun u ↦ |f u|)
    ((Ioc 0 a).indicator fun r ↦ r ^ (-(dim E : ℝ)) * r) ?_ (integrable_abs_sphereRestrict hfc) ?_
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioc 0 a
    · have hx : r • (u : E) ∈ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact hmem.2
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn,
        abs_hom hhom r hr u (sphere_coe_ne_zero u)]
      ring
    · have hx : r • (u : E) ∉ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact fun h ↦ hmem ⟨hr, h⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]
  · have : IntegrableOn ((Ioc (0 : ℝ) a).indicator fun _ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
    refine this.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr' : 0 < r := hr
    by_cases hmem : r ∈ Ioc 0 a
    · simp only [indicator_of_mem hmem, ← mul_assoc, pow_mul_rpow_neg_dim hr']
      rw [inv_mul_cancel₀ hr'.ne']
    · simp [indicator_of_notMem hmem]

/-- If `∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x` and `0 < a`, then
`∫ x in closedBall (0 : E) a, |f x| * ‖x‖` equals `(∫ u : sphere (0 : E) 1, |f u| ∂(volume :
Measure E).toSphere) * a`. -/
theorem setIntegral_abs_mul_norm_closedBall {f : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    {a : ℝ} (ha : 0 < a) :
    ∫ x in closedBall (0 : E) a, |f x| * ‖x‖ =
      (∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * a := by
  rw [← integral_indicator measurableSet_closedBall]
  rw [PDEResLib.integral_eq_integral_toSphere_mul_integral_Ioi volume
    ((closedBall (0 : E) a).indicator fun x ↦ |f x| * ‖x‖)
    (fun u ↦ |f u|) ((Ioc 0 a).indicator fun r ↦ r ^ (-(dim E : ℝ)) * r)]
  · congr 1
    calc ∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) *
          (Ioc 0 a).indicator (fun r ↦ r ^ (-(dim E : ℝ)) * r) r
        = ∫ r in Ioi (0 : ℝ), (Ioc 0 a).indicator (fun _ ↦ (1 : ℝ)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          have hr' : 0 < r := hr
          by_cases hmem : r ∈ Ioc 0 a
          · simp only [indicator_of_mem hmem, ← mul_assoc, pow_mul_rpow_neg_dim hr']
            rw [inv_mul_cancel₀ hr'.ne']
          · simp [indicator_of_notMem hmem]
      _ = ∫ _ in Ioc (0 : ℝ) a, (1 : ℝ) := by
          have hI : Ioi (0 : ℝ) ∩ Ioc 0 a = Ioc 0 a := inter_eq_right.mpr fun r hr ↦ hr.1
          rw [setIntegral_indicator measurableSet_Ioc, hI]
      _ = a := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul, sub_zero, mul_one]
  · intro u r hr
    have hn : ‖r • (u : E)‖ = r := norm_smul_sphere u hr.le
    by_cases hmem : r ∈ Ioc 0 a
    · have hx : r • (u : E) ∈ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact hmem.2
      rw [indicator_of_mem hx, indicator_of_mem hmem, hn,
        abs_hom hhom r hr u (sphere_coe_ne_zero u)]
      ring
    · have hx : r • (u : E) ∉ closedBall (0 : E) a := by
        rw [mem_closedBall_zero_iff, hn]; exact fun h ↦ hmem ⟨hr, h⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hmem, mul_zero]

/-! ### Non-integrability near the origin (part (i)) -/

omit [Nontrivial E] in
/-- If `f ≠ 0` somewhere off the origin, the spherical integral of `|f|` is positive. -/
theorem integral_abs_sphere_pos {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hne : ∃ x : E, x ≠ 0 ∧ f x ≠ 0) :
    0 < ∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere := by
  obtain ⟨x, hx, hfx⟩ := hne
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have hu : f u ≠ 0 := by
    intro h0
    apply hfx
    have hxu : x = ‖x‖ • (u : E) := by
      change x = ‖x‖ • (‖x‖⁻¹ • x)
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [hxu, hom_smul_sphere hhom u hn, h0, mul_zero]
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ |f u|) :=
    (continuous_sphereRestrict hfc).abs
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ abs_nonneg _)
    (integrable_abs_sphereRestrict hfc)]
  exact hcont.isOpen_support.measure_pos _ ⟨u, by simpa [Function.mem_support] using hu⟩

/-- **Part (i)**: unless `f ≡ 0` off the origin, `f` is not integrable on any ball
`ball 0 a`, `a > 0`. -/
theorem not_integrableOn_ball {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hne : ∃ x : E, x ≠ 0 ∧ f x ≠ 0) {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn f (ball (0 : E) a) := by
  intro hint
  set c := ∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere with hc
  have hcpos : 0 < c := integral_abs_sphere_pos hfc hhom hne
  set B := ∫ x in ball (0 : E) a, |f x| with hB
  have hB0 : 0 ≤ B := integral_nonneg fun x ↦ abs_nonneg _
  have habs : IntegrableOn (fun x ↦ |f x|) (ball (0 : E) a) := hint.abs
  -- the truncated integrals are bounded by `B`
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ a / 2 → c * Real.log ((a / 2) / ε) ≤ B := by
    intro ε hε hεa
    rw [← setIntegral_abs_annulus hhom hε hεa]
    refine setIntegral_mono_set habs (Eventually.of_forall fun x ↦ abs_nonneg _)
      (Eventually.of_forall fun x hx ↦ ?_)
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hx.2 (by linarith)
  -- choose `ε` so that `c log((a/2)/ε) = B + c`
  set ε := (a / 2) * Real.exp (-(B / c + 1)) with hεdef
  have hexp : 0 < Real.exp (-(B / c + 1)) := Real.exp_pos _
  have hε : 0 < ε := by positivity
  have hεa : ε ≤ a / 2 := by
    have : Real.exp (-(B / c + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ B / c := div_nonneg hB0 hcpos.le
      linarith)
    calc ε = (a / 2) * Real.exp (-(B / c + 1)) := rfl
      _ ≤ (a / 2) * 1 := by gcongr
      _ = a / 2 := mul_one _
  have hlog : Real.log ((a / 2) / ε) = B / c + 1 := by
    rw [hεdef, show (a / 2) / ((a / 2) * Real.exp (-(B / c + 1))) = (Real.exp (-(B / c + 1)))⁻¹ by
      field_simp, ← Real.exp_neg, Real.log_exp, neg_neg]
  have := hbound ε hε hεa
  rw [hlog] at this
  have : c * (B / c + 1) = B + c := by field_simp
  linarith

/-- **Part (i)** (filter form): `f` is not locally integrable at the origin, i.e. there is no
neighbourhood of `0` on which `f` is integrable. -/
theorem not_integrableAtFilter_nhds_zero {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hne : ∃ x : E, x ≠ 0 ∧ f x ≠ 0) :
    ¬ IntegrableAtFilter f (𝓝 (0 : E)) (volume : Measure E) := by
  rintro ⟨s, hs, hint⟩
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact not_integrableOn_ball hfc hhom hne ha (hint.mono_set hball)

/-! ### Truncated integrals and the principal value -/

/-- The truncated integral `∫_{|x|>ε} f φ`. -/
noncomputable def truncated (f φ : E → ℝ) (ε : ℝ) : ℝ := ∫ x in {x : E | ε < ‖x‖}, f x * φ x

/-- The right-hand side of (7) for the cut-off radius `a`:
`∫_{|x|≤a} f (φ − φ(0)) + ∫_{|x|>a} f φ`. -/
noncomputable def pvValueAt (f φ : E → ℝ) (a : ℝ) : ℝ :=
  (∫ x in closedBall (0 : E) a, f x * (φ x - φ 0)) + ∫ x in {x : E | a < ‖x‖}, f x * φ x

/-- The principal value `⟨PV f, φ⟩` (formula (7) with `a = 1`). -/
noncomputable def pvValue (f φ : E → ℝ) : ℝ := pvValueAt f φ 1

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] in
/-- `f ψ` is integrable on `{|x| > ε}` for `ψ` continuous with compact support. -/
theorem integrableOn_mul_gtNorm {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ) {ψ : E → ℝ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun x ↦ f x * ψ x) {x : E | ε < ‖x‖} := by
  set K := tsupport ψ ∩ {x : E | ε ≤ ‖x‖} with hKdef
  have hKc : IsCompact K :=
    (hψs : IsCompact (tsupport ψ)).inter_right (isClosed_le continuous_const continuous_norm)
  have hKsub : K ⊆ {0}ᶜ := fun x hx h0 ↦ by
    have h : ε ≤ ‖x‖ := hx.2
    rw [mem_singleton_iff.mp h0, norm_zero] at h
    exact absurd h (not_le.mpr hε)
  have hcont : ContinuousOn (fun x ↦ f x * ψ x) K := (hfc.mono hKsub).mul hψc.continuousOn
  have hK : IntegrableOn (fun x ↦ f x * ψ x) K := hcont.integrableOn_compact hKc
  refine hK.of_forall_sdiff_eq_zero (measurableSet_gtNorm ε) fun x hx ↦ ?_
  have hxs : x ∉ tsupport ψ := fun h ↦ hx.2 ⟨h, by
    change ε ≤ ‖x‖
    exact le_of_lt hx.1⟩
  rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]

omit [Nontrivial E] in
/-- `f` is integrable on every annulus `{ε < |x| ≤ a}`, `ε > 0`. -/
theorem integrableOn_annulus {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ) {ε : ℝ} (hε : 0 < ε)
    (a : ℝ) : IntegrableOn f (annulus ε a) := by
  set K := {x : E | ε ≤ ‖x‖ ∧ ‖x‖ ≤ a} with hKdef
  have hKclosed : IsClosed K := by
    have : K = {x : E | ε ≤ ‖x‖} ∩ {x : E | ‖x‖ ≤ a} := ofPred_and
    rw [this]
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKb : Bornology.IsBounded K :=
    (isBounded_closedBall (x := (0 : E)) (r := a)).subset fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKb
  have hKsub : K ⊆ {0}ᶜ := fun x hx h0 ↦ by
    have h : ε ≤ ‖x‖ := hx.1
    rw [mem_singleton_iff.mp h0, norm_zero] at h
    exact absurd h (not_le.mpr hε)
  exact ((hfc.mono hKsub).integrableOn_compact hKc).mono_set fun x hx ↦ ⟨hx.1.le, hx.2⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- **Mean-value estimate (5)**: `|φ x − φ 0| ≤ M ‖x‖` on `closedBall 0 a` when
`‖∇φ‖ ≤ M` there. -/
theorem abs_sub_le_of_fderiv_bound {φ : E → ℝ} (hφ : Differentiable ℝ φ) {a M : ℝ}
    (hM : ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ φ y‖ ≤ M) {x : E}
    (hx : x ∈ closedBall (0 : E) a) : |φ x - φ 0| ≤ M * ‖x‖ := by
  have h0 : (0 : E) ∈ closedBall (0 : E) a := by
    rw [mem_closedBall_zero_iff, norm_zero]
    exact (norm_nonneg x).trans (mem_closedBall_zero_iff.mp hx)
  have := (convex_closedBall (0 : E) a).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hφ y) hM h0 hx
  rwa [sub_zero, Real.norm_eq_abs] at this

/-- `f (φ − φ(0))` is integrable on `closedBall 0 a` (domination (6)). -/
theorem integrableOn_mul_sub_closedBall {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) {a M : ℝ}
    (hM : ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ φ y‖ ≤ M) :
    IntegrableOn (fun x ↦ f x * (φ x - φ 0)) (closedBall (0 : E) a) := by
  have hdom := (integrableOn_abs_mul_norm_closedBall hfc hhom a).const_mul M
  refine Integrable.mono' hdom ?_ ?_
  · exact ((aestronglyMeasurable_of_continuousOn_compl_zero hfc).restrict).mul
      ((hφ.continuous.sub continuous_const).aestronglyMeasurable.restrict)
  · refine (ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |f x| * |φ x - φ 0| ≤ |f x| * (M * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_of_fderiv_bound hφ hM hx) (abs_nonneg _)
      _ = M * (|f x| * ‖x‖) := by ring

/-- The estimate `|∫_{|x|≤ε} f (φ − φ(0))| ≤ M (∫_S |f| dσ) ε` for `0 < ε ≤ a`. -/
theorem abs_setIntegral_mul_sub_closedBall_le {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) {a M ε : ℝ}
    (hM : ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ φ y‖ ≤ M) (hε : 0 < ε) (hεa : ε ≤ a) :
    |∫ x in closedBall (0 : E) ε, f x * (φ x - φ 0)| ≤
      M * ((∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * ε) := by
  have hsub : closedBall (0 : E) ε ⊆ closedBall 0 a := closedBall_subset_closedBall hεa
  have hM' : ∀ y ∈ closedBall (0 : E) ε, ‖fderiv ℝ φ y‖ ≤ M := fun y hy ↦ hM y (hsub hy)
  have hdom := (integrableOn_abs_mul_norm_closedBall hfc hhom ε).const_mul M
  rw [← Real.norm_eq_abs]
  calc ‖∫ x in closedBall (0 : E) ε, f x * (φ x - φ 0)‖
      ≤ ∫ x in closedBall (0 : E) ε, M * (|f x| * ‖x‖) := by
        refine norm_integral_le_of_norm_le hdom
          ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |f x| * |φ x - φ 0| ≤ |f x| * (M * ‖x‖) :=
              mul_le_mul_of_nonneg_left (abs_sub_le_of_fderiv_bound hφ hM' hx) (abs_nonneg _)
          _ = M * (|f x| * ‖x‖) := by ring
    _ = M * ((∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * ε) := by
        rw [integral_const_mul, setIntegral_abs_mul_norm_closedBall hhom hε]

/-- **Identity (4)**: for `0 < ε ≤ a`,
`∫_{|x|>ε} f φ = ∫_{ε<|x|≤a} f (φ − φ(0)) + ∫_{|x|>a} f φ`. -/
theorem truncated_eq_split {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    {φ : E → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) {ε a : ℝ} (hε : 0 < ε)
    (hεa : ε ≤ a) :
    truncated f φ ε =
      (∫ x in annulus ε a, f x * (φ x - φ 0)) + ∫ x in {x : E | a < ‖x‖}, f x * φ x := by
  have hunion : {x : E | ε < ‖x‖} = annulus ε a ∪ {x : E | a < ‖x‖} := by
    ext x
    simp only [annulus, mem_ofPred_eq, mem_union]
    constructor
    · intro h
      by_cases hxa : ‖x‖ ≤ a
      · exact Or.inl ⟨h, hxa⟩
      · exact Or.inr (not_le.mp hxa)
    · rintro (h | h)
      · exact h.1
      · exact lt_of_le_of_lt hεa h
  have hdisj : Disjoint (annulus ε a) {x : E | a < ‖x‖} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx' (not_lt.mpr hx.2)
  have hint := integrableOn_mul_gtNorm hfc hφc hφs hε
  have hint1 : IntegrableOn (fun x ↦ f x * φ x) (annulus ε a) :=
    hint.mono_set fun x hx ↦ hx.1
  have hint2 : IntegrableOn (fun x ↦ f x * φ x) {x : E | a < ‖x‖} :=
    hint.mono_set fun x hx ↦ lt_of_le_of_lt hεa hx
  have hintf : IntegrableOn f (annulus ε a) := integrableOn_annulus hfc hε a
  have hu : ∫ x in annulus ε a ∪ {x : E | a < ‖x‖}, f x * φ x =
      (∫ x in annulus ε a, f x * φ x) + ∫ x in {x : E | a < ‖x‖}, f x * φ x :=
    setIntegral_union hdisj (measurableSet_gtNorm a) hint1 hint2
  have hsub : ∫ x in annulus ε a, (f x * φ x - φ 0 * f x) =
      (∫ x in annulus ε a, f x * φ x) - ∫ x in annulus ε a, φ 0 * f x :=
    integral_sub hint1 (hintf.const_mul _)
  have hann : ∫ x in annulus ε a, f x * (φ x - φ 0) = ∫ x in annulus ε a, f x * φ x := by
    have hfun : (fun x ↦ f x * (φ x - φ 0)) = fun x ↦ f x * φ x - φ 0 * f x := by
      funext x; ring
    rw [hfun, hsub, integral_const_mul, setIntegral_annulus_eq_zero hhom hmean hε hεa, mul_zero,
      sub_zero]
  unfold truncated
  rw [hunion, hu, hann]

/-- The defect between the truncated integral and (7): for `0 < ε ≤ a`,
`∫_{|x|>ε} f φ − pvValueAt a = −∫_{|x|≤ε} f (φ − φ(0))`. -/
theorem truncated_sub_pvValueAt {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hφs : HasCompactSupport φ) {a M ε : ℝ}
    (hM : ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ φ y‖ ≤ M) (hε : 0 < ε) (hεa : ε ≤ a) :
    truncated f φ ε - pvValueAt f φ a = -∫ x in closedBall (0 : E) ε, f x * (φ x - φ 0) := by
  have hsplit := truncated_eq_split hfc hhom hmean hφ.continuous hφs hε hεa
  have hunion : closedBall (0 : E) a = closedBall 0 ε ∪ annulus ε a := by
    ext x
    simp only [mem_closedBall_zero_iff, annulus, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hxε : ‖x‖ ≤ ε
      · exact Or.inl hxε
      · exact Or.inr ⟨not_le.mp hxε, h⟩
    · rintro (h | h)
      · exact h.trans hεa
      · exact h.2
  have hdisj : Disjoint (closedBall (0 : E) ε) (annulus ε a) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx'.1 (not_lt.mpr (mem_closedBall_zero_iff.mp hx))
  have hint := integrableOn_mul_sub_closedBall hfc hhom hφ hM
  have hint1 : IntegrableOn (fun x ↦ f x * (φ x - φ 0)) (closedBall (0 : E) ε) :=
    hint.mono_set (closedBall_subset_closedBall hεa)
  have hint2 : IntegrableOn (fun x ↦ f x * (φ x - φ 0)) (annulus ε a) :=
    hint.mono_set fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2
  have hu : ∫ x in closedBall (0 : E) ε ∪ annulus ε a, f x * (φ x - φ 0) =
      (∫ x in closedBall (0 : E) ε, f x * (φ x - φ 0)) +
        ∫ x in annulus ε a, f x * (φ x - φ 0) :=
    setIntegral_union hdisj (measurableSet_annulus ε a) hint1 hint2
  unfold pvValueAt
  rw [hsplit, hunion, hu]
  ring

omit [Nontrivial E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- The derivative of a test function is bounded on every closed ball. -/
theorem exists_fderiv_bound (φ : TestFn E) (a : ℝ) :
    ∃ M : ℝ, ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ (φ : E → ℝ) y‖ ≤ M :=
  (isCompact_closedBall (0 : E) a).exists_bound_of_continuousOn
    ((φ.property.2.fderiv_right (m := ∞) le_rfl).continuous.continuousOn)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [MeasureSpace E] in
/-- A test function is differentiable. -/
theorem testFn_differentiable (φ : TestFn E) : Differentiable ℝ (φ : E → ℝ) :=
  φ.property.2.differentiable (by decide)

/-- **Existence of the principal value (7)** with an arbitrary cut-off radius `a > 0`:
`∫_{|x|>ε} f φ → pvValueAt f φ a` as `ε ↓ 0`. -/
theorem tendsto_truncated_at {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) {a : ℝ} (ha : 0 < a) :
    Tendsto (truncated f (φ : E → ℝ)) (𝓝[>] 0) (𝓝 (pvValueAt f (φ : E → ℝ) a)) := by
  obtain ⟨M, hM⟩ := exists_fderiv_bound φ a
  have hφd := testFn_differentiable φ
  set c := ∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere with hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε ↦ M * (c * ε)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT ha] with ε hε
    rw [truncated_sub_pvValueAt hfc hhom hmean hφd φ.property.1 hM hε.1 hε.2, norm_neg,
      Real.norm_eq_abs]
    exact abs_setIntegral_mul_sub_closedBall_le hfc hhom hφd hM hε.1 hε.2
  · have : Tendsto (fun ε : ℝ ↦ M * (c * ε)) (𝓝 0) (𝓝 (M * (c * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- **Existence of the principal value**: `lim_{ε↓0} ∫_{|x|>ε} f φ = pvValue f φ`. -/
theorem tendsto_truncated {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) :
    Tendsto (truncated f (φ : E → ℝ)) (𝓝[>] 0) (𝓝 (pvValue f (φ : E → ℝ))) :=
  tendsto_truncated_at hfc hhom hmean φ one_pos

/-- Formula (7) does not depend on the cut-off radius. -/
theorem pvValueAt_eq_pvValue {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) {a : ℝ} (ha : 0 < a) :
    pvValueAt f (φ : E → ℝ) a = pvValue f (φ : E → ℝ) :=
  tendsto_nhds_unique (tendsto_truncated_at hfc hhom hmean φ ha)
    (tendsto_truncated hfc hhom hmean φ)

/-! ### The principal-value distribution -/

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] in
/-- The truncated integral is additive in the test function. -/
theorem truncated_add {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ) {φ ψ : E → ℝ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) :
    truncated f (φ + ψ) ε = truncated f φ ε + truncated f ψ ε := by
  unfold truncated
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add (integrableOn_mul_gtNorm hfc hφc hφs hε)
    (integrableOn_mul_gtNorm hfc hψc hψs hε)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ E] in
/-- The truncated integral is homogeneous in the test function. -/
theorem truncated_smul (f φ : E → ℝ) (c ε : ℝ) :
    truncated f (c • φ) ε = c * truncated f φ ε := by
  unfold truncated
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

/-- **The principal-value distribution** `⟨PV f, φ⟩ = lim_{ε↓0} ∫_{|x|>ε} f φ`. -/
noncomputable def pvDist (f : E → ℝ) (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0) : Dist E where
  toFun φ := pvValue f (φ : E → ℝ)
  map_add' φ ψ := by
    have h1 := tendsto_truncated hfc hhom hmean (φ + ψ)
    have h2 := (tendsto_truncated hfc hhom hmean φ).add (tendsto_truncated hfc hhom hmean ψ)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change truncated f (φ : E → ℝ) ε + truncated f (ψ : E → ℝ) ε =
      truncated f ((φ : E → ℝ) + (ψ : E → ℝ)) ε
    rw [truncated_add hfc φ.property.2.continuous φ.property.1 ψ.property.2.continuous
      ψ.property.1 hε]
  map_smul' c φ := by
    have h1 := tendsto_truncated hfc hhom hmean (c • φ)
    have h2 := (tendsto_truncated hfc hhom hmean φ).const_mul c
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε _
    change c * truncated f (φ : E → ℝ) ε = truncated f (c • (φ : E → ℝ)) ε
    rw [truncated_smul]

/-- The principal value distribution, tested against `φ`, is the principal value integral. -/
theorem pvDist_apply {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0) (φ : TestFn E) :
    pvDist f hfc hhom hmean φ = pvValue f (φ : E → ℝ) := rfl

/-- **Continuity estimate (8), sharp form**: for test functions supported in `closedBall 0 K`
(`K ≥ 1`) with `|φ| ≤ M₀` and `‖∇φ‖ ≤ M₁` there,
`|⟨PV f, φ⟩| ≤ (∫_S |f| dσ) (M₁ + log K · M₀)`. -/
theorem abs_pvValue_le {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (φ : TestFn E) {K : ℝ} (hK : 1 ≤ K) (hsupp : tsupport (φ : E → ℝ) ⊆ closedBall 0 K)
    {M₀ M₁ : ℝ} (h0 : ∀ x ∈ closedBall (0 : E) K, |(φ : E → ℝ) x| ≤ M₀)
    (h1 : ∀ x ∈ closedBall (0 : E) K, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ M₁) :
    |pvValue f (φ : E → ℝ)| ≤
      (∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) *
        (M₁ + Real.log K * M₀) := by
  set c := ∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere with hc
  have hφd := testFn_differentiable φ
  have hsub : closedBall (0 : E) 1 ⊆ closedBall 0 K := closedBall_subset_closedBall hK
  have hM1 : ∀ y ∈ closedBall (0 : E) 1, ‖fderiv ℝ (φ : E → ℝ) y‖ ≤ M₁ :=
    fun y hy ↦ h1 y (hsub hy)
  have hA := abs_setIntegral_mul_sub_closedBall_le hfc hhom hφd hM1 one_pos le_rfl
  have houter : ∫ x in {x : E | 1 < ‖x‖}, f x * (φ : E → ℝ) x =
      ∫ x in annulus 1 K, f x * (φ : E → ℝ) x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gtNorm 1)
      (fun x hx ↦ hx.1) fun x hx ↦ ?_
    have hxK : x ∉ tsupport (φ : E → ℝ) := fun h ↦
      hx.2 ⟨hx.1, mem_closedBall_zero_iff.mp (hsupp h)⟩
    rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]
  have hintf : IntegrableOn f (annulus 1 K) := integrableOn_annulus hfc one_pos K
  have hB : |∫ x in annulus 1 K, f x * (φ : E → ℝ) x| ≤ M₀ * (c * Real.log (K / 1)) := by
    rw [hc, ← setIntegral_abs_annulus hhom one_pos hK, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hintf.abs.const_mul M₀)
      ((ae_restrict_mem (measurableSet_annulus 1 K)).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hxK : x ∈ closedBall (0 : E) K := mem_closedBall_zero_iff.mpr hx.2
    calc |f x| * |(φ : E → ℝ) x| ≤ |f x| * M₀ :=
          mul_le_mul_of_nonneg_left (h0 x hxK) (abs_nonneg _)
      _ = M₀ * |f x| := mul_comm _ _
  rw [div_one] at hB
  unfold pvValue pvValueAt
  rw [houter]
  calc |(∫ x in closedBall (0 : E) 1, f x * ((φ : E → ℝ) x - (φ : E → ℝ) 0)) +
          ∫ x in annulus 1 K, f x * (φ : E → ℝ) x|
      ≤ |∫ x in closedBall (0 : E) 1, f x * ((φ : E → ℝ) x - (φ : E → ℝ) 0)| +
          |∫ x in annulus 1 K, f x * (φ : E → ℝ) x| := abs_add_le _ _
    _ ≤ M₁ * (c * 1) + M₀ * (c * Real.log K) := add_le_add hA hB
    _ = c * (M₁ + Real.log K * M₀) := by ring

/-- **Continuity estimate (8)**: for test functions supported in `closedBall 0 K` (`K ≥ 1`),
`|⟨PV f, φ⟩| ≤ C_{f,K} (sup |φ| + sup ‖∇φ‖)` with `C_{f,K} = (∫_S |f| dσ)(1 + log K)`. -/
theorem abs_pvDist_le {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) {K : ℝ} (hK : 1 ≤ K) (hsupp : tsupport (φ : E → ℝ) ⊆ closedBall 0 K)
    {M₀ M₁ : ℝ} (h0 : ∀ x ∈ closedBall (0 : E) K, |(φ : E → ℝ) x| ≤ M₀)
    (h1 : ∀ x ∈ closedBall (0 : E) K, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ M₁) :
    |pvDist f hfc hhom hmean φ| ≤
      ((∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) * (1 + Real.log K)) *
        (M₀ + M₁) := by
  have h0K : (0 : E) ∈ closedBall (0 : E) K := mem_closedBall_self (by linarith)
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (h0 0 h0K)
  have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 h0K)
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have hc : 0 ≤ ∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [pvDist_apply]
  refine (abs_pvValue_le hfc hhom φ hK hsupp h0 h1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  nlinarith [mul_nonneg hlog hM1]

/-- **Agreement with `f` away from the origin**: if `0 ∉ supp φ`, then
`⟨PV f, φ⟩ = ∫ f φ`. -/
theorem pvValue_eq_integral_of_notMem_tsupport {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) (hφ : (0 : E) ∉ tsupport (φ : E → ℝ)) :
    pvValue f (φ : E → ℝ) = ∫ x, f x * (φ : E → ℝ) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport _).isOpen_compl 0 hφ
  have ha : 0 < r / 2 := by positivity
  have hvan : ∀ x ∈ closedBall (0 : E) (r / 2), (φ : E → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hball (by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) (by linarith)))
  have hφ0 : (φ : E → ℝ) 0 = 0 := hvan 0 (mem_closedBall_self ha.le)
  rw [← pvValueAt_eq_pvValue hfc hhom hmean φ ha]
  unfold pvValueAt
  have h1 : ∫ x in closedBall (0 : E) (r / 2), f x * ((φ : E → ℝ) x - (φ : E → ℝ) 0) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hvan x hx, hφ0, sub_zero, mul_zero]
  have h2 : ∫ x in {x : E | r / 2 < ‖x‖}, f x * (φ : E → ℝ) x = ∫ x, f x * (φ : E → ℝ) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx' : x ∈ closedBall (0 : E) (r / 2) := mem_closedBall_zero_iff.mpr (not_lt.mp hx)
    rw [hvan x hx', mul_zero]
  rw [h1, h2, zero_add]

/-- Against a test function supported away from `0`, the principal value is an ordinary integral. -/
theorem pvDist_apply_of_notMem_tsupport {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) (hφ : (0 : E) ∉ tsupport (φ : E → ℝ)) :
    pvDist f hfc hhom hmean φ = ∫ x, f x * (φ : E → ℝ) x :=
  pvValue_eq_integral_of_notMem_tsupport hfc hhom hmean φ hφ

/-! ### Homogeneity of degree `−d` -/

omit [Nontrivial E] in
/-- **Change of variables `x = r y` in the truncated integral (10)**:
`∫_{|x|>ε} f(x) φ(x/r) dx = ∫_{|y|>ε/r} f(y) φ(y) dy`. -/
theorem truncated_dilate {f : E → ℝ}
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (φ : E → ℝ) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    truncated f (fun x ↦ φ (r⁻¹ • x)) ε = truncated f φ (ε / r) := by
  unfold truncated
  set H : E → ℝ := {x : E | ε / r < ‖x‖}.indicator (fun y ↦ f y * φ y) with hH
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have hnorm : ∀ x : E, ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := fun x ↦ by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
  have key : ∀ x : E, {x : E | ε < ‖x‖}.indicator (fun x ↦ f x * φ (r⁻¹ • x)) x =
      r ^ (-(dim E : ℝ)) * H (r⁻¹ • x) := by
    intro x
    by_cases hx : ε < ‖x‖
    · have hx0 : x ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hx
        exact absurd hx (not_lt.mpr hε.le)
      have hx' : r⁻¹ • x ∈ {x : E | ε / r < ‖x‖} := by
        change ε / r < ‖r⁻¹ • x‖
        rw [hnorm, div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left hx hr'
      have hxm : x ∈ {x : E | ε < ‖x‖} := hx
      rw [indicator_of_mem hxm, hH, indicator_of_mem hx', hhom r⁻¹ hr' x hx0,
        Real.inv_rpow hr.le]
      have hne : r ^ (-(dim E : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      field_simp
    · have hx' : r⁻¹ • x ∉ {x : E | ε / r < ‖x‖} := by
        change ¬ (ε / r < ‖r⁻¹ • x‖)
        rw [hnorm, div_eq_inv_mul]
        exact fun h ↦ hx (lt_of_mul_lt_mul_left h hr'.le)
      have hxm : x ∉ {x : E | ε < ‖x‖} := hx
      rw [indicator_of_notMem hxm, hH, indicator_of_notMem hx', mul_zero]
  rw [← integral_indicator (measurableSet_gtNorm ε),
    ← integral_indicator (measurableSet_gtNorm (ε / r))]
  have hfun : (fun x ↦ {x : E | ε < ‖x‖}.indicator (fun x ↦ f x * φ (r⁻¹ • x)) x) =
      fun x ↦ r ^ (-(dim E : ℝ)) * H (r⁻¹ • x) := funext key
  rw [hfun, integral_const_mul, Measure.integral_comp_inv_smul volume H r, smul_eq_mul,
    abs_of_pos (pow_pos hr _), ← mul_assoc, Real.rpow_neg hr.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_pos hr _).ne', one_mul]

/-- The truncated integrals of the dilated test function `φ(·/r)` converge to `⟨PV f, φ⟩`. -/
theorem tendsto_truncated_dilateTest {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) {r : ℝ} (hr : 0 < r) :
    Tendsto (truncated f (dilateTest r hr.ne' φ : E → ℝ)) (𝓝[>] 0)
      (𝓝 (pvValue f (φ : E → ℝ))) := by
  have h1 : Tendsto (fun ε : ℝ ↦ ε / r) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Tendsto (fun ε : ℝ ↦ ε / r) (𝓝 0) (𝓝 (0 / r)) := tendsto_id.div_const r
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε hr
  have h2 := (tendsto_truncated hfc hhom hmean φ).comp h1
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change truncated f (φ : E → ℝ) (ε / r) = truncated f (fun x ↦ (φ : E → ℝ) (r⁻¹ • x)) ε
  rw [truncated_dilate hhom (φ : E → ℝ) hr hε]

/-- `⟨PV f, φ(·/r)⟩ = ⟨PV f, φ⟩` for every `r > 0`. -/
theorem pvValue_dilateTest {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    (φ : TestFn E) {r : ℝ} (hr : 0 < r) :
    pvValue f (dilateTest r hr.ne' φ : E → ℝ) = pvValue f (φ : E → ℝ) :=
  tendsto_nhds_unique (tendsto_truncated hfc hhom hmean _)
    (tendsto_truncated_dilateTest hfc hhom hmean φ hr)

/-- **Homogeneity (10)**: `PV f` is homogeneous of degree `−d`. -/
theorem isHomogeneous_pvDist {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0) :
    IsHomogeneous (-(dim E : ℝ)) (pvDist f hfc hhom hmean) := by
  intro r hr
  ext φ
  rw [pullbackScale_apply, LinearMap.smul_apply, smul_eq_mul]
  change r ^ (-(dim E : ℝ)) * pvValue f (dilateTest r hr.ne' φ : E → ℝ) =
    r ^ (-(dim E : ℝ)) * pvValue f (φ : E → ℝ)
  rw [pvValue_dilateTest hfc hhom hmean φ hr]

/-! ### Consequences for general compact supports -/

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] in
/-- If `ψ` is continuous with compact support and `0 ∉ supp ψ`, then `f ψ` is integrable on all
of `E` (the integral `∫ f ψ` in the agreement statement is a genuine Lebesgue integral). -/
theorem integrable_mul_of_notMem_tsupport {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ) {ψ : E → ℝ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψ : (0 : E) ∉ tsupport ψ) :
    Integrable (fun x ↦ f x * ψ x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport _).isOpen_compl 0 hψ
  refine (integrableOn_mul_gtNorm hfc hψc hψs (half_pos hr)).integrable_of_forall_notMem_eq_zero
    fun x hx ↦ ?_
  have hx' : x ∉ tsupport ψ :=
    hball (mem_ball_zero_iff.mpr (lt_of_le_of_lt (not_lt.mp hx) (half_lt_self hr)))
  rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

/-- **Continuity estimate (8) for an arbitrary compact set `K`**: there is a constant `C_{f,K}`
such that `|⟨PV f, φ⟩| ≤ C_{f,K} (sup_K |φ| + sup_K ‖∇φ‖)` for every test function `φ` supported
in `K` (the suprema are encoded by arbitrary bounds `M₀`, `M₁` valid on `K`). -/
theorem exists_abs_pvDist_le_of_isCompact {f : E → ℝ} (hfc : ContinuousOn f {0}ᶜ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 → f (r • x) = r ^ (-(dim E : ℝ)) * f x)
    (hmean : ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere = 0)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ φ : TestFn E, tsupport (φ : E → ℝ) ⊆ K → ∀ M₀ M₁ : ℝ,
      (∀ x ∈ K, |(φ : E → ℝ) x| ≤ M₀) → (∀ x ∈ K, ‖fderiv ℝ (φ : E → ℝ) x‖ ≤ M₁) →
      |pvDist f hfc hhom hmean φ| ≤ C * (M₀ + M₁) := by
  rcases K.eq_empty_or_nonempty with hKe | ⟨x₀, hx₀⟩
  · refine ⟨0, fun φ hsupp M₀ M₁ _ _ ↦ ?_⟩
    have hφ : φ = 0 := Subtype.ext (tsupport_eq_empty_iff.mp (eq_empty_of_subset hsupp hKe))
    rw [hφ, map_zero, abs_zero, zero_mul]
  · obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
    have hK1 : 1 ≤ max R 1 := le_max_right _ _
    have hKsub : K ⊆ closedBall 0 (max R 1) :=
      hR.trans (closedBall_subset_closedBall (le_max_left _ _))
    refine ⟨(∫ u : sphere (0 : E) 1, |f u| ∂(volume : Measure E).toSphere) *
      (1 + Real.log (max R 1)), fun φ hsupp M₀ M₁ h0 h1 ↦ ?_⟩
    have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (h0 x₀ hx₀)
    have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (h1 x₀ hx₀)
    refine abs_pvDist_le hfc hhom hmean φ hK1 (hsupp.trans hKsub) (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · by_cases hxK : x ∈ K
      · exact h0 x hxK
      · have hx : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxK (hsupp h)
        rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact hM0
    · by_cases hxK : x ∈ K
      · exact h1 x hxK
      · have hx : x ∉ tsupport (φ : E → ℝ) := fun h ↦ hxK (hsupp h)
        rw [(HasFDerivAt.of_notMem_tsupport ℝ hx).fderiv, norm_zero]
        exact hM1

end Distrib.PVHomogeneous

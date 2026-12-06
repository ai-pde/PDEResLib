import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Theorem2.Thm2Algebra
import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.Proposition5.Prop5Drift

/-!
# Theorem 2, helpers: BMO under affine maps, means over small cubes

* `setAverage_cube_affine` — `⨍_{B_ρ(c')} f(c + r y) dy = ⨍_{B_{rρ}(c + r c')} f`;
* `meanOsc_cube_affine`, `seminormOn_cube_affine_le` — the mean oscillation is invariant, so
  `‖f(c + r ·)‖_{BMO(B_ρ)} ≤ ‖f‖_{BMO(Ω)}` when `c + B_{rρ} ⊆ Ω`;
* `memBMOOn_cube_affine` — membership transfers;
* `enorm_setAverage_cube_sub_le` — `|f_{Q'} − f_Q| ≤ (|Q|/|Q'|) ‖f‖_{BMO(Q)}` for cubes `Q' ⊆ Q`;
* `enorm_setAverage_small_cube_le` — **means over small cubes**: for `Q' = cube c ρ ⊆ B₂`,
  `|f_{Q'}| ≤ K ρ^{−1/2} (‖f‖_{BMO(B₂)} + |f_{B₂}|)` (John–Nirenberg in `L^{2N}` and Hölder).
-/

open MeasureTheory PDEResLib Set
open scoped ENNReal

noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Cubes under affine maps -/

/-- `c + r y ∈ cube (c + r c') (r ρ) ↔ y ∈ cube c' ρ`. -/
theorem affine_mem_cube_iff {r : ℝ} (hr : 0 < r) (c c' : E) (ρ : ℝ) (y : E) :
    c + r • y ∈ BMO.cube (c + r • c') (r * ρ) ↔ y ∈ BMO.cube c' ρ := by
  simp only [BMO.cube, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [show c i + r * y i - (c i + r * c' i) = r * (y i - c' i) by ring, abs_mul, abs_of_pos hr]
  exact mul_lt_mul_iff_right₀ hr

theorem affine_image_cube_subset {r : ℝ} (hr : 0 < r) (c : E) {c' : E} {ρ ρ' : ℝ}
    (h : BMO.cube c' ρ ⊆ BMO.cube 0 ρ') :
    BMO.cube (c + r • c') (r * ρ) ⊆ BMO.cube c (r * ρ') := fun x hx => by
  set y := r⁻¹ • (x - c) with hy
  have hxy : x = c + r • y := by rw [hy, smul_inv_smul₀ hr.ne', add_sub_cancel]
  rw [hxy] at hx ⊢
  have h1 : y ∈ BMO.cube 0 ρ' := h ((affine_mem_cube_iff hr c c' ρ y).1 hx)
  have := (affine_mem_cube_iff hr c 0 ρ' y).2 h1
  simpa using this

theorem affine_cube_subset_of_subset {r : ℝ} (hr : 0 < r) (c : E) {c' : E} {ρ ρ' : ℝ}
    (h : BMO.cube c' ρ ⊆ BMO.cube 0 ρ') {Ω : Set E} (hΩ : BMO.cube c (r * ρ') ⊆ Ω) :
    BMO.cube (c + r • c') (r * ρ) ⊆ Ω :=
  (affine_image_cube_subset hr c h).trans hΩ

/-- `∫⁻_{B_ρ(c')} g(c + r y) dy = r^{−N} ∫⁻_{B_{rρ}(c + r c')} g`. -/
theorem setLIntegral_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) (ρ : ℝ) (g : E → ℝ≥0∞) :
    ∫⁻ y in BMO.cube c' ρ, g (c + r • y) =
      (ENNReal.ofReal (r ^ N))⁻¹ * ∫⁻ x in BMO.cube (c + r • c') (r * ρ), g x := by
  rw [← lintegral_indicator (BMO.measurableSet_cube _ _),
    ← lintegral_indicator (BMO.measurableSet_cube _ _),
    lintegral_E_affine hr c ((BMO.cube (c + r • c') (r * ρ)).indicator g), ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [pow_pos hr]) ENNReal.ofReal_ne_top, one_mul]
  congr 1; funext y
  by_cases hy : y ∈ BMO.cube c' ρ
  · rw [indicator_of_mem hy, indicator_of_mem ((affine_mem_cube_iff hr c c' ρ y).2 hy)]
  · rw [indicator_of_notMem hy,
      indicator_of_notMem (fun h => hy ((affine_mem_cube_iff hr c c' ρ y).1 h))]

/-- `∫ f = rᴺ ∫ f(c + r y)` for vector-valued `f`. -/
theorem integral_E_affine' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r)
    (c : E) (f : E → F) : ∫ x, f x = (r ^ N) • ∫ y, f (c + r • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E) (fun y => f (c + y)) r
    (hR := hr.le)
  rw [integral_add_left_eq_self (fun y => f y) c, finrank_euclideanSpace_fin] at h
  rw [h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- `∫_{B_ρ(c')} f(c + r y) dy = r^{−N} ∫_{B_{rρ}(c + r c')} f`. -/
theorem setIntegral_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) (ρ : ℝ) (f : E → E) :
    ∫ y in BMO.cube c' ρ, f (c + r • y) = (r ^ N)⁻¹ • ∫ x in BMO.cube (c + r • c') (r * ρ), f x := by
  rw [← integral_indicator (BMO.measurableSet_cube _ _),
    ← integral_indicator (BMO.measurableSet_cube _ _)]
  have h := integral_E_affine' hr c ((BMO.cube (c + r • c') (r * ρ)).indicator f)
  rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  congr 1; funext y
  by_cases hy : y ∈ BMO.cube c' ρ
  · rw [indicator_of_mem hy, indicator_of_mem ((affine_mem_cube_iff hr c c' ρ y).2 hy)]
  · rw [indicator_of_notMem hy,
      indicator_of_notMem (fun h => hy ((affine_mem_cube_iff hr c c' ρ y).1 h))]

theorem volume_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (BMO.cube (c + r • c') (r * ρ)) = ENNReal.ofReal (r ^ N) * volume (BMO.cube c' ρ) := by
  rw [BMO.volume_cube _ hρ.le, BMO.volume_cube _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_pow, mul_pow]; ring

/-- `⨍_{B_ρ(c')} f(c + r y) dy = ⨍_{B_{rρ}(c + r c')} f`. -/
theorem setAverage_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) {ρ : ℝ} (hρ : 0 < ρ) (f : E → E) :
    ⨍ y in BMO.cube c' ρ, f (c + r • y) = ⨍ x in BMO.cube (c + r • c') (r * ρ), f x := by
  rw [setAverage_eq, setAverage_eq, setIntegral_cube_affine hr c c' ρ f, smul_smul]
  congr 1
  rw [measureReal_def, measureReal_def, volume_cube_affine hr c c' hρ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_inv, mul_comm]

/-- `⨍⁻_{B_ρ(c')} g(c + r y) dy = ⨍⁻_{B_{rρ}(c + r c')} g`. -/
theorem setLAverage_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) {ρ : ℝ} (hρ : 0 < ρ) (g : E → ℝ≥0∞) :
    ⨍⁻ y in BMO.cube c' ρ, g (c + r • y) ∂volume =
      ⨍⁻ x in BMO.cube (c + r • c') (r * ρ), g x ∂volume := by
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_cube_affine hr c c' ρ g, volume_cube_affine hr c c' hρ,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp [pow_pos hr])
      (by simp), mul_assoc]
  ring

/-- The mean oscillation is invariant under affine maps. -/
theorem meanOsc_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) {ρ : ℝ} (hρ : 0 < ρ) (f : E → E) :
    BMO.meanOsc (fun y => f (c + r • y)) (BMO.cube c' ρ) =
      BMO.meanOsc f (BMO.cube (c + r • c') (r * ρ)) := by
  simp only [BMO.meanOsc]
  rw [setAverage_cube_affine hr c c' hρ f]
  exact setLAverage_cube_affine hr c c' hρ fun x => ‖f x - ⨍ y in BMO.cube (c + r • c') (r * ρ), f y‖ₑ

/-- `‖f(c + r ·)‖_{BMO(B_ρ)} ≤ ‖f‖_{BMO(Ω)}` when `c + B_{rρ} ⊆ Ω`. -/
theorem seminormOn_cube_affine_le {r : ℝ} (hr : 0 < r) (c : E) {ρ : ℝ} {Ω : Set E}
    (hΩ : BMO.cube c (r * ρ) ⊆ Ω) (f : E → E) :
    BMO.seminormOn (BMO.cube 0 ρ) (fun y => f (c + r • y)) ≤ BMO.seminormOn Ω f := by
  refine BMO.seminormOn_le_of_forall fun c' ρ' hρ' hQ => ?_
  rw [meanOsc_cube_affine hr c c' hρ' f]
  exact BMO.meanOsc_le_seminormOn (by positivity) (affine_cube_subset_of_subset hr c hQ hΩ)

/-- Integrability on cubes transfers along the affine map. -/
theorem integrableOn_cube_affine {r : ℝ} (hr : 0 < r) (c c' : E) (ρ : ℝ) {f : E → E}
    (hf : IntegrableOn f (BMO.cube (c + r • c') (r * ρ))) :
    IntegrableOn (fun y => f (c + r • y)) (BMO.cube c' ρ) := by
  have hφ : Measurable fun y : E => c + r • y := by fun_prop
  have hpre : (fun y : E => c + r • y) ⁻¹' BMO.cube (c + r • c') (r * ρ) = BMO.cube c' ρ := by
    ext y; exact affine_mem_cube_iff hr c c' ρ y
  have hmap : Measure.map (fun y : E => c + r • y) volume = ENNReal.ofReal |(r ^ N)⁻¹| • volume := by
    show Measure.map ((fun x => c + x) ∘ fun x => r • x) volume = _
    rw [← Measure.map_map (measurable_const_add c) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr.ne', Measure.map_smul, map_add_left_eq_self,
      finrank_euclideanSpace_fin]
  have hq : Measure.QuasiMeasurePreserving (fun y : E => c + r • y)
      (volume.restrict (BMO.cube c' ρ)) (volume.restrict (BMO.cube (c + r • c') (r * ρ))) := by
    refine ⟨hφ, ?_⟩
    rw [← hpre, ← Measure.restrict_map hφ (BMO.measurableSet_cube _ _), hmap, Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous
  refine ⟨hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, setLIntegral_cube_affine hr c c' ρ (fun x => ‖f x‖ₑ)]
  exact ENNReal.mul_lt_top (by simp; positivity) hf.2

/-- `f ∈ BMO(Ω)` gives `f(c + r ·) ∈ BMO(B_ρ)` when `c + B_{rρ} ⊆ Ω`. -/
theorem memBMOOn_cube_affine {r : ℝ} (hr : 0 < r) (c : E) {ρ : ℝ} {Ω : Set E}
    (hΩ : BMO.cube c (r * ρ) ⊆ Ω) {f : E → E} (hf : BMO.MemBMOOn Ω f) :
    BMO.MemBMOOn (BMO.cube 0 ρ) fun y => f (c + r • y) where
  integrableOn c' ρ' hρ' hQ :=
    integrableOn_cube_affine hr c c' ρ' (hf.integrableOn _ _ (by positivity)
      (affine_cube_subset_of_subset hr c hQ hΩ))
  seminormOn_lt_top := (seminormOn_cube_affine_le hr c hΩ f).trans_lt hf.seminormOn_lt_top

/-- Subtracting a constant does not change the seminorm or the membership. -/
theorem seminormOn_sub_const {Ω : Set E} {f : E → E}
    (hf : ∀ c r, 0 < r → BMO.cube c r ⊆ Ω → IntegrableOn f (BMO.cube c r)) (a : E) :
    BMO.seminormOn Ω (fun x => f x - a) = BMO.seminormOn Ω f := by
  simp_rw [sub_eq_add_neg]
  exact BMO.seminormOn_add_const hf (-a)

theorem memBMOOn_sub_const {Ω : Set E} {f : E → E} (hf : BMO.MemBMOOn Ω f) (a : E) :
    BMO.MemBMOOn Ω fun x => f x - a where
  integrableOn c r hr hQ := (hf.integrableOn c r hr hQ).sub (integrableOn_const (by
    exact BMO.volume_cube_ne_top c r))
  seminormOn_lt_top := by rw [seminormOn_sub_const hf.integrableOn]; exact hf.seminormOn_lt_top

theorem setAverage_sub_const {s : Set E} (hs₀ : volume s ≠ 0) (hs : volume s ≠ ⊤) {f : E → E}
    (hf : IntegrableOn f s) (a : E) : ⨍ x in s, (f x - a) = (⨍ x in s, f x) - a := by
  haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  have hν : ((volume s)⁻¹ • volume.restrict s : Measure E) Set.univ = 1 := by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hs₀ hs]
  haveI : IsProbabilityMeasure ((volume s)⁻¹ • volume.restrict s : Measure E) := ⟨hν⟩
  rw [setAverage_eq', setAverage_eq', integral_sub (hf.smul_measure (ENNReal.inv_ne_top.2 hs₀))
    (integrable_const a), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-! ### Means over nested cubes -/

/-- `|f_{Q'} − f_Q| ≤ (|Q|/|Q'|) ‖f‖_{BMO(Q)}` for cubes `Q' ⊆ Q`. -/
theorem enorm_setAverage_cube_sub_le {c c' : E} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hQ : BMO.cube c' ρ' ⊆ BMO.cube c ρ) {f : E → E} (hf : BMO.MemBMOOn (BMO.cube c ρ) f) :
    ‖(⨍ y in BMO.cube c' ρ', f y) - ⨍ y in BMO.cube c ρ, f y‖ₑ ≤
      ENNReal.ofReal ((ρ / ρ') ^ N) * BMO.seminormOn (BMO.cube c ρ) f := by
  refine (BMO.enorm_setAverage_sub_le hQ (BMO.volume_cube_pos _ hρ').ne' (BMO.volume_cube_ne_top _ _)
    (hf.integrableOn c ρ hρ subset_rfl)).trans ?_
  rw [← mul_assoc, BMO.volume_cube _ hρ.le, BMO.volume_cube _ hρ'.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  · refine le_of_eq ?_
    rw [div_pow, mul_pow, mul_pow]; field_simp
  · exact BMO.meanOsc_le_seminormOn hρ subset_rfl

/-- `|f_{Q'}| ≤ |f_Q| + (|Q|/|Q'|) ‖f‖_{BMO(Q)}` for cubes `Q' ⊆ Q`. -/
theorem enorm_setAverage_cube_le {c c' : E} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hQ : BMO.cube c' ρ' ⊆ BMO.cube c ρ) {f : E → E} (hf : BMO.MemBMOOn (BMO.cube c ρ) f) :
    ‖⨍ y in BMO.cube c' ρ', f y‖ₑ ≤
      ‖⨍ y in BMO.cube c ρ, f y‖ₑ + ENNReal.ofReal ((ρ / ρ') ^ N) * BMO.seminormOn (BMO.cube c ρ) f := by
  calc ‖⨍ y in BMO.cube c' ρ', f y‖ₑ
      = ‖(⨍ y in BMO.cube c ρ, f y) + ((⨍ y in BMO.cube c' ρ', f y) - ⨍ y in BMO.cube c ρ, f y)‖ₑ := by
        rw [add_sub_cancel]
    _ ≤ _ := (enorm_add_le _ _).trans (add_le_add_right (enorm_setAverage_cube_sub_le hρ hρ' hQ hf) _)

/-! ### Means over small cubes (John–Nirenberg) -/

/-- The average of an integrable function is bounded by the lower average of the norm. -/
theorem enorm_setAverage_le_setLAverage {s : Set E} (f : E → E) :
    ‖⨍ y in s, f y‖ₑ ≤ (volume s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ := by
  rw [setAverage_eq']
  exact (enorm_integral_le_lintegral_enorm _).trans (by rw [lintegral_smul_measure, smul_eq_mul])

/-- **Means over small cubes**: for `Q' = cube c ρ ⊆ B₂`,
`|f_{Q'}| ≤ K ρ^{−1/2} (‖f‖_{BMO(B₂)} + |f_{B₂}|)`. -/
theorem enorm_setAverage_small_cube_le (hN : 1 ≤ N) : ∃ K : ℝ, 0 < K ∧
    ∀ (f : E → E) (c : E) (ρ : ℝ), 0 < ρ → BMO.cube c ρ ⊆ BMO.cube 0 2 →
      BMO.MemBMOOn (BMO.cube 0 2) f →
      ‖⨍ y in BMO.cube c ρ, f y‖ₑ ≤ ENNReal.ofReal (K * ρ ^ (-(1 / 2 : ℝ))) *
        (BMO.seminormOn (BMO.cube 0 2) f + ‖⨍ x in BMO.cube 0 2, f x‖ₑ) := by
  obtain ⟨K, hK, hJN⟩ := lintegral_cube_rpow_le (N := N) hN
  refine ⟨K, hK, fun f c ρ hρ hQ hf => ?_⟩
  set A := BMO.seminormOn (BMO.cube 0 2) f + ‖⨍ x in BMO.cube 0 2, f x‖ₑ
  set p : ℝ := 2 * N with hp
  have hp1 : 1 < p := by rw [hp]; norm_cast; omega
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1) with hq
  have hq0 : 0 < q := by positivity
  have hpq : 1 / (1 : ℝ) = 1 / p + 1 / q := by
    rw [hq]; field_simp; ring
  have hQ0 : volume (BMO.cube c ρ) ≠ 0 := (BMO.volume_cube_pos _ hρ).ne'
  have hQt : volume (BMO.cube c ρ) ≠ ⊤ := BMO.volume_cube_ne_top _ _
  -- Hölder
  have hfm : AEMeasurable (fun x => (BMO.cube (0 : E) 2).indicator (fun x => ‖f x‖ₑ) x) volume :=
    (aemeasurable_indicator_iff (BMO.measurableSet_cube _ _)).2
      (hf.integrableOn 0 2 two_pos subset_rfl).aestronglyMeasurable.enorm
  have hH := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr one_pos hp1 hpq volume hfm
    (aemeasurable_const.indicator (BMO.measurableSet_cube c ρ) :
      AEMeasurable ((BMO.cube c ρ).indicator fun _ => (1 : ℝ≥0∞)) volume)
  simp only [ENNReal.rpow_one, div_one, Pi.mul_apply] at hH
  have h1 : ∫⁻ x in BMO.cube c ρ, ‖f x‖ₑ = ∫⁻ x, (BMO.cube (0 : E) 2).indicator (fun x => ‖f x‖ₑ) x *
      (BMO.cube c ρ).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [← lintegral_indicator (BMO.measurableSet_cube c ρ)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ BMO.cube c ρ
    · simp [hx, hQ hx]
    · simp [hx]
  have h2 : (∫⁻ x, (BMO.cube c ρ).indicator (fun _ => (1 : ℝ≥0∞)) x ^ q) ^ (1 / q) =
      volume (BMO.cube c ρ) ^ (1 / q) := by
    congr 1
    rw [← lintegral_indicator_one (BMO.measurableSet_cube c ρ)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ BMO.cube c ρ <;> simp [hx, ENNReal.zero_rpow_of_pos hq0]
  have h3 : (∫⁻ x, (BMO.cube (0 : E) 2).indicator (fun x => ‖f x‖ₑ) x ^ p) ^ (1 / p) ≤
      ENNReal.ofReal K * A := by
    have : ∫⁻ x, (BMO.cube (0 : E) 2).indicator (fun x => ‖f x‖ₑ) x ^ p =
        ∫⁻ x in BMO.cube 0 2, ‖f x‖ₑ ^ p := by
      rw [← lintegral_indicator (BMO.measurableSet_cube 0 2)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ BMO.cube (0 : E) 2
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hp0]
    rw [this]; exact hJN f hf
  -- the volume factor
  have hvol : (volume (BMO.cube c ρ))⁻¹ * volume (BMO.cube c ρ) ^ (1 / q) =
      ENNReal.ofReal (ρ ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (2 ^ (-(1 / 2 : ℝ))) := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hQ0 hQt, BMO.volume_cube _ hρ.le,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), mul_comm (ρ : ℝ), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    rw [hq, hp]; field_simp; ring
  calc ‖⨍ y in BMO.cube c ρ, f y‖ₑ
      ≤ (volume (BMO.cube c ρ))⁻¹ * ∫⁻ y in BMO.cube c ρ, ‖f y‖ₑ := enorm_setAverage_le_setLAverage f
    _ ≤ (volume (BMO.cube c ρ))⁻¹ * ((ENNReal.ofReal K * A) * volume (BMO.cube c ρ) ^ (1 / q)) := by
        gcongr
        rw [h1]
        exact hH.trans (by rw [h2]; gcongr)
    _ = ENNReal.ofReal (ρ ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (2 ^ (-(1 / 2 : ℝ))) *
          (ENNReal.ofReal K * A) := by rw [← hvol]; ring
    _ ≤ ENNReal.ofReal (ρ ^ (-(1 / 2 : ℝ))) * 1 * (ENNReal.ofReal K * A) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    _ = ENNReal.ofReal (K * ρ ^ (-(1 / 2 : ℝ))) * A := by
        rw [mul_one, ENNReal.ofReal_mul hK.le]; ring

/-- **John–Nirenberg for means over nested cubes**: for cubes `Q' = cube c' s' ⊆ Q = cube c s`,
`|f_{Q'} − f_Q| ≤ K √(s/s') ‖f‖_{BMO(Q)}`. -/
theorem enorm_setAverage_sub_le_sqrt (hN : 1 ≤ N) : ∃ K : ℝ, 0 < K ∧
    ∀ (f : E → E) (c c' : E) (s s' : ℝ), 0 < s → 0 < s' → BMO.cube c' s' ⊆ BMO.cube c s →
      BMO.MemBMOOn (BMO.cube c s) f →
      ‖(⨍ y in BMO.cube c' s', f y) - ⨍ y in BMO.cube c s, f y‖ₑ ≤
        ENNReal.ofReal (K * √(s / s')) * BMO.seminormOn (BMO.cube c s) f := by
  obtain ⟨K, hK, hsmall⟩ := enorm_setAverage_small_cube_le (N := N) hN
  refine ⟨K, hK, fun f c c' s s' hs hs' hQ hf => ?_⟩
  set r : ℝ := s / 2 with hr
  have hr0 : 0 < r := by positivity
  set m := ⨍ y in BMO.cube c s, f y with hm
  set g : E → E := fun y => f (c + r • y) - m with hg
  have hcs : BMO.cube c (r * 2) = BMO.cube c s := by rw [hr]; ring_nf
  have hc0 : c + r • (0 : E) = c := by simp
  have hgBMO : BMO.MemBMOOn (BMO.cube 0 2) g :=
    memBMOOn_sub_const (memBMOOn_cube_affine hr0 c (hcs.le) hf) m
  have hgsem : BMO.seminormOn (BMO.cube 0 2) g ≤ BMO.seminormOn (BMO.cube c s) f := by
    rw [hg, seminormOn_sub_const (memBMOOn_cube_affine hr0 c hcs.le hf).integrableOn]
    exact seminormOn_cube_affine_le hr0 c hcs.le f
  have hgmean : ⨍ x in BMO.cube 0 2, g x = 0 := by
    rw [hg, setAverage_sub_const (BMO.volume_cube_pos _ two_pos).ne' (BMO.volume_cube_ne_top _ _)
      ((memBMOOn_cube_affine hr0 c hcs.le hf).integrableOn 0 2 two_pos subset_rfl),
      setAverage_cube_affine hr0 c 0 two_pos f, hc0, hcs, sub_self]
  set c'' : E := r⁻¹ • (c' - c)
  have hc'' : c + r • c'' = c' := by simp [c'', smul_inv_smul₀ hr0.ne']
  have hs'' : r * (s' / r) = s' := by field_simp
  have hsub : BMO.cube c'' (s' / r) ⊆ BMO.cube 0 2 := fun y hy => by
    have h1 : c + r • y ∈ BMO.cube c' s' := by
      rw [← hc'', ← hs'']; exact (affine_mem_cube_iff hr0 c c'' _ y).2 hy
    have h2 := hQ h1
    rw [← hcs] at h2
    have h3 : c + r • y ∈ BMO.cube (c + r • (0 : E)) (r * 2) := by rw [hc0]; exact h2
    exact (affine_mem_cube_iff hr0 c 0 2 y).1 h3
  have hmain := hsmall g c'' (s' / r) (by positivity) hsub hgBMO
  rw [hgmean, enorm_zero, add_zero] at hmain
  have havg : ⨍ y in BMO.cube c'' (s' / r), g y = (⨍ y in BMO.cube c' s', f y) - m := by
    rw [hg, setAverage_sub_const (BMO.volume_cube_pos _ (by positivity)).ne'
      (BMO.volume_cube_ne_top _ _)
      ((memBMOOn_cube_affine hr0 c hcs.le hf).integrableOn c'' _ (by positivity) hsub),
      setAverage_cube_affine hr0 c c'' (by positivity) f, hc'', hs'']
  rw [havg] at hmain
  refine hmain.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hgsem)
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
  exact Real.sqrt_le_sqrt (by rw [hr]; gcongr; linarith)

/-- `∫_Q |f| ≤ |Q| (‖f‖_{BMO(Q)} + |f_Q|)`. -/
theorem lintegral_cube_enorm_le {c : E} {s : ℝ} (hs : 0 < s) {f : E → E} :
    ∫⁻ y in BMO.cube c s, ‖f y‖ₑ ≤
      volume (BMO.cube c s) * (BMO.seminormOn (BMO.cube c s) f + ‖⨍ y in BMO.cube c s, f y‖ₑ) := by
  set m := ⨍ y in BMO.cube c s, f y
  calc ∫⁻ y in BMO.cube c s, ‖f y‖ₑ ≤ ∫⁻ y in BMO.cube c s, (‖f y - m‖ₑ + ‖m‖ₑ) :=
        lintegral_mono fun y => by simpa using enorm_add_le (f y - m) m
    _ = volume (BMO.cube c s) * BMO.meanOsc f (BMO.cube c s) + volume (BMO.cube c s) * ‖m‖ₑ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          BMO.lintegral_eq_volume_mul_meanOsc (BMO.volume_cube_pos _ hs).ne'
            (BMO.volume_cube_ne_top _ _), mul_comm ‖m‖ₑ]
    _ ≤ _ := by
        rw [mul_add]; gcongr; exact BMO.meanOsc_le_seminormOn hs subset_rfl

end CaffarelliVasseur2010

import PDEResLib.EllipticRegularity.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Integral.Average

/-!
# Affine changes of variables

For the affine map `T y = a + r y` (`r > 0`):

* `norm_add_smul_sub_add_smul` — `|T x − T y| = r |x − y|`, in any real normed space;
* `preimage_affine_ball`, `preimage_affine_ball_zero`, `mapsTo_affine_ball`,
  `exists_mem_ball_affine_eq` — `T⁻¹ B_{rρ}(a + r c) = B_ρ(c)`, in any real normed space;
* `map_restrict_preimage_affine`, `setLIntegral_comp_affine`, `setLAverage_comp_affine` — for an
  additive Haar measure `μ` on a finite-dimensional space `E`, `T_*(μ|_{T⁻¹ S}) = r^{−dim E} μ|_S`,
  hence `∫_{T⁻¹ S} F ∘ T dμ = r^{−dim E} ∫_S F dμ` and `⨍_{T⁻¹ S} F ∘ T dμ = ⨍_S F dμ`;
* on `ℝᵈ = EuclideanSpace ℝ (Fin d)` with Lebesgue measure:
  `volume_preimage_affine`, `volume_eq_preimage_affine` (`|T⁻¹ S| = r^{−d} |S|`),
  `mul_volume_le_rescaled` (the fraction of a ball on which a function is large),
  `setLIntegral_eq_comp_affine`, `setLIntegral_ball_eq_comp_affine`, `lintegral_eq_comp_affine`
  (`∫_S f = rᵈ ∫_{T⁻¹ S} f ∘ T`),
  `eLpNorm_comp_affine` (`‖g ∘ T‖_{L^d(T⁻¹ S)} = r^{−1} ‖g‖_{L^d(S)}`),
  `eLpNorm_sq_mul_comp_affine` (`‖r² g ∘ T‖_{L^d(T⁻¹ S)} = r ‖g‖_{L^d(S)}`),
  and `volume_ball_eq`, `volume_real_ball_pos` (`|B_r(x)| = rᵈ |B_1| > 0`).
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace EllipticRegularity

/-! ### Any finite-dimensional space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `x ↦ a + r x` multiplies distances by `r`. -/
theorem norm_add_smul_sub_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V)
    {r : ℝ} (hr : 0 ≤ r) (x y : V) : ‖a + r • x - (a + r • y)‖ = r * ‖x - y‖ := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr]

/-- For `r > 0`, `T y = a + r y` pulls `B_{rρ}(a + r c)` back to `B_ρ(c)`. -/
theorem preimage_affine_ball (a c : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (fun y : E ↦ a + r • y) ⁻¹' ball (a + r • c) (r * ρ) = ball c ρ := by
  ext y
  simp only [Set.mem_preimage, mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul_lt_mul_iff hr]

/-- For `r > 0`, `T y = a + r y` pulls `B_{rρ}(a)` back to `B_ρ(0)`. -/
theorem preimage_affine_ball_zero (a : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (fun y : E ↦ a + r • y) ⁻¹' ball a (r * ρ) = ball 0 ρ := by
  simpa using preimage_affine_ball a 0 hr ρ

/-- Every point of `B_{rρ}(a)` is `a + r y` with `y ∈ B_ρ(0)`. -/
theorem exists_mem_ball_affine_eq {a x : E} {r ρ : ℝ} (hr : 0 < r) (hx : x ∈ ball a (r * ρ)) :
    ∃ y ∈ ball (0 : E) ρ, a + r • y = x := by
  have h : a + r • r⁻¹ • (x - a) = x := by simp [smul_smul, hr.ne']
  exact ⟨_, by rwa [← preimage_affine_ball_zero a hr, Set.mem_preimage, h], h⟩

/-- `T y = a + r y` maps `B_1(0)` into `B_r(a)`. -/
theorem mapsTo_affine_ball (a : E) {r : ℝ} (hr : 0 < r) :
    Set.MapsTo (fun y : E ↦ a + r • y) (ball 0 1) (ball a r) := fun y hy ↦ by
  rwa [← preimage_affine_ball_zero a hr, mul_one] at hy

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- `T_*(μ|_{T⁻¹ S}) = r^{−dim E} μ|_S` for `T y = a + r y`, `r > 0`. -/
theorem map_restrict_preimage_affine (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    (μ.restrict ((fun y ↦ a + r • y) ⁻¹' S)).map (fun y ↦ a + r • y) =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) • μ.restrict S := by
  rw [← (measurableEmbedding_affine a hr.ne').restrict_map, map_affine_addHaar μ a hr,
    Measure.restrict_smul]

/-- **Change of variables** `x = a + r y`: `∫_{T⁻¹ S} F ∘ T dμ = r^{−dim E} ∫_S F dμ`. -/
theorem setLIntegral_comp_affine (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) (F : E → ENNReal) :
    ∫⁻ y in (fun y ↦ a + r • y) ⁻¹' S, F (a + r • y) ∂μ =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ x in S, F x ∂μ := by
  rw [← (measurableEmbedding_affine a hr.ne').lintegral_map, map_restrict_preimage_affine μ a hr,
    lintegral_smul_measure, smul_eq_mul]

/-- Averages are invariant under `x = a + r y`: `⨍_{T⁻¹ S} F ∘ T dμ = ⨍_S F dμ`. -/
theorem setLAverage_comp_affine (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) (F : E → ENNReal) :
    ⨍⁻ y in (fun y ↦ a + r • y) ⁻¹' S, F (a + r • y) ∂μ = ⨍⁻ x in S, F x ∂μ := by
  have hS := setLIntegral_comp_affine μ a hr S 1
  simp only [Pi.one_apply, setLIntegral_one] at hS
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_comp_affine μ a hr, hS,
    ENNReal.mul_div_mul_left _ _ (by simp [hr]) ENNReal.ofReal_ne_top]

end General

/-! ### Lebesgue measure on `ℝᵈ` -/

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|T⁻¹ S| = r^{−d} |S|` for `T y = a + r y`, `r > 0`. -/
theorem volume_preimage_affine (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    volume ((fun y ↦ a + r • y) ⁻¹' S) = ENNReal.ofReal (r ^ (-(d : ℝ))) * volume S := by
  simpa using setLIntegral_comp_affine volume a hr S 1

/-- **Change of variables** `x = a + r y`: `∫_S f = rᵈ ∫_{T⁻¹ S} f ∘ T`. -/
theorem setLIntegral_eq_comp_affine (f : E → ENNReal) (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    ∫⁻ x in S, f x =
      ENNReal.ofReal (r ^ d) * ∫⁻ y in (fun y ↦ a + r • y) ⁻¹' S, f (a + r • y) := by
  rw [setLIntegral_comp_affine volume a hr, finrank_euclideanSpace_fin, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- `|S| = rᵈ |T⁻¹ S|` for `T y = a + r y`, `r > 0`. -/
theorem volume_eq_preimage_affine (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) :
    volume S = ENNReal.ofReal (r ^ d) * volume ((fun y ↦ a + r • y) ⁻¹' S) := by
  simpa using setLIntegral_eq_comp_affine 1 a hr S

/-- The fraction of the unit ball on which the rescaled function `1 − a⁻¹ v(x₀ + r ·)` is not
positive. -/
theorem mul_volume_le_rescaled {x₀ : E} {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {v : E → ℝ}
    {m : ℝ≥0∞} (h : m * volume (ball x₀ r) ≤ volume {y | y ∈ ball x₀ r ∧ a ≤ v y}) :
    m * volume (ball (0 : E) 1) ≤
      volume {y | y ∈ ball (0 : E) 1 ∧ a⁻¹ * -v (x₀ + r • y) + 1 ≤ 0} := by
  have e1 : (fun y ↦ x₀ + r • y) ⁻¹' ball x₀ r = ball (0 : E) 1 := by
    simpa only [mul_one] using preimage_affine_ball_zero x₀ hr 1
  rw [volume_eq_preimage_affine x₀ hr (ball x₀ r), volume_eq_preimage_affine x₀ hr
    {y | y ∈ ball x₀ r ∧ a ≤ v y}, mul_left_comm, e1] at h
  refine ((ENNReal.mul_le_mul_iff_right (by simp [hr]) ENNReal.ofReal_ne_top).1 h).trans
    (measure_mono fun y hy ↦ ⟨e1 ▸ hy.1, ?_⟩)
  have h3 : 1 ≤ a⁻¹ * v (x₀ + r • y) := by rw [inv_mul_eq_div, one_le_div ha]; exact hy.2
  linarith

/-- **Change of variables** on balls: `∫_{B_{rρ}(a + r c)} f = rᵈ ∫_{B_ρ(c)} f(a + r y) dy`. -/
theorem setLIntegral_ball_eq_comp_affine (f : E → ENNReal) (a c : E) {r : ℝ} (hr : 0 < r)
    (ρ : ℝ) :
    ∫⁻ x in ball (a + r • c) (r * ρ), f x =
      ENNReal.ofReal (r ^ d) * ∫⁻ y in ball c ρ, f (a + r • y) := by
  rw [setLIntegral_eq_comp_affine f a hr, preimage_affine_ball a c hr]

/-- **Change of variables** on `ℝᵈ`: `∫ f = rᵈ ∫ f(a + r y) dy`. -/
theorem lintegral_eq_comp_affine (f : E → ENNReal) (a : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f x = ENNReal.ofReal (r ^ d) * ∫⁻ y, f (a + r • y) := by
  simpa using setLIntegral_eq_comp_affine f a hr Set.univ

/-- `‖g ∘ T‖_{L^d(T⁻¹ S)} = r^{−1} ‖g‖_{L^d(S)}` for `T y = a + r y`, `r > 0`. -/
theorem eLpNorm_comp_affine {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] (hd : 0 < d)
    (a : E) {r : ℝ} (hr : 0 < r) (S : Set E) {g : E → ε}
    (hg : AEStronglyMeasurable g (volume.restrict S)) :
    eLpNorm (fun y ↦ g (a + r • y)) d (volume.restrict ((fun y ↦ a + r • y) ⁻¹' S)) =
      ENNReal.ofReal r⁻¹ * eLpNorm g d (volume.restrict S) := by
  have hm : AEStronglyMeasurable (fun y ↦ g (a + r • y))
      (volume.restrict ((fun y ↦ a + r • y) ⁻¹' S)) := by
    refine hg.comp_quasiMeasurePreserving
      ⟨(measurableEmbedding_affine a hr.ne').measurable.aemeasurable, ?_⟩
    rw [map_restrict_preimage_affine volume a hr]
    exact (Measure.AbsolutelyContinuous.refl _).smul_left _
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hd0 hdt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hd0 hdt hg, ENNReal.toReal_natCast,
    setLIntegral_comp_affine volume a hr S (fun y ↦ ‖g y‖ₑ ^ (d : ℝ)),
    finrank_euclideanSpace_fin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
    neg_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_neg_one]

/-- **The scaling of a right-hand side**: `‖r² g ∘ T‖_{L^d(T⁻¹ S)} = r ‖g‖_{L^d(S)}` for
`T y = a + r y`, `r > 0`. -/
theorem eLpNorm_sq_mul_comp_affine (hd : 0 < d) (a : E) {r : ℝ} (hr : 0 < r) {S : Set E}
    {g : E → ℝ} (hg : AEStronglyMeasurable g (volume.restrict S)) :
    eLpNorm (fun y ↦ r ^ 2 * g (a + r • y)) d
      (volume.restrict ((fun y ↦ a + r • y) ⁻¹' S)) =
      ENNReal.ofReal r * eLpNorm g d (volume.restrict S) := by
  change eLpNorm (r ^ 2 • fun y ↦ g (a + r • y)) _ _ = _
  rw [eLpNorm_const_smul, eLpNorm_comp_affine hd a hr S hg, Real.eNorm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), sq, mul_assoc, mul_inv_cancel₀ hr.ne',
    mul_one]

/-- The scaling of a right-hand side on a ball: `‖r² g(a + r ·)‖_{L^d(B_1)} = r ‖g‖_{L^d(B_r(a))}`
for `r > 0`. -/
theorem eLpNorm_sq_mul_comp_affine_ball (hd : 0 < d) (a : E) {r : ℝ} (hr : 0 < r) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (ball a r))) :
    eLpNorm (fun y ↦ r ^ 2 * g (a + r • y)) d (volume.restrict (ball 0 1)) =
      ENNReal.ofReal r * eLpNorm g d (volume.restrict (ball a r)) := by
  rw [← eLpNorm_sq_mul_comp_affine hd a hr hg, ← preimage_affine_ball_zero a hr 1, mul_one]

/-- `|B_r(x)| = rᵈ |B_1|` for `r > 0`. -/
theorem volume_ball_eq (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d * volume.real (ball (0 : E) 1)) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

variable (d) in
/-- `|B_1| > 0` in `ℝᵈ`, as a real number. -/
theorem volume_real_ball_pos : 0 < volume.real (ball (0 : E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

end EllipticRegularity

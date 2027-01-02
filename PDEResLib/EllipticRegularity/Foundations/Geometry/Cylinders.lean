import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Cylinder geometries

Regularity theory for elliptic, parabolic and kinetic equations runs the same scaling argument on
different families of "cylinders". A `CylinderGeometry` on a measure space `(X, μ)` consists of

* cylinders `Q_r(z)` (`cyl z r`), nondecreasing in `r`;
* for `r > 0`, a map `T_{z,r} : X → X` (`map z r`) sending `Q_ρ(o)` onto `Q_{rρ}(z)` (`o` the
  origin), a measurable bijection that scales the measure: `(T_{z,r})_* μ = r^{−𝒬} μ`, where `𝒬 ≥ 0`
  is the
  **homogeneous dimension** (`dim`);
* `0 < μ(Q_1(o)) < ∞`, and `Q_r(z) ⊆ Q_1(o)` whenever `z ∈ Q_{1/2}(o)` and `r ≤ 1/2`.

## Instances

* `euclidean d` — balls `B_r(x)` in `ℝᵈ`, `T(y) = x + r y`, `𝒬 = d`;
* `parabolic d` — `Q_r(t, x) = (t − r², t] × B_r(x)` in `ℝ × ℝᵈ`, `T(s, y) = (t + r² s, x + r y)`,
  `𝒬 = d + 2`;
* `kinetic d` — `Q_r(t, x, v) = {(s, y, w) : t − r² < s ≤ t, |y − x − (s − t) v| < r³, |w − v| < r}`
  in `ℝ × ℝᵈ × ℝᵈ`, with the Galilean scaling `T(s, y, w) = (t + r² s, x + r³ y + r² s v, v + r w)`,
  `𝒬 = 4d + 2`.

`ae_restrict_of_forall_nhds` passes from properties that hold almost everywhere near every point,
for example on small cylinders, to a whole set. `ae_le_of_forall_pos_le_add` removes an arbitrary
error from a bound that holds almost everywhere.
-/

open MeasureTheory Metric Topology

noncomputable section

namespace EllipticRegularity

/-- A **cylinder geometry** on a measure space: cylinders with translation–dilation maps that scale
the measure by a power of the radius. -/
structure CylinderGeometry (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The cylinder `Q_r(z)`. -/
  cyl : X → ℝ → Set X
  /-- The origin `o`. -/
  origin : X
  /-- The translation–dilation `T_{z,r}`, sending `Q_ρ(o)` onto `Q_{rρ}(z)`. -/
  map : X → ℝ → X → X
  /-- The homogeneous dimension `𝒬`. -/
  dim : ℝ
  /-- The homogeneous dimension is nonnegative. -/
  dim_nonneg : 0 ≤ dim
  /-- Every cylinder is measurable. -/
  measurableSet_cyl : ∀ z r, MeasurableSet (cyl z r)
  /-- Concentric cylinders are nested as the radius increases. -/
  cyl_mono : ∀ z, Monotone (cyl z)
  /-- Translation and dilation at a positive scale give a measurable embedding. -/
  measurableEmbedding_map : ∀ z r, 0 < r → MeasurableEmbedding (map z r)
  /-- Translation and dilation at a positive scale are surjective. -/
  surjective_map : ∀ z r, 0 < r → Function.Surjective (map z r)
  /-- Translation and dilation send a centered cylinder of radius `ρ` to one of radius `r * ρ`. -/
  map_cyl : ∀ z r ρ, 0 < r → 0 < ρ → map z r '' cyl origin ρ = cyl z (r * ρ)
  /-- Dilation by `r > 0` scales the pushforward measure by `r ^ (-dim)`. -/
  map_measure : ∀ z r, 0 < r → μ.map (map z r) = ENNReal.ofReal (r ^ (-dim)) • μ
  /-- The unit cylinder at the origin has positive measure. -/
  measure_cyl_pos : 0 < μ (cyl origin 1)
  /-- The unit cylinder at the origin has finite measure. -/
  measure_cyl_lt_top : μ (cyl origin 1) < ⊤
  /-- A cylinder of radius at most one half centered in the half cylinder lies in the unit
  cylinder when its radius is positive. -/
  cyl_subset : ∀ z ∈ cyl origin (1 / 2), ∀ r, 0 < r → r ≤ 1 / 2 → cyl z r ⊆ cyl origin 1

/-! ### Affine maps of a finite-dimensional space -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine map `y ↦ a + c y` (`c ≠ 0`) is a measurable embedding. -/
theorem measurableEmbedding_affine [MeasurableSpace E] [BorelSpace E] (a : E) {c : ℝ}
    (hc : c ≠ 0) : MeasurableEmbedding fun y : E ↦ a + c • y :=
  ((Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addLeft a)).measurableEmbedding

/-- The affine map `y ↦ a + c y` (`c ≠ 0`) is surjective. -/
theorem surjective_affine (a : E) {c : ℝ} (hc : c ≠ 0) :
    Function.Surjective fun y : E ↦ a + c • y :=
  fun q ↦ ⟨c⁻¹ • (q - a), by simp [smul_inv_smul₀ hc]⟩

/-- For `c > 0`, the affine map `y ↦ a + c y` sends `B_ρ(0)` onto `B_{cρ}(a)`. -/
theorem image_affine_ball (a : E) {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    (fun y : E ↦ a + c • y) '' ball 0 ρ = ball a (c * ρ) := by
  rw [← Set.image_preimage_eq (ball a (c * ρ)) (surjective_affine a hc.ne')]
  congr 1
  ext y
  simp [dist_eq_norm, norm_smul, abs_of_pos hc, hc]

/-- For `c > 0`, the affine map `y ↦ a + c y` pushes an additive Haar measure `μ` forward to
`c^{−dim E} μ`. -/
theorem map_affine_addHaar [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) {c : ℝ} (hc : 0 < c) :
    μ.map (fun y ↦ a + c • y) = ENNReal.ofReal (c ^ (-(Module.finrank ℝ E : ℝ))) • μ := by
  have : (fun y : E ↦ a + c • y) = (fun y ↦ a + y) ∘ fun y ↦ c • y := rfl
  rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_smul c),
    Measure.map_addHaar_smul μ hc.ne', Measure.map_smul _ (measurable_const_add a).aemeasurable,
    map_add_left_eq_self, Real.rpow_neg hc.le,
    Real.rpow_natCast, abs_of_nonneg (by positivity)]

/-- For `c > 0`, the map `s ↦ t + c s` sends `(−a, 0]` onto `(t − c a, t]`. -/
theorem image_affine_Ioc (t : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (fun s ↦ t + c * s) '' Set.Ioc (-a) 0 = Set.Ioc (t - c * a) t := by
  simpa [add_comm t, neg_add_eq_sub] using Set.image_affine_Ioc hc t (-a) 0

/-- `r^{−a} r^{−b} = r^{−(a+b)}` for `r > 0`, inside `ENNReal.ofReal`. -/
theorem ofReal_rpow_neg_mul {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ (-b)) = ENNReal.ofReal (r ^ (-(a + b))) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, neg_add]

/-- `(rⁿ)^{−a} = r^{−na}` for `r ≥ 0`. -/
theorem pow_rpow_neg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (a : ℝ) : (r ^ n) ^ (-a) = r ^ (-(n * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, mul_neg]

/-- The pushforward of a product measure under a product of maps that scale each factor. -/
theorem map_prodMap_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → α} {g : β → β}
    (hf : Measurable f) (hg : Measurable g) {a b : ENNReal} (hμ : μ.map f = a • μ)
    (hν : ν.map g = b • ν) : (μ.prod ν).map (Prod.map f g) = (a * b) • μ.prod ν := by
  rw [← Measure.map_prod_map μ ν hf hg, hμ, hν, Measure.prod_smul_right, Measure.prod_smul_left,
    smul_smul, mul_comm]

/-- For `c > 0`: `‖c y‖ < c a ↔ ‖y‖ < a`. -/
theorem norm_smul_lt_mul_iff {c : ℝ} (hc : 0 < c) (y : E) (a : ℝ) : ‖c • y‖ < c * a ↔ ‖y‖ < a := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc]

/-- The **Galilean shear** `(s, y, w) ↦ (s, y + (s − t) v, w)` of `ℝ × E × E`. -/
def galileanShear (t : ℝ) (v : E) : ℝ × E × E ≃ₜ ℝ × E × E where
  toFun q := (q.1, q.2.1 + (q.1 - t) • v, q.2.2)
  invFun q := (q.1, q.2.1 - (q.1 - t) • v, q.2.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the Galilean shear. -/
@[simp]
theorem galileanShear_apply (t : ℝ) (v : E) (q : ℝ × E × E) :
    galileanShear t v q = (q.1, q.2.1 + (q.1 - t) • v, q.2.2) := rfl

/-- The value of the inverse of the Galilean shear. -/
@[simp]
theorem galileanShear_symm_apply (t : ℝ) (v : E) (q : ℝ × E × E) :
    (galileanShear t v).symm q = (q.1, q.2.1 - (q.1 - t) • v, q.2.2) := rfl

/-- The Galilean shear preserves `volume ⊗ μ ⊗ μ` for an additive Haar measure `μ`. -/
theorem measurePreserving_galileanShear [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant] (t : ℝ) (v : E) :
    MeasurePreserving (galileanShear t v) (volume.prod (μ.prod μ)) (volume.prod (μ.prod μ)) := by
  refine MeasurePreserving.id volume |>.skew_product
    (g := fun (s : ℝ) (p : E × E) ↦ (p.1 + (s - t) • v, p.2))
    (by fun_prop) (ae_of_all _ fun s ↦ ?_)
  change Measure.map (Prod.map (fun y ↦ y + (s - t) • v) id) _ = _
  rw [← Measure.map_prod_map μ μ (measurable_add_const _) measurable_id, map_add_right_eq_self,
    Measure.map_id]

end Affine

/-! ### The three geometries -/

/-- **Euclidean balls** in `ℝᵈ`. -/
def euclidean (d : ℕ) : CylinderGeometry (EuclideanSpace ℝ (Fin d)) volume where
  cyl x r := ball x r
  origin := 0
  map x r y := x + r • y
  dim := d
  dim_nonneg := Nat.cast_nonneg d
  measurableSet_cyl _ _ := measurableSet_ball
  cyl_mono _ _ _ h := ball_subset_ball h
  measurableEmbedding_map x _ hr := measurableEmbedding_affine x hr.ne'
  surjective_map x _ hr := surjective_affine x hr.ne'
  map_cyl x _ ρ hr _ := image_affine_ball x hr ρ
  map_measure x r hr := by simp [map_affine_addHaar volume x hr]
  measure_cyl_pos := measure_ball_pos volume 0 one_pos
  measure_cyl_lt_top := measure_ball_lt_top
  cyl_subset x hx r _ hr := ball_subset_ball' <| by
    rw [mem_ball] at hx
    linarith

/-- **Parabolic cylinders** `(t − r², t] × B_r(x)` in `ℝ × ℝᵈ`. -/
def parabolic (d : ℕ) : CylinderGeometry (ℝ × EuclideanSpace ℝ (Fin d)) volume where
  cyl z r := Set.Ioc (z.1 - r ^ 2) z.1 ×ˢ ball z.2 r
  origin := 0
  map z r q := (z.1 + r ^ 2 * q.1, z.2 + r • q.2)
  dim := d + 2
  dim_nonneg := by positivity
  measurableSet_cyl _ _ := measurableSet_Ioc.prod measurableSet_ball
  cyl_mono z r r' h q := by
    rintro ⟨⟨h1, h2⟩, h3⟩
    have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.1 h3)
    exact ⟨⟨by nlinarith, h2⟩, ball_subset_ball h h3⟩
  measurableEmbedding_map z r hr :=
    (measurableEmbedding_affine z.1 (pow_pos hr 2).ne').prodMap
      (measurableEmbedding_affine z.2 hr.ne')
  surjective_map z r hr :=
    (surjective_affine z.1 (pow_pos hr 2).ne').prodMap (surjective_affine z.2 hr.ne')
  map_cyl z r ρ hr _ := by
    change Prod.map (fun s ↦ z.1 + r ^ 2 * s) (fun y ↦ z.2 + r • y) '' _ = _
    rw [Set.prodMap_image_prod, Prod.fst_zero, Prod.snd_zero, zero_sub, image_affine_ball _ hr,
      image_affine_Ioc _ (pow_pos hr 2), mul_pow]
  map_measure z r hr := by
    change Measure.map (Prod.map (fun s : ℝ ↦ z.1 + r ^ 2 • s) (fun y ↦ z.2 + r • y)) _ = _
    rw [Measure.volume_eq_prod, map_prodMap_of_map_eq (by fun_prop) (by fun_prop)
      (map_affine_addHaar volume z.1 (pow_pos hr 2)) (map_affine_addHaar volume z.2 hr),
      pow_rpow_neg hr.le, ofReal_rpow_neg_mul hr]
    simp only [Module.finrank_self, finrank_euclideanSpace_fin]
    congr 3
    push_cast
    ring
  measure_cyl_pos := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (by simp) (measure_ball_pos volume _ one_pos).ne'
  measure_cyl_lt_top := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  cyl_subset z hz r hr0 hr := by
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    rw [mem_ball] at hz3
    refine Set.prod_mono (fun s ⟨h1, h2⟩ ↦ ⟨?_, h2.trans hz2⟩) (ball_subset_ball' (by linarith))
    simp only [Prod.fst_zero] at hz1 ⊢
    nlinarith

/-- The kinetic map `T_{z,r}` is the Galilean shear composed with a product of dilations and
translations. -/
theorem kineticMap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℝ × E × E)
    (r : ℝ) :
    (fun q : ℝ × E × E ↦
      (z.1 + r ^ 2 * q.1, z.2.1 + r ^ 3 • q.2.1 + (r ^ 2 * q.1) • z.2.2, z.2.2 + r • q.2.2)) =
      galileanShear z.1 z.2.2 ∘ Prod.map (fun s : ℝ ↦ z.1 + r ^ 2 • s)
        (Prod.map (fun y ↦ z.2.1 + r ^ 3 • y) fun w ↦ z.2.2 + r • w) := by
  funext q
  simp [smul_eq_mul]

/-- **Kinetic cylinders** with the Galilean scaling, in `ℝ × ℝᵈ × ℝᵈ`. -/
def kinetic (d : ℕ) :
    CylinderGeometry (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) volume where
  cyl z r := {q | z.1 - r ^ 2 < q.1 ∧ q.1 ≤ z.1 ∧ ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ < r ^ 3 ∧
    ‖q.2.2 - z.2.2‖ < r}
  origin := 0
  map z r q := (z.1 + r ^ 2 * q.1, z.2.1 + r ^ 3 • q.2.1 + (r ^ 2 * q.1) • z.2.2, z.2.2 + r • q.2.2)
  dim := 4 * d + 2
  dim_nonneg := by positivity
  measurableSet_cyl _ _ := by
    simp only [Set.ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter <|
      (measurableSet_le (by fun_prop) (by fun_prop)).inter <|
        (measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop))
  cyl_mono z r r' h q := by
    rintro ⟨h1, h2, h3, h4⟩
    have hr : 0 < r := (norm_nonneg _).trans_lt h4
    exact ⟨by nlinarith [pow_le_pow_left₀ hr.le h 2], h2,
      h3.trans_le (pow_le_pow_left₀ hr.le h 3), h4.trans_le h⟩
  measurableEmbedding_map z r hr := by
    rw [kineticMap_eq]
    exact (galileanShear _ _).measurableEmbedding.comp
      ((measurableEmbedding_affine _ (pow_pos hr 2).ne').prodMap
        ((measurableEmbedding_affine _ (pow_pos hr 3).ne').prodMap
          (measurableEmbedding_affine _ hr.ne')))
  surjective_map z r hr := by
    rw [kineticMap_eq]
    exact (galileanShear _ _).surjective.comp ((surjective_affine _ (pow_pos hr 2).ne').prodMap
      ((surjective_affine _ (pow_pos hr 3).ne').prodMap (surjective_affine _ hr.ne')))
  map_cyl z r ρ hr _ := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero,
      mul_pow]
    constructor
    · rintro ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
      refine ⟨by nlinarith [pow_pos hr 2], by nlinarith [pow_pos hr 2], ?_, ?_⟩
      · dsimp only
        rwa [add_sub_cancel_left,
          show ∀ a b c : EuclideanSpace ℝ (Fin d), a + b + c - a - c = b by intros; abel,
          norm_smul_lt_mul_iff (pow_pos hr 3)]
      · dsimp only
        rwa [add_sub_cancel_left, norm_smul_lt_mul_iff hr]
    · rintro ⟨h1, h2, h3, h4⟩
      have hr2 := pow_pos hr 2
      refine ⟨((q.1 - z.1) / r ^ 2, (r ^ 3)⁻¹ • (q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2),
        r⁻¹ • (q.2.2 - z.2.2)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hr2]; linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr2.le
      · rwa [← norm_smul_lt_mul_iff (pow_pos hr 3), smul_inv_smul₀ (pow_pos hr 3).ne']
      · rwa [← norm_smul_lt_mul_iff hr, smul_inv_smul₀ hr.ne']
      · simp only [smul_inv_smul₀ (pow_pos hr 3).ne', smul_inv_smul₀ hr.ne',
          mul_div_cancel₀ _ hr2.ne']
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel
  map_measure z r hr := by
    rw [kineticMap_eq, ← Measure.map_map (galileanShear _ _).measurable (by fun_prop),
      Measure.volume_eq_prod ℝ, Measure.volume_eq_prod (EuclideanSpace ℝ (Fin d)),
      map_prodMap_of_map_eq (by fun_prop) (by fun_prop)
        (map_affine_addHaar volume z.1 (pow_pos hr 2))
        (map_prodMap_of_map_eq (by fun_prop) (by fun_prop)
          (map_affine_addHaar volume z.2.1 (pow_pos hr 3)) (map_affine_addHaar volume z.2.2 hr)),
      Measure.map_smul _ (galileanShear _ _).measurable.aemeasurable,
      (measurePreserving_galileanShear volume _ _).map_eq]
    simp only [pow_rpow_neg hr.le, ofReal_rpow_neg_mul hr, Module.finrank_self,
      finrank_euclideanSpace_fin]
    congr 3
    push_cast
    ring
  measure_cyl_pos := by
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc (-1) 0 ×ˢ (ball 0 1 ×ˢ ball 0 1)) ?_)
    · rw [Measure.volume_eq_prod ℝ, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_pos (by simp) (ENNReal.mul_pos (measure_ball_pos volume _ one_pos).ne'
        (measure_ball_pos volume _ one_pos).ne').ne'
    · rintro q ⟨⟨h1, h2⟩, h3, h4⟩
      simp_all
  measure_cyl_lt_top := by
    refine lt_of_le_of_lt (measure_mono (t := Set.Ioc (-1) 0 ×ˢ (ball 0 1 ×ˢ ball 0 1)) ?_) ?_
    · rintro q ⟨h1, h2, h3, h4⟩
      simp_all
    · rw [Measure.volume_eq_prod ℝ, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp)
        (ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top)
  cyl_subset z hz r hr0 hr q hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, smul_zero] at hz hq ⊢
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    have hst : |q.1 - z.1| * ‖z.2.2‖ ≤ 1 / 4 * (1 / 2) :=
      mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hz4.le (norm_nonneg _) (by norm_num)
    have hy :
        ‖q.2.1‖ ≤ ‖q.2.1 - z.2.1 - (q.1 - z.1) • z.2.2‖ + ‖z.2.1‖ + |q.1 - z.1| * ‖z.2.2‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul]
      exact (congrArg norm (by abel)).trans_le norm_add₃_le
    refine ⟨by nlinarith, h2.trans hz2, by nlinarith, ?_⟩
    linarith [norm_sub_norm_le q.2.2 z.2.2]

/-- **Localization of properties that hold almost everywhere**: if every point of `S` has a
neighborhood on which `P` holds almost everywhere, then `P` holds almost everywhere on `S`. -/
theorem ae_restrict_of_forall_nhds {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {μ : Measure X} {S : Set X} (hS : MeasurableSet S) {P : X → Prop}
    (h : ∀ z ∈ S, ∃ V ∈ 𝓝 z, ∀ᵐ y ∂μ.restrict V, P y) : ∀ᵐ y ∂μ.restrict S, P y := by
  rw [ae_restrict_iff' hS, ae_iff]
  refine measure_null_of_locally_null _ fun z hz ↦ ?_
  obtain ⟨V, hV, hP⟩ := h z (Classical.not_imp.1 hz).1
  exact ⟨{y | ¬P y} ∩ V, Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds hV)) fun y hy ↦ ⟨(Classical.not_imp.1 hy.1).2, hy.2⟩,
    measure_mono_null subset_rfl (le_antisymm ((Measure.le_restrict_apply _ _).trans_eq hP) bot_le)⟩

/-- An almost everywhere bound with an arbitrary error. -/
theorem ae_le_of_forall_pos_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {c : ℝ} (h : ∀ η, 0 < η → ∀ᵐ x ∂μ, f x ≤ c + η) : ∀ᵐ x ∂μ, f x ≤ c :=
  eventually_le_const_iff_forall_gt_eventually_lt_const.2 fun b hb ↦
    (h ((b - c) / 2) (by linarith)).mono fun x hx ↦ by linarith

end EllipticRegularity

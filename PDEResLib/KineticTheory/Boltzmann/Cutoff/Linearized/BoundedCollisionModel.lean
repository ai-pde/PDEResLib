import PDEResLib.KineticTheory.Boltzmann.Cutoff.Linearized.BoundedCollisionGain
import PDEResLib.KineticTheory.Boltzmann.LinearizedDirichletForm

/-! # A bounded collision model for the local part of weighted coercivity -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal RealInnerProductSpace InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1
/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- The space of square-integrable functions `Lp ℝ 2 (volume : Measure (Vel d))`. -/
local notation "H" => Lp ℝ 2 (volume : Measure (Vel d))

/-- The collision kernel with kinetic factor $r^q$ on $[1,2]$ and angular factor the indicator of
$[a,b]$. -/
private def boundedCollisionKernel (q a b : ℝ) : CollisionKernel d where
  kin r := if r ∈ Icc 1 2 then r ^ q else 0
  ang t := if t ∈ Icc a b then 1 else 0
  kin_nonneg r := by split_ifs with h; exacts [Real.rpow_nonneg (zero_le_one.trans h.1) q, le_rfl]
  ang_nonneg t := by split_ifs <;> norm_num

/-- `(boundedCollisionKernel (d := d) q a b).kin` is measurable. -/
private theorem measurable_boundedCollisionKernel_kin (q a b : ℝ) :
    Measurable (boundedCollisionKernel (d := d) q a b).kin :=
  Measurable.ite measurableSet_Icc (measurable_id.pow measurable_const) measurable_const

/-- `(boundedCollisionKernel (d := d) q a b).ang` is measurable. -/
private theorem measurable_boundedCollisionKernel_ang (q a b : ℝ) :
    Measurable (boundedCollisionKernel (d := d) q a b).ang :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

/-- Velocity pairs with total squared speed at most `E`. -/
private def energyBall (E : ℝ) : Set P := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ E}

/-- `energyBall (d := d) E` is measurable. -/
private theorem measurableSet_energyBall (E : ℝ) : MeasurableSet (energyBall (d := d) E) := by
  unfold energyBall
  exact measurableSet_le (by fun_prop) measurable_const

/-- The local model retains relative speeds between one and two, cosines between a and b,
and incoming pairs whose total kinetic energy is at most E. -/
def boundedCollisionMeasure (q a b E : ℝ) : Measure Z :=
  ((boundedCollisionKernel (d := d) q a b).collisionMeasure).restrict (Prod.fst ⁻¹' energyBall E)

/-- Energy conservation gives pre/post symmetry for the bounded collision model. -/
theorem map_boundedCollisionPair_eq (q a b E : ℝ) :
    (boundedCollisionMeasure (d := d) q a b E).map collisionPair =
      (boundedCollisionMeasure (d := d) q a b E).map (Prod.swap ∘ collisionPair) := by
  let S : Set (P × P) := Prod.fst ⁻¹' energyBall E
  have hS : MeasurableSet S := (measurableSet_energyBall E).preimage measurable_fst
  have hm : Measurable (collisionPair (d := d)) := continuous_collisionPair.measurable
  have hn : Measurable (Prod.swap ∘ collisionPair (d := d)) := measurable_swap.comp hm
  have hpre : collisionPair ⁻¹' S = (Prod.swap ∘ collisionPair) ⁻¹' S := by
    ext x
    change ‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 ≤ E ↔
      ‖postVel x.1.1 x.1.2 x.2‖ ^ 2 + ‖postVelStar x.1.1 x.1.2 x.2‖ ^ 2 ≤ E
    rw [norm_sq_postVel_add (norm_eq_of_mem_sphere x.2)]
  unfold boundedCollisionMeasure
  change _ = (Measure.map (Prod.swap ∘ collisionPair)
    ((boundedCollisionKernel (d := d) q a b).collisionMeasure.restrict (collisionPair ⁻¹' S)))
  change (Measure.map collisionPair
    ((boundedCollisionKernel (d := d) q a b).collisionMeasure.restrict (collisionPair ⁻¹' S))) = _
  conv_rhs => rw [hpre]
  rw [← Measure.restrict_map hm hS, ← Measure.restrict_map hn hS,
    map_collisionPair_eq _ (measurable_boundedCollisionKernel_kin q a b)
      (measurable_boundedCollisionKernel_ang q a b)]

/-- The density of the bounded collision model relative to velocity volume and sphere measure. -/
def boundedCollisionDensity (q a b E : ℝ) (x : Z) : ℝ≥0∞ :=
  (Prod.fst ⁻¹' energyBall E).indicator
    (fun x : Z => ENNReal.ofReal ((boundedCollisionKernel q a b).B (x.1.1 - x.1.2) x.2)) x

/-- `boundedCollisionDensity (d := d) q a b E` is measurable. -/
theorem measurable_boundedCollisionDensity (q a b E : ℝ) :
    Measurable (boundedCollisionDensity (d := d) q a b E) := by
  have hz : Continuous (fun x : Z => x.1.1 - x.1.2) := by fun_prop
  have hs : Continuous (fun x : Z => (x.2 : Vel d)) := by fun_prop
  unfold boundedCollisionDensity CollisionKernel.B
  exact ((((measurable_boundedCollisionKernel_kin q a b).comp hz.norm.measurable).mul
    ((measurable_boundedCollisionKernel_ang q a b).comp
      ((hz.inner hs).measurable.div hz.norm.measurable))).ennreal_ofReal).indicator
        ((measurableSet_energyBall E).preimage measurable_fst)

/-- `boundedCollisionMeasure (d := d) q a b E` equals `((volume.prod volume).prod (sphereMeasure
d)).withDensity (boundedCollisionDensity q a b E)`. -/
theorem boundedCollisionMeasure_eq_withDensity (q a b E : ℝ) :
    boundedCollisionMeasure (d := d) q a b E =
      ((volume.prod volume).prod (sphereMeasure d)).withDensity
        (boundedCollisionDensity q a b E) := by
  unfold boundedCollisionMeasure CollisionKernel.collisionMeasure boundedCollisionDensity
  rw [restrict_withDensity ((measurableSet_energyBall E).preimage measurable_fst),
    ← withDensity_indicator ((measurableSet_energyBall E).preimage measurable_fst)]

/-- Simultaneous particle relabeling preserves the bounded collision model. -/
theorem measurePreserving_exchangeParticleLabels_bounded (q a b E : ℝ) :
    MeasurePreserving (exchangeParticleLabels (d := d))
      (boundedCollisionMeasure q a b E) (boundedCollisionMeasure q a b E) := by
  rw [boundedCollisionMeasure_eq_withDensity]
  apply measurePreserving_exchangeParticleLabels_withDensity
    (measurable_boundedCollisionDensity q a b E)
  rintro ⟨⟨v, vs⟩, σ⟩
  let S : Set Z := Prod.fst ⁻¹' energyBall E
  have hE : exchangeParticleLabels ((v, vs), σ) ∈ S ↔ ((v, vs), σ) ∈ S := by
    change ‖vs‖ ^ 2 + ‖v‖ ^ 2 ≤ E ↔ ‖v‖ ^ 2 + ‖vs‖ ^ 2 ≤ E
    rw [add_comm]
  have hB : (boundedCollisionKernel (d := d) q a b).B (vs - v) (-(σ : Vel d)) =
      (boundedCollisionKernel (d := d) q a b).B (v - vs) σ := by
    rw [show vs - v = -(v - vs) by abel, CollisionKernel.B, CollisionKernel.B,
      norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  by_cases hs : ((v, vs), σ) ∈ S
  · have ht := hE.2 hs
    unfold boundedCollisionDensity
    rw [indicator_of_mem ht, indicator_of_mem hs]
    exact congrArg ENNReal.ofReal hB
  · have ht := mt hE.1 hs
    unfold boundedCollisionDensity
    rw [indicator_of_notMem ht, indicator_of_notMem hs]

/-- If `boundedCollisionDensity q a b E x ≠ 0`, then `x.1` belongs to `energyBall E` and the norm
of `x.1.1 - x.1.2` belongs to `Icc 1 2` and `⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖`
belongs to `Icc a b`. -/
private theorem boundedCollisionDensity_ne_zero {q a b E : ℝ} {x : Z}
    (h : boundedCollisionDensity q a b E x ≠ 0) :
    x.1 ∈ energyBall E ∧ ‖x.1.1 - x.1.2‖ ∈ Icc 1 2 ∧
      ⟪x.1.1 - x.1.2, (x.2 : Vel d)⟫ / ‖x.1.1 - x.1.2‖ ∈ Icc a b := by
  by_contra! hn
  apply h
  unfold boundedCollisionDensity
  by_cases he : x.1 ∈ energyBall E
  · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' energyBall E from he)]
    simp only [boundedCollisionKernel, CollisionKernel.B]
    split_ifs <;> simp_all
  · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' energyBall E from he)]

/-- `boundedCollisionDensity q a b E x` is bounded above by the nonnegative extended-real value of
`(2 : ℝ) ^ |q|`. -/
private theorem boundedCollisionDensity_le (q a b E : ℝ) (x : Z) :
    boundedCollisionDensity q a b E x ≤ ENNReal.ofReal ((2 : ℝ) ^ |q|) := by
  by_cases h0 : boundedCollisionDensity q a b E x = 0
  · simp [h0]
  · obtain ⟨hE, hr, ht⟩ := boundedCollisionDensity_ne_zero h0
    unfold boundedCollisionDensity
    rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' energyBall E from hE)]
    simp only [boundedCollisionKernel, CollisionKernel.B, if_pos hr, if_pos ht, mul_one]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.rpow_le_rpow_of_exponent_le hr.1 (le_abs_self _)).trans
      (Real.rpow_le_rpow (zero_le_one.trans hr.1) hr.2 (abs_nonneg _))

/-- Each bounded-model gain pairing remains compact after inserting a measurable
nonnegative multiplier that is bounded on the collision support. -/
theorem exists_compact_boundedCollisionGain_withDensity (hd : 2 ≤ d) (second : Bool)
    (q : ℝ) {a b E : ℝ} (ha : -1 < a) (hb : b < 1) (hE : 0 ≤ E)
    {W : Z → ℝ≥0∞} (hW : Measurable W) {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hC : ∀ x, boundedCollisionDensity q a b E x ≠ 0 → W x ≤ C) :
    ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u v : H,
      ⟪v, K u⟫_ℝ = ∫ x : Z, v x.1.1 * u (gainPostVelocity second x)
        ∂(boundedCollisionMeasure q a b E).withDensity W := by
  rw [boundedCollisionMeasure_eq_withDensity,
    ← withDensity_mul _ (measurable_boundedCollisionDensity q a b E) hW]
  refine exists_compact_gain_pairing hd second (κ := max (-a) b)
    (max_lt (by linarith) hb) (T := Real.sqrt E)
    ((measurable_boundedCollisionDensity q a b E).mul hW)
    (C := ENNReal.ofReal ((2 : ℝ) ^ |q|) * C) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt) ?_ ?_
  · intro x
    by_cases h : boundedCollisionDensity q a b E x = 0
    · simp [h]
    · exact mul_le_mul' (boundedCollisionDensity_le q a b E x) (hC x h)
  · intro x hx
    have hx' : boundedCollisionDensity q a b E x ≠ 0 := (mul_ne_zero_iff.mp hx).1
    obtain ⟨hkin, hr, hangle⟩ := boundedCollisionDensity_ne_zero hx'
    change ‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 ≤ E at hkin
    have hpost := (norm_sq_postVel_add (norm_eq_of_mem_sphere x.2)).trans_le hkin
    have hbound (v : Vel d) (hv : ‖v‖ ^ 2 ≤ E) : v ∈ closedBall 0 (Real.sqrt E) := by
      rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt hE]
      exact hv
    refine ⟨hbound _ (by linarith [sq_nonneg ‖x.1.2‖]), ?_, ?_, ?_⟩
    · apply hbound
      cases second
      · change ‖postVel x.1.1 x.1.2 x.2‖ ^ 2 ≤ E
        linarith [sq_nonneg ‖postVelStar x.1.1 x.1.2 x.2‖]
      · change ‖postVelStar x.1.1 x.1.2 x.2‖ ^ 2 ≤ E
        linarith [sq_nonneg ‖postVel x.1.1 x.1.2 x.2‖]
    · exact (sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le hr.1))).symm
    · exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-a) b)).trans (by simpa using hangle.1),
        hangle.2.trans (le_max_right _ _)⟩

/-- Each of the two unweighted gain pairings of the bounded model is compact. -/
theorem exists_compact_boundedCollisionGain (hd : 2 ≤ d) (second : Bool)
    (q : ℝ) {a b E : ℝ} (ha : -1 < a) (hb : b < 1) (hE : 0 ≤ E) :
    ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u v : H,
      ⟪v, K u⟫_ℝ = ∫ x : Z, v x.1.1 * u (gainPostVelocity second x)
        ∂boundedCollisionMeasure q a b E := by
  simpa only [withDensity_one] using
    (exists_compact_boundedCollisionGain_withDensity hd second q ha hb hE
      (W := 1) measurable_one (C := 1) ENNReal.one_ne_top (fun _ _ => le_rfl))

/-- A bounded multiplier of the bounded collision model gives a compact incoming
cross-loss pairing on velocity L². -/
theorem exists_compact_boundedCollisionCrossLoss_withDensity
    (q a b : ℝ) {E : ℝ} (hE : 0 ≤ E)
    {W : Z → ℝ≥0∞} (hW : Measurable W) {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hC : ∀ x, boundedCollisionDensity q a b E x ≠ 0 → W x ≤ C) :
    ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u v : H,
      ⟪v, K u⟫_ℝ = ∫ x : Z, v x.1.1 * u x.1.2 ∂(boundedCollisionMeasure q a b E).withDensity W :=
    by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := MeasureTheory.Lp.SecondCountableTopology
  let ν : Measure (Vel d) := volume
  let ρ := sphereMeasure d
  let S := (closedBall (0 : Vel d) (Real.sqrt E)) ×ˢ (closedBall (0 : Vel d) (Real.sqrt E))
  let D := boundedCollisionDensity (d := d) q a b E
  let M := ENNReal.ofReal ((2 : ℝ) ^ |q|) * C
  let μ := ((ν.prod ν).prod ρ).withDensity (D * W)
  have hS : MeasurableSet S := measurableSet_closedBall.prod measurableSet_closedBall
  have hSt : (ν.prod ν) S ≠ ⊤ := by
    unfold S
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have hm : Measurable (D * W) := (measurable_boundedCollisionDensity _ _ _ _).mul hW
  have hMt : M * ρ univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt) (measure_ne_top _ _)
  have hdom : μ.map Prod.fst ≤ (M * ρ univ) • (ν.prod ν).restrict S := by
    change (((ν.prod ν).prod ρ).withDensity (D * W)).map Prod.fst ≤ _
    rw [map_fst_collision_withDensity hm]
    have he : (M * ρ univ) • (ν.prod ν).restrict S =
        (ν.prod ν).withDensity (S.indicator (fun _ : P => M * ρ univ)) := by
      rw [withDensity_indicator hS, withDensity_const]
    rw [he]
    apply withDensity_mono
    refine Filter.Eventually.of_forall fun y => ?_
    have hpoint (σ : sphere (0 : Vel d) 1) : (D * W) (y, σ) ≤
        S.indicator (fun _ : P => M) y := by
      by_cases hx : D (y, σ) = 0
      · simp [hx]
      · have hy := (boundedCollisionDensity_ne_zero hx).1
        change ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 ≤ E at hy
        have hball (w : Vel d) (hw : ‖w‖ ^ 2 ≤ E) : w ∈ closedBall 0 (Real.sqrt E) := by
          rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
            Real.sq_sqrt hE]
          exact hw
        have hyS : y ∈ S := ⟨hball _ (by linarith [sq_nonneg ‖y.2‖]),
          hball _ (by linarith [sq_nonneg ‖y.1‖])⟩
        rw [indicator_of_mem hyS, Pi.mul_apply]
        exact mul_le_mul' (boundedCollisionDensity_le q a b E (y, σ)) (hC _ hx)
    refine (lintegral_mono hpoint).trans_eq ?_
    rw [lintegral_const]
    by_cases hy : y ∈ S <;> simp [hy, ρ]
  obtain ⟨K, hK, hpair⟩ := exists_compact_pairing_of_le_smul_restrict hS hSt hMt hdom
  rw [boundedCollisionMeasure_eq_withDensity,
    ← withDensity_mul _ (measurable_boundedCollisionDensity q a b E) hW]
  refine ⟨K, hK, fun u v => (hpair u v).trans ?_⟩
  have hp : Measurable (fun y : P => v y.1 * u y.2) :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  exact integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable

/-- The incoming loss frequency of the bounded collision model. -/
def boundedCollisionFrequency (q a b E : ℝ) (v : Vel d) : ℝ≥0∞ :=
  ∫⁻ vs : Vel d, (∫⁻ σ : sphere (0 : Vel d) 1,
    boundedCollisionDensity q a b E ((v, vs), σ) ∂sphereMeasure d) *
    ENNReal.ofReal (stdMaxwellian d vs)

/-- The weighted diagonal of the local model is multiplication by its loss frequency. -/
theorem lintegral_boundedCollision_incoming_sq (q a b E : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g) :
    (∫⁻ x : Z, ENNReal.ofReal (perturbationTest g (collisionPair x).1 ^ 2)
      ∂boundedCollisionMeasure q a b E) =
    ∫⁻ v, boundedCollisionFrequency q a b E v * ENNReal.ofReal (g v ^ 2) := by
  rw [boundedCollisionMeasure_eq_withDensity]
  exact lintegral_collision_incoming_sq_withDensity
    (measurable_boundedCollisionDensity q a b E) hg

/-- The bounded model splits into the local loss-frequency term and three pairings. -/
theorem boundedCollisionEnergy_split (q a b E : ℝ) {g : Vel d → ℝ} (hg : Measurable g)
    (hfin : (∫⁻ v, boundedCollisionFrequency q a b E v * ENNReal.ofReal (g v ^ 2)) ≠ ⊤) :
    ((1 / 4 : ℝ≥0∞) * ∫⁻ x : Z, ENNReal.ofReal (linearizedDifference g x ^ 2)
      ∂boundedCollisionMeasure q a b E).toReal =
    (∫⁻ v, boundedCollisionFrequency q a b E v * ENNReal.ofReal (g v ^ 2)).toReal +
    (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).1.swap ∂boundedCollisionMeasure q a b E) -
    (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2 ∂boundedCollisionMeasure q a b E) -
    (∫ x : Z, perturbationTest g (collisionPair x).1 *
        perturbationTest g (collisionPair x).2.swap ∂boundedCollisionMeasure q a b E) := by
  let T (x : Z) := perturbationTest g (collisionPair x).1
  have htest : Measurable (perturbationTest g) := by
    have hm : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (hm.comp measurable_snd).mul (hg.comp measurable_fst)
  have hT : Measurable T := htest.comp continuous_collisionPair.measurable.fst
  have hTI : Integrable (fun x => T x ^ 2) (boundedCollisionMeasure q a b E) := by
    refine ⟨(hT.pow_const _).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (T _))]
    rw [show (∫⁻ x, ENNReal.ofReal (T x ^ 2) ∂boundedCollisionMeasure q a b E) = _ from
      lintegral_boundedCollision_incoming_sq q a b E hg]
    exact hfin.lt_top
  rw [linearizedEnergy_split_of_symmetries (map_boundedCollisionPair_eq q a b E)
    (measurePreserving_exchangeParticleLabels_bounded q a b E) hg hTI]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (T x))
    hTI.aestronglyMeasurable, lintegral_boundedCollision_incoming_sq q a b E hg]

/-- If `‖v - vs‖ ∈ Icc 1 2` and `(v, vs) ∈ energyBall E`, then `boundedCollisionDensity q
(Real.cos β) (Real.cos α) E ((v, vs), σ)` equals `if Real.cos (deviationAngle (v - vs) σ) ∈ Icc
(Real.cos β) (Real.cos α) then ENNReal.ofReal (‖v - vs‖ ^ q) else 0`. -/
private theorem boundedCollisionDensity_eq_angle {q α β E : ℝ} {v vs : Vel d}
    (hr : ‖v - vs‖ ∈ Icc 1 2) (hE : (v, vs) ∈ energyBall E)
    (σ : sphere (0 : Vel d) 1) :
    boundedCollisionDensity q (Real.cos β) (Real.cos α) E ((v, vs), σ) =
      if Real.cos (deviationAngle (v - vs) σ) ∈ Icc (Real.cos β) (Real.cos α)
      then ENNReal.ofReal (‖v - vs‖ ^ q) else 0 := by
  have h := abs_real_inner_div_norm_mul_norm_le_one (v - vs) (σ : Vel d)
  rw [norm_eq_of_mem_sphere σ, mul_one] at h
  have he := Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  unfold boundedCollisionDensity deviationAngle
  rw [indicator_of_mem (show ((v, vs), σ) ∈ Prod.fst ⁻¹' energyBall E from hE)]
  simp only [boundedCollisionKernel, CollisionKernel.B, if_pos hr, he]
  split <;> simp_all

/-- Restricting relative speed, total energy, and scattering angle gives a positive lower bound
for the bounded collision angular mass on the prescribed band. -/
private theorem exists_boundedCollisionAngularMass_ge (hd : 2 ≤ d) (q : ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ E : ℝ, ∀ v vs : Vel d,
      ‖v - vs‖ ∈ Icc 1 2 → (v, vs) ∈ energyBall E →
      A ≤ ∫⁻ σ : sphere (0 : Vel d) 1,
        boundedCollisionDensity q (Real.cos β) (Real.cos α) E ((v, vs), σ)
          ∂sphereMeasure d := by
  let S := UnitSphereArea.unitSphereArea (d - 1)
  have hS : 0 < S := by
    dsimp [S]
    rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
    have hdp : (0 : ℝ) < (d - 1 : ℕ) := by
      exact_mod_cast (show 0 < d - 1 by omega)
    have hΓ := Real.Gamma_pos_of_pos (half_pos hdp)
    positivity
  let f (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2))
  let A := ∫⁻ θ in Ioo α β, f θ
  have hAt : A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (β - α)) ENNReal.ofReal_ne_top
    unfold A
    rw [← Real.volume_Ioo, ← setLIntegral_one]
    apply setLIntegral_mono' measurableSet_Ioo
    intro θ hθ
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀
      (Real.sin_nonneg_of_nonneg_of_le_pi (hα.trans hθ.1).le (hθ.2.trans hβ).le)
      (Real.sin_le_one θ))
  have hA : 0 < A := by
    have hf : Measurable f := by unfold f; fun_prop
    rw [show A = ∫⁻ θ, (Ioo α β).indicator f θ from
      (lintegral_indicator measurableSet_Ioo f).symm,
      lintegral_pos_iff_support (hf.indicator measurableSet_Ioo)]
    refine lt_of_lt_of_le (b := volume (Ioo α β)) ?_ (measure_mono (fun θ hθ => ?_))
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
    · rw [Function.mem_support, indicator_of_mem hθ]
      exact (ENNReal.ofReal_pos.mpr (pow_pos
        (Real.sin_pos_of_pos_of_lt_pi (hα.trans hθ.1) (hθ.2.trans hβ)) _)).ne'
  let c := ENNReal.ofReal ((2 : ℝ) ^ (-|q|))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨ENNReal.ofReal S * A * c, ENNReal.mul_pos
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hS).ne' hA.ne').ne' hc.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt) ENNReal.ofReal_ne_top,
    fun E v vs hr hE => ?_⟩
  rw [mul_assoc]
  let r := ‖v - vs‖
  let G (θ : ℝ) := if Real.cos θ ∈ Icc (Real.cos β) (Real.cos α)
    then ENNReal.ofReal (r ^ q) else 0
  have hG : Measurable G := Measurable.ite
    (measurableSet_Icc.preimage Real.continuous_cos.measurable)
    measurable_const measurable_const
  simp_rw [boundedCollisionDensity_eq_angle hr hE]
  change ENNReal.ofReal S * (A * c) ≤
    ∫⁻ σ : sphere (0 : Vel d) 1, G (deviationAngle (v - vs) σ) ∂sphereMeasure d
  rw [lintegral_deviationAngle hd (zero_lt_one.trans_le hr.1) hG]
  apply mul_le_mul_right
  have hq : (2 : ℝ) ^ (-|q|) ≤ r ^ q := by
    by_cases h : 0 ≤ q
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
        (neg_nonpos.mpr (abs_nonneg _))).trans (Real.one_le_rpow hr.1 h)
    · rw [abs_of_neg (lt_of_not_ge h), neg_neg]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr.1) hr.2 (le_of_not_ge h)
  unfold A
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hsub : Ioo α β ⊆ Ioo 0 Real.pi := fun _ hθ => ⟨hα.trans hθ.1, hθ.2.trans hβ⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' measurableSet_Ioo
  intro θ hθ
  have hs : Real.cos θ ∈ Icc (Real.cos β) (Real.cos α) :=
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (hα.trans hθ.1).le hβ.le hθ.2.le,
      Real.cos_le_cos_of_nonneg_of_le_pi hα.le (hθ.2.trans hβ).le hθ.1.le⟩
  unfold G
  rw [if_pos hs]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hq) _


/-- A bounded ball of incoming velocities has a uniform positive loss frequency
when the energy cap covers all partners in the relative-speed shell. -/
theorem exists_boundedCollisionFrequency_ge (hd : 2 ≤ d) (q : ℝ)
    {α β T : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) (hT : 0 ≤ T) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ∀ v : Vel d, ‖v‖ ≤ T →
      c ≤ boundedCollisionFrequency q (Real.cos β) (Real.cos α) (T ^ 2 + (T + 2) ^ 2) v := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hAt, hmass⟩ := exists_boundedCollisionAngularMass_ge hd q hα hαβ hβ
  let B : Set (Vel d) := {z | ‖z‖ ∈ Ioo 1 2}
  have hBo : IsOpen B := isOpen_Ioo.preimage continuous_norm
  obtain ⟨z, hz⟩ := exists_norm_eq (Vel d) (by norm_num : 0 ≤ (3 / 2 : ℝ))
  have hzB : z ∈ B := by norm_num [B, hz]
  have hB : 0 < (volume : Measure (Vel d)) B :=
    Measure.measure_pos_of_mem_nhds volume (hBo.mem_nhds hzB)
  have hBt : (volume : Measure (Vel d)) B ≠ ⊤ := by
    have ht : (volume : Measure (Vel d)) (closedBall 0 2) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    refine ne_top_of_le_ne_top ht (measure_mono ?_)
    intro z hz
    exact mem_closedBall.2 (by simpa only [dist_zero_right] using (show ‖z‖ < 2 from hz.2).le)
  let m := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((T + 2) ^ 2) / 2)
  have hm : 0 < m := by dsimp [m]; positivity
  let D := A * ENNReal.ofReal m
  refine ⟨D * volume B, ENNReal.mul_pos
    (ENNReal.mul_pos hA.ne' (ENNReal.ofReal_pos.mpr hm).ne').ne' hB.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top) hBt, fun v hv => ?_⟩
  unfold boundedCollisionFrequency
  have hD : D * volume B = ∫⁻ z, B.indicator (fun _ => D) z := by
    rw [lintegral_indicator hBo.measurableSet, lintegral_const, Measure.restrict_apply_univ]
  rw [hD, ← lintegral_sub_right_eq_self (fun z => B.indicator (fun _ => D) z) v]
  apply lintegral_mono
  intro vs
  dsimp only []
  by_cases hb : vs - v ∈ B
  · rw [indicator_of_mem hb]
    have hr : ‖v - vs‖ ∈ Icc 1 2 := by
      rw [norm_sub_rev]
      exact ⟨hb.1.le, hb.2.le⟩
    have hvs : ‖vs‖ ≤ T + 2 := by
      linarith [norm_le_insert' vs v, hb.2]
    have hE : (v, vs) ∈ energyBall (T ^ 2 + (T + 2) ^ 2) := by
      exact add_le_add ((sq_le_sq₀ (norm_nonneg v) hT).2 hv)
        ((sq_le_sq₀ (norm_nonneg vs) (by linarith)).2 hvs)
    have hμ : m ≤ stdMaxwellian d vs := by
      unfold m
      rw [stdMaxwellian_def]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith [(sq_le_sq₀ (norm_nonneg vs) (by linarith : 0 ≤ T + 2)).2 hvs]
    exact mul_le_mul' (hmass _ v vs hr hE) (ENNReal.ofReal_le_ofReal hμ)
  · rw [indicator_of_notMem hb]
    exact bot_le

/-- The bounded collision model is dominated by the physical collision measure whenever
its angle interval lies under the cap of the local non-cutoff lower bound. -/
theorem smul_boundedCollisionMeasure_le {K : CollisionKernel d}
    {γ a c α β θ₀ E : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hα : 0 < α)
    (hαβ : α ≤ β) (hβ : β ≤ Real.pi) (hβθ : β ≤ θ₀)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-a) ≤ K.B z σ) :
    ENNReal.ofReal (c * 2 ^ (-a)) •
      boundedCollisionMeasure (γ + a) (Real.cos β) (Real.cos α) E ≤ K.collisionMeasure := by
  rw [boundedCollisionMeasure_eq_withDensity, CollisionKernel.collisionMeasure,
    ← withDensity_smul _ (measurable_boundedCollisionDensity _ _ _ _)]
  apply withDensity_mono
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : boundedCollisionDensity (γ + a) (Real.cos β) (Real.cos α) E x = 0
  · simp [hx]
  · obtain ⟨hE, hr, ht⟩ := boundedCollisionDensity_ne_zero hx
    let z := x.1.1 - x.1.2
    let r := ‖z‖
    let θ := deviationAngle z (x.2 : Vel d)
    have hσ := norm_eq_of_mem_sphere x.2
    have hrpos : 0 < r := zero_lt_one.trans_le hr.1
    have hratio := abs_real_inner_div_norm_mul_norm_le_one z (x.2 : Vel d)
    rw [hσ, mul_one] at hratio
    have hcos : Real.cos θ = ⟪z, (x.2 : Vel d)⟫ / r :=
      Real.cos_arccos (abs_le.mp hratio).1 (abs_le.mp hratio).2
    have hθrange : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hαrange : α ∈ Icc 0 Real.pi := ⟨hα.le, hαβ.trans hβ⟩
    have hβrange : β ∈ Icc 0 Real.pi := ⟨hα.le.trans hαβ, hβ⟩
    have hθcos : Real.cos θ ∈ Icc (Real.cos β) (Real.cos α) := by rwa [hcos]
    have hlo : α ≤ θ := Real.strictAntiOn_cos.le_iff_ge hθrange hαrange |>.mp hθcos.2
    have hhi : θ ≤ β := Real.strictAntiOn_cos.le_iff_ge hβrange hθrange |>.mp hθcos.1
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi
      (half_pos (hα.trans_le hlo)) (by linarith [hθrange.2, Real.pi_pos])
    have hh : 2 ^ (-a) * r ^ a ≤ Real.sin (θ / 2) ^ (-a) := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), mul_comm, ← div_eq_mul_inv,
        ← Real.div_rpow hrpos.le (by norm_num)]
      calc
        (r / 2) ^ a ≤ 1 := by
          rw [← Real.one_rpow a]
          exact Real.rpow_le_rpow (div_nonneg hrpos.le (by norm_num))
            (by linarith [hr.2]) ha
        _ ≤ _ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hsin
          (Real.sin_le_one _) (neg_nonpos.mpr ha)
    have he : boundedCollisionDensity (γ + a) (Real.cos β) (Real.cos α) E x =
        ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ (γ + a)) := by
      unfold boundedCollisionDensity
      rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' energyBall E from hE)]
      simp only [boundedCollisionKernel, CollisionKernel.B, if_pos hr, if_pos ht, mul_one]
    rw [he, ← ENNReal.ofReal_mul (mul_nonneg hc (by positivity))]
    apply ENNReal.ofReal_le_ofReal
    change c * 2 ^ (-a) * r ^ (γ + a) ≤ K.B z x.2
    rw [Real.rpow_add hrpos,
      show c * 2 ^ (-a) * (r ^ γ * r ^ a) = (c * r ^ γ) * (2 ^ (-a) * r ^ a) by ring]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hc (Real.rpow_nonneg hrpos.le _))).trans
      (hK z x.2 hrpos hσ ⟨hα.trans_le hlo, hhi.trans hβθ⟩)

/-- A continuous multiplier has a finite upper bound wherever the bounded collision density is
nonzero, for nonnegative energy bound `E`. -/
private theorem exists_boundedCollision_multiplier_bound (q a b E : ℝ) (hE : 0 ≤ E)
    {f : Z → ℝ} (hf : Continuous f) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x, boundedCollisionDensity q a b E x ≠ 0 →
      ENNReal.ofReal (f x) ≤ C := by
  let B := (closedBall (0 : Vel d) (Real.sqrt E)) ×ˢ (closedBall (0 : Vel d) (Real.sqrt E))
  let S : Set Z := B ×ˢ univ
  have hball := isCompact_closedBall (0 : Vel d) (Real.sqrt E)
  have hB : IsCompact B := hball.prod hball
  haveI : CompactSpace (sphere (0 : Vel d) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hS : IsCompact S := hB.prod isCompact_univ
  obtain ⟨C, hC⟩ := hS.bddAbove_image hf.continuousOn
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun x hx => ENNReal.ofReal_le_ofReal ?_⟩
  have henergy := (boundedCollisionDensity_ne_zero hx).1
  change ‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 ≤ E at henergy
  have hb (v : Vel d) (hv : ‖v‖ ^ 2 ≤ E) : v ∈ closedBall 0 (Real.sqrt E) := by
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt hE]
    exact hv
  exact hC ⟨x, ⟨⟨hb _ (by linarith [sq_nonneg ‖x.1.2‖]),
    hb _ (by linarith [sq_nonneg ‖x.1.1‖])⟩, mem_univ _⟩, rfl⟩

/-- After conjugation by the velocity weight, the bounded model energy is the loss diagonal
plus a single compact quadratic pairing on velocity L². -/
theorem exists_boundedCollisionEnergy_split_compact (hd : 2 ≤ d) (q p : ℝ)
    {a b E : ℝ} (ha : -1 < a) (hb : b < 1) (hE : 0 ≤ E) :
    ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u : H,
      (∫⁻ v, boundedCollisionFrequency q a b E v *
        ENNReal.ofReal ((removeVelocityWeight p u) v ^ 2)) ≠ ⊤ →
      ((1 / 4 : ℝ≥0∞) * ∫⁻ x : Z,
        ENNReal.ofReal (linearizedDifference (removeVelocityWeight p u) x ^ 2)
          ∂boundedCollisionMeasure q a b E).toReal =
        (∫⁻ v, boundedCollisionFrequency q a b E v *
          ENNReal.ofReal ((removeVelocityWeight p u) v ^ 2)).toReal + ⟪u, K u⟫_ℝ := by
  let test (y : P) := Real.sqrt (stdMaxwellian d y.2) * bracket y.1 ^ (-(p / 2))
  have ht : Continuous test := continuous_maxwellian.sqrt.comp continuous_snd |>.mul
    ((continuous_bracket_rpow _).comp continuous_fst)
  have ht₀ (y : P) : 0 ≤ test y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (bracket_pos _).le _)
  let c (x : Z) := test (collisionPair x).1 * test (collisionPair x).1.swap
  let g (x : Z) := test (collisionPair x).1 * test (collisionPair x).2
  let h (x : Z) := test (collisionPair x).1 * test (collisionPair x).2.swap
  have hm := continuous_collisionPair (d := d)
  have hc : Continuous c :=
    (ht.comp hm.fst).mul (ht.comp (continuous_swap.comp hm.fst))
  have hg : Continuous g := (ht.comp hm.fst).mul (ht.comp hm.snd)
  have hh : Continuous h :=
    (ht.comp hm.fst).mul (ht.comp (continuous_swap.comp hm.snd))
  obtain ⟨C₀, hC₀t, hC₀⟩ := exists_boundedCollision_multiplier_bound q a b E hE hc
  obtain ⟨C₁, hC₁t, hC₁⟩ := exists_boundedCollision_multiplier_bound q a b E hE hg
  obtain ⟨C₂, hC₂t, hC₂⟩ := exists_boundedCollision_multiplier_bound q a b E hE hh
  obtain ⟨K₀, hK₀, hpair₀⟩ := exists_compact_boundedCollisionCrossLoss_withDensity
    q a b hE hc.measurable.ennreal_ofReal hC₀t hC₀
  obtain ⟨K₁, hK₁, hpair₁⟩ := exists_compact_boundedCollisionGain_withDensity
    hd false q ha hb hE hg.measurable.ennreal_ofReal hC₁t hC₁
  obtain ⟨K₂, hK₂, hpair₂⟩ := exists_compact_boundedCollisionGain_withDensity
    hd true q ha hb hE hh.measurable.ennreal_ofReal hC₂t hC₂
  refine ⟨K₀ - K₁ - K₂, (hK₀.sub hK₁).sub hK₂, fun u hfin => ?_⟩
  rw [boundedCollisionEnergy_split q a b E
    (measurable_removeVelocityWeight p (Lp.stronglyMeasurable u).measurable) hfin]
  simp only [sub_apply, inner_sub_right, hpair₀ u u, hpair₁ u u, hpair₂ u u]
  let μ := boundedCollisionMeasure (d := d) q a b E
  have hrewrite {m : Z → ℝ} (hm : Continuous m) (hm₀ : ∀ x, 0 ≤ m x) (f : Z → ℝ) :
      (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (m x))) = ∫ x, m x * f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hm₀ _), smul_eq_mul]
  rw [hrewrite hc (fun _ => mul_nonneg (ht₀ _) (ht₀ _)),
    hrewrite hg (fun _ => mul_nonneg (ht₀ _) (ht₀ _)),
    hrewrite hh (fun _ => mul_nonneg (ht₀ _) (ht₀ _))]
  have hc' : (∫ x : Z, perturbationTest (removeVelocityWeight p u) (collisionPair x).1 *
      perturbationTest (removeVelocityWeight p u) (collisionPair x).1.swap ∂μ) =
        ∫ x : Z, c x * (u x.1.1 * u x.1.2) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [c, test, collisionPair, Prod.fst_swap, Prod.snd_swap,
        perturbationTest, removeVelocityWeight]
      ring
  have hg' : (∫ x : Z, perturbationTest (removeVelocityWeight p u) (collisionPair x).1 *
      perturbationTest (removeVelocityWeight p u) (collisionPair x).2 ∂μ) =
        ∫ x : Z, g x * (u x.1.1 * u (gainPostVelocity false x)) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [g, test, collisionPair, perturbationTest, removeVelocityWeight, gainPostVelocity,
        Bool.false_eq_true, if_false]
      ring
  have hh' : (∫ x : Z, perturbationTest (removeVelocityWeight p u) (collisionPair x).1 *
      perturbationTest (removeVelocityWeight p u) (collisionPair x).2.swap ∂μ) =
        ∫ x : Z, h x * (u x.1.1 * u (gainPostVelocity true x)) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [h, test, collisionPair, Prod.fst_swap, Prod.snd_swap,
        perturbationTest, removeVelocityWeight, gainPostVelocity, if_true]
      ring
  rw [hc', hg', hh']
  ring

/-- `boundedCollisionFrequency q a b E v` is bounded above by `ENNReal.ofReal ((2 : ℝ) ^ |q|) *
sphereMeasure d univ`. -/
private theorem boundedCollisionFrequency_le (q a b E : ℝ) (v : Vel d) :
    boundedCollisionFrequency q a b E v ≤
      ENNReal.ofReal ((2 : ℝ) ^ |q|) * sphereMeasure d univ := by
  let C := ENNReal.ofReal ((2 : ℝ) ^ |q|) * sphereMeasure d univ
  have hμ : Measurable (fun w : Vel d => ENNReal.ofReal (stdMaxwellian d w)) :=
    continuous_maxwellian.measurable.ennreal_ofReal
  have hI : (∫ w : Vel d, stdMaxwellian d w) = 1 := integral_stdMaxwellian
  have hInt : Integrable (stdMaxwellian d) := by
    by_contra h
    rw [integral_undef h] at hI
    exact zero_ne_one hI
  have hMass : (∫⁻ w : Vel d, ENNReal.ofReal (stdMaxwellian d w)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun w => (stdMaxwellian_pos w).le), hI, ENNReal.ofReal_one]
  change _ ≤ C
  rw [← mul_one C, ← hMass, ← lintegral_const_mul C hμ]
  apply lintegral_mono
  intro vs
  apply mul_le_mul_left
  exact (lintegral_mono fun σ => boundedCollisionDensity_le q a b E ((v, vs), σ)).trans_eq
    (lintegral_const _)

/-- If `0 ≤ E` and `v` lies outside `closedBall 0 (Real.sqrt E)`, then `boundedCollisionFrequency
q a b E v` vanishes. -/
private theorem boundedCollisionFrequency_eq_zero_of_outside (q a b : ℝ) {E : ℝ}
    (hE : 0 ≤ E) {v : Vel d} (hv : v ∉ closedBall 0 (Real.sqrt E)) :
    boundedCollisionFrequency q a b E v = 0 := by
  unfold boundedCollisionFrequency
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Filter.Eventually.of_forall fun vs => ?_
  have h : ∀ σ : sphere (0 : Vel d) 1, boundedCollisionDensity q a b E ((v, vs), σ) = 0 := by
    intro σ
    by_contra he
    have hkin := (boundedCollisionDensity_ne_zero he).1
    change ‖v‖ ^ 2 + ‖vs‖ ^ 2 ≤ E at hkin
    apply hv
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt hE]
    linarith [sq_nonneg ‖vs‖]
  simp_rw [h, lintegral_zero, zero_mul, Pi.zero_apply]

/-- The weighted local loss diagonal is finite on the natural conjugated L² space. -/
theorem boundedCollision_diagonal_ne_top (q a b p : ℝ) {E : ℝ}
    (hE : 0 ≤ E) (u : H) :
    (∫⁻ v, boundedCollisionFrequency q a b E v *
      ENNReal.ofReal ((removeVelocityWeight p u) v ^ 2)) ≠ ⊤ := by
  let B := closedBall (0 : Vel d) (Real.sqrt E)
  let C := ENNReal.ofReal ((2 : ℝ) ^ |q|) * sphereMeasure d univ
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let w (v : Vel d) := (bracket v ^ (-(p / 2))) ^ 2
  have hw : Continuous w := (continuous_bracket_rpow _).pow _
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Vel d) (Real.sqrt E)).bddAbove_image
    hw.continuousOn
  have hf : (∫⁻ v, ENNReal.ofReal (u v ^ 2)) ≠ ⊤ := by
    have he (v : Vel d) : ENNReal.ofReal (u v ^ 2) = ‖u v‖ₑ ^ (2 : ℕ) := by
      rw [← enorm_pow, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    rw [← eLpNorm_two_sq, eLpNormWithoutMeasurability_eq (Lp.aestronglyMeasurable u)]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)
  refine ne_top_of_le_ne_top (b := C * ENNReal.ofReal A * ∫⁻ v, ENNReal.ofReal (u v ^ 2))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt ENNReal.ofReal_ne_top) hf) ?_
  rw [← lintegral_const_mul (C * ENNReal.ofReal A)
    ((Lp.stronglyMeasurable u).measurable.pow_const 2).ennreal_ofReal]
  apply lintegral_mono
  intro v
  dsimp only []
  by_cases hv : v ∈ B
  · have ha : w v ≤ A := hA ⟨v, hv, rfl⟩
    have hb := boundedCollisionFrequency_le q a b E v
    have hf' : (removeVelocityWeight p u v) ^ 2 ≤ A * u v ^ 2 := by
      change (bracket v ^ (-(p / 2)) * u v) ^ 2 ≤ A * u v ^ 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    refine (mul_le_mul' hb (ENNReal.ofReal_le_ofReal hf')).trans_eq ?_
    have hA₀ : 0 ≤ A := (sq_nonneg (bracket v ^ (-(p / 2)))).trans ha
    rw [ENNReal.ofReal_mul hA₀]
    exact (mul_assoc C _ _).symm
  · rw [boundedCollisionFrequency_eq_zero_of_outside q a b hE hv, zero_mul]
    exact bot_le

/-- The bounded model controls the interior norm of the conjugated input up to
a compact error. The ball determines the energy cap, while the angular interval
can be chosen inside any positive non-cutoff cap. -/
theorem exists_boundedCollision_local_control (hd : 2 ≤ d) (q p : ℝ)
    {α β T : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) (hT : 0 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ u : H,
      c * (∫⁻ v in {v : Vel d | ‖v‖ ≤ T}, ENNReal.ofReal (u v ^ 2)).toReal ≤
        ((1 / 4 : ℝ≥0∞) * ∫⁻ x : Z,
          ENNReal.ofReal (linearizedDifference (removeVelocityWeight p u) x ^ 2)
          ∂boundedCollisionMeasure q (Real.cos β) (Real.cos α) (T ^ 2 + (T + 2) ^ 2)).toReal +
        ‖K u‖ * ‖u‖ := by
  let E := T ^ 2 + (T + 2) ^ 2
  let a := Real.cos β
  let b := Real.cos α
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have ha : -1 < a := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨(hα.trans hαβ).le, hβ.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hβ
  have hb : b < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα.le, (hαβ.trans hβ).le⟩ hα
  obtain ⟨A, hA, hAt, hfreq⟩ := exists_boundedCollisionFrequency_ge hd q hα hαβ hβ hT
  obtain ⟨K, hK, hsplit⟩ := exists_boundedCollisionEnergy_split_compact hd q p ha hb hE
  let m : ℝ := (1 + T) ^ (-|p|)
  have hm : 0 < m := by dsimp [m]; positivity
  let c := A * ENNReal.ofReal m
  have hc : 0 < c := ENNReal.mul_pos hA.ne' (ENNReal.ofReal_pos.mpr hm).ne'
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top
  refine ⟨c.toReal, ENNReal.toReal_pos hc.ne' hct, K, hK, fun u => ?_⟩
  let S : Set (Vel d) := {v | ‖v‖ ≤ T}
  let J := ∫⁻ v in S, ENNReal.ofReal (u v ^ 2)
  let D := ∫⁻ v, boundedCollisionFrequency q a b E v *
    ENNReal.ofReal ((removeVelocityWeight p u) v ^ 2)
  have hD : D ≠ ⊤ := boundedCollision_diagonal_ne_top q a b p hE u
  have hB (v : Vel d) (hv : v ∈ S) : m ≤ bracket v ^ (-p) := by
    by_cases hp : p ≤ 0
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + T)
          (neg_nonpos.mpr (abs_nonneg _))).trans (Real.one_le_rpow (one_le_bracket _) (by linarith))
    · unfold m
      rw [abs_of_pos (lt_of_not_ge hp)]
      exact Real.rpow_le_rpow_of_nonpos (bracket_pos _)
        ((bracket_le_one_add v).trans (add_le_add_right hv _)) (by linarith)
  have hSJ : c * J ≤ D := by
    have hs : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
    unfold J
    rw [← lintegral_const_mul _ ((Lp.stronglyMeasurable u).measurable.pow_const 2).ennreal_ofReal,
      ← lintegral_indicator hs]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
      have hcomp := mul_le_mul' (hfreq v hv) (ENNReal.ofReal_le_ofReal (hB v hv))
      have h := mul_le_mul_left hcomp (ENNReal.ofReal (u v ^ 2))
      have hw : ENNReal.ofReal (bracket v ^ (-p)) * ENNReal.ofReal (u v ^ 2) =
          ENNReal.ofReal ((removeVelocityWeight p u) v ^ 2) := by
        have hpw : (bracket v ^ (-(p / 2))) ^ (2 : ℕ) = bracket v ^ (-p) := by
          rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (bracket_pos _).le,
            show -(p / 2) * 2 = -p by ring]
        unfold removeVelocityWeight
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos _).le _), mul_pow, hpw]
      calc
        _ ≤ (boundedCollisionFrequency q a b E v * ENNReal.ofReal (bracket v ^ (-p))) *
            ENNReal.ofReal (u v ^ 2) := h
        _ = _ := by rw [mul_assoc, hw]
    · rw [indicator_of_notMem hv]
      exact bot_le
  have hreal : c.toReal * J.toReal ≤ D.toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hD hSJ
  have hpair := hsplit u hD
  have hnorm := abs_real_inner_le_norm u (K u)
  change c.toReal * J.toReal ≤ _
  rw [hpair]
  rw [mul_comm ‖K u‖]
  linarith [neg_le_of_abs_le hnorm]

end KineticTheory.Boltzmann

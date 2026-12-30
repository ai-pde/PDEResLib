import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.CarlemanRepresentation
import PDEResLib.KineticTheory.Boltzmann.Operator.LinearizedDirichletForm
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The small-displacement model form for non-cutoff coercivity

The comparison at the start of Mouhot–Strain (2007), §4, transfers a local angular
lower bound to a model with bounded collision displacement.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- Product of Lebesgue measure on the incoming velocity pair and surface measure on the
scattering sphere. -/
private abbrev collisionBaseMeasure (d : ℕ) : Measure ((Vel d × Vel d) × sphere (0 : Vel d) 1) :=
  ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)

/-- If `‖σ‖ = 1`, then the norm of `postVel v vs σ - v` equals `‖v - vs‖ * Real.sin
(deviationAngle (v - vs) σ / 2)`. -/
private theorem norm_postVel_sub_eq_norm_mul_sin_half (v vs σ : Vel d) (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ - v‖ = ‖v - vs‖ * Real.sin (deviationAngle (v - vs) σ / 2) := by
  let t := deviationAngle (v - vs) σ
  have ht := abs_le.mp (abs_inner_div_norm_le_one (v - vs) hσ)
  have hcos : Real.cos t = ⟪v - vs, σ⟫ / ‖v - vs‖ := Real.cos_arccos ht.1 ht.2
  have ht₀ : 0 ≤ t := Real.arccos_nonneg _
  have htπ : t ≤ Real.pi := Real.arccos_le_pi _
  have hsin : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  change ‖postVel v vs σ - v‖ = ‖v - vs‖ * Real.sin (t / 2)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hsin)).mp
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ,
    mul_pow, Real.sin_sq_eq_half_sub, show 2 * (t / 2) = t by ring, hcos]
  ring

/-- The density of the model measure in §4 of Mouhot–Strain. The displacement and the
angle cutoffs are independent, and the relative speed is positive on the retained set. -/
def smallDisplacementDensity (q θ₀ : ℝ) (x : Z) : ℝ≥0∞ :=
  if 0 < ‖x.1.1 - x.1.2‖ ∧ deviationAngle (x.1.1 - x.1.2) x.2 ∈ Ioc 0 θ₀ ∧
      ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ≤ 1
  then ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ q)
  else 0

/-- `smallDisplacementDensity (d := d) q θ₀` is measurable. -/
theorem measurable_smallDisplacementDensity (q θ₀ : ℝ) :
    Measurable (smallDisplacementDensity (d := d) q θ₀) := by
  have hz : Continuous (fun x : Z ↦ x.1.1 - x.1.2) := by fun_prop
  have hσ : Continuous (fun x : Z ↦ (x.2 : Vel d)) := continuous_subtypeVal.comp continuous_snd
  have ht : Measurable (fun x : Z ↦ deviationAngle (x.1.1 - x.1.2) x.2) :=
    Real.continuous_arccos.measurable.comp ((hz.inner hσ).measurable.div hz.norm.measurable)
  have hv : Continuous (fun x : Z ↦ ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖) := by fun_prop
  unfold smallDisplacementDensity
  apply Measurable.ite
  · have h₁ : MeasurableSet {x : Z | 0 < ‖x.1.1 - x.1.2‖} :=
      measurableSet_lt measurable_const hz.norm.measurable
    have h₂ : MeasurableSet {x : Z | deviationAngle (x.1.1 - x.1.2) x.2 ∈ Ioc 0 θ₀} :=
      ht measurableSet_Ioc
    have h₃ : MeasurableSet {x : Z | ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ≤ 1} :=
      measurableSet_le hv.measurable measurable_const
    exact h₁.inter (h₂.inter h₃)
  · exact ENNReal.measurable_ofReal.comp (hz.norm.measurable.pow measurable_const)
  · exact measurable_const

/-- The measure of the bounded-displacement model in Mouhot–Strain, §4. -/
def smallDisplacementMeasure (q θ₀ : ℝ) : Measure Z :=
  (collisionBaseMeasure d).withDensity (smallDisplacementDensity q θ₀)

/-- The quadratic form with relative-speed exponent q and bounded displacement. -/
def smallDisplacementDirichletForm (q θ₀ : ℝ) (g : Vel d → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ x : Z, ENNReal.ofReal (linearizedDifference g x ^ 2)
    ∂smallDisplacementMeasure q θ₀

/-- The collision kernel dominates a multiple of the small-displacement density on the prescribed
angular range. -/
private theorem smallDisplacementDensity_mul_le {K : CollisionKernel d}
    {γ α θ₀ c : ℝ} (hα : 0 ≤ α) (hd : 1 ≤ d)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ)
    (x : Z) :
    ENNReal.ofReal c * smallDisplacementDensity (γ + α + (d : ℝ) - 1) θ₀ x ≤
      ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) := by
  unfold smallDisplacementDensity
  split
  · next h =>
    obtain ⟨hr, hθ, hdist⟩ := h
    let r := ‖x.1.1 - x.1.2‖
    let t := deviationAngle (x.1.1 - x.1.2) x.2
    let p := (d : ℝ) - 1 + α
    have hp : 0 ≤ p := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [p]
      linarith
    have htπ : t ≤ Real.pi := Real.arccos_le_pi _
    have ht : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [Real.pi_pos])
    have hs := norm_eq_of_mem_sphere x.2
    rw [norm_postVel_sub_eq_norm_mul_sin_half _ _ _ hs] at hdist
    have hr' : 0 < r := hr
    have hsin : r ≤ (Real.sin (t / 2))⁻¹ := by
      rw [← one_div, le_div_iff₀ ht]
      exact hdist
    have hpow : r ^ p ≤ Real.sin (t / 2) ^ (-p) := by
      rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
      exact Real.rpow_le_rpow hr'.le hsin hp
    by_cases hc : 0 ≤ c
    · rw [← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      have he : γ + α + (d : ℝ) - 1 = γ + p := by dsimp [p]; ring
      rw [he, Real.rpow_add hr, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (Real.rpow_nonneg hr.le _))).trans
        (hK _ _ hr hs hθ)
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hc)]
  · simp

/-- The local angular lower bound in Mouhot–Strain, Proposition 4.1, dominates the
small-displacement model form. The statement uses the joint kernel lower bound. -/
theorem smallDisplacementDirichletForm_le {K : CollisionKernel d} {γ α θ₀ c : ℝ}
    (hα : 0 ≤ α) (hd : 1 ≤ d)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ)
    (g : Vel d → ℝ) :
    ENNReal.ofReal c * smallDisplacementDirichletForm (γ + α + (d : ℝ) - 1) θ₀ g ≤
      linearizedDirichletForm K g := by
  have hμ : (collisionBaseMeasure d).withDensity
      (ENNReal.ofReal c • smallDisplacementDensity (γ + α + (d : ℝ) - 1) θ₀) ≤
      K.collisionMeasure :=
    by
      unfold CollisionKernel.collisionMeasure
      apply withDensity_mono
      exact Filter.Eventually.of_forall fun x ↦ smallDisplacementDensity_mul_le hα hd hK x
  rw [withDensity_smul _ (measurable_smallDisplacementDensity _ _)] at hμ
  unfold smallDisplacementDirichletForm linearizedDirichletForm smallDisplacementMeasure
  rw [mul_left_comm]
  let f (x : Z) := ENNReal.ofReal (linearizedDifference g x ^ 2)
  have h : ENNReal.ofReal c • (∫⁻ x, f x
      ∂(collisionBaseMeasure d).withDensity (smallDisplacementDensity (γ + α + (d : ℝ) - 1) θ₀)) ≤
      ∫⁻ x, f x ∂K.collisionMeasure := by
    rw [← lintegral_smul_measure]
    exact lintegral_mono' hμ le_rfl
  exact mul_le_mul' le_rfl h

/-- Local notation for `(Vel d × Vel d) × (Vel d × Vel d)`. -/
local notation "Pairs" => (Vel d × Vel d) × (Vel d × Vel d)

/-- The power-law collision kernel restricted to angles in $(0,θ₀]$, with kinetic factor zero at
nonpositive radii. -/
private def angularPowerKernel (q θ₀ : ℝ) : CollisionKernel d where
  kin r := if 0 < r then r ^ q else 0
  ang t := if Real.arccos t ∈ Ioc 0 θ₀ then 1 else 0
  kin_nonneg r := by split_ifs with h; exacts [Real.rpow_nonneg h.le _, le_rfl]
  ang_nonneg t := by split_ifs <;> norm_num

/-- `(angularPowerKernel (d := d) q θ₀).kin` is measurable. -/
private theorem measurable_angularPowerKernel_kin (q θ₀ : ℝ) :
    Measurable (angularPowerKernel (d := d) q θ₀).kin :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow measurable_const) measurable_const

/-- `(angularPowerKernel (d := d) q θ₀).ang` is measurable. -/
private theorem measurable_angularPowerKernel_ang (q θ₀ : ℝ) :
    Measurable (angularPowerKernel (d := d) q θ₀).ang :=
  Measurable.ite (measurableSet_Ioc.preimage Real.continuous_arccos.measurable)
    measurable_const measurable_const

/-- Collision pairs for which the first particle moves by at most one. -/
private def displacementSet : Set Pairs := {p | ‖p.2.1 - p.1.1‖ ≤ 1}

/-- `displacementSet (d := d)` is measurable. -/
private theorem measurableSet_displacementSet : MeasurableSet (displacementSet (d := d)) :=
  measurableSet_le (by fun_prop : Measurable (fun p : Pairs ↦ ‖p.2.1 - p.1.1‖))
    measurable_const

/-- `Prod.swap ⁻¹' (displacementSet (d := d))` equals `displacementSet`. -/
private theorem displacementSet_preimage_swap :
    Prod.swap ⁻¹' (displacementSet (d := d)) = displacementSet := by
  ext p
  change ‖p.1.1 - p.2.1‖ ≤ 1 ↔ ‖p.2.1 - p.1.1‖ ≤ 1
  rw [norm_sub_rev]

/-- `(collisionBaseMeasure d).withDensity (smallDisplacementDensity q θ₀)` equals
`((angularPowerKernel (d := d) q θ₀).collisionMeasure).restrict (collisionPair ⁻¹'
displacementSet)`. -/
private theorem withDensity_smallDisplacementDensity (q θ₀ : ℝ) :
    (collisionBaseMeasure d).withDensity (smallDisplacementDensity q θ₀) =
      ((angularPowerKernel (d := d) q θ₀).collisionMeasure).restrict
        (collisionPair ⁻¹' displacementSet) := by
  rw [CollisionKernel.collisionMeasure,
    restrict_withDensity (measurableSet_displacementSet.preimage
      continuous_collisionPair.measurable), ← withDensity_indicator
      (measurableSet_displacementSet.preimage continuous_collisionPair.measurable)]
  congr 1
  funext x
  by_cases hv : x ∈ collisionPair ⁻¹' displacementSet
  · have hv' : ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ≤ 1 := hv
    rw [indicator_of_mem hv]
    simp [smallDisplacementDensity, angularPowerKernel, CollisionKernel.B, deviationAngle, hv']
    split_ifs <;> simp_all
  · have hv' : ¬ ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ≤ 1 := hv
    rw [indicator_of_notMem hv]
    simp [smallDisplacementDensity, hv']

/-- The small-displacement model preserves the pre/post-collisional exchange of pairs. -/
theorem map_smallDisplacementCollisionPair_eq (q θ₀ : ℝ) :
    (smallDisplacementMeasure (d := d) q θ₀).map collisionPair =
      (smallDisplacementMeasure (d := d) q θ₀).map
        (Prod.swap ∘ collisionPair) := by
  let K : CollisionKernel d := angularPowerKernel q θ₀
  have hk := measurable_angularPowerKernel_kin q θ₀ (d := d)
  have hb := measurable_angularPowerKernel_ang q θ₀ (d := d)
  have hf := continuous_collisionPair (d := d) |>.measurable
  have hg := continuous_swap.measurable.comp hf
  have he : (Prod.swap ∘ collisionPair) ⁻¹' (displacementSet (d := d)) =
      collisionPair ⁻¹' displacementSet := by
    rw [preimage_comp, displacementSet_preimage_swap]
  rw [smallDisplacementMeasure, withDensity_smallDisplacementDensity, ← Measure.restrict_map hf
    measurableSet_displacementSet, ← he, ← Measure.restrict_map hg measurableSet_displacementSet,
    map_collisionPair_eq K hk hb]

/-- Pre/post symmetrization identifies the real model energy with its incoming pairing.
Integrability of the incoming pairing suffices by pre/post exchange. -/
theorem smallDisplacementDirichletForm_toReal_eq (q θ₀ : ℝ)
    {g : Vel d → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x : Z ↦
      -linearizedDifference g x * linearizedPairTest g (collisionPair x).1)
      (smallDisplacementMeasure q θ₀)) :
    (smallDisplacementDirichletForm q θ₀ g).toReal =
      (1 / 2 : ℝ) * ∫ x : Z, -linearizedDifference g x * linearizedPairTest g (collisionPair x).1
        ∂smallDisplacementMeasure q θ₀ :=
  linearizedEnergy_toReal_eq_of_map_swap (map_smallDisplacementCollisionPair_eq q θ₀) hg hi

/-- The bounded-displacement model in Carleman coordinates. The inner radial variable
is the displacement of the first velocity, so the truncation becomes the interval (0, 1]. -/
theorem lintegral_smallDisplacementMeasure_eq_orthogonal (hd : 2 ≤ d) (q θ₀ : ℝ)
    {F : Pairs → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (collisionPair x) ∂smallDisplacementMeasure q θ₀) =
      ∫⁻ v : Vel d, ∫⁻ e : sphere (0 : Vel d) 1, (∫⁻ t in Ioc (0 : ℝ) 1,
        ∫⁻ y : (ℝ ∙ (e : Vel d))ᗮ,
          let h := t • (e : Vel d)
          let r := ‖h + (y : Vel d)‖
          let a := Real.arccos ((‖(y : Vel d)‖ ^ 2 - t ^ 2) / r ^ 2)
          if a ∈ Ioc 0 θ₀ then
            ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * (t / r) ^ (d - 2) * r ^ q) *
              F ((v, v + h + y), (v + h, v + y))
          else 0) ∂sphereMeasure d := by
  let K : CollisionKernel d := angularPowerKernel q θ₀
  have hk := measurable_angularPowerKernel_kin q θ₀ (d := d)
  have hb := measurable_angularPowerKernel_ang q θ₀ (d := d)
  let G := displacementSet.indicator F
  have hG : Measurable G := hF.indicator measurableSet_displacementSet
  rw [smallDisplacementMeasure, withDensity_smallDisplacementDensity,
    ← lintegral_indicator (measurableSet_displacementSet.preimage
      continuous_collisionPair.measurable)]
  change (∫⁻ x, G (collisionPair x) ∂K.collisionMeasure) = _
  have hB : Measurable (fun x : Z ↦ ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)) :=
    (K.measurable_B_comp hk hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hGC : Measurable (fun x : Z ↦ G (collisionPair x)) :=
    hG.comp continuous_collisionPair.measurable
  rw [CollisionKernel.collisionMeasure, lintegral_withDensity_eq_lintegral_mul _ hB hGC]
  have hm := hB.mul hGC
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _
    hm.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro v
  change (∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ) *
    G ((v, vs), (postVel v vs σ, postVelStar v vs σ)) ∂sphereMeasure d) = _
  rw [lintegral_kernel_mul_eq_lintegral_orthogonal hd K hk hb v
    (F := fun p ↦ G ((v, p.1), (p.2.1, p.2.2))) (hG.comp (by fun_prop))]
  apply lintegral_congr
  intro e
  rw [← Measure.restrict_restrict_of_subset (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h ↦ h.1)]
  rw [← lintegral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := ht
  have he : ‖t • (e : Vel d)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht₀.le, norm_eq_of_mem_sphere e, mul_one]
  have hr (y : (ℝ ∙ (e : Vel d))ᗮ) : 0 < ‖t • (e : Vel d) + (y : Vel d)‖ := by
    have he' : t • (e : Vel d) ∈ ℝ ∙ (e : Vel d) := Submodule.smul_mem _
      _ (Submodule.mem_span_singleton_self _)
    have ho : ⟪t • (e : Vel d), (y : Vel d)⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp y.property _ he'
    have hs := norm_add_sq_real (t • (e : Vel d)) (y : Vel d)
    rw [ho, he] at hs
    by_contra! h
    rw [le_antisymm h (norm_nonneg _)] at hs
    nlinarith [sq_nonneg ‖(y : Vel d)‖]
  by_cases h1 : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht₀, h1⟩)]
    apply lintegral_congr
    intro y
    have hy : ((v, v + t • (e : Vel d) + (y : Vel d)),
        (v + t • (e : Vel d), v + (y : Vel d))) ∈ displacementSet := by
      change ‖v + t • (e : Vel d) - v‖ ≤ 1
      simpa only [add_sub_cancel_left, he] using h1
    simp only [G, indicator_of_mem hy, K, angularPowerKernel, ite_eq_left (hr y), he]
    split_ifs <;> simp only [mul_one, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤
      (2 : ℝ) ^ (d - 1) * (t / ‖t • (e : Vel d) + (y : Vel d)‖) ^ (d - 2)), mul_assoc]
  · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ h1 h.2)]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall fun y ↦ by
      have hy : ((v, v + t • (e : Vel d) + (y : Vel d)),
          (v + t • (e : Vel d), v + (y : Vel d))) ∉ displacementSet := by
        change ¬ ‖v + t • (e : Vel d) - v‖ ≤ 1
        simpa only [add_sub_cancel_left, he] using h1
      simp [G, indicator_of_notMem hy]

/-- The angular mass of the model, which enters the loss frequency, depends on the
relative speed alone. The retained angles satisfy the two model cutoffs. -/
theorem lintegral_smallDisplacementDensity_sphere (hd : 2 ≤ d) (q θ₀ : ℝ)
    {v vs : Vel d} (hr : 0 < ‖v - vs‖) :
    (∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ ((v, vs), σ)
      ∂sphereMeasure d) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
          (if θ ∈ Ioc 0 θ₀ ∧ ‖v - vs‖ * Real.sin (θ / 2) ≤ 1
            then ENNReal.ofReal (‖v - vs‖ ^ q) else 0) := by
  let r := ‖v - vs‖
  let F (θ : ℝ) : ℝ≥0∞ :=
    if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ≤ 1 then ENNReal.ofReal (r ^ q) else 0
  have hF : Measurable F := by
    have hs : Measurable (fun θ : ℝ ↦ r * Real.sin (θ / 2)) := by fun_prop
    exact Measurable.ite (measurableSet_Ioc.inter (measurableSet_le hs measurable_const))
      measurable_const measurable_const
  have he (σ : sphere (0 : Vel d) 1) :
      smallDisplacementDensity q θ₀ ((v, vs), σ) = F (deviationAngle (v - vs) σ) := by
    unfold smallDisplacementDensity F
    simp only [hr, true_and]
    rw [norm_postVel_sub_eq_norm_mul_sin_half v vs σ (norm_eq_of_mem_sphere σ)]
  simp_rw [he]
  exact lintegral_deviationAngle hd hr hF

/-- A subcap inside the two cutoffs gives the lower bound for the angular mass.
The aperture is proportional to the reciprocal of one plus the relative speed. -/
theorem smallDisplacementAngularMass_lower (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) {v vs : Vel d} (hr : 0 < ‖v - vs‖) :
    let δ := min θ₀ 1 / (1 + ‖v - vs‖)
    ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        (ENNReal.ofReal (δ / 2) *
          (ENNReal.ofReal ((δ / Real.pi) ^ (d - 2)) * ENNReal.ofReal (‖v - vs‖ ^ q))) ≤
      ∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ ((v, vs), σ)
        ∂sphereMeasure d := by
  let r := ‖v - vs‖
  let δ := min θ₀ 1 / (1 + r)
  have hr' : 0 < r := hr
  have hδ : 0 < δ := div_pos (lt_min hθ₀ one_pos) (by positivity)
  have hδ₁ : δ ≤ min θ₀ 1 :=
    div_le_self (le_of_lt (lt_min hθ₀ one_pos)) (by linarith)
  have hδθ : δ ≤ θ₀ := hδ₁.trans (min_le_left _ _)
  have hδunit : δ ≤ 1 := hδ₁.trans (min_le_right _ _)
  have hδr : r * δ ≤ 1 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + r), one_mul]
    exact (mul_le_of_le_one_right hr'.le (min_le_right _ _)).trans (by linarith)
  dsimp only
  rw [lintegral_smallDisplacementDensity_sphere hd q θ₀ hr]
  apply mul_le_mul_right
  let C := ENNReal.ofReal ((δ / Real.pi) ^ (d - 2)) * ENNReal.ofReal (r ^ q)
  let A := Ioo (δ / 2) δ
  have hA : A ⊆ Ioo 0 Real.pi := fun θ h ↦ ⟨(half_pos hδ).trans h.1,
    h.2.trans_le (hδunit.trans (by linarith [Real.pi_gt_three]))⟩
  let F (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
    (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ≤ 1 then ENNReal.ofReal (r ^ q) else 0)
  have hl : (∫⁻ _ in A, C) ≤ ∫⁻ θ in A, F θ := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro θ hθ
    have ht : 0 < θ := (hA hθ).1
    have hsin : δ / Real.pi ≤ Real.sin θ := by
      calc
        δ / Real.pi = 2 / Real.pi * (δ / 2) := by ring
        _ ≤ 2 / Real.pi * θ := mul_le_mul_of_nonneg_left hθ.1.le (by positivity)
        _ ≤ Real.sin θ := Real.mul_le_sin ht.le
          (hθ.2.le.trans (hδunit.trans (by linarith [Real.pi_gt_three])))
    have hprod : r * Real.sin (θ / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((Real.sin_le (half_pos ht).le).trans (by linarith [hθ.2]))
        hr'.le).trans hδr
    unfold F
    rw [ite_eq_left ⟨⟨ht, hθ.2.le.trans hδθ⟩, hprod⟩]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) hsin _)) _
  have hAvol : volume A = ENNReal.ofReal (δ / 2) := by
    unfold A
    rw [Real.volume_Ioo, show δ - δ / 2 = δ / 2 by ring]
  rw [lintegral_const, Measure.restrict_apply_univ, hAvol, mul_comm] at hl
  exact hl.trans (lintegral_mono_set hA)

/-- `smallDisplacementDensity q θ₀ (exchangeParticleLabels x)` equals `smallDisplacementDensity q
θ₀ x`. -/
private theorem smallDisplacementDensity_exchangeParticleLabels (q θ₀ : ℝ) (x : Z) :
    smallDisplacementDensity q θ₀ (exchangeParticleLabels x) =
      smallDisplacementDensity q θ₀ x := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  change (if 0 < ‖vs - v‖ ∧ deviationAngle (vs - v) (-(σ : Vel d)) ∈ Ioc 0 θ₀ ∧
      ‖postVel vs v (-(σ : Vel d)) - vs‖ ≤ 1 then ENNReal.ofReal (‖vs - v‖ ^ q) else 0) =
    (if 0 < ‖v - vs‖ ∧ deviationAngle (v - vs) σ ∈ Ioc 0 θ₀ ∧
      ‖postVel v vs σ - v‖ ≤ 1 then ENNReal.ofReal (‖v - vs‖ ^ q) else 0)
  have hθ : deviationAngle (vs - v) (-(σ : Vel d)) = deviationAngle (v - vs) σ := by
    rw [show vs - v = -(v - vs) by abel, deviationAngle, deviationAngle,
      norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hpost : postVel vs v (-(σ : Vel d)) = postVelStar v vs σ :=
    congrArg (fun p : Pairs ↦ p.2.1) (collisionPair_exchangeParticleLabels ((v, vs), σ))
  rw [hθ, hpost, postVelStar_sub_self, norm_neg, norm_sub_rev vs v]

/-- The model measure is invariant under simultaneous exchange of both particle labels. -/
theorem measurePreserving_exchangeParticleLabels (q θ₀ : ℝ) :
    MeasurePreserving (exchangeParticleLabels (d := d))
      (smallDisplacementMeasure q θ₀) (smallDisplacementMeasure q θ₀) :=
  measurePreserving_exchangeParticleLabels_withDensity
    (measurable_smallDisplacementDensity q θ₀)
    (smallDisplacementDensity_exchangeParticleLabels q θ₀)

/-- The density of the pure-power model on a displacement window below the angular cap. -/
def displacementWindowDensity (q θ₀ lo hi : ℝ) (x : Z) : ℝ≥0∞ :=
  if 0 < ‖x.1.1 - x.1.2‖ ∧ deviationAngle (x.1.1 - x.1.2) x.2 ∈ Ioc 0 θ₀ ∧
      ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ∈ Icc lo hi
  then ENNReal.ofReal (‖x.1.1 - x.1.2‖ ^ q)
  else 0

/-- Displacement window densities are measurable for all real powers and endpoints. -/
theorem measurable_displacementWindowDensity (q θ₀ lo hi : ℝ) :
    Measurable (displacementWindowDensity (d := d) q θ₀ lo hi) := by
  let z (x : Z) := x.1.1 - x.1.2
  have hz : Continuous z := by unfold z; fun_prop
  have hs : Continuous (fun x : Z ↦ (x.2 : Vel d)) :=
    continuous_subtypeVal.comp continuous_snd
  have ha : Measurable (fun x : Z ↦ deviationAngle (z x) x.2) :=
    Real.continuous_arccos.measurable.comp ((hz.inner hs).measurable.div hz.norm.measurable)
  have hd : Measurable (fun x : Z ↦ ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖) := by
    fun_prop
  have h₁ : MeasurableSet {x : Z | 0 < ‖z x‖} :=
    measurableSet_lt measurable_const hz.norm.measurable
  have h₂ : MeasurableSet {x : Z | deviationAngle (z x) x.2 ∈ Ioc 0 θ₀} := ha measurableSet_Ioc
  have h₃ : MeasurableSet {x : Z | ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ∈ Icc lo hi} :=
    hd measurableSet_Icc
  exact Measurable.ite (h₁.inter (h₂.inter h₃))
    (ENNReal.measurable_ofReal.comp (hz.norm.measurable.pow measurable_const)) measurable_const

/-- The pure-power model restricted to a displacement interval and an angular cap. -/
def displacementWindowMeasure (q θ₀ lo hi : ℝ) : Measure Z :=
  (collisionBaseMeasure d).withDensity (displacementWindowDensity q θ₀ lo hi)

/-- The annular model is invariant under simultaneous exchange of both particle labels. -/
theorem measurePreserving_exchangeParticleLabels_window (q θ₀ lo hi : ℝ) :
    MeasurePreserving (exchangeParticleLabels (d := d))
      (displacementWindowMeasure q θ₀ lo hi) (displacementWindowMeasure q θ₀ lo hi) := by
  apply measurePreserving_exchangeParticleLabels_withDensity
    (measurable_displacementWindowDensity q θ₀ lo hi)
  rintro ⟨⟨v, vs⟩, σ⟩
  change (if 0 < ‖vs - v‖ ∧ deviationAngle (vs - v) (-(σ : Vel d)) ∈ Ioc 0 θ₀ ∧
      ‖postVel vs v (-(σ : Vel d)) - vs‖ ∈ Icc lo hi
      then ENNReal.ofReal (‖vs - v‖ ^ q) else 0) =
    (if 0 < ‖v - vs‖ ∧ deviationAngle (v - vs) σ ∈ Ioc 0 θ₀ ∧
      ‖postVel v vs σ - v‖ ∈ Icc lo hi then ENNReal.ofReal (‖v - vs‖ ^ q) else 0)
  have hθ : deviationAngle (vs - v) (-(σ : Vel d)) = deviationAngle (v - vs) σ := by
    rw [show vs - v = -(v - vs) by abel, deviationAngle, deviationAngle,
      norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hpost : postVel vs v (-(σ : Vel d)) = postVelStar v vs σ :=
    congrArg (fun p : Pairs ↦ p.2.1) (collisionPair_exchangeParticleLabels ((v, vs), σ))
  rw [hθ, hpost, postVelStar_sub_self, norm_neg, norm_sub_rev vs v]

/-- The angular mass on a displacement window has a polar angle representation. -/
theorem lintegral_displacementWindowDensity_sphere (hd : 2 ≤ d) (q θ₀ lo hi : ℝ)
    {v vs : Vel d} (hr : 0 < ‖v - vs‖) :
    (∫⁻ σ : sphere (0 : Vel d) 1, displacementWindowDensity q θ₀ lo hi ((v, vs), σ)
      ∂sphereMeasure d) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
          (if θ ∈ Ioc 0 θ₀ ∧ ‖v - vs‖ * Real.sin (θ / 2) ∈ Icc lo hi
            then ENNReal.ofReal (‖v - vs‖ ^ q) else 0) := by
  let r := ‖v - vs‖
  let F (θ : ℝ) : ℝ≥0∞ :=
    if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ∈ Icc lo hi then ENNReal.ofReal (r ^ q) else 0
  have hF : Measurable F := by
    have hs : Measurable (fun θ : ℝ ↦ r * Real.sin (θ / 2)) := by fun_prop
    exact Measurable.ite (measurableSet_Ioc.inter (hs measurableSet_Icc))
      measurable_const measurable_const
  have he (σ : sphere (0 : Vel d) 1) :
      displacementWindowDensity q θ₀ lo hi ((v, vs), σ) = F (deviationAngle (v - vs) σ) := by
    unfold displacementWindowDensity F
    simp only [hr, true_and]
    rw [norm_postVel_sub_eq_norm_mul_sin_half v vs σ (norm_eq_of_mem_sphere σ)]
  simp_rw [he]
  exact lintegral_deviationAngle hd hr hF

/-- Collision pairs for which the first particle's displacement has norm in `Icc lo hi`. -/
private def displacementWindowSet (lo hi : ℝ) : Set Pairs :=
  {p | ‖p.2.1 - p.1.1‖ ∈ Icc lo hi}

/-- `displacementWindowSet (d := d) lo hi` is measurable. -/
private theorem measurableSet_displacementWindowSet (lo hi : ℝ) :
    MeasurableSet (displacementWindowSet (d := d) lo hi) :=
  (continuous_norm.comp (continuous_snd.fst.sub continuous_fst.fst)).measurable
    measurableSet_Icc

/-- `displacementWindowMeasure (d := d) q θ₀ lo hi` equals `((angularPowerKernel (d := d) q
θ₀).collisionMeasure).restrict (collisionPair ⁻¹' displacementWindowSet lo hi)`. -/
private theorem displacementWindowMeasure_eq_restrict (q θ₀ lo hi : ℝ) :
    displacementWindowMeasure (d := d) q θ₀ lo hi =
      ((angularPowerKernel (d := d) q θ₀).collisionMeasure).restrict
        (collisionPair ⁻¹' displacementWindowSet lo hi) := by
  rw [CollisionKernel.collisionMeasure,
    restrict_withDensity ((measurableSet_displacementWindowSet lo hi).preimage
      continuous_collisionPair.measurable), ← withDensity_indicator
      ((measurableSet_displacementWindowSet lo hi).preimage continuous_collisionPair.measurable)]
  unfold displacementWindowMeasure displacementWindowDensity
  congr 1
  funext x
  by_cases hv : x ∈ collisionPair ⁻¹' displacementWindowSet lo hi
  · have hv' : ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ∈ Icc lo hi := hv
    rw [indicator_of_mem hv]
    simp [angularPowerKernel, CollisionKernel.B, deviationAngle, hv']
    split_ifs <;> simp_all
  · have hv' : ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ∉ Icc lo hi := hv
    rw [indicator_of_notMem hv]
    simp [hv']

/-- Restricting the model to a displacement window preserves pre/post-collisional exchange. -/
theorem map_displacementWindowCollisionPair_eq (q θ₀ lo hi : ℝ) :
    (displacementWindowMeasure (d := d) q θ₀ lo hi).map collisionPair =
      (displacementWindowMeasure (d := d) q θ₀ lo hi).map
        (Prod.swap ∘ collisionPair) := by
  let K : CollisionKernel d := angularPowerKernel q θ₀
  have hf := continuous_collisionPair (d := d) |>.measurable
  have hg := continuous_swap.measurable.comp hf
  have he : (Prod.swap ∘ collisionPair) ⁻¹' (displacementWindowSet (d := d) lo hi) =
      collisionPair ⁻¹' displacementWindowSet lo hi := by
    ext x
    change ‖(collisionPair x).1.1 - (collisionPair x).2.1‖ ∈ Icc lo hi ↔
      ‖(collisionPair x).2.1 - (collisionPair x).1.1‖ ∈ Icc lo hi
    rw [norm_sub_rev]
  rw [displacementWindowMeasure_eq_restrict, ← Measure.restrict_map hf
    (measurableSet_displacementWindowSet lo hi), ← he, ← Measure.restrict_map hg
    (measurableSet_displacementWindowSet lo hi), map_collisionPair_eq K
    (measurable_angularPowerKernel_kin q θ₀) (measurable_angularPowerKernel_ang q θ₀)]

/-- A bounded displacement interval below the angular cap gives a measure dominated by
the non-cutoff measure, up to the scale factor from the upper displacement bound. -/
theorem smul_displacementWindowMeasure_le {K : CollisionKernel d}
    {γ α θ₀ c hi : ℝ} (hc : 0 ≤ c) (hhi : 0 < hi) (hp : 0 ≤ (d : ℝ) - 1 + α)
    (hK : ∀ z σ : Vel d, 0 < ‖z‖ → ‖σ‖ = 1 → deviationAngle z σ ∈ Ioc 0 θ₀ →
      c * ‖z‖ ^ γ * Real.sin (deviationAngle z σ / 2) ^ (-((d : ℝ) - 1 + α)) ≤ K.B z σ)
    (lo : ℝ) :
    ENNReal.ofReal (c * hi ^ (-((d : ℝ) - 1 + α))) •
      displacementWindowMeasure (γ + ((d : ℝ) - 1 + α)) θ₀ lo hi ≤ K.collisionMeasure := by
  let B : Measure Z := collisionBaseMeasure d
  let p := (d : ℝ) - 1 + α
  let W := displacementWindowDensity (d := d) (γ + p) θ₀ lo hi
  have hw : Measurable W := measurable_displacementWindowDensity _ _ _ _
  change ENNReal.ofReal (c * hi ^ (-p)) • B.withDensity W ≤ B.withDensity _
  rw [← withDensity_smul _ hw]
  apply withDensity_mono
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rcases x with ⟨⟨v, vs⟩, σ⟩
  let r := ‖v - vs‖
  let θ := deviationAngle (v - vs) σ
  change ENNReal.ofReal (c * hi ^ (-p)) * W ((v, vs), σ) ≤ ENNReal.ofReal (K.B (v - vs) σ)
  unfold W displacementWindowDensity
  split
  · next h =>
    obtain ⟨hr, hθ, hdisp⟩ := h
    have hσ := norm_eq_of_mem_sphere σ
    have htπ : θ ≤ Real.pi := Real.arccos_le_pi _
    have ht : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [Real.pi_pos])
    have hdist : ‖postVel v vs σ - v‖ = r * Real.sin (θ / 2) :=
      norm_postVel_sub_eq_norm_mul_sin_half v vs σ hσ
    have hrhi : r / hi ≤ (Real.sin (θ / 2))⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hhi ht, one_mul]
      exact hdist ▸ hdisp.2
    have hpow : (r / hi) ^ p ≤ Real.sin (θ / 2) ^ (-p) := by
      rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
      exact Real.rpow_le_rpow (div_nonneg hr.le hhi.le) hrhi hp
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg hhi.le _))]
    apply ENNReal.ofReal_le_ofReal
    change c * hi ^ (-p) * r ^ (γ + p) ≤ _
    rw [Real.rpow_add hr, Real.rpow_neg hhi.le, show
      c * (hi ^ p)⁻¹ * (r ^ γ * r ^ p) = c * r ^ γ * (r ^ p / hi ^ p) by ring,
      ← Real.div_rpow hr.le hhi.le]
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (Real.rpow_nonneg hr.le _))).trans
      (hK _ _ hr hσ hθ)
  · simp

/-- The outgoing partner leaves the incoming partner ball by at least the lower
displacement radius, since the two particles have opposite changes in velocity. -/
theorem sub_norm_le_norm_postVelStar_of_displacement {v vs σ : Vel d} {R : ℝ}
    (hR : R ≤ ‖postVel v vs σ - v‖) :
    R - ‖vs‖ ≤ ‖postVelStar v vs σ‖ := by
  have h := norm_sub_le (postVelStar v vs σ) vs
  rw [postVelStar_sub_self, norm_neg] at h
  linarith

/-- Swapping the pre- and post-collisional arguments in a lower integral over
the displacement window leaves the integral unchanged. -/
theorem lintegral_displacementWindow_swap (q θ₀ lo hi : ℝ)
    {F : Pairs → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (collisionPair x) ∂displacementWindowMeasure q θ₀ lo hi) =
      ∫⁻ x, F ((collisionPair x).swap) ∂displacementWindowMeasure q θ₀ lo hi := by
  have hf := continuous_collisionPair (d := d) |>.measurable
  change (∫⁻ x, F (collisionPair x) ∂displacementWindowMeasure q θ₀ lo hi) =
    ∫⁻ x, F ((Prod.swap ∘ collisionPair) x) ∂displacementWindowMeasure q θ₀ lo hi
  rw [← lintegral_map hF hf, ← lintegral_map hF (continuous_swap.measurable.comp hf),
    map_displacementWindowCollisionPair_eq]

end KineticTheory.Boltzmann

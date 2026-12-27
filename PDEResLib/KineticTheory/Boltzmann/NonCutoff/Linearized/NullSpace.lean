import PDEResLib.KineticTheory.Boltzmann.CollisionGeometry.CollisionInvariants
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacement
import PDEResLib.Toolkit.MeasureTheory.Convolution.Mollifier

set_option synthInstance.maxSize 512

/-! # The null space of the small-displacement model form

A measurable, locally integrable perturbation `g = √M ψ` with zero small-displacement Dirichlet
form agrees almost everywhere with `√M` times a collision invariant: mollification reduces to the
differentiable case. This is the null-space step of Mouhot–Strain (2007), §4.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped RealInnerProductSpace Topology ENNReal Convolution

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The unweighted change of the sum of a function at the two colliding velocities. -/
def collisionInvariantDefect (ψ : Vel d → ℝ) (x : Z) : ℝ :=
  let p := collisionPair x
  ψ p.2.1 + ψ p.2.2 - (ψ p.1.1 + ψ p.1.2)

/-- `linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) x` equals `(Real.sqrt
(stdMaxwellian d x.1.1) * Real.sqrt (stdMaxwellian d x.1.2)) * collisionInvariantDefect ψ x`. -/
private theorem linearizedDifference_sqrtMaxwellian_eq (ψ : Vel d → ℝ) (x : Z) :
    linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) x =
      (Real.sqrt (stdMaxwellian d x.1.1) * Real.sqrt (stdMaxwellian d x.1.2)) *
        collisionInvariantDefect ψ x := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  let a (w : Vel d) := Real.sqrt (stdMaxwellian d w)
  have balance := sqrt_stdMaxwellian_mul_post v vs σ (norm_eq_of_mem_sphere σ)
  change a (postVel v vs σ) * a (postVelStar v vs σ) = a v * a vs at balance
  change a (postVelStar v vs σ) * (a (postVel v vs σ) * ψ (postVel v vs σ)) +
    a (postVel v vs σ) * (a (postVelStar v vs σ) * ψ (postVelStar v vs σ)) -
    (a vs * (a v * ψ v) + a v * (a vs * ψ vs)) =
      (a v * a vs) * (ψ (postVel v vs σ) + ψ (postVelStar v vs σ) - (ψ v + ψ vs))
  calc
    _ = (a (postVel v vs σ) * a (postVelStar v vs σ)) *
        (ψ (postVel v vs σ) + ψ (postVelStar v vs σ)) - (a v * a vs) * (ψ v + ψ vs) := by ring
    _ = _ := by rw [balance]; ring

/-- `linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) x` vanishes if and only
if `collisionInvariantDefect ψ x` vanishes. -/
private theorem linearizedDifference_sqrtMaxwellian_eq_zero_iff (ψ : Vel d → ℝ) (x : Z) :
    linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) x = 0 ↔
      collisionInvariantDefect ψ x = 0 := by
  rw [linearizedDifference_sqrtMaxwellian_eq, mul_eq_zero]
  have h (v : Vel d) : Real.sqrt (stdMaxwellian d v) ≠ 0 :=
    (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  simp [h]

/-- Zero model dissipation gives the almost-everywhere collision identity with respect
to the underlying product measure on the region of strictly positive density. -/
theorem ae_linearizedDifference_eq_zero_of_smallDisplacementDirichletForm_eq_zero
    (q θ₀ : ℝ) {g : Vel d → ℝ} (hg : Measurable g)
    (hzero : smallDisplacementDirichletForm q θ₀ g = 0) :
    ∀ᵐ x : Z ∂((volume.prod volume).prod (sphereMeasure d)),
      smallDisplacementDensity q θ₀ x ≠ 0 → linearizedDifference g x = 0 := by
  let μ : Measure Z := ((volume.prod volume).prod (sphereMeasure d))
  let D (x : Z) := linearizedDifference g x
  let W (x : Z) := smallDisplacementDensity q θ₀ x
  have hw : Measurable (perturbationTest g) :=
    (continuous_maxwellian.sqrt.measurable.comp measurable_snd).mul
      (hg.comp measurable_fst)
  have hD : Measurable D := by
    let F (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
      perturbationTest g p.2 + perturbationTest g p.2.swap -
        (perturbationTest g p.1 + perturbationTest g p.1.swap)
    have hF : Measurable F :=
      ((hw.comp measurable_snd).add (hw.comp (measurable_swap.comp measurable_snd))).sub
        ((hw.comp measurable_fst).add (hw.comp (measurable_swap.comp measurable_fst)))
    exact hF.comp continuous_collisionPair.measurable
  have hDm : Measurable (fun x => ENNReal.ofReal (D x ^ 2)) :=
    (hD.pow_const _).ennreal_ofReal
  have hin : (∫⁻ x, ENNReal.ofReal (D x ^ 2) ∂μ.withDensity W) = 0 := by
    have he : (1 / 4 : ℝ≥0∞) *
        (∫⁻ x, ENNReal.ofReal (D x ^ 2) ∂μ.withDensity W) = 0 := hzero
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hW : Measurable W := measurable_smallDisplacementDensity q θ₀
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hDm] at hin
  filter_upwards [(lintegral_eq_zero_iff' (hW.mul hDm).aemeasurable).1 hin] with x hx hxW
  have h := (mul_eq_zero.mp hx).resolve_left hxW
  by_contra hne
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hne)).ne' h

/-- A measurable unweighted perturbation of zero dissipation satisfies the ordinary
collision-invariant identity almost everywhere on the model collision region. -/
theorem ae_collisionInvariantDefect_eq_zero_of_smallDisplacementDirichletForm_eq_zero
    (q θ₀ : ℝ) {ψ : Vel d → ℝ} (hψ : Measurable ψ)
    (hzero : smallDisplacementDirichletForm q θ₀
      (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) = 0) :
    ∀ᵐ x : Z ∂((volume.prod volume).prod (sphereMeasure d)),
      smallDisplacementDensity q θ₀ x ≠ 0 → collisionInvariantDefect ψ x = 0 := by
  have hg : Measurable (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) :=
    continuous_maxwellian.sqrt.measurable.mul hψ
  filter_upwards [ae_linearizedDifference_eq_zero_of_smallDisplacementDirichletForm_eq_zero
    q θ₀ hg hzero] with x hx hxpos
  exact (linearizedDifference_sqrtMaxwellian_eq_zero_iff ψ x).1 (hx hxpos)

/-- On differentiable perturbations of the Maxwellian, zero model dissipation forces
the unweighted perturbation to be a collision invariant. -/
theorem isCollisionInvariant_of_smallDisplacementDirichletForm_eq_zero
    (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {ψ : Vel d → ℝ}
    (hψ : Differentiable ℝ ψ)
    (hzero : smallDisplacementDirichletForm q θ₀
      (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) = 0) :
    IsCollisionInvariant ψ := by
  let g (v : Vel d) := Real.sqrt (stdMaxwellian d v) * ψ v
  let μ : Measure Z := ((volume.prod volume).prod (sphereMeasure d))
  let D (x : Z) := linearizedDifference g x
  have hg : Continuous g := continuous_maxwellian.sqrt.mul hψ.continuous
  have hw : Continuous (perturbationTest g) :=
    (continuous_maxwellian.sqrt.comp continuous_snd).mul (hg.comp continuous_fst)
  have hD : Continuous D := by
    let F (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
      perturbationTest g p.2 + perturbationTest g p.2.swap -
        (perturbationTest g p.1 + perturbationTest g p.1.swap)
    have hF : Continuous F :=
      ((hw.comp continuous_snd).add (hw.comp (continuous_swap.comp continuous_snd))).sub
        ((hw.comp continuous_fst).add (hw.comp (continuous_swap.comp continuous_fst)))
    exact hF.comp continuous_collisionPair
  have ha := ae_linearizedDifference_eq_zero_of_smallDisplacementDirichletForm_eq_zero
    q θ₀ hg.measurable hzero
  apply isCollisionInvariant_of_differentiable_of_local_collision_identity hd hθ₀ hψ
  intro v vs σ hr hθ hdist
  let x : Z := ((v, vs), σ)
  let z (w : Z) := w.1.1 - w.1.2
  let θ (w : Z) := deviationAngle (z w) w.2
  let t (w : Z) := ‖postVel w.1.1 w.1.2 w.2 - w.1.1‖
  have hz : Continuous z := by unfold z; fun_prop
  have hcoe : Continuous (fun w : Z => (w.2 : Vel d)) := continuous_subtype_val.comp continuous_snd
  have hθc : ContinuousAt θ x := by
    unfold θ deviationAngle
    exact Real.continuous_arccos.continuousAt.comp
      ((hz.inner hcoe).continuousAt.div hz.norm.continuousAt hr.ne')
  have ht : Continuous t := by unfold t; fun_prop
  have hzeroD : D x = 0 := by
    by_contra hx
    have hy : ∀ᶠ w in 𝓝 x, 0 < ‖z w‖ ∧ θ w ∈ Ioo 0 θ₀ ∧ t w < 1 ∧ D w ≠ 0 := by
      have hr' : ‖z x‖ ∈ Ioi (0 : ℝ) := hr
      have hz' : ∀ᶠ w in 𝓝 x, 0 < ‖z w‖ := hz.norm.continuousAt (isOpen_Ioi.mem_nhds hr')
      filter_upwards [hz',
        hθc (isOpen_Ioo.mem_nhds hθ), ht.continuousAt (isOpen_Iio.mem_nhds hdist),
        hD.continuousAt (isOpen_compl_singleton.mem_nhds hx)] with w hw₁ hw₂ hw₃ hw₄
      exact ⟨hw₁, hw₂, hw₃, hw₄⟩
    have hpos (w : Z) (hw : 0 < ‖z w‖ ∧ θ w ∈ Ioo 0 θ₀ ∧ t w < 1 ∧ D w ≠ 0) :
        smallDisplacementDensity q θ₀ w ≠ 0 := by
      obtain ⟨hw₁, hw₂, hw₃, _⟩ := hw
      have he : smallDisplacementDensity q θ₀ w = ENNReal.ofReal (‖z w‖ ^ q) := by
        unfold smallDisplacementDensity
        exact if_pos ⟨hw₁, ⟨hw₂.1, hw₂.2.le⟩, hw₃.le⟩
      rw [he]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hw₁ _)).ne'
    have hnull : μ {w | 0 < ‖z w‖ ∧ θ w ∈ Ioo 0 θ₀ ∧ t w < 1 ∧ D w ≠ 0} = 0 := by
      apply measure_mono_null _ (ae_iff.1 ha)
      intro w hw he
      exact hw.2.2.2 (he (hpos w hw))
    haveI : (sphereMeasure d).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
    haveI : μ.IsOpenPosMeasure := by dsimp [μ]; infer_instance
    exact (Measure.measure_pos_of_mem_nhds μ hy).ne' hnull
  exact sub_eq_zero.mp ((linearizedDifference_sqrtMaxwellian_eq_zero_iff ψ x).1 hzeroD)

/-- Simultaneous translation of both incoming velocities, preserving the scattering direction. -/
private def translateCollision (t : Vel d) (x : Z) : Z :=
  ((x.1.1 + t, x.1.2 + t), x.2)

/-- `postVel (v + t) (vs + t) σ` equals `postVel v vs σ + t`. -/
private theorem translated_postVel (v vs : Vel d) (σ : Vel d) (t : Vel d) :
    postVel (v + t) (vs + t) σ = postVel v vs σ + t := by
  rw [postVel, postVel, show v + t - (vs + t) = v - vs by abel]
  module

/-- `postVelStar (v + t) (vs + t) σ` equals `postVelStar v vs σ + t`. -/
private theorem translated_postVelStar (v vs : Vel d) (σ : Vel d) (t : Vel d) :
    postVelStar (v + t) (vs + t) σ = postVelStar v vs σ + t := by
  rw [postVelStar, postVelStar, show v + t - (vs + t) = v - vs by abel]
  module

/-- `smallDisplacementDensity q θ₀ (translateCollision t x)` equals `smallDisplacementDensity q θ₀
x`. -/
private theorem smallDisplacementDensity_translateCollision (q θ₀ : ℝ) (t : Vel d) (x : Z) :
    smallDisplacementDensity q θ₀ (translateCollision t x) = smallDisplacementDensity q θ₀ x := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  simp only [smallDisplacementDensity, translateCollision]
  have hz : v + t - (vs + t) = v - vs := by abel
  have hp : postVel (v + t) (vs + t) σ - (v + t) = postVel v vs σ - v := by
    rw [translated_postVel]
    abel
  simp only [hz, hp]

/-- `collisionInvariantDefect ψ (translateCollision t x)` equals `collisionInvariantDefect (fun v
=> ψ (v + t)) x`. -/
private theorem collisionInvariantDefect_translateCollision (ψ : Vel d → ℝ) (t : Vel d) (x : Z) :
    collisionInvariantDefect ψ (translateCollision t x) =
      collisionInvariantDefect (fun v => ψ (v + t)) x := by
  rcases x with ⟨⟨v, vs⟩, σ⟩
  simp only [collisionInvariantDefect, translateCollision, collisionPair, translated_postVel,
    translated_postVelStar]

/-- `translateCollision t` pushes `(volume.prod volume).prod (sphereMeasure d)` forward to
`(volume.prod volume).prod (sphereMeasure d)`. -/
private theorem measurePreserving_translateCollision (t : Vel d) :
    MeasurePreserving (translateCollision t)
      ((volume.prod volume).prod (sphereMeasure d))
      ((volume.prod volume).prod (sphereMeasure d)) :=
  (((measurePreserving_add_right volume t).prod (measurePreserving_add_right volume t)).prod
    (MeasurePreserving.id (sphereMeasure d)))

/-- The almost-everywhere collision identity holds for almost every simultaneous
translation of both velocities, for almost every collision in the model. -/
theorem ae_ae_collisionInvariantDefect_add_eq_zero (q θ₀ : ℝ)
    {ψ : Vel d → ℝ} (hψ : Measurable ψ)
    (hzero : smallDisplacementDirichletForm q θ₀
      (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) = 0) :
    ∀ᵐ x : Z ∂((volume.prod volume).prod (sphereMeasure d)),
      ∀ᵐ t : Vel d ∂volume, smallDisplacementDensity q θ₀ x ≠ 0 →
        collisionInvariantDefect (fun v => ψ (v + t)) x = 0 := by
  let μ : Measure Z := ((volume.prod volume).prod (sphereMeasure d))
  let P (x : Z) (t : Vel d) : Prop := smallDisplacementDensity q θ₀ x ≠ 0 →
    collisionInvariantDefect (fun v => ψ (v + t)) x = 0
  have hm : MeasurableSet {z : Z × Vel d | P z.1 z.2} := by
    apply MeasurableSet.imp
    · exact ((measurable_smallDisplacementDensity q θ₀).comp
        measurable_fst) (measurableSet_singleton 0).compl
    · change MeasurableSet {z : Z × Vel d |
        collisionInvariantDefect (fun v => ψ (v + z.2)) z.1 = 0}
      let p (z : Z × Vel d) := collisionPair z.1
      have hp : Measurable p := continuous_collisionPair.measurable.comp measurable_fst
      have h₁ := hψ.comp (hp.snd.fst.add (measurable_snd : Measurable Prod.snd))
      have h₂ := hψ.comp (hp.snd.snd.add (measurable_snd : Measurable Prod.snd))
      have h₃ := hψ.comp (hp.fst.fst.add (measurable_snd : Measurable Prod.snd))
      have h₄ := hψ.comp (hp.fst.snd.add (measurable_snd : Measurable Prod.snd))
      exact ((h₁.add h₂).sub (h₃.add h₄)) (measurableSet_singleton 0)
  have h (t : Vel d) : ∀ᵐ x ∂μ, P x t := by
    have hbase := ae_collisionInvariantDefect_eq_zero_of_smallDisplacementDirichletForm_eq_zero
      q θ₀ hψ hzero
    filter_upwards [(measurePreserving_translateCollision t).quasiMeasurePreserving.ae hbase]
      with x hx
    change smallDisplacementDensity q θ₀ (translateCollision t x) ≠ 0 →
      collisionInvariantDefect ψ (translateCollision t x) = 0 at hx
    simpa only [P, smallDisplacementDensity_translateCollision,
      collisionInvariantDefect_translateCollision] using hx
  exact (Measure.ae_ae_comm hm).2 (Eventually.of_forall h)

/-- Convolution with a smooth compactly supported kernel preserves zero model dissipation.
Local integrability of the unweighted input suffices to define the convolution. -/
theorem isCollisionInvariant_convolution_of_smallDisplacementDirichletForm_eq_zero
    (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {ψ ρ : Vel d → ℝ}
    (hψ : Measurable ψ) (hloc : LocallyIntegrable ψ volume)
    (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (hzero : smallDisplacementDirichletForm q θ₀
      (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) = 0) :
    IsCollisionInvariant (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := by
  let f := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hf : Differentiable ℝ f :=
    (hρs.contDiff_convolution_left _ hρ hloc).differentiable one_ne_zero
  have hI (v : Vel d) : Integrable (fun t => ρ t * ψ (v - t)) :=
    hρs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ.continuous hloc v
  have hA : ∀ᵐ x : Z ∂((volume.prod volume).prod (sphereMeasure d)),
      smallDisplacementDensity q θ₀ x ≠ 0 → collisionInvariantDefect f x = 0 := by
    filter_upwards [ae_ae_collisionInvariantDefect_add_eq_zero q θ₀ hψ hzero] with x hx hpos
    let p := collisionPair x
    have he := (Measure.measurePreserving_neg (volume : Measure (Vel d))).quasiMeasurePreserving
      |>.ae (hx.mono fun t ht => ht hpos)
    have he' : ∀ᵐ t : Vel d ∂volume,
        ρ t * collisionInvariantDefect (fun v => ψ (v - t)) x = 0 := by
      filter_upwards [he] with t ht
      change collisionInvariantDefect (fun v => ψ (v + -t)) x = 0 at ht
      simp only [sub_eq_add_neg, ht, mul_zero]
    change f p.2.1 + f p.2.2 - (f p.1.1 + f p.1.2) = 0
    simp only [f, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hr : (∫ t, ρ t * collisionInvariantDefect (fun v => ψ (v - t)) x) =
        (∫ t, ρ t * ψ (p.2.1 - t)) + (∫ t, ρ t * ψ (p.2.2 - t)) -
          ((∫ t, ρ t * ψ (p.1.1 - t)) + (∫ t, ρ t * ψ (p.1.2 - t))) := by
      simp only [collisionInvariantDefect, ← show collisionPair x = p from rfl,
        mul_sub, mul_add]
      have hs := integral_sub ((hI p.2.1).add (hI p.2.2)) ((hI p.1.1).add (hI p.1.2))
      simp only [Pi.add_apply] at hs
      rw [hs, integral_add (hI p.2.1) (hI p.2.2), integral_add (hI p.1.1) (hI p.1.2)]
    rw [← hr]
    exact (integral_congr_ae he').trans (by simp)
  apply isCollisionInvariant_of_smallDisplacementDirichletForm_eq_zero hd q hθ₀ hf
  have hMeas : Measurable
      (fun x : Z => ENNReal.ofReal
        (linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * f v) x ^ 2)) := by
    simp_rw [linearizedDifference_sqrtMaxwellian_eq]
    have hD : Measurable (collisionInvariantDefect f) := by
      let p : Z → (Vel d × Vel d) × (Vel d × Vel d) := collisionPair
      have hp : Measurable p := continuous_collisionPair.measurable
      have hm := hf.continuous.measurable
      exact ((hm.comp hp.snd.fst).add (hm.comp hp.snd.snd)).sub
        ((hm.comp hp.fst.fst).add (hm.comp hp.fst.snd))
    have hm : Measurable (fun v : Vel d => Real.sqrt (stdMaxwellian d v)) :=
      continuous_maxwellian.sqrt.measurable
    exact (((hm.comp measurable_fst.fst).mul (hm.comp measurable_fst.snd)).mul
      hD |>.pow_const 2).ennreal_ofReal
  unfold smallDisplacementDirichletForm smallDisplacementMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_smallDisplacementDensity q θ₀) hMeas]
  have hh : (∫⁻ x : Z, smallDisplacementDensity q θ₀ x * ENNReal.ofReal
      (linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * f v) x ^ 2)
      ∂((volume.prod volume).prod (sphereMeasure d))) = 0 := by
    have he : ∀ᵐ x : Z ∂((volume.prod volume).prod (sphereMeasure d)),
        smallDisplacementDensity q θ₀ x * ENNReal.ofReal
          (linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * f v) x ^ 2) = 0 := by
      filter_upwards [hA] with x hx
      by_cases hn : smallDisplacementDensity q θ₀ x = 0
      · simp [hn]
      · rw [(linearizedDifference_sqrtMaxwellian_eq_zero_iff f x).2 (hx hn)]
        simp
    exact (lintegral_congr_ae he).trans lintegral_zero
  change (1 / 4 : ℝ≥0∞) * (∫⁻ x : Z, smallDisplacementDensity q θ₀ x * ENNReal.ofReal
      (linearizedDifference (fun v => Real.sqrt (stdMaxwellian d v) * f v) x ^ 2)
      ∂((volume.prod volume).prod (sphereMeasure d))) = 0
  rw [hh, mul_zero]

/-- Assume `∀ n, IsCollisionInvariant (f n)` and `∀ᵐ v : Vel d ∂volume, Tendsto (fun n => f n v)
atTop (𝓝 (ψ v))`. Then there exists `p : Vel d → ℝ` such that `p` is a collision invariant and `ψ`
agrees with `p` almost everywhere with respect to `volume`. -/
private theorem exists_isCollisionInvariant_of_ae_pointwise_limit
    {f : ℕ → Vel d → ℝ} {ψ : Vel d → ℝ} (hf : ∀ n, IsCollisionInvariant (f n))
    (hlim : ∀ᵐ v : Vel d ∂volume, Tendsto (fun n => f n v) atTop (𝓝 (ψ v))) :
    ∃ p : Vel d → ℝ, IsCollisionInvariant p ∧ ψ =ᵐ[volume] p := by
  let A := {v : Vel d | Tendsto (fun n => f n v) atTop (𝓝 (ψ v))}
  let p (c : ℝ × Vel d × ℝ) (v : Vel d) : ℝ := c.1 + ⟪c.2.1, v⟫ + c.2.2 * ‖v‖ ^ 2
  let L : (ℝ × Vel d × ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun c v => p c v
      map_add' := by
        intro a b
        ext v
        simp only [p, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
        ring
      map_smul' := by
        intro c a
        ext v
        simp only [p, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          real_inner_smul_left, RingHom.id_apply]
        ring }
  have hclosed : IsClosed (L.range : Set (A → ℝ)) := L.range.closed_of_finiteDimensional
  have hseq (n : ℕ) : (fun v : A => f n v) ∈ L.range := by
    obtain ⟨a, b, c, habc⟩ := hf n
    exact ⟨(a, b, c), funext fun v => (habc v).symm⟩
  have hconv : Tendsto (fun n (v : A) => f n v) atTop (𝓝 (fun v : A => ψ v)) :=
    tendsto_pi_nhds.2 fun v => v.property
  obtain ⟨c, hc⟩ := hclosed.mem_of_tendsto hconv (Eventually.of_forall hseq)
  refine ⟨p c, ⟨c.1, c.2.1, c.2.2, fun _ => rfl⟩, ?_⟩
  filter_upwards [hlim] with v hv
  exact (congrFun hc (⟨v, hv⟩ : A)).symm

/-- A measurable, locally integrable unweighted perturbation of zero model dissipation
agrees almost everywhere with a polynomial collision invariant. -/
theorem exists_isCollisionInvariant_of_smallDisplacementDirichletForm_eq_zero
    (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {ψ : Vel d → ℝ}
    (hψ : Measurable ψ) (hloc : LocallyIntegrable ψ volume)
    (hzero : smallDisplacementDirichletForm q θ₀
      (fun v => Real.sqrt (stdMaxwellian d v) * ψ v) = 0) :
    ∃ p : Vel d → ℝ, IsCollisionInvariant p ∧ ψ =ᵐ[volume] p := by
  let φ : ℕ → ContDiffBump (0 : Vel d) :=
    fun n => PDEResLib.bumpOfRadius (Vel d) (1 / ((n : ℝ) + 1))
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    (PDEResLib.tendsto_bumpOfRadius_rOut (Vel d)).comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)
  haveI : NeZero d := ⟨by omega⟩
  refine exists_isCollisionInvariant_of_ae_pointwise_limit
    (f := fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ)
    (fun n => isCollisionInvariant_convolution_of_smallDisplacementDirichletForm_eq_zero
      hd q hθ₀ hψ hloc (ContDiffBump.contDiff_normed _) (ContDiffBump.hasCompactSupport_normed _)
      hzero) ?_
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (K := 2) (φ := φ) (l := atTop) hφ
    (Eventually.of_forall fun _ => (PDEResLib.bumpOfRadius_rOut_eq_two_mul_rIn _).le) hloc

/-- The null space in the conjugated L² form domain consists of the velocity-weighted
Maxwellian times collision invariants. No differentiability of the input is required. -/
theorem exists_isCollisionInvariant_of_removeVelocityWeight_zero
    (hd : 2 ≤ d) (q p : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {u : Vel d → ℝ}
    (hu : Measurable u) (hu₂ : MemLp u 2 volume)
    (hzero : smallDisplacementDirichletForm q θ₀ (removeVelocityWeight p u) = 0) :
    ∃ ψ : Vel d → ℝ, IsCollisionInvariant ψ ∧
      u =ᵐ[volume] fun v => bracket v ^ (p / 2) * (Real.sqrt (stdMaxwellian d v) * ψ v) := by
  let a (v : Vel d) := Real.sqrt (stdMaxwellian d v)
  let b (v : Vel d) := bracket v ^ (-(p / 2))
  let ψ (v : Vel d) := (b v / a v) * u v
  have ha (v : Vel d) : a v ≠ 0 := (Real.sqrt_pos.2 (stdMaxwellian_pos v)).ne'
  have hc : Continuous (fun v => b v / a v) :=
    (PDEResLib.continuous_bracket_rpow _).div continuous_maxwellian.sqrt ha
  have hψ : Measurable ψ := hc.measurable.mul hu
  have hu₁ := (hu₂.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ
  have hloc : LocallyIntegrable ψ volume := locallyIntegrableOn_univ.mp
    (hu₁.continuousOn_mul hc.continuousOn isOpen_univ.isLocallyClosed)
  have he : (fun v => a v * ψ v) = removeVelocityWeight p u := by
    funext v
    change a v * (b v / a v * u v) = b v * u v
    field_simp [ha v]
  obtain ⟨χ, hχ, hχψ⟩ :=
    exists_isCollisionInvariant_of_smallDisplacementDirichletForm_eq_zero
      hd q hθ₀ hψ hloc (he.symm ▸ hzero)
  refine ⟨χ, hχ, ?_⟩
  filter_upwards [hχψ] with v hv
  change u v = bracket v ^ (p / 2) * (a v * χ v)
  rw [← hv, congrFun he v]
  unfold removeVelocityWeight
  rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), add_neg_cancel, Real.rpow_zero, one_mul]

end KineticTheory.Boltzmann

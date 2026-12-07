import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalMomentCollisionInvariant
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalBackgroundSmallness
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalMomentTrace

/-! # From the tested conservation identity to vanishing hydrodynamic moments -/

open Filter MeasureTheory Set PDEResLib
open scoped ENNReal NNReal Topology SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The conservation limit in AMSY (1.7), Step A of the splitting plan.
The spatial and time integrals of the localized collision invariants tend to zero
as the velocity radius tends to infinity. -/
def HydroCollisionPrimitivesVanish (K : CollisionKernel 3) (T : ℝ) {m₀ : ℝ≥0} {k : ℝ}
    (f : ℝ → WeightedJet 0 m₀ k) : Prop :=
  ∀ i : HydroIdx 3, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    Tendsto (fun R : ℕ => ∫ r in (0 : ℝ)..t,
      collisionMoment K 0 (hydroMomentTest R i) (f r).density (f r).density) atTop (𝓝 0)

/-- `(fun v : Vel 3 => bracket v ^ 4 * stdMaxwellian 3 v)` is integrable. -/
private theorem integrable_fourthMaxwellianMoment :
    Integrable (fun v : Vel 3 => bracket v ^ 4 * stdMaxwellian 3 v) := by
  let M := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  exact ((weightedSchwartzCLM 4 M).integrable (μ := volume)).congr (ae_of_all _ fun v => by
    change weightedSchwartzCLM 4 M v = _
    rw [weightedSchwartzCLM_apply, stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
    norm_cast)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The polynomial weight and the uniform phase bound supply the fourth
velocity moment required in the cutoff argument. -/
theorem IsWeakSolution.hydroCollisionPrimitivesVanish {K : CollisionKernel 3}
    {T k γ d : ℝ} {m₀ : ℝ≥0} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K T f₀ f) (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hd : 3 / 2 + 4 < d) (hdk : d ≤ k - 2 * m₀)
    {A : ℝ} (hA : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ A) :
    HydroCollisionPrimitivesVanish K T f := by
  intro i
  obtain ⟨B, hB, hMoment⟩ := exists_ae_integrable_velocityMoment_le_phaseNorm hd hdk
  obtain ⟨C, hC, hCutoff⟩ := exists_norm_weakCollision_hydroMomentTest_le hK hk hγ hγ₁ hkin i
  let M := ∫ v : Vel 3, ‖bracket v ^ 4 * stdMaxwellian 3 v‖
  let W := C * (M + B * A) ^ 2
  let g (R : ℕ) (t : ℝ) :=
    collisionMoment K 0 (hydroMomentTest R i) (f t).density (f t).density
  have hgMeas (R : ℕ) : IntegrableOn (g R) (Ioo 0 T) :=
    (h.2.2 0 (hydroMomentTest R i)).2.1
  have hSpatialMeas : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℕ,
      Integrable (fun x : Position =>
        weakCollision K ((f t).density x) ((f t).density x) (hydroMomentTest R i)) :=
    ae_all_iff.2 fun R => (h.2.2 0 (hydroMomentTest R i)).1
  have hVel : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : Position ∂volume,
      AEMeasurable ((f t).density x) volume ∧
        Integrable (fun v => bracket v ^ 4 * (f t).density x v) ∧
        (∫ v, ‖bracket v ^ 4 * (f t).density x v‖) ≤ M + B * A := by
    filter_upwards [h.2.1, hA] with t ht htA
    filter_upwards [hMoment (f t) ht] with x hx
    have hPow : (fun v => bracket v ^ (4 : ℝ) * (f t).perturbation x v) =
        (fun v => bracket v ^ (4 : ℕ) * (f t).perturbation x v) := by
      funext v
      norm_cast
    rw [hPow] at hx
    have hp := hx.1
    have hdensity : (fun v => bracket v ^ 4 * (f t).density x v) =
        (fun v => bracket v ^ 4 * stdMaxwellian 3 v +
          bracket v ^ 4 * (f t).perturbation x v) := by
      funext v
      exact mul_add _ _ _
    refine ⟨?_, hdensity ▸ integrable_fourthMaxwellianMoment.add hp, ?_⟩
    · exact (continuous_stdMaxwellian.measurable.add (Complex.continuous_re.measurable.comp
        (measurable_velocityRepresentative ((f t).component none x)))).aemeasurable
    rw [congrArg (fun q : Vel 3 → ℝ => ∫ v, ‖q v‖) hdensity]
    have hpNorm : (∫ v, ‖bracket v ^ 4 * (f t).perturbation x v‖) ≤ B * ‖f t‖ := by
      rw [integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm]
      exact hx.2
    refine (integral_mono_ae (integrable_fourthMaxwellianMoment.add hp).norm
      (integrable_fourthMaxwellianMoment.norm.add hp.norm) (ae_of_all _ fun v =>
        norm_add_le _ _)).trans ?_
    change (∫ v, ‖bracket v ^ 4 * stdMaxwellian 3 v‖ +
      ‖bracket v ^ 4 * (f t).perturbation x v‖) ≤ M + B * A
    rw [integral_add integrable_fourthMaxwellianMoment.norm hp.norm]
    exact add_le_add_right (hpNorm.trans (mul_le_mul_of_nonneg_left htA hB)) M
  have hgEq (R : ℕ) (t : ℝ) :
      g R t = ∫ x : Position,
        weakCollision K ((f t).density x) ((f t).density x) (hydroMomentTest R i) := by
    simp only [g, collisionMoment, neg_zero, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply, one_mul]
  have hSpatialBound : ∀ᶠ R : ℕ in atTop, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x : Position ∂volume,
        ‖weakCollision K ((f t).density x) ((f t).density x) (hydroMomentTest R i)‖ ≤ W := by
    filter_upwards [hCutoff] with R hR
    filter_upwards [hVel] with t ht
    filter_upwards [ht] with x hx
    exact (hR hx.1 hx.2.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hx.2.2 2) hC)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hSpatialBound
  have hSpatialAll : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℕ, N ≤ R →
      ∀ᵐ x : Position ∂volume,
        ‖weakCollision K ((f t).density x) ((f t).density x) (hydroMomentTest R i)‖ ≤ W :=
    ae_all_iff.2 fun R => by
      by_cases hR : N ≤ R
      · exact (hN R hR).mono fun _ ht _ => ht
      · exact ae_of_all _ fun _ h => (hR h).elim
  have hBound : ∀ᶠ R : ℕ in atTop, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖g R t‖ ≤ W := by
    filter_upwards [hSpatialBound] with R hR
    filter_upwards [hR] with t ht
    rw [hgEq]
    simpa using norm_integral_le_of_norm_le (integrable_const W) ht
  have hLim : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Tendsto (fun R => g R t) atTop (𝓝 0) := by
    filter_upwards [hSpatialMeas, hSpatialAll, hVel] with t htm htB htV
    simp only [hgEq]
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : Position => W)
      (Eventually.of_forall fun R => (htm R).aestronglyMeasurable)
      ((eventually_ge_atTop N).mono htB) (integrable_const W)
      (htV.mono fun x hx => tendsto_weakCollision_hydroMomentTest_zero hK hk hγ hγ₁ hkin
        hx.1 hx.2.1 i)
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
  have hμ : volume.restrict (Ioo 0 t) ≤ (volume : Measure ℝ).restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
  have hInt : Integrable (fun _ : ℝ => W) (volume.restrict (Ioo 0 t)) :=
    integrable_const W
  change Tendsto (fun R => ∫ r in (0 : ℝ)..t, g R r) atTop (𝓝 0)
  simpa only [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
    integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo 0 t)) (fun _ : ℝ => W)
      (Eventually.of_forall fun R => (hgMeas R).aestronglyMeasurable.mono_measure hμ)
      (hBound.mono fun _ hR => ae_mono hμ hR) hInt (ae_mono hμ hLim)

/-- `transportTest 0 φ` vanishes. -/
private theorem transportTest_zero_mode (φ : 𝓢(Vel 3, ℂ)) : transportTest 0 φ = 0 := by
  simp [transportTest]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Once the cutoff collision primitives vanish, the weak solution conserves
its hydrodynamic coefficients almost everywhere in time. -/
theorem IsWeakSolution.ae_weightedPhaseMacroCoeff_eq_initial {K : CollisionKernel 3}
    {T k : ℝ} {m₀ : ℝ≥0} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K T f₀ f) (hT : 0 < T)
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none)
    (hlim : HydroCollisionPrimitivesVanish K T f) (i : HydroIdx 3) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      weightedPhaseMacroCoeff hk i ((f t).component none) =
        weightedPhaseMacroCoeff hk i (f₀.component none) := by
  have hEq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ R : ℕ,
      (f t).moment 0 (hydroMomentTest R i) =
        f₀.moment 0 (hydroMomentTest R i) + ∫ r in (0 : ℝ)..t,
          collisionMoment K 0 (hydroMomentTest R i) (f r).density (f r).density := by
    apply ae_all_iff.2
    intro R
    exact (h.moment_primitive hT 0 (hydroMomentTest R i)).mono fun t heq => by
      simpa only [transportTest_zero_mode, WeightedJet.moment,
        map_zero, zero_add] using heq
  filter_upwards [hEq, hlim i] with t ht hLim
  have h₁ := tendsto_moment_hydroMomentTest hk i (f t)
  have h₂ := (tendsto_moment_hydroMomentTest hk i f₀).add hLim
  exact tendsto_nhds_unique h₁ (by simpa only [add_zero] using h₂.congr fun R => (ht R).symm)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Conservation propagates the zero moments imposed on the initial distribution
in Theorem 1.2. -/
theorem IsWeakSolution.ae_hasZeroHydroMoments {K : CollisionKernel 3}
    {T k : ℝ} {m₀ : ℝ≥0} {f₀ : WeightedJet 0 m₀ k} {f : ℝ → WeightedJet 0 m₀ k}
    (h : IsWeakSolution K T f₀ f) (hT : 0 < T) (h₀ : f₀.HasZeroHydroMoments)
    (hlim : HydroCollisionPrimitivesVanish K T f) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasZeroHydroMoments := by
  obtain ⟨hk, h₀⟩ := h₀
  filter_upwards [ae_all_iff.2 (h.ae_weightedPhaseMacroCoeff_eq_initial hT hk hlim)] with t ht
  exact ⟨hk, fun i => (ht i).trans (h₀ i)⟩

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The local solution preserves the mass, momentum and energy constraints
of Theorem 1.2 almost everywhere in time. -/
theorem IsLocalSolution.ae_hasZeroHydroMoments {K : CollisionKernel 3}
    {s γ T δ k d : ℝ} {m₀ : ℝ≥0} {f₀ : WeightedJet 0 m₀ k}
    {f : ℝ → WeightedJet 0 m₀ k} (h : IsLocalSolution K s γ T δ f₀ f) (hT : 0 < T)
    (hK : HasFiniteMomentumTransfer K) (hk : Measurable K.kin)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hd : 3 / 2 + 4 < d) (hdk : d ≤ k - 2 * m₀) (hδ : 0 ≤ δ)
    (h₀ : f₀.HasZeroHydroMoments) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).HasZeroHydroMoments := by
  have hEss : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ‖f t‖ₑ ≤ eLpNormEssSup f (volume.restrict (Ioo 0 T)) := ae_le_eLpNormEssSup
  have hA : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ δ := by
    filter_upwards [hEss] with t ht
    have hb : eLpNormEssSup f (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal δ := h.bounded
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans hb)
  exact h.weak.ae_hasZeroHydroMoments hT h₀
    (h.weak.hydroCollisionPrimitivesVanish hK hk hγ hγ₁ hkin hd hdk hA)

end KineticTheory.Boltzmann.AMSY

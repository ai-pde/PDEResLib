import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.EnergyDensity
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.CollisionEvaluation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.SliceEnergy

/-! # Approximation on the velocity form domain in AMUXY JFA (2012), §2 -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The convention for the squared weight in Proposition 2.2. -/
theorem weightedVelocityEnergy_eq_eLpNorm_sq (p : ℝ) (g : V → ℝ) :
    weightedVelocityEnergy p g = eLpNorm (fun v => bracket v ^ (p / 2) * g v) 2 volume ^ 2 :=
  KineticTheory.Boltzmann.weightedVelocityEnergy_eq_eLpNorm_sq p g

/-- Form-core approximation with pointwise convergence in velocity after
subsequencing. The weighted (L^2) bound suffices to identify the limit. -/
theorem _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_velocityFormCore
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    {g : V → ℝ} (hg : Measurable g) (hE : nonIsotropicEnergy K g ≠ ⊤) :
    ∃ F : ℕ → 𝓢(V, ℝ),
      (∀ n, nonIsotropicEnergy K (F n) ≠ ⊤) ∧
      Tendsto (fun n => (nonIsotropicEnergy K ((F n : V → ℝ) - g)) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) ∧
      (∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (g v))) := by
  obtain ⟨J, hJ, hJm, hkin, hmeasure⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨b, hb, hb'⟩ := hJ.grazing_asymptotic
  have he (f : V → ℝ) : nonIsotropicEnergy J f = nonIsotropicEnergy K f := by
    simp only [nonIsotropicEnergy, ← hmeasure]
  obtain ⟨F, hF, hlim, _⟩ := exists_schwartz_approx_nonIsotropicEnergy J hJ.s_pos hJ.s_lt_one
    hJ.neg_three_lt_gamma hb hJ.forward_supported hJm hJ.measurable_angular hkin
    hJ.angular_mass_finite hb' hg (by rwa [he])
  change Tendsto (fun n => (nonIsotropicEnergy J ((F n : V → ℝ) - g)) ^ (1 / 2 : ℝ))
    atTop (𝓝 0) at hlim
  simp_rw [he] at hlim hF
  obtain ⟨C, hC, hweight⟩ := hK.exists_weightedVelocityEnergy_le
  let w (v : V) := bracket v ^ ((γ + 2 * s) / 2)
  let G (n : ℕ) (v : V) := w v * F n v
  let u (v : V) := w v * g v
  have hw : Measurable w := (continuous_bracket_rpow _).measurable
  have hbound (n : ℕ) : eLpNorm (G n - u) 2 volume ≤
      (C * nonIsotropicEnergy K ((F n : V → ℝ) - g)) ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow (hweight ((F n).continuous.measurable.sub hg))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [weightedVelocityEnergy_eq_eLpNorm_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hh
    change eLpNorm (fun v => w v * F n v - w v * g v) 2 volume ≤ _
    simpa only [w, Pi.sub_apply, mul_sub] using hh
  have hW : Tendsto (fun n => eLpNorm (G n - u) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => bot_le) hbound
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim
      (a := C ^ (1 / 2 : ℝ)) (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC))
  obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (hw.mul (F n).continuous.measurable).aestronglyMeasurable)
    (hw.mul hg).aestronglyMeasurable hW).exists_seq_tendsto_ae
  refine ⟨F ∘ m, fun n => hF (m n), hlim.comp hm.tendsto_atTop, ?_⟩
  filter_upwards [hm'] with v hv
  change Tendsto (fun n => w v * F (m n) v) atTop (𝓝 (w v * g v)) at hv
  have hwv : w v ≠ 0 := (bracket_rpow_pos _ _).ne'
  simpa only [G, u, Function.comp_apply, ← mul_assoc, inv_mul_cancel₀ hwv, one_mul]
    using hv.const_mul (w v)⁻¹

/-- Transfer an a.e. velocity property to the three evaluations in the collision
energy, using the phase collision graph's a.e. evaluation lemma. -/
theorem ae_velocity_collision_evaluations (K : CollisionKernel 3) {P : V → Prop}
    (h : ∀ᵐ v ∂(volume : Measure V), P v) :
    ∀ᵐ y : Z ∂K.collisionMeasure, P y.1.1 ∧ P y.1.2 ∧ P (postVel y.1.1 y.1.2 y.2) := by
  letI : SigmaFinite K.collisionMeasure := by
    unfold CollisionKernel.collisionMeasure
    set_option synthInstance.maxSize 512 in infer_instance
  have hPhase : ∀ᵐ z : Phase ∂volume, P z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure V)) (ν := volume)).ae h
  have hTransfer := Measure.ae_ae_of_ae_prod (ae_phaseCollision_velocities K hPhase)
  exact hTransfer.exists.choose_spec

/-- Lower semicontinuity of the first collision increment under a.e. convergence. -/
theorem collisionDifferenceEnergyWith_le_liminf
    (K : CollisionKernel 3) {m : V → ℝ} (hm : Measurable m)
    {F : ℕ → V → ℝ} {g : V → ℝ} (hF : ∀ n, Measurable (F n))
    (h : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (g v))) :
    collisionDifferenceEnergyWith K m g ≤
      liminf (fun n => collisionDifferenceEnergyWith K m (F n)) atTop := by
  unfold collisionDifferenceEnergyWith
  have hae := ae_velocity_collision_evaluations K h
  have hm' (n : ℕ) : Measurable (fun x : Z => ENNReal.ofReal
      (m x.1.2 * (F n (postVel x.1.1 x.1.2 x.2) - F n x.1.1) ^ 2)) := by
    fun_prop
  refine le_trans ?_ (lintegral_liminf_le hm')
  refine lintegral_mono_ae (hae.mono fun y hy => ?_)
  have hd := ((hy.2.2.sub hy.1).pow 2).const_mul (m y.1.2)
  exact (ENNReal.tendsto_ofReal hd).liminf_eq.symm.le

/-- Lower semicontinuity of the full collision energy under a.e. convergence. -/
theorem nonIsotropicEnergy_le_liminf
    (K : CollisionKernel 3) {F : ℕ → V → ℝ} {g : V → ℝ} (hg : Measurable g)
    (hF : ∀ n, Measurable (F n))
    (h : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (g v))) :
    nonIsotropicEnergy K g ≤ liminf (fun n => nonIsotropicEnergy K (F n)) atTop := by
  unfold nonIsotropicEnergy
  let A (f : V → ℝ) (x : Z) := ENNReal.ofReal (stdMaxwellian 3 x.1.2 *
    (f (postVel x.1.1 x.1.2 x.2) - f x.1.1) ^ 2)
  let B (f : V → ℝ) (x : Z) := ENNReal.ofReal (f x.1.2 ^ 2 *
    (Real.sqrt (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2)) -
      Real.sqrt (stdMaxwellian 3 x.1.1)) ^ 2)
  change ((∫⁻ x, A g x ∂K.collisionMeasure) + ∫⁻ x, B g x ∂K.collisionMeasure) ≤
    liminf (fun n => (∫⁻ x, A (F n) x ∂K.collisionMeasure) +
      ∫⁻ x, B (F n) x ∂K.collisionMeasure) atTop
  have hA (f : V → ℝ) (hf : Measurable f) : Measurable (A f) := by
    simp only [A, stdMaxwellian_def]
    fun_prop
  have hB (f : V → ℝ) (hf : Measurable f) : Measurable (B f) := by
    simp only [B, stdMaxwellian_def]
    fun_prop
  have ha := ae_velocity_collision_evaluations K h
  simp_rw [← lintegral_add_left (hA _ (hF _))]
  rw [← lintegral_add_left (hA _ hg)]
  refine le_trans ?_ (lintegral_liminf_le fun n => (hA _ (hF n)).add (hB _ (hF n)))
  apply lintegral_mono_ae
  filter_upwards [ha] with x hx
  have h₁ := ENNReal.tendsto_ofReal (((hx.2.2.sub hx.1).pow 2).const_mul (stdMaxwellian 3 x.1.2))
  have h₂ := ENNReal.tendsto_ofReal ((hx.2.1.pow 2).mul_const
    ((Real.sqrt (stdMaxwellian 3 (postVel x.1.1 x.1.2 x.2)) -
      Real.sqrt (stdMaxwellian 3 x.1.1)) ^ 2))
  exact (h₁.add h₂).liminf_eq.symm.le

end KineticTheory.Boltzmann.AMUXY.JFA

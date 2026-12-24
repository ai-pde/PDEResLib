import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.FormContinuity
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedL2
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.TestKineticProfiles
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightedEnergy
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation

/-! # The regularized two-weight estimate on the velocity energy domain -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × sphere (0 : V) 1
/-- Local notation for `(V × V) × (V × V)`. -/
local notation "P" => (V × V) × (V × V)
/-- Real Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℝ)
/-- The standard Maxwellian in dimension three. -/
local notation "M" => stdMaxwellian 3

/-- A measurable a.e. velocity property holds at all four collision evaluations. -/
private theorem AMUXY.JFA.ae_all_collision_velocities {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {Q : V → Prop}
    (hQ : MeasurableSet {v | Q v}) (h : ∀ᵐ v ∂(volume : Measure V), Q v) :
    ∀ᵐ x : Z ∂K.collisionMeasure,
      Q (collisionPair x).1.1 ∧ Q (collisionPair x).1.2 ∧
        Q (collisionPair x).2.1 ∧ Q (collisionPair x).2.2 := by
  have hm : MeasurableSet {y : P | Q y.1.1 ∧ Q y.1.2} :=
    (hQ.preimage (measurable_fst.comp measurable_fst)).inter
      (hQ.preimage (measurable_snd.comp measurable_fst))
  have hpre := (ae_velocity_collision_evaluations K h).mono fun x hx => And.intro hx.1 hx.2.1
  have hpre' := (ae_map_iff (continuous_collisionPair (d := 3)).aemeasurable hm).2 hpre
  have hpost := ae_of_ae_map (continuous_swap.comp continuous_collisionPair).aemeasurable
    ((map_collisionPair_eq K hk hb) ▸ hpre')
  exact hpre.mp (hpost.mono fun x hx hx' => ⟨hx'.1, hx'.2, hx.1, hx.2⟩)

/-- Lower semicontinuity of the input square under a.e. convergence of both inputs. -/
theorem AMUXY.JFA.gaussianWeightedInputEnergy_le_liminf {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {f g : V → ℝ} {F G : ℕ → V → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : ∀ n, Measurable (F n))
    (hG : ∀ n, Measurable (G n))
    (hf' : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => F n v) atTop (𝓝 (f v)))
    (hg' : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => G n v) atTop (𝓝 (g v))) :
    gaussianWeightedInputEnergy K 1 f g ≤
      liminf (fun n => gaussianWeightedInputEnergy K 1 (F n) (G n)) atTop := by
  have hm (n : ℕ) : Measurable (fun x : Z => ENNReal.ofReal (Real.sqrt (M x.1.2) *
      perturbationInputDifference (F n) (G n) (collisionPair x) ^ 2)) := by
    have hp : Measurable (collisionPair (d := 3)) := continuous_collisionPair.measurable
    have hΔ : Measurable (fun x : Z => perturbationInputDifference (F n) (G n) (collisionPair x)) :=
      (((hF n).comp hp.snd.snd).mul ((hG n).comp hp.snd.fst)).sub
        (((hF n).comp hp.fst.snd).mul ((hG n).comp hp.fst.fst))
    have hM : Measurable (fun x : Z => Real.sqrt (M x.1.2)) :=
      (continuous_maxwellian.measurable.comp measurable_fst.snd).sqrt
    exact (hM.mul (hΔ.pow_const 2)).ennreal_ofReal
  have hF₄ := ae_all_collision_velocities hk hb (measurableSet_tendsto_fun hF hf) hf'
  have hG₄ := ae_all_collision_velocities hk hb (measurableSet_tendsto_fun hG hg) hg'
  unfold gaussianWeightedInputEnergy
  simp only [Pi.one_apply, one_mul]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le hm)
  filter_upwards [hF₄, hG₄] with x hFx hGx
  have ht := (((hFx.2.2.2.mul hGx.2.2.1).sub (hFx.2.1.mul hGx.1)).pow 2).const_mul
    (Real.sqrt (M x.1.2))
  exact (ENNReal.tendsto_ofReal ht).liminf_eq.symm.le

/-- Lower semicontinuity of the test square under a.e. convergence. -/
private theorem AMUXY.JFA.gaussianWeightedTestEnergy_le_liminf {K : CollisionKernel 3}
    (hk : Measurable K.kin) (hb : Measurable K.ang) {h : V → ℝ} {H : ℕ → V → ℝ}
    (hh : Measurable h) (hH : ∀ n, Measurable (H n))
    (hh' : ∀ᵐ v ∂(volume : Measure V), Tendsto (fun n => H n v) atTop (𝓝 (h v))) :
    gaussianWeightedTestEnergy K 1 h
      ≤ liminf (fun n => gaussianWeightedTestEnergy K 1 (H n)) atTop := by
  have hm (n : ℕ) : Measurable (fun x : Z => ENNReal.ofReal
      (quarterMaxwellianTestDifference (H n) (collisionPair x) ^ 2 +
        quarterMaxwellianDifferenceMul (H n) (collisionPair x) ^ 2)) := by
    let q (v : V) := Real.sqrt (Real.sqrt (M v))
    have hq : Measurable q := continuous_maxwellian.measurable.sqrt.sqrt
    have hp : Measurable (collisionPair (d := 3)) := continuous_collisionPair.measurable
    have h₁ := (hH n).comp hp.fst.fst
    have h₂ := (hH n).comp hp.snd.fst
    have hq₁ := hq.comp hp.fst.snd
    have hq₂ := hq.comp hp.snd.snd
    have hDiff : Measurable (fun x : Z => quarterMaxwellianTestDifference (H n) (collisionPair x)) :=
      (hq₁.mul h₁).sub (hq₂.mul h₂)
    have hMul : Measurable (fun x : Z => quarterMaxwellianDifferenceMul (H n) (collisionPair x)) :=
      (hq₁.sub hq₂).mul h₁
    exact ((hDiff.pow_const 2).add (hMul.pow_const 2)).ennreal_ofReal
  have hH₄ := ae_all_collision_velocities hk hb (measurableSet_tendsto_fun hH hh) hh'
  unfold gaussianWeightedTestEnergy
  simp only [Pi.one_apply, inv_one, one_mul]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le hm)
  filter_upwards [hH₄] with x hx
  let q (v : V) := Real.sqrt (Real.sqrt (M v))
  let y := collisionPair x
  have a := (hx.1.const_mul (q y.1.2)).sub (hx.2.2.1.const_mul (q y.2.2))
  have b := hx.1.const_mul (q y.1.2 - q y.2.2)
  exact (ENNReal.tendsto_ofReal ((a.pow 2).add (b.pow 2))).liminf_eq.symm.le

/-- The squared weight converges along energy approximations. -/
private theorem NonCutoff.IsPowerLawNonCutoff.tendsto_weightedEnergy_of_tendsto_sub
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) {f : V → ℝ} {F : ℕ → S}
    (hf : Measurable f) (hfE : nonIsotropicEnergy K f ≠ ⊤)
    (hF : Tendsto (fun n => (nonIsotropicEnergy K ((F n : V → ℝ) - f)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => weightedVelocityEnergy (γ + 2 * s) (F n)) atTop
      (𝓝 (weightedVelocityEnergy (γ + 2 * s) f)) := by
  have ht := hK.tendsto_weightedL2_of_tendsto_collisionRoot_sub hf
    (fun n => (F n).continuous.measurable) hfE hF
  have h := ht.ennrpow_const 2
  have hsq (n : ℕ) := weightedVelocityEnergy_eq_eLpNorm_sq_of_aestronglyMeasurable
    (γ + 2 * s) (F n).continuous.aestronglyMeasurable
  simp only [hsq, weightedVelocityEnergy_eq_eLpNorm_sq_of_aestronglyMeasurable _ hf.aestronglyMeasurable]
  simpa only [ENNReal.rpow_two] using h

/-- For Corollary 3.5, both redistributed squares retain their bounds on
measurable inputs of finite collision energy. -/
private theorem NonCutoff.IsPowerLawNonCutoff.exists_regularized_squares_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : -3 * s ≤ γ) :
    let R := K.regularizedPower γ
    let E := nonIsotropicEnergy K
    let W := weightedVelocityEnergy (γ + 2 * s)
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧
      (∀ {f g : V → ℝ}, Measurable f → Measurable g → E f ≠ ⊤ → E g ≠ ⊤ →
        gaussianWeightedInputEnergy R 1 f g ≤ A * (W f * E g + W g * E f)) ∧
      (∀ {h : V → ℝ}, Measurable h → E h ≠ ⊤ → gaussianWeightedTestEnergy R 1 h ≤ B * E h) := by
  intro R E W
  obtain ⟨J, hJ, hkm, hkin, he, hAng⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb, ha⟩ := hJ.grazing_asymptotic
  obtain ⟨A, hA, hI⟩ :=
    exists_lintegral_regularizedPower_maxwellian_mul_perturbationInputDifference_sq_le_weighted
      J hJ.s_pos hJ.s_lt_one hJ.neg_three_lt_gamma hb hJ.forward_supported hJ.measurable_angular
      hJ.angular_mass_finite hkm hkin ha (τ := 1 / 2) (by norm_num) hγ
  obtain ⟨B, hB, hT⟩ := hK.exists_gaussianWeightedTestEnergy_regularizedPower_le
  have hR' : J.regularizedPower γ = R := by
    unfold R CollisionKernel.regularizedPower
    simp only [hAng]
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  have hCore (f g : S) : gaussianWeightedInputEnergy R 1 f g ≤ A * (W f * E g + W g * E f) := by
    simpa only [gaussianWeightedInputEnergy, Pi.one_apply, one_mul, Real.sqrt_eq_rpow,
      E, W, nonIsotropicEnergy, he, hR', weightedVelocityEnergy] using hI f g
  have hWfin {u : V → ℝ} (hu : Measurable u) (hE : E u ≠ ⊤) : W u ≠ ⊤ := by
    obtain ⟨D₀, hD₀, hd₀⟩ := hK.exists_weightedVelocityEnergy_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD₀ hE) (hd₀ hu)
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro f g hf hg hfE hgE
    obtain ⟨F, hF, hFt, hf'⟩ := hK.exists_velocityFormCore hf hfE
    obtain ⟨G, hG, hGt, hg'⟩ := hK.exists_velocityFormCore hg hgE
    have hfM (n : ℕ) : Measurable (F n : V → ℝ) := (F n).continuous.measurable
    have hgM (n : ℕ) : Measurable (G n : V → ℝ) := (G n).continuous.measurable
    have hFj := (tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub
      K hfM hf hF hfE hFt).ennrpow_const 2
    have hGj := (tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub
      K hgM hg hG hgE hGt).ennrpow_const 2
    simp only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one] at hFj hGj
    have hFw := hK.tendsto_weightedEnergy_of_tendsto_sub hf hfE hFt
    have hGw := hK.tendsto_weightedEnergy_of_tendsto_sub hg hgE hGt
    have hlim := ENNReal.Tendsto.const_mul
      ((ENNReal.Tendsto.mul hFw (Or.inr hgE) hGj (Or.inr (hWfin hf hfE))).add
        (ENNReal.Tendsto.mul hGw (Or.inr hfE) hFj (Or.inr (hWfin hg hgE)))) (a := A) (Or.inr hA)
    exact (gaussianWeightedInputEnergy_le_liminf hRm hK.measurable_angular hf hg
      hfM hgM hf' hg').trans
      ((liminf_le_liminf (Eventually.of_forall fun n => hCore (F n) (G n))).trans_eq hlim.liminf_eq)
  · intro h hh hhE
    obtain ⟨H, hH, hHt, hh'⟩ := hK.exists_velocityFormCore hh hhE
    have hm (n : ℕ) : Measurable (H n : V → ℝ) := (H n).continuous.measurable
    have ht := (tendsto_nonIsotropicEnergy_rpow_half_of_tendsto_sub
      K hm hh hH hhE hHt).ennrpow_const 2
    simp only [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at ht
    have hlim := ENNReal.Tendsto.const_mul ht (a := B) (Or.inr hB)
    exact (gaussianWeightedTestEnergy_le_liminf hRm hK.measurable_angular hh hm hh').trans
      ((liminf_le_liminf (Eventually.of_forall fun n => hT (H n))).trans_eq hlim.liminf_eq)

/-- AMUXY JFA 2012, Corollary 3.5 on measurable finite-energy inputs. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_symmetricPairing_regularized_le_two_weights
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : -3 * s ≤ γ) :
    let p := s + γ / 2
    let N (f : V → ℝ) := eLpNorm (fun v => bracket v ^ p * f v) 2 volume
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g h : V → ℝ}, Measurable f → Measurable g → Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ‖symmetricPerturbationPairing (K.regularizedPower γ) f g h‖ₑ ≤
        D * (N f * J g + N g * J f) * J h := by
  intro p N J
  obtain ⟨A, B, hA, hB, hi, ht⟩ := hK.exists_regularized_squares_le hγ
  let R := K.regularizedPower γ
  have hRm : Measurable R.kin := by
    change Measurable (fun r : ℝ => (1 + r ^ 2) ^ (γ / 2))
    fun_prop
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  let D := ENNReal.ofReal (1 / 2) * (2 * A) ^ q * B ^ q
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq (by finiteness))) (ENNReal.rpow_ne_top_of_nonneg hq hB)
  refine ⟨D, hD, fun {f g h} hf hg hh hfE hgE hhE => ?_⟩
  refine (enorm_symmetricPerturbationPairing_le_gaussianWeighted R hRm hK.measurable_angular
    (w := 1) measurable_const (fun _ _ => zero_lt_one) hf hg hh).trans ?_
  have hbnd := mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul_right (hi hf hg hfE hgE) 2) hq)
    (ENNReal.rpow_le_rpow (ht hh hhE) hq)
  refine (mul_le_mul_right hbnd _).trans ?_
  rw [← mul_assoc 2]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq]
  let X := weightedVelocityEnergy (γ + 2 * s) f * nonIsotropicEnergy K g
  let Y := weightedVelocityEnergy (γ + 2 * s) g * nonIsotropicEnergy K f
  have hN (f : V → ℝ) (hfm : Measurable f) : (weightedVelocityEnergy (γ + 2 * s) f) ^ q = N f := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq_of_aestronglyMeasurable _ hfm.aestronglyMeasurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have he : (γ + 2 * s) / 2 = p := by dsimp only [p]; ring
    norm_num [q, N, he]
  have hsum := ENNReal.rpow_add_le_add_rpow X Y hq (by norm_num [q])
  refine (show _ = D * (X + Y) ^ q * J h by
    simp only [D, X, Y, J, ENNReal.mul_rpow_of_nonneg _ _ hq]
    ac_rfl).le.trans ?_
  exact mul_le_mul_left (mul_le_mul_right (by
    simpa only [X, Y, ENNReal.mul_rpow_of_nonneg _ _ hq, hN f hf, hN g hg, J] using hsum) D) _

/-- AMUXY JFA 2012, Corollary 3.5 in weighted L² and real dissipation norms. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_norm_symmetricPairing_regularized_le_two_weights
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hγ : -3 * s ≤ γ) :
    let p := s + γ / 2
    let J (f : V → ℝ) := (nonIsotropicEnergy K f) ^ (1 / 2 : ℝ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : WeightedVelocityL2 p) {h : V → ℝ}, Measurable h →
      nonIsotropicEnergy K f ≠ ⊤ → nonIsotropicEnergy K g ≠ ⊤ → nonIsotropicEnergy K h ≠ ⊤ →
      ‖symmetricPerturbationPairing (K.regularizedPower γ) f g h‖ ≤
        C * (‖f‖ * (J g).toReal + ‖g‖ * (J f).toReal) * (J h).toReal := by
  intro p J
  obtain ⟨D, hD, hb⟩ := hK.exists_symmetricPairing_regularized_le_two_weights hγ
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun f g h hh hfE hgE hhE => ?_⟩
  have hf : Measurable (f : V → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hg : Measurable (g : V → ℝ) := (Lp.stronglyMeasurable g).measurable
  have hbound := hb hf hg hh hfE hgE hhE
  change _ ≤ D * (eLpNorm (fun v => bracket v ^ p * f v) 2 volume * J g +
    eLpNorm (fun v => bracket v ^ p * g v) 2 volume * J f) * J h at hbound
  rw [← enorm_weightedVelocityL2 p f, ← enorm_weightedVelocityL2 p g] at hbound
  have hJ {u : V → ℝ} (hu : nonIsotropicEnergy K u ≠ ⊤) : J u ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu
  have h₁ := ENNReal.mul_ne_top (show ‖f‖ₑ ≠ ⊤ from enorm_ne_top) (hJ hgE)
  have h₂ := ENNReal.mul_ne_top (show ‖g‖ₑ ≠ ⊤ from enorm_ne_top) (hJ hfE)
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hD (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩))
    (hJ hhE)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add h₁ h₂, toReal_enorm]
    using ENNReal.toReal_mono hfin hbound

end KineticTheory.Boltzmann

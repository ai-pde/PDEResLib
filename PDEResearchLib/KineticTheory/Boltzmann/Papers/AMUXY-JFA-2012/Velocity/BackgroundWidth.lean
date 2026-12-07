import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Background
import PDEResearchLib.Toolkit.MeasureTheory.DyadicShellWeightedBound

/-! # Maxwell-molecule background estimate at arbitrary Gaussian width -/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `V`. -/
local notation "S" => sphere (0 : V) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-- If `0 < a`, then `postVel (a • v) (a • w) σ` equals `a • postVel v w σ`. -/
private theorem postVel_scale (a : ℝ) (ha : 0 < a) (v w σ : V) :
    postVel (a • v) (a • w) σ = a • postVel v w σ := by
  simp only [postVel, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  module

/-- If `∀ r, K.kin r = 1` and `0 < a`, then `K.B (a • u) σ` equals `K.B u σ`. -/
private theorem maxwellKernel_scale {K : CollisionKernel 3} (hk : ∀ r, K.kin r = 1)
    (a : ℝ) (ha : 0 < a) (u σ : V) : K.B (a • u) σ = K.B u σ := by
  simp only [CollisionKernel.B, hk, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    real_inner_smul_left]
  congr 1
  exact mul_div_mul_left _ _ ha.ne'

/-- Assume `∀ r, K.kin r = 1`, `K.ang` is measurable, `0 < a`, `m` is measurable, and `g` is
measurable. Then `collisionDifferenceEnergyWith K (fun v => m (a • v)) (fun v => g (a • v))`
equals `ENNReal.ofReal ((a ^ (6 : ℕ))⁻¹) * collisionDifferenceEnergyWith K m g`. -/
private theorem collisionDifferenceEnergyWith_scale {K : CollisionKernel 3}
    (hk : ∀ r, K.kin r = 1) (hb : Measurable K.ang) {a : ℝ} (ha : 0 < a)
    {m g : V → ℝ} (hm : Measurable m) (hg : Measurable g) :
    collisionDifferenceEnergyWith K (fun v => m (a • v)) (fun v => g (a • v)) =
      ENNReal.ofReal ((a ^ (6 : ℕ))⁻¹) * collisionDifferenceEnergyWith K m g := by
  let D (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let F (x : Z) := ENNReal.ofReal
    (m x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  have hD : Measurable D :=
    (K.measurable_B_comp
      (show Measurable K.kin from (funext hk : K.kin = fun _ => 1) ▸ measurable_const) hb
      (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hF : Measurable F := by dsimp only [F]; fun_prop
  let e (x : Z) : Z := (a • x.1, x.2)
  have he : Measurable e := by dsimp only [e]; fun_prop
  have hDe (x : Z) : D (e x) = D x := by
    simpa only [D, e, Prod.smul_fst, Prod.smul_snd, ← smul_sub] using
      congrArg ENNReal.ofReal (maxwellKernel_scale hk a ha (x.1.1 - x.1.2) x.2)
  unfold collisionDifferenceEnergyWith
  have hFe (x : Z) :
      ENNReal.ofReal (m (a • x.1.2) *
        (g (a • postVel x.1.1 x.1.2 x.2) - g (a • x.1.1)) ^ 2) = F (e x) := by
    simp only [F, e, Prod.smul_fst, Prod.smul_snd, postVel_scale a ha]
  simp_rw [hFe]
  change (∫⁻ x : Z, F (e x) ∂((volume.prod volume).prod (sphereMeasure 3)).withDensity D) =
    _ * ∫⁻ x : Z, F x ∂((volume.prod volume).prod (sphereMeasure 3)).withDensity D
  have hFeM : Measurable (fun x => F (e x)) := hF.comp he
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hFeM,
    lintegral_withDensity_eq_lintegral_mul _ hD hF]
  simp only [Pi.mul_apply]
  have hmul (x : Z) : D x * F (e x) = D (e x) * F (e x) := by rw [hDe]
  simp_rw [hmul]
  have hEm : Measurable (fun x : Z => D (e x) * F (e x)) := (hD.mul hF).comp he
  rw [lintegral_prod _ hEm.aemeasurable,
    lintegral_prod _ (show Measurable (fun x : Z => D x * F x)
      from hD.mul hF).aemeasurable]
  simpa [e, Module.finrank_prod, finrank_euclideanSpace_fin] using
    (DyadicShellBound.lintegral_comp_smul
      ((volume : Measure V).prod (volume : Measure V))
      ((hD.mul hF).lintegral_prod_right' (ν := sphereMeasure 3)).aemeasurable ha)

/-- Assume `0 ≤ p`, `0 < a`, and `g` is measurable. Then `weightedVelocityEnergy p (fun v => g (a
• v))` is bounded above by `ENNReal.ofReal ((a ^ (3 : ℕ))⁻¹) * ENNReal.ofReal ((1 + a⁻¹ ^ 2) ^ (p
/ 2)) * weightedVelocityEnergy p g`. -/
private theorem weightedVelocityEnergy_scale_le {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    {g : V → ℝ} (hg : Measurable g) :
    weightedVelocityEnergy p (fun v => g (a • v)) ≤
      ENNReal.ofReal ((a ^ (3 : ℕ))⁻¹) * ENNReal.ofReal ((1 + a⁻¹ ^ 2) ^ (p / 2)) *
        weightedVelocityEnergy p g := by
  let c := (1 + a⁻¹ ^ 2) ^ (p / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb (v : V) : bracket v ^ p ≤ c * bracket (a • v) ^ p := by
    simp only [bracket_rpow_eq, c, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      ← Real.mul_rpow (by positivity : 0 ≤ 1 + a⁻¹ ^ 2) (by positivity : 0 ≤ 1 + (a * ‖v‖) ^ 2)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have h : (a * ‖v‖) ^ 2 * a⁻¹ ^ 2 = ‖v‖ ^ 2 := by field_simp
    nlinarith only [h, sq_nonneg a⁻¹, sq_nonneg (a * ‖v‖)]
  unfold weightedVelocityEnergy
  let F (v : V) := ENNReal.ofReal (bracket v ^ p * g v ^ 2)
  have hm : Measurable F :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const _)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ v : V, ENNReal.ofReal c * F (a • v) := by
      refine lintegral_mono fun v => ?_
      dsimp only [F]
      rw [← ENNReal.ofReal_mul hc, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb v) (sq_nonneg _))
    _ = _ := by
      rw [lintegral_const_mul _ (show Measurable (fun v : V => F (a • v))
        from hm.comp (measurable_const_smul a)),
        DyadicShellBound.lintegral_comp_smul volume hm.aemeasurable ha]
      simp only [finrank_euclideanSpace_fin, F, c]
      ac_rfl

/-- Lemma 2.17. The reference Gaussian can have any positive width. Both
inputs require only the norms on the right-hand side. -/
theorem JFAKernel.exists_background_energy_le_gaussian
    {K : CollisionKernel 3} {s ρ : ℝ} (hK : JFAKernel K s 0) (hρ : 0 < ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      weightedVelocityEnergy (2 * s) f ≠ ⊤ →
      collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g ≠ ⊤ →
      weightedVelocityEnergy (2 * s) g ≠ ⊤ →
      collisionDifferenceEnergyWith K (fun v => f v ^ 2) g ≤
        C * weightedVelocityEnergy (2 * s) f *
          (collisionDifferenceEnergyWith K (collisionGaussian 3 ρ) g +
            weightedVelocityEnergy (2 * s) g) := by
  let R := K.regularizedPower 0
  have hk (r : ℝ) : R.kin r = 1 := by simp [R, CollisionKernel.regularizedPower]
  have he := collisionMeasure_congr_kin_of_pos (K := K) (J := R)
    (fun r hr => by rw [hK.kinetic_power r hr, hk, Real.rpow_zero]) rfl
  have hR := hK.regularized_zero
  obtain ⟨B, hB, hbackground⟩ := hR.exists_background_energy_le
  obtain ⟨A, hA⟩ := hR.exists_angular_tail_bound
  obtain ⟨D, hD, hsecond⟩ := hA.exists_lintegral_maxwellianDifferenceEnergy_le (γ := 0)
    hR.forward_supported (by decide) hR.s_pos.le hR.s_lt_one
    (by norm_num; linarith [hR.s_pos]) (fun r _ => (hk r).trans (Real.rpow_zero _).symm)
  let a := (Real.sqrt (2 * ρ))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 (by positivity))
  let t := ENNReal.ofReal ((a ^ (6 : ℕ))⁻¹)
  let c := ENNReal.ofReal ((a ^ (3 : ℕ))⁻¹) * ENNReal.ofReal ((1 + a⁻¹ ^ 2) ^ (2 * s / 2))
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by dsimp [a]; positivity)).ne'
  have ht' : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc : c ≠ ⊤ := by dsimp [c]; finiteness
  refine ⟨B * c * (1 + D * c / t), by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hc)
      (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.div_ne_top (ENNReal.mul_ne_top hD hc) ht⟩),
    fun {f g} hf hg hfW hgJ hgW => ?_⟩
  simp only [collisionDifferenceEnergyWith, he] at hgJ ⊢
  change collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g ≠ ⊤ at hgJ
  change collisionDifferenceEnergyWith R (fun v => f v ^ 2) g ≤
    _ * weightedVelocityEnergy (2 * s) f *
      (collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g + _)
  let fa (v : V) := f (a • v)
  let ga (v : V) := g (a • v)
  have hfa : Measurable fa := hf.comp (measurable_const_smul a)
  have hga : Measurable ga := hg.comp (measurable_const_smul a)
  have hfaW := weightedVelocityEnergy_scale_le (a := a) (by linarith [hK.s_pos] : 0 ≤ 2 * s) ha hf
  have hgaW := weightedVelocityEnergy_scale_le (a := a) (by linarith [hK.s_pos] : 0 ≤ 2 * s) ha hg
  have hsc {m : V → ℝ} (hm : Measurable m) :=
    collisionDifferenceEnergyWith_scale hk hK.measurable_angular ha hm hg
  have hGaussian (v : V) : collisionGaussian 3 ρ (a • v) = stdMaxwellian 3 v := by
    rw [← collisionGaussian_half, collisionGaussian, collisionGaussian, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    have hsq : Real.sqrt (2 * ρ) ^ 2 = 2 * ρ := Real.sq_sqrt (by positivity)
    congr 2
    simp only [a, mul_pow, inv_pow, hsq]
    field_simp
  have hJ : collisionDifferenceEnergy R ga =
      t * collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g := by
    rw [← collisionDifferenceEnergyWith_stdMaxwellian]
    simpa only [hGaussian, ga, t] using
      hsc (show Measurable (collisionGaussian 3 ρ) by unfold collisionGaussian; fun_prop)
  have hE : nonIsotropicEnergy R ga ≤
      t * collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g +
        D * (c * weightedVelocityEnergy (2 * s) g) := by
    rw [nonIsotropicEnergy_eq_add, hJ]
    have hMax : maxwellianDifferenceEnergy R ga ≤ D * weightedVelocityEnergy (2 * s) ga := by
      simpa only [zero_add, weightedVelocityEnergy, maxwellianDifferenceEnergy] using hsecond ga hga
    exact add_le_add_right (hMax.trans (mul_le_mul_right hgaW D)) _
  have hEa : nonIsotropicEnergy R ga ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hE
  have hfaW' : weightedVelocityEnergy (2 * s) fa ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hfaW
  have hbound := (hbackground hfa hga hfaW' hEa).trans
    (mul_le_mul' (mul_le_mul_right hfaW B) hE)
  rw [hsc (hf.pow_const 2)] at hbound
  let J := collisionDifferenceEnergyWith R (collisionGaussian 3 ρ) g
  let W := weightedVelocityEnergy (2 * s) g
  let U := weightedVelocityEnergy (2 * s) f
  change t * collisionDifferenceEnergyWith R (fun v => f v ^ 2) g ≤
    B * (c * U) * (t * J + D * (c * W)) at hbound
  have heq : t * (1 + D * c / t) = t + D * c := by
    rw [mul_add, mul_one, mul_comm t (_ / _), ENNReal.div_mul_cancel ht ht']
  have hcancel {x y : ℝ≥0∞} (h : t * x ≤ t * y) : x ≤ y := by
    have hh := mul_le_mul_right h t⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel ht ht', one_mul] using hh
  apply hcancel (hbound.trans ?_)
  calc
    _ ≤ B * (c * U) * ((t + D * c) * (J + W)) := by
      rw [add_mul, mul_add t, mul_add (D * c), ← mul_assoc D]
      apply mul_le_mul_right
      exact add_le_add (le_self_add : t * J ≤ t * J + t * W)
        (le_add_self : D * c * W ≤ D * c * J + D * c * W)
    _ = t * ((B * c * (1 + D * c / t)) * U * (J + W)) := by
      rw [← heq]
      ac_rfl

end KineticTheory.Boltzmann.AMUXY.JFA

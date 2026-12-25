import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Carleman.CarlemanDensity
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.CollisionDifferenceEnergy
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Perturbation
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

/-!
# Finite-angular-mass bounds for the first collision energy

The complementary part in AMUXY JFA (2012), Proposition 2.10.
-/

open MeasureTheory Set Metric Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

open NonCutoff

/-- Finite angular mass controls a nonnegative test at a collision segment point.
The kernel vanishes at zero angle, as it does for a positive angular cutoff. -/
theorem lintegral_finiteAngularMass_comp_lineMap_le [NeZero d] (hd : 2 ≤ d)
    {K : CollisionKernel d} {C : ℝ≥0} (h : HasAngularTailBound K 0 C)
    (hf : IsForwardSupported K) (hzero : K.ang 1 = 0) (vs : Vel d)
    {F : Vel d → ℝ≥0∞} (hF : Continuous F) {κ : ℝ} (hκ : κ ∈ Icc 0 1) :
    (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
        F (AffineMap.lineMap v (postVel v vs σ) κ) ∂sphereMeasure d) ≤
      2 ^ d * (C * ENNReal.ofReal (angularMomentConst d 0)) * ∫⁻ w, F w := by
  let S := sphere (0 : Vel d) 1
  let P := (volume : Measure (Vel d)).prod (sphereMeasure d)
  let A (p : Vel d × S) := ENNReal.ofReal (K.ang (⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖))
  let B (p : Vel d × S) := F (AffineMap.lineMap p.1 (postVel p.1 vs p.2) κ)
  let D (p : Vel d × S) := ‖postVel p.1 vs p.2 - p.1‖
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let G (n : ℕ) (p : Vel d × S) := (if r n < D p then A p else 0) * B p
  have hA : Measurable A := (h.measurable_ang.comp (by fun_prop)).ennreal_ofReal
  have hB : Measurable B := by
    apply hF.measurable.comp
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hD : Measurable D := by unfold D; fun_prop
  have hG (n : ℕ) : Measurable (G n) :=
    (Measurable.ite (measurableSet_lt measurable_const hD) hA measurable_const).mul hB
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb (n : ℕ) : (∫⁻ p, G n p ∂P) ≤
      2 ^ d * (C * ENNReal.ofReal (angularMomentConst d 0)) * ∫⁻ w, F w := by
    have hn := h.lintegral_lintegral_large_displacement_comp_postVel_le hf hd le_rfl
      zero_lt_one vs (hr n) hF hκ
    simp only [mul_zero, Real.rpow_zero, one_mul, mul_one] at hn
    exact (lintegral_lintegral (hG n).aemeasurable).ge.trans hn
  rw [lintegral_lintegral ((hA.mul hB).aemeasurable)]
  calc
    _ = ∫⁻ p, liminf (fun n => G n p) atTop ∂P := by
      apply lintegral_congr_ae
      have hne : ∀ᵐ p : Vel d × S ∂P, p.1 ≠ vs :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume vs)
      filter_upwards [hne] with p hp
      have hv : 0 < ‖p.1 - vs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hE : (fun n => G n p) =ᶠ[atTop] fun _ => A p * B p := by
        by_cases hpos : 0 < D p
        · filter_upwards [hlim.eventually (eventually_lt_nhds hpos)] with n hn
          simp [G, hn]
        · have hz : ‖postVel p.1 vs p.2 - p.1‖ = 0 :=
            le_antisymm (le_of_not_gt hpos) (norm_nonneg _)
          have hsq := norm_postVel_sub_self_sq p.1 vs (norm_eq_of_mem_sphere p.2)
          rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
          have hm : ‖p.1 - vs‖ *
              (‖p.1 - vs‖ - ⟪p.1 - vs, (p.2 : Vel d)⟫) = 0 := by nlinarith
          have hc : ⟪p.1 - vs, (p.2 : Vel d)⟫ / ‖p.1 - vs‖ = 1 := by
            rw [div_eq_iff hv.ne', one_mul]
            exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hv.ne')).symm
          exact Eventually.of_forall fun n => by simp [G, D, hz, (hr n).not_gt, A, hc, hzero]
      exact ((tendsto_const_nhds.congr' hE.symm).liminf_eq).symm
    _ ≤ _ := (lintegral_liminf_le hG).trans
      (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hb))

/-- The finite-angular-mass Gaussian bound with the original kinetic
power and an additional bracket weight. The same bound holds at every
point on the forward collision segment. -/
theorem exists_lintegral_finiteAngularMass_gaussian_le [NeZero d] (hd : 2 ≤ d)
    {K : CollisionKernel d} {C : ℝ≥0} (h : HasAngularTailBound K 0 C)
    (hf : IsForwardSupported K) (hzero : K.ang 1 = 0)
    {α β ρ : ℝ} (hα : -(d : ℝ) < α) (hρ : 0 < ρ)
    (hkin : ∀ r > 0, K.kin r = r ^ α * PDEResLib.bracket r ^ β) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (vs : Vel d) (κ : ℝ), κ ∈ Icc 0 1 →
      (∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        Real.exp (-(ρ * ‖AffineMap.lineMap v (postVel v vs σ) κ‖ ^ 2))) ∂sphereMeasure d) ≤
        D * ENNReal.ofReal (PDEResLib.bracket vs ^ (α + β)) := by
  obtain ⟨M, hM, hbound⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) α β 0 (by simpa only [finrank_euclideanSpace_fin] using hα) hρ
  let A := (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal (angularMomentConst d 0))
  let L := ENNReal.ofReal ((2 : ℝ) ^ |α| * 2 ^ |β|)
  have hA : A ≠ ⊤ := by unfold A; finiteness
  refine ⟨L * (A * M), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA hM),
    fun vs κ hκ => ?_⟩
  let G (w : Vel d) := ENNReal.ofReal
    (PDEResLib.bracket (w - vs) ^ β * Real.exp (-(ρ * ‖w‖ ^ 2)))
  let F (w : Vel d) := ‖w - vs‖ₑ ^ α * G w
  have hG : Continuous G := ENNReal.continuous_ofReal.comp
    (((PDEResLib.continuous_bracket_rpow β).comp (continuous_id.sub continuous_const)).mul
      (by fun_prop))
  have hG₀ (w : Vel d) : G w ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr
    (mul_pos (PDEResLib.bracket_rpow_pos _ _) (Real.exp_pos _))
  have hF : Continuous F :=
    (ENNReal.continuous_rpow_const.comp (continuous_enorm.comp
      (continuous_id.sub continuous_const))).ennreal_mul hG
        (fun _ => Or.inr ENNReal.ofReal_ne_top) (fun w => Or.inl (hG₀ w))
  have hrad : (∫⁻ v, F v) ≤ M * ENNReal.ofReal (PDEResLib.bracket vs ^ (α + β)) := by
    rw [← lintegral_add_right_eq_self F vs]
    have he : (∫⁻ z : Vel d, F (z + vs)) = ∫⁻ z : Vel d, ENNReal.ofReal
        (‖z‖ ^ α * PDEResLib.bracket z ^ β * Real.exp (-(ρ * ‖z + vs‖ ^ 2))) := by
      apply lintegral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure (Vel d)) 0] with z hz
      simp only [F, G, add_sub_cancel_right, ← ofReal_norm]
      rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc]
    rw [he]
    simpa only [Real.rpow_zero, one_mul, mul_one] using hbound vs
  have hvel := lintegral_finiteAngularMass_comp_lineMap_le hd h hf hzero vs hF hκ
  let S := sphere (0 : Vel d) 1
  let T (v : Vel d) (σ : S) :=
    ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
        F (AffineMap.lineMap v (postVel v vs σ) κ)
  have hpoint (v : Vel d) (hv : v ≠ vs) (σ : S) :
      ENNReal.ofReal (K.B (v - vs) σ * Real.exp
        (-(ρ * ‖AffineMap.lineMap v (postVel v vs σ) κ‖ ^ 2))) ≤ L * T v σ := by
    let z := v - vs
    let w := AffineMap.lineMap v (postVel v vs σ) κ
    have hσ := norm_eq_of_mem_sphere σ
    by_cases hfwd : 0 ≤ ⟪z, (σ : Vel d)⟫
    · have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
      have hw : w ∈ segment ℝ v (postVel v vs σ) := by
        rw [segment_eq_image_lineMap]
        exact ⟨κ, hκ, rfl⟩
      have hlow : ‖z‖ / 2 ≤ ‖w - vs‖ :=
        (by rw [postVel_sub]; exact half_norm_le_norm_postVel_zero hσ hfwd :
          ‖z‖ / 2 ≤ ‖postVel v vs σ - vs‖).trans (norm_postVel_sub_le_of_mem_segment hσ hw)
      have hhigh := norm_sub_le_of_mem_segment_postVel hσ.le hw
      have hr : 0 < ‖w - vs‖ := (half_pos hz).trans_le hlow
      have hr' : ‖z‖ ≤ 2 * ‖w - vs‖ := by linarith
      have hc := radial_power_bracket_le_of_le_of_le_two_mul hr hhigh hr' α β
      have hbr (u : Vel d) : PDEResLib.bracket ‖u‖ = PDEResLib.bracket u := by
        simp [PDEResLib.bracket]
      rw [hbr, hbr] at hc
      let b := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
      let E := Real.exp (-(ρ * ‖w‖ ^ 2))
      let l := (2 : ℝ) ^ |α| * 2 ^ |β|
      have hl : 0 ≤ l := by dsimp [l]; positivity
      change ENNReal.ofReal (K.kin ‖z‖ * b * E) ≤
        ENNReal.ofReal l * (ENNReal.ofReal b * (‖w - vs‖ₑ ^ α *
          ENNReal.ofReal (PDEResLib.bracket (w - vs) ^ β * E)))
      rw [hkin _ hz, hbr, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr]
      have hprod : ENNReal.ofReal l * (ENNReal.ofReal b *
          (ENNReal.ofReal (‖w - vs‖ ^ α) * ENNReal.ofReal (PDEResLib.bracket (w - vs) ^ β * E))) =
          ENNReal.ofReal ((l * (‖w - vs‖ ^ α * PDEResLib.bracket (w - vs) ^ β)) * b * E) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (K.ang_nonneg _), ← ENNReal.ofReal_mul hl]
        congr 1
        ring
      rw [hprod]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (K.ang_nonneg _))
          (Real.exp_nonneg _))
    · have hz := hf.ang_div_norm_eq_zero_of_inner_neg hσ (lt_of_not_ge hfwd)
      change ENNReal.ofReal (K.kin ‖z‖ * K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * _) ≤ _
      simp only [hz, mul_zero, zero_mul, ENNReal.ofReal_zero, zero_le]
  have hmajor :
      (∫⁻ v : Vel d, ∫⁻ σ : S, ENNReal.ofReal (K.B (v - vs) σ *
        Real.exp (-(ρ * ‖AffineMap.lineMap v (postVel v vs σ) κ‖ ^ 2))) ∂sphereMeasure d) ≤
        L * (∫⁻ v : Vel d, ∫⁻ σ : S, T v σ ∂sphereMeasure d) := by
    rw [← lintegral_const_mul' L _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [Measure.ae_ne (volume : Measure (Vel d)) vs] with v hv
    rw [← lintegral_const_mul' L _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (hpoint v hv)
  exact hmajor.trans
    ((mul_le_mul_right (hvel.trans (mul_le_mul_right hrad A)) L).trans_eq (by ac_rfl))

/-- The first collision energy for a finite-angular-mass kernel is controlled
by weighted (L^2). The original and regularized kinetic factors are both
instances, with no pointwise angular bound on the tail. -/
theorem exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass [NeZero d]
    (hd : 2 ≤ d)
    {K : CollisionKernel d} {C : ℝ≥0} (h : HasAngularTailBound K 0 C)
    (hf : IsForwardSupported K) (hzero : K.ang 1 = 0) (hk : Measurable K.kin)
    {ρ : ℝ} (hρ : 0 < ρ) {α β : ℝ} (hα : -(d : ℝ) < α)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      collisionDifferenceEnergyWith K (collisionGaussian d ρ) g ≤
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (α + β) * g v ^ 2)) := by
  obtain ⟨M, hM, hbound⟩ := exists_lintegral_finiteAngularMass_gaussian_le hd h hf hzero
    hα hρ hkin
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  let A := ENNReal.ofReal c * M
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  refine ⟨2 * (A + A), ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hAt, hAt⟩),
    fun g hg => ?_⟩
  let S := sphere (0 : Vel d) 1
  let X := (Vel d × Vel d) × S
  let E := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (α + β) * g v ^ 2)
  let N (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
    ENNReal.ofReal (collisionGaussian d ρ p.1.2 * g p.1.1 ^ 2)
  let L (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
    ENNReal.ofReal (collisionGaussian d ρ p.1.2 * g p.2.1 ^ 2)
  have hN : Measurable N := by simp only [N, collisionGaussian]; fun_prop
  have hL : Measurable L := by simp only [L, collisionGaussian]; fun_prop
  have hcp := (continuous_collisionPair (d := d)).measurable
  have hpoint (x : X) : ENNReal.ofReal (collisionGaussian d ρ x.1.2 *
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) ≤
        2 * (N (collisionPair x) + L (collisionPair x)) := by
    let b := collisionGaussian d ρ x.1.2
    let a := g x.1.1
    let z := g (postVel x.1.1 x.1.2 x.2)
    have hb : 0 ≤ b := mul_nonneg hc (Real.exp_nonneg _)
    change ENNReal.ofReal (b * (z - a) ^ 2) ≤ 2 *
      (ENNReal.ofReal (b * a ^ 2) + ENNReal.ofReal (b * z ^ 2))
    rw [← ENNReal.ofReal_add (mul_nonneg hb (sq_nonneg a)) (mul_nonneg hb (sq_nonneg z)),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have he : (z - a) ^ 2 ≤ 2 * (a ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (z + a)]
    exact (mul_le_mul_of_nonneg_left he hb).trans_eq (by ring)
  have hmajor : collisionDifferenceEnergyWith K (collisionGaussian d ρ) g ≤
      2 * ((∫⁻ x : X, N (collisionPair x) ∂K.collisionMeasure) +
        (∫⁻ x : X, L (collisionPair x) ∂K.collisionMeasure)) := by
    unfold collisionDifferenceEnergyWith
    refine (lintegral_mono hpoint).trans_eq ?_
    have hn : Measurable fun x : X => N (collisionPair x) := hN.comp hcp
    have hs : Measurable fun x : X => N (collisionPair x) + L (collisionPair x) :=
      hn.add (hL.comp hcp)
    rw [lintegral_const_mul _ hs, lintegral_add_left hn]
  let L' (p : (Vel d × Vel d) × (Vel d × Vel d)) := L p.swap
  have hL' : Measurable L' := hL.comp measurable_swap
  have hswapL : (∫⁻ x : X, L (collisionPair x) ∂K.collisionMeasure) =
      ∫⁻ x : X, L' (collisionPair x) ∂K.collisionMeasure := by
    rw [← lintegral_map hL hcp, map_collisionPair_eq K hk h.measurable_ang,
      lintegral_map hL (measurable_swap.comp hcp)]
    rfl
  have hpair (κ : ℝ) (hκ : κ ∈ Icc 0 1) :
      (∫⁻ x : X, ENNReal.ofReal (collisionGaussian d ρ
        (AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) κ) * g x.1.2 ^ 2)
          ∂K.collisionMeasure) ≤ A * E := by
    let W (x : X) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
    let U (x : X) := ENNReal.ofReal (Real.exp (-(ρ *
      ‖AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) κ‖ ^ 2)))
    let G (x : X) := ENNReal.ofReal (g x.1.2 ^ 2)
    have hW : Measurable W :=
      (K.measurable_B_comp hk h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
    have hU : Measurable U := by
      unfold U
      simp only [AffineMap.lineMap_apply_module']
      fun_prop
    have hG : Measurable G := by unfold G; fun_prop
    have he (x : X) : ENNReal.ofReal (collisionGaussian d ρ
        (AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) κ) * g x.1.2 ^ 2) =
          ENNReal.ofReal c * (U x * G x) := by
      rw [collisionGaussian]
      rw [mul_assoc, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simp_rw [he]
    have hUG : Measurable fun x : X => U x * G x := hU.mul hG
    have hWUG : Measurable fun x : X => W x * (U x * G x) := hW.mul hUG
    rw [lintegral_const_mul _ hUG]
    change ENNReal.ofReal c * (∫⁻ x : X, U x * G x
      ∂((volume.prod volume).prod (sphereMeasure d)).withDensity W) ≤ _
    rw [lintegral_withDensity_eq_lintegral_mul _ hW hUG]
    simp only [Pi.mul_apply]
    rw [lintegral_prod _ hWUG.aemeasurable,
      lintegral_prod_symm' _ hWUG.lintegral_prod_right', mul_assoc]
    apply mul_le_mul_right
    have hmv : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (α + β) * g v ^ 2) :=
      ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
    unfold E
    rw [← lintegral_const_mul M hmv]
    apply lintegral_mono
    intro vs
    let B (v : Vel d) (σ : S) := W ((v, vs), σ) * U ((v, vs), σ)
    let Q := ENNReal.ofReal (g vs ^ 2)
    have hm : Measurable (Function.uncurry B) :=
      (hW.mul hU).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hsep : (∫⁻ v : Vel d, ∫⁻ σ : S, W ((v, vs), σ) *
        (U ((v, vs), σ) * G ((v, vs), σ)) ∂sphereMeasure d) =
        (∫⁻ v : Vel d, ∫⁻ σ : S, B v σ ∂sphereMeasure d) * Q := by
      have hh (v : Vel d) :
          (∫⁻ σ : S, W ((v, vs), σ) * (U ((v, vs), σ) * G ((v, vs), σ)) ∂sphereMeasure d) =
            (∫⁻ σ : S, B v σ ∂sphereMeasure d) * Q := by
        change (∫⁻ σ : S, W ((v, vs), σ) * (U ((v, vs), σ) * Q) ∂sphereMeasure d) = _
        simp_rw [← mul_assoc]
        exact lintegral_mul_const _ (hm.of_uncurry_left (x := v))
      simp_rw [hh]
      exact lintegral_mul_const _ hm.lintegral_prod_right'
    change (∫⁻ v : Vel d, ∫⁻ σ : S, W ((v, vs), σ) *
        (U ((v, vs), σ) * G ((v, vs), σ)) ∂sphereMeasure d) ≤ _
    rw [hsep]
    dsimp only
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
    apply mul_le_mul_left
    refine (le_of_eq (lintegral_congr fun v => lintegral_congr fun σ => ?_)).trans (hbound vs κ hκ)
    unfold B W U
    exact (ENNReal.ofReal_mul (K.B_nonneg _ _)).symm
  have hfirst : (∫⁻ x : X, N (collisionPair x) ∂K.collisionMeasure) ≤ A * E := by
    rw [lintegral_collisionPair_swap_labels K hk h.measurable_ang hN]
    simpa only [N, collisionPair, Prod.swap, AffineMap.lineMap_apply_zero] using
      hpair 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hlast : (∫⁻ x : X, L (collisionPair x) ∂K.collisionMeasure) ≤ A * E := by
    rw [hswapL, lintegral_collisionPair_swap_labels K hk h.measurable_ang hL']
    simpa only [L', L, collisionPair, Prod.swap, AffineMap.lineMap_apply_one] using
      hpair 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  exact hmajor.trans ((mul_le_mul_right (add_le_add hfirst hlast) 2).trans_eq (by
    change 2 * (A * E + A * E) = 2 * (A + A) * E
    rw [← add_mul, mul_assoc]))

/-- The first collision energy for a finite-angular-mass kernel is controlled
by weighted (L^2). The original and regularized kinetic factors are both
instances, with no pointwise angular bound on the tail. -/
theorem exists_collisionDifferenceEnergy_le_of_finiteAngularMass [NeZero d] (hd : 2 ≤ d)
    {K : CollisionKernel d} {C : ℝ≥0} (h : HasAngularTailBound K 0 C)
    (hf : IsForwardSupported K) (hzero : K.ang 1 = 0) (hk : Measurable K.kin)
    {α β : ℝ} (hα : -(d : ℝ) < α)
    (hkin : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      collisionDifferenceEnergy K g ≤
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (α + β) * g v ^ 2)) := by
  simpa only [collisionGaussian_half, collisionDifferenceEnergyWith_stdMaxwellian] using
    exists_collisionDifferenceEnergyWith_gaussian_le_of_finiteAngularMass
      hd h hf hzero hk (ρ := 1 / 2) (by norm_num) hα hkin

end KineticTheory.Boltzmann

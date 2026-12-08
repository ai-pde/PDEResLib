import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.MaxwellianCoercivity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Comparison
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.ComparisonRemainders
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.GaussianCancellation

/-! # Quantitative comparison of the modified and raw cutoff pairings -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

/-- The comparison (4.5) at zero auxiliary weight. This is the case
needed by the diagonal estimate, uniformly in the cutoff and time. -/
theorem exists_enorm_modifiedCutoffWeakCollision_sub_raw_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ f g h : S,
      let J := K.angularTruncation ε
      let m := muKappa ρ κ t
      let E (w : S) := weightedVelocityEnergy (γ + 2 * s) w ^ (1 / 2 : ℝ)
      let N := eLpNorm f 2 (volume : Measure V)
      ‖modifiedCutoffWeakCollision J ρ κ t f g h -
        Cutoff.weakCollision J (fun v => m v * f v) g h‖ₑ ≤
        A * (collisionDifferenceEnergyWith K (fun v => m v * |f v|) g) ^
          (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * E h +
        B * N * E g * E h := by
  obtain ⟨R, hR, hk, hkin, hμ, ha⟩ := hK.exists_kinetic_representative_eq_ang
  have hkin' {r : ℝ} (hr : 0 < r) : K.kin r = R.kin r :=
    (hK.kinetic_power r hr).trans (hkin r hr.le).symm
  have hκ' : 0 ≤ κ / 2 := div_nonneg hκ (by norm_num)
  have hT' : 0 < ρ / 2 - κ / 2 * T := by linarith only [hT]
  obtain ⟨A₁, hA₁, hfirst⟩ := exists_enorm_gaussian_first_comparison_term_le
    hR hβ hk hkin hκ' hT₀ hT'
  obtain ⟨A₂, hA₂, hsecond⟩ := exists_lintegral_muKappa_increment_sq_mul_le
    hR hβ hκ' hT₀ hT'
  obtain ⟨A₃, hA₃, hthird⟩ := exists_lintegral_muKappa_increment_mul_testDifference_le
    hR hβ hκ hT₀ hT
  let a : ℝ := 1 / 2
  refine ⟨2 * A₃ ^ a, 2 * A₁ + A₂ ^ a * A₂ ^ a,
    by finiteness, by finiteness, ?_⟩
  intro t ht ε hε f g h J m E N
  let J' := R.angularTruncation ε
  let q := muKappa (ρ / 2) (κ / 2) t
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let D (x : Z) := q (u' x) - q x.1.2
  let X (x : Z) := D x * q x.1.2 * f x.1.2 * g (v' x) * h (v' x)
  let Y (x : Z) := D x ^ 2 * f x.1.2 * g x.1.1 * h (v' x)
  let Z₃ (x : Z) := D x * q x.1.2 * f x.1.2 * (g (v' x) - g x.1.1) * h (v' x)
  let Z₀ (x : Z) := f x.1.2 * g x.1.1 * ((m (u' x) - m x.1.2) * h (v' x))
  let C₀ := collisionDifferenceEnergyWith R (fun v => m v * |f v|) g
  have hmeas : Measurable J'.ang := R.measurable_angularTruncation_ang hR.measurable_angular ε
  have hq (v : V) : q v ^ 2 = m v := by
    dsimp only [q, m, muKappa]
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  have hdecomp (x : Z) : Z₀ x = 2 * X x + Y x - 2 * Z₃ x := by
    dsimp only [Z₀, X, Y, Z₃, D]
    rw [← hq, ← hq]
    ring
  have hγt : 0 < ρ / 2 - κ / 2 * t :=
    hT'.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ') _)
  have hq₀ (v : V) : 0 ≤ q v := (muKappa_pos _ _ _ _).le
  have hq₁ (v : V) : q v ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγt.le (by positivity)))
  have hqf (v : V) : ‖q v * f v‖ ≤ SchwartzMap.seminorm ℝ 0 0 f *
      Real.exp (-((ρ / 2 - κ / 2 * t) * ‖v‖ ^ 2)) := by
    rw [norm_mul, Real.norm_of_nonneg (hq₀ v), mul_comm]
    refine mul_le_mul (SchwartzMap.norm_le_seminorm ℝ f v) ?_ (hq₀ v) (apply_nonneg _ _)
    apply Real.exp_le_exp.mpr
    change -((ρ / 2 - κ / 2 * t) * (1 + ‖v‖ ^ 2)) ≤ _
    linarith only [hγt]
  have hmf : Measurable (fun v => q v * f v) := by unfold q muKappa; fun_prop
  have hIg := (integrable_cutoff_diagonal_of_gaussian_bound hR hk hε hγt hmf
    g.continuous.measurable (weightedVelocityEnergy_ne_top_ofSchwartz γ g) hqf).1
  have hIh := (integrable_cutoff_diagonal_of_gaussian_bound hR hk hε hγt hmf
    h.continuous.measurable (weightedVelocityEnergy_ne_top_ofSchwartz γ h) hqf).1
  have hiX : Integrable X J'.collisionMeasure := by
    have hmX : Measurable X := by unfold X D q muKappa u' v' postVelStar postVel; fun_prop
    refine (hIg.norm.add hIh.norm).mono' hmX.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hd : |D x| ≤ 2 := (abs_sub _ _).trans (by
      simp only [abs_of_nonneg (hq₀ _)]
      linarith only [hq₁ (u' x), hq₁ x.1.2])
    have hgH : 2 * (|g (v' x)| * |h (v' x)|) ≤ g (v' x) ^ 2 + h (v' x) ^ 2 := by
      nlinarith only [sq_nonneg (|g (v' x)| - |h (v' x)|), sq_abs (g (v' x)), sq_abs (h (v' x))]
    simp only [X, Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq₀ _),
      abs_of_nonneg (sq_nonneg (g (v' x))), abs_of_nonneg (sq_nonneg (h (v' x))), v']
    calc
      _ = (q x.1.2 * |f x.1.2|) * (|D x| * (|g (v' x)| * |h (v' x)|)) := by ring
      _ ≤ (q x.1.2 * |f x.1.2|) * (g (v' x) ^ 2 + h (v' x) ^ 2) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hd
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hgH)
          (mul_nonneg (hq₀ _) (abs_nonneg _))
      _ = _ := by ring
  have hAbs (x : ℝ) : ‖|x|‖ₑ = ‖x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
  have hYfull := hsecond t ht f.continuous g.continuous.measurable h.continuous.measurable
  have hZfull := hthird t ht f.continuous g.continuous.measurable h.continuous.measurable
  have hY : (∫⁻ x, ‖Y x‖ₑ ∂J'.collisionMeasure) ≤
      (A₂ * N * weightedVelocityEnergy (γ + 2 * s) g) ^ a *
        (A₂ * N * weightedVelocityEnergy (γ + 2 * s) h) ^ a := by
    refine (lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl).trans ?_
    simpa only [Y, D, q, v', u', N, a, enorm_mul, hAbs] using hYfull
  have hZ : (∫⁻ x, ‖Z₃ x‖ₑ ∂J'.collisionMeasure) ≤
      C₀ ^ a * (A₃ * N * weightedVelocityEnergy (γ + 2 * s) h) ^ a := by
    refine (lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl).trans ?_
    simpa only [Z₃, D, q, v', u', N, a, C₀, m, enorm_mul, hAbs] using hZfull
  have hN : N ≠ ⊤ := (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
  have hC₀ : C₀ ≠ ⊤ := by
    obtain ⟨B, hB, hbound⟩ := exists_modified_background_differenceEnergy_le hR hβ hκ hT
    obtain ⟨B', hB', hcore⟩ := hR.exists_schwartz_energy_le_weightedSobolev
    have hE : nonIsotropicEnergy R g ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore g)
    exact ne_top_of_le_ne_top (by finiteness) (hbound t ht.2 f g)
  have hG : weightedVelocityEnergy (γ + 2 * s) g ≠ ⊤ :=
    weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hH : weightedVelocityEnergy (γ + 2 * s) h ≠ ⊤ :=
    weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hYmeas : Measurable Y := by unfold Y D q muKappa u' v' postVelStar postVel; fun_prop
  have hZmeas : Measurable Z₃ := by unfold Z₃ D q muKappa u' v' postVelStar postVel; fun_prop
  have hiY : Integrable Y J'.collisionMeasure :=
    ⟨hYmeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (hY.trans_lt (by finiteness))⟩
  have hiZ : Integrable Z₃ J'.collisionMeasure :=
    ⟨hZmeas.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (hZ.trans_lt (by finiteness))⟩
  have hi₀ : Integrable Z₀ J'.collisionMeasure :=
    (((hiX.const_mul 2).add hiY).sub (hiZ.const_mul 2)).congr
      (ae_of_all _ fun x => (hdecomp x).symm)
  have hX := hfirst t ht ε hε 0 f.continuous g.continuous.measurable h.continuous.measurable hiX
  simp only [mul_zero, add_zero, sub_zero] at hX
  have hraw : modifiedCutoffWeakCollision J ρ κ t f g h -
      Cutoff.weakCollision J (fun v => m v * f v) g h = ∫ x, Z₀ x ∂J'.collisionMeasure := by
    rw [modifiedCutoffWeakCollision_sub_raw_eq hK hε (by linarith only [hγt]) f g h]
    have hp := (integrable_collisionMeasure_iff J' hk hmeas).1 hi₀
    rw [integral_collisionMeasure J' hk hmeas, ← integral_integral_integral_eq_integral_prod hp]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only [Z₀, v', u']
    rw [smul_eq_mul]
    have hB : J.B (v - u) σ = J'.B (v - u) σ := by
      unfold CollisionKernel.B
      change K.kin ‖v - u‖ * J.ang _ = R.kin ‖v - u‖ * J'.ang _
      have hangle : J.ang = J'.ang := by
        dsimp only [J, J', CollisionKernel.angularTruncation]
        rw [ha]
      rw [hangle, hkin' (norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm))]
    rw [hB]
    ring
  rw [hraw]
  simp_rw [hdecomp]
  have hsplit : (∫ x : Z, 2 * X x + Y x - 2 * Z₃ x ∂J'.collisionMeasure) =
      (∫ x : Z, 2 * X x + Y x ∂J'.collisionMeasure) -
        ∫ x : Z, 2 * Z₃ x ∂J'.collisionMeasure := by
    simpa only [Pi.add_apply] using integral_sub ((hiX.const_mul 2).add hiY) (hiZ.const_mul 2)
  rw [hsplit, integral_add (hiX.const_mul 2) hiY, integral_const_mul, integral_const_mul]
  have htwo : ‖(2 : ℝ)‖ₑ = 2 := by
    rw [Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine enorm_sub_le.trans ((add_le_add (enorm_add_le _ _) le_rfl).trans ?_)
  simp only [enorm_mul, htwo]
  refine (add_le_add (add_le_add (mul_le_mul_right hX _)
    ((enorm_integral_le_lintegral_enorm _).trans hY))
    (mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans hZ) _)).trans_eq ?_
  have hNN : N ^ a * N ^ a = N := by
    rw [← ENNReal.rpow_add_of_nonneg a a (by norm_num [a]) (by norm_num [a]),
      show a + a = 1 by norm_num [a], ENNReal.rpow_one]
  have hCC : C₀ = collisionDifferenceEnergyWith K (fun v => m v * |f v|) g := by
    unfold C₀ collisionDifferenceEnergyWith
    rw [hμ]
  simp only [E, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [a] : 0 ≤ a), hCC, a]
  rw [show (1 / 2 : ℝ) = a from rfl]
  calc
    _ = (2 * A₁ * N * E g * E h) +
        (A₂ ^ a * A₂ ^ a * (N ^ a * N ^ a) * E g * E h) +
        (2 * A₃ ^ a * (collisionDifferenceEnergyWith K (fun v => m v * |f v|) g) ^ a *
          N ^ a * E h) := by dsimp only [N, E, a]; ac_rfl
    _ = _ := by rw [hNN]; simp only [add_mul, E, a]; ac_rfl

/-- The comparison integral with a measurable representative of the kinetic factor. -/
theorem integral_modified_comparison_of_measurable_kinetic
    {K : CollisionKernel 3} {s γ ε ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (ht : 0 ≤ ρ - κ * t) (f g h : S) :
    let J := K.angularTruncation ε
    let m := muKappa ρ κ t
    let F (x : Z) := f x.1.2 * g x.1.1 *
      ((m (postVelStar x.1.1 x.1.2 x.2) - m x.1.2) * h (postVel x.1.1 x.1.2 x.2))
    Integrable F J.collisionMeasure ∧
      modifiedCutoffWeakCollision J ρ κ t f g h -
        Cutoff.weakCollision J (fun v => m v * f v) g h = ∫ x, F x ∂J.collisionMeasure := by
  intro J m F
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  have hb := K.measurable_angularTruncation_ang hK.measurable_angular ε
  have hi : Integrable (fun x : V × V => f x.2 * g x.1 * J.kin ‖x.1 - x.2‖)
      (volume.prod volume) := by
    change Integrable (fun x : V × V => f x.2 * g x.1 * K.kin ‖x.1 - x.2‖) _
    simpa only [hkin _ (norm_nonneg _)] using
      integrable_schwartz_mul_schwartz_relative_rpow f g (by simpa using hK.neg_three_lt_gamma)
  have hprod := (K.isGradCutoff_angularTruncation
    (hB.hasFiniteMomentumTransfer (by decide) hK.s_lt_one) hε).integrable_B_mul_mul hb
    (hk.comp measurable_norm).aemeasurable.aestronglyMeasurable
    f.continuous.measurable.aemeasurable.aestronglyMeasurable
    g.continuous.measurable.aemeasurable.aestronglyMeasurable hi
  let A := SchwartzMap.seminorm ℝ 0 0 h
  have hm (v : V) : ‖m v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (muKappa_pos _ _ _ _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (by positivity)))
  have hfun : Continuous (fun x : Z =>
      (m (postVelStar x.1.1 x.1.2 x.2) - m x.1.2) * h (postVel x.1.1 x.1.2 x.2)) := by
    unfold m muKappa postVel postVelStar
    fun_prop
  have hprod' := hprod.mul_bdd (c := (1 + 1) * A) hfun.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hm _) (hm _)))
        (SchwartzMap.norm_le_seminorm ℝ h _) (norm_nonneg _) (by norm_num))
  have hI : Integrable F J.collisionMeasure := (integrable_collisionMeasure_iff J hk hb).2
    (by simpa only [smul_eq_mul, F, mul_assoc] using hprod')
  refine ⟨hI, ?_⟩
  rw [modifiedCutoffWeakCollision_sub_raw_eq hK hε ht f g h,
    integral_collisionMeasure J hk hb, ← integral_integral_integral_eq_integral_prod
      ((integrable_collisionMeasure_iff J hk hb).1 hI)]
  simp only [smul_eq_mul, F, mul_assoc]
  rfl

private theorem weightedVelocityEnergy_weightedSchwartz (p β : ℝ) (g : S) :
    weightedVelocityEnergy p (weightedSchwartzCLM β g) =
      weightedVelocityEnergy (p + 2 * β) g := by
  unfold weightedVelocityEnergy
  simp_rw [weightedSchwartzCLM_apply, mul_pow, ← Real.rpow_two (bracket _ ^ β),
    ← Real.rpow_mul (bracket_pos _).le, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
    mul_comm β 2]

/-- Lemma 4.5 on Schwartz inputs, with the full range of auxiliary weights.
The constants are independent of the angular cutoff and time in the slab. -/
theorem exists_enorm_modifiedCutoffWeakCollision_sub_raw_weighted_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (β : ℝ) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ f g h : S,
      let J := K.angularTruncation ε
      let m := muKappa ρ κ t
      let E (p : ℝ) (w : S) := weightedVelocityEnergy p w ^ (1 / 2 : ℝ)
      let N := eLpNorm f 2 (volume : Measure V)
      ‖modifiedCutoffWeakCollision J ρ κ t f g h -
        Cutoff.weakCollision J (fun v => m v * f v) g h‖ₑ ≤
        A * (collisionDifferenceEnergyWith K (fun v => m v * |f v|) (weightedSchwartzCLM β g)) ^
          (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * E (γ + 2 * s - 2 * β) h +
        B * N * E (γ + 2 * s + 2 * β) g * E (γ + 2 * s - 2 * β) h := by
  obtain ⟨R, hR, hk, hkin, hμ, hang⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, B, hA, hB, hzero⟩ := exists_enorm_modifiedCutoffWeakCollision_sub_raw_le hR hβ
    hκ hT₀ hT
  obtain ⟨C, hC, hshift⟩ := exists_lintegral_muKappa_bracket_increment_mul_le hR hβ
    hκ hT₀ hT β
  refine ⟨A, B + C, hA, ENNReal.add_ne_top.mpr ⟨hB, hC⟩, ?_⟩
  intro t ht ε hε f g h J m E N
  let J' := R.angularTruncation ε
  let G := weightedSchwartzCLM β g
  let H := weightedSchwartzCLM (-β) h
  let I (g h : S) := modifiedCutoffWeakCollision J' ρ κ t f g h -
    Cutoff.weakCollision J' (fun v => m v * f v) g h
  have hkin' (r : ℝ) (hr : 0 < r) : J.kin r = J'.kin r :=
    (hK.kinetic_power r hr).trans (hkin r hr.le).symm
  have hang' : J.ang = J'.ang := by
    change angularTruncation (fun _ θ => K.ang θ) ε 0 =
      angularTruncation (fun _ θ => R.ang θ) ε 0
    rw [hang]
  have hcut := cutoffWeakCollision_congr_kin_of_pos hkin' hang'
  unfold modifiedCutoffWeakCollision
  rw [hcut _ _ _, hcut _ _ _]
  change ‖I g h‖ₑ ≤ _
  let v' (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let X (g h : S) (x : Z) := f x.1.2 * g x.1.1 * ((m (u' x) - m x.1.2) * h (v' x))
  let D (x : Z) := (m (u' x) - m x.1.2) * (bracket (v' x) ^ β - bracket x.1.1 ^ β) *
    f x.1.2 * g x.1.1 * H (v' x)
  have ht' : 0 ≤ ρ - κ * t := hT.le.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  have hi (g h : S) : Integrable (X g h) J'.collisionMeasure ∧
      I g h = ∫ x, X g h x ∂J'.collisionMeasure :=
    integral_modified_comparison_of_measurable_kinetic hR hk hkin hε ht' f g h
  have hH (v : V) : bracket v ^ β * H v = h v := by
    rw [weightedSchwartzCLM_apply, ← mul_assoc, ← Real.rpow_add (bracket_pos _),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hD (x : Z) : X g h x - X G H x = D x := by
    dsimp only [X, D, G]
    rw [weightedSchwartzCLM_apply, ← hH (v' x)]
    ring
  have he : I g h - I G H = ∫ x, D x ∂J'.collisionMeasure := by
    rw [(hi g h).2, (hi G H).2, ← integral_sub (hi g h).1 (hi G H).1]
    simp_rw [hD]
  have hE (β : ℝ) (g : S) :
      E (γ + 2 * s) (weightedSchwartzCLM β g) = E (γ + 2 * s + 2 * β) g := by
    unfold E
    rw [weightedVelocityEnergy_weightedSchwartz]
  have hhI := hzero t ht ε hε f G H
  change ‖I G H‖ₑ ≤
    A * (collisionDifferenceEnergyWith R (fun v => m v * |f v|) G) ^ (1 / 2 : ℝ) *
      N ^ (1 / 2 : ℝ) * E (γ + 2 * s) H +
      B * N * E (γ + 2 * s) G * E (γ + 2 * s) H at hhI
  have hE' : E (γ + 2 * s) H = E (γ + 2 * s - 2 * β) h := by
    rw [hE]
    congr 1
    ring
  rw [hE β g, hE', show collisionDifferenceEnergyWith R (fun v => m v * |f v|) G =
      collisionDifferenceEnergyWith K (fun v => m v * |f v|) G by
    unfold collisionDifferenceEnergyWith
    rw [hμ]] at hhI
  have hhD : ‖I g h - I G H‖ₑ
    ≤ C * N * E (γ + 2 * s + 2 * β) g * E (γ + 2 * s - 2 * β) h := by
    rw [he]
    refine (enorm_integral_le_lintegral_enorm _).trans
      ((lintegral_mono' (collisionMeasure_angularTruncation_le R ε) le_rfl).trans ?_)
    have hb := hshift t ht f.continuous g.continuous.measurable H.continuous.measurable
    change (∫⁻ x, ‖D x‖ₑ ∂ R.collisionMeasure) ≤
      C * N * E (γ + 2 * s + 2 * β) g * E (γ + 2 * s) H at hb
    rwa [hE'] at hb
  rw [show I g h = I G H + (I g h - I G H) by ring]
  exact (enorm_add_le _ _).trans ((add_le_add hhI hhD).trans_eq (by simp only [add_mul]; ac_rfl))

end KineticTheory.Boltzmann.AMUXY.ARMA

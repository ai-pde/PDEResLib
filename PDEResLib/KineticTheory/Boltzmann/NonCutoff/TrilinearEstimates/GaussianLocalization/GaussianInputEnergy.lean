import PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.MaxwellianBackground

/-!
# Gaussian localization of the regularized input energy

The first input-side difference in AMUXY JFA (2012), §3.1 and §3.2.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- Local notation for `((Vel d × Vel d) × sphere (0 : Vel d) 1)`. -/
local notation "Z" => ((Vel d × Vel d) × sphere (0 : Vel d) 1)

/-- A positive Maxwellian power absorbs the partner weight in Peetre's inequality. -/
theorem exists_bracket_sub_rpow_mul_maxwellian_rpow_le (d : ℕ) (γ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v vs : Vel d,
      bracket (v - vs) ^ γ * stdMaxwellian d vs ^ a ≤ C * bracket v ^ γ := by
  obtain ⟨N, hN⟩ := exists_nat_ge |γ|
  obtain ⟨D, hD, hpow⟩ := bracket_pow_mul_exp_le (E := Vel d) N
    (show 0 < a / 2 by positivity)
  let M : ℝ := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a
  have hM : 0 ≤ M := by unfold M; positivity
  have hG (vs : Vel d) :
      stdMaxwellian d vs ^ a = M * Real.exp (-((a / 2) * ‖vs‖ ^ 2)) := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have h2 : 0 ≤ (2 : ℝ) ^ (|γ| / 2) := by positivity
  refine ⟨2 ^ (|γ| / 2) * M * D, mul_nonneg (mul_nonneg h2 hM) hD, fun v vs ↦ ?_⟩
  have hpeetre := rpow_bracket_le_mul (v - vs) v γ
  rw [sub_sub_cancel_left, bracket_neg] at hpeetre
  have hpoly : bracket vs ^ |γ| ≤ bracket vs ^ N := by
    rw [← Real.rpow_natCast]
    exact bracket_rpow_mono hN
  calc
    _ ≤ (2 ^ (|γ| / 2) * bracket v ^ γ * bracket vs ^ |γ|) *
        (M * Real.exp (-((a / 2) * ‖vs‖ ^ 2))) := by
      rw [hG]
      exact mul_le_mul_of_nonneg_right hpeetre (mul_nonneg hM (Real.exp_nonneg _))
    _ = 2 ^ (|γ| / 2) * M * bracket v ^ γ *
        (bracket vs ^ |γ| * Real.exp (-((a / 2) * ‖vs‖ ^ 2))) := by ring
    _ ≤ 2 ^ (|γ| / 2) * M * bracket v ^ γ * D := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg h2 hM) (bracket_rpow_nonneg _ _))
      refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)).trans ((hpow vs).trans ?_)
      exact mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    _ = _ := by ring

/-- Polynomially weighted input squares are controlled after any positive
Gaussian localization. The exponents of the two weights are independent. -/
theorem exists_lintegral_weighted_maxwellian_rpow_mul_sq_le (d : ℕ) (b c : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : Vel d → ℝ,
      (∫⁻ v, ENNReal.ofReal (bracket v ^ b * (stdMaxwellian d v ^ ρ * f v) ^ 2)) ≤
        D * ∫⁻ v, ENNReal.ofReal (bracket v ^ c * f v ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d (b - c)
    (show 0 < 2 * ρ by positivity)
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, fun f ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  have hbnd : bracket v ^ (b - c) * stdMaxwellian d v ^ (2 * ρ) ≤ D := by
    simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hbound 0 v
  have he : (stdMaxwellian d v ^ ρ) ^ 2 = stdMaxwellian d v ^ (2 * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos _).le]
    norm_num
    rw [mul_comm]
  dsimp only
  rw [← ENNReal.ofReal_mul hD, mul_pow, he]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hbnd
    (mul_nonneg (bracket_rpow_nonneg v c) (sq_nonneg (f v)))
  refine le_trans (le_of_eq ?_) h
  rw [show (bracket v ^ (b - c) * stdMaxwellian d v ^ (2 * ρ)) *
      (bracket v ^ c * f v ^ 2) =
      (bracket v ^ (b - c) * bracket v ^ c) * (stdMaxwellian d v ^ (2 * ρ) * f v ^ 2) by ring,
    ← Real.rpow_add (bracket_pos _), sub_add_cancel]

/-- For a negative power, the outgoing Gaussian absorbs the loss in
comparing a relative velocity with either incoming velocity. -/
theorem exists_bracket_rpow_mul_maxwellian_rpow_le_of_norm_sub_le
    (d : ℕ) {p ρ : ℝ} (hp : p ≤ 0) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z : Vel d, ‖x - y‖ ≤ ‖z‖ →
      bracket z ^ p * stdMaxwellian d y ^ ρ ≤ C * bracket x ^ p := by
  obtain ⟨D, hD, hb⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d (-p) hρ
  let A : ℝ := 2 ^ (|-p| / 2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * D, mul_nonneg hA hD, fun x y z h ↦ ?_⟩
  have hweight : bracket (x - y) ≤ bracket z := by
    unfold bracket
    gcongr
  have hl := rpow_bracket_le_mul x (x - y) (-p)
  rw [sub_sub_cancel, show bracket y ^ |(-p)| = bracket y ^ (-p) by
    rw [abs_of_nonneg (neg_nonneg.mpr hp)]] at hl
  have hpeetre : bracket x ^ (-p) ≤ A * bracket z ^ (-p) * bracket y ^ (-p) := by
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (bracket_pos _).le hweight
        (neg_nonneg.mpr hp)) hA) (bracket_rpow_nonneg _ _))
  have hD' : bracket y ^ (-p) * stdMaxwellian d y ^ ρ ≤ D := by
    simpa only [zero_sub, bracket_neg, bracket_zero, Real.one_rpow, mul_one] using hb 0 y
  have hcancel (v : Vel d) : bracket v ^ (-p) * bracket v ^ p = 1 := by
    rw [← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero]
  have hm := Real.rpow_nonneg (stdMaxwellian_pos y).le ρ
  have hf := bracket_rpow_nonneg z p
  have hmul := mul_le_mul_of_nonneg_right hpeetre (mul_nonneg hf hm)
  have hle : bracket x ^ (-p) * (bracket z ^ p * stdMaxwellian d y ^ ρ) ≤ A * D := by
    refine hmul.trans ?_
    calc
      _ = A * (bracket z ^ (-p) * bracket z ^ p) *
          (bracket y ^ (-p) * stdMaxwellian d y ^ ρ) := by ring
      _ ≤ _ := by rw [hcancel, mul_one]; exact mul_le_mul_of_nonneg_left hD' hA
  calc
    _ = (bracket x ^ (-p) * (bracket z ^ p * stdMaxwellian d y ^ ρ)) * bracket x ^ p := by
      rw [mul_comm (bracket x ^ (-p)), mul_assoc, hcancel, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (bracket_rpow_nonneg _ _)

/-- An integral with a partner Maxwellian power against the regularized collision measure is
controlled by the indicated bracket-weighted comparison integral under the collision hypotheses.
-/
private theorem exists_lintegral_regularizedPower_mul_maxwellian_rpow_le
    (K : CollisionKernel d) (hb : Measurable K.ang) (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {F : Z → ℝ≥0∞}, Measurable F →
      (∫⁻ x : Z, ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ) * F x
        ∂(K.regularizedPower γ).collisionMeasure) ≤
      D * (∫⁻ x : Z, ENNReal.ofReal (bracket x.1.1 ^ γ) * F x
        ∂(K.regularizedPower 0).collisionMeasure) := by
  let T := K.regularizedPower 0
  let R := K.regularizedPower γ
  obtain ⟨A, hA, hpt⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d γ hρ
  refine ⟨ENNReal.ofReal A, ENNReal.ofReal_ne_top, fun {F} hF ↦ ?_⟩
  let w (x : Z) := ENNReal.ofReal (bracket x.1.1 ^ γ)
  let m (x : Z) := ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ)
  have hm₁ : Continuous (fun v : Vel d ↦ stdMaxwellian d v ^ ρ) :=
    continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')
  have hm : Measurable m := (hm₁.measurable.comp (by fun_prop)).ennreal_ofReal
  have hw : Measurable w := ((continuous_bracket_rpow γ).measurable.comp
    (show Measurable (fun x : Z ↦ x.1.1) by fun_prop)).ennreal_ofReal
  have hwF : Measurable (fun x : Z ↦ w x * F x) := hw.mul hF
  have hmF : Measurable (fun x : Z ↦ m x * F x) := hm.mul hF
  have hwt : Measurable (fun x : Z ↦ ENNReal.ofReal A * (w x * F x)) :=
    measurable_const.mul hwF
  have hkin (β : ℝ) : Measurable (K.regularizedPower β).kin := by
    change Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (β / 2))
    fun_prop
  let B (J : CollisionKernel d) (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  have hB (β : ℝ) : Measurable (B (K.regularizedPower β)) :=
    ((K.regularizedPower β).measurable_B_comp (hkin β) hb
      (by fun_prop) (by fun_prop)).ennreal_ofReal
  change (∫⁻ x : Z, m x * F x ∂(R.collisionMeasure)) ≤
    ENNReal.ofReal A * ∫⁻ x : Z, w x * F x ∂T.collisionMeasure
  rw [← lintegral_const_mul _ hwF]
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (hB γ) hmF,
    lintegral_withDensity_eq_lintegral_mul _ (hB 0) hwt]
  apply lintegral_mono
  intro x
  have hR : R.B (x.1.1 - x.1.2) x.2 =
      bracket (x.1.1 - x.1.2) ^ γ * T.B (x.1.1 - x.1.2) x.2 := by
    simp only [CollisionKernel.B, R, T, CollisionKernel.regularizedPower, Real.rpow_zero, one_mul,
      bracket_rpow_eq, zero_div]
  have hRB : B R x * m x =
      B T x * ENNReal.ofReal (bracket (x.1.1 - x.1.2) ^ γ * stdMaxwellian d x.1.2 ^ ρ) := by
    unfold B m
    rw [hR, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
      ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
    ac_rfl
  have hbase := ENNReal.ofReal_le_ofReal (hpt x.1.1 x.1.2)
  rw [ENNReal.ofReal_mul hA] at hbase
  change B R x * (m x * F x) ≤ B T x * (ENNReal.ofReal A * (w x * F x))
  rw [← mul_assoc, hRB, ← mul_assoc (ENNReal.ofReal A), ← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_right hbase _) _

/-- The term where the difference lands on the Gaussian-localized first
input is bounded by Corollary 2.18 after exchanging the particle labels. -/
theorem HasAngularTailBound.exists_lintegral_regularized_postVelStar_difference_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (hfwd : IsForwardSupported K)
    {a c : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi / 2) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Continuous f → Integrable f →
      Integrable (fun v ↦ f v ^ 2) → Integrable (𝓕 (fun v ↦ (f v : ℂ))) →
      Measurable g → Integrable (fun v ↦ (bracket v ^ (γ / 2) * g v) ^ 2) →
      (∫⁻ x : Z, ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ * g x.1.1 ^ 2 *
        (f (postVelStar x.1.1 x.1.2 x.2) - f x.1.2) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤
      D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) *
        nonIsotropicEnergy (K.regularizedPower 0) f := by
  let T := K.regularizedPower 0
  let R := K.regularizedPower γ
  have hT : HasAngularTailBound T s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hkT (r : ℝ) : T.kin r = 1 := by simp [T, CollisionKernel.regularizedPower]
  obtain ⟨B, hB, hcor⟩ := hT.exists_collisionDifferenceEnergyWith_sq_le_nonIsotropicEnergy
    hd hs₀ hs hfwd hkT ha haπ hc hlow
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_regularizedPower_mul_maxwellian_rpow_le
    K h.measurable_ang γ hρ
  refine ⟨A * B, by finiteness, fun {f g} hfc hfi hf₂ hfF hg hg₂ ↦ ?_⟩
  let u (v : Vel d) := bracket v ^ (γ / 2) * g v
  have hu : Measurable u := (continuous_bracket_rpow _).measurable.mul hg
  have hkTm : Measurable T.kin := by
    rw [show T.kin = fun _ ↦ 1 from funext hkT]
    exact measurable_const
  have hsq (v : Vel d) : u v ^ 2 = bracket v ^ γ * g v ^ 2 := by
    unfold u
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
    norm_num
  have hswap :
      (∫⁻ x : Z, ENNReal.ofReal (u x.1.1 ^ 2 *
        (f (postVelStar x.1.1 x.1.2 x.2) - f x.1.2) ^ 2) ∂T.collisionMeasure) =
      collisionDifferenceEnergyWith T (fun v ↦ u v ^ 2) f := by
    let F (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
      ENNReal.ofReal (u p.1.1 ^ 2 * (f p.2.2 - f p.1.2) ^ 2)
    have hF : Measurable F := by unfold F; fun_prop
    exact lintegral_collisionPair_swap_labels T hkTm h.measurable_ang hF
  let F (x : Z) := ENNReal.ofReal (g x.1.1 ^ 2 *
    (f (postVelStar x.1.1 x.1.2 x.2) - f x.1.2) ^ 2)
  have hF : Measurable F := by unfold F; fun_prop
  have hl (x : Z) : ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ * g x.1.1 ^ 2 *
        (f (postVelStar x.1.1 x.1.2 x.2) - f x.1.2) ^ 2) =
      ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ) * F x := by
    rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg (stdMaxwellian_pos _).le _)]
  have hr (x : Z) :
      ENNReal.ofReal (bracket x.1.1 ^ γ) * F x = ENNReal.ofReal (u x.1.1 ^ 2 *
        (f (postVelStar x.1.1 x.1.2 x.2) - f x.1.2) ^ 2) := by
    dsimp only [F]
    rw [hsq, mul_assoc, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
  have hestimate := hbound hF
  simp_rw [hr] at hestimate
  rw [hswap] at hestimate
  simp_rw [hl]
  have hw (v : Vel d) : bracket v ^ (2 * s) * u v ^ 2 = bracket v ^ (γ + 2 * s) * g v ^ 2 := by
    rw [hsq, ← mul_assoc, ← Real.rpow_add (bracket_pos _), add_comm]
  refine hestimate.trans ((mul_le_mul_right (hcor hu hg₂ hfc hfi hf₂ hfF) _).trans_eq ?_)
  simp_rw [hw, mul_assoc]
  rfl

/-- The regularized input term in which the difference falls on the
second input. Pre/post exchange puts the localized first input at the
incoming partner velocity and the polynomial weight at the outgoing velocity. -/
theorem exists_lintegral_regularized_postVel_difference_le
    (K : CollisionKernel d) (hb : Measurable K.ang) (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ *
        f (postVelStar x.1.1 x.1.2 x.2) ^ 2 *
        (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
        ∂(K.regularizedPower γ).collisionMeasure) ≤
      D * (∫⁻ x : Z, ENNReal.ofReal (bracket (postVel x.1.1 x.1.2 x.2) ^ γ *
        f x.1.2 ^ 2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
        ∂(K.regularizedPower 0).collisionMeasure) := by
  obtain ⟨D, hD, hbound⟩ := exists_lintegral_regularizedPower_mul_maxwellian_rpow_le K hb γ hρ
  refine ⟨D, hD, fun {f g} hf hg ↦ ?_⟩
  let T := K.regularizedPower 0
  let F (x : Z) := ENNReal.ofReal (f (postVelStar x.1.1 x.1.2 x.2) ^ 2 *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  have hF : Measurable F := by unfold F; fun_prop
  have hl (x : Z) : ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ *
      f (postVelStar x.1.1 x.1.2 x.2) ^ 2 *
      (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2) =
      ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ) * F x := by
    rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg (stdMaxwellian_pos _).le _)]
  let q (v : Vel d) := bracket v ^ γ
  have hq : Measurable q := (continuous_bracket_rpow γ).measurable
  let H (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
    ENNReal.ofReal (q p.1.1 * f p.2.2 ^ 2 * (g p.2.1 - g p.1.1) ^ 2)
  have hH : Measurable H := by unfold H; fun_prop
  have hkin : Measurable T.kin := by
    simpa only [T, CollisionKernel.regularizedPower, zero_div, Real.rpow_zero] using
      (measurable_const : Measurable (fun _ : ℝ ↦ (1 : ℝ)))
  have hswitch :
      (∫⁻ x : Z, H (collisionPair x) ∂T.collisionMeasure) =
        ∫⁻ x : Z, H (collisionPair x).swap ∂T.collisionMeasure := by
    rw [← lintegral_map hH continuous_collisionPair.measurable,
      map_collisionPair_eq T hkin hb, lintegral_map hH
        (continuous_swap.comp continuous_collisionPair).measurable]
    rfl
  simp_rw [hl]
  refine (hbound hF).trans_eq ?_
  congr 1
  calc
    _ = ∫⁻ x : Z, H (collisionPair x) ∂T.collisionMeasure := by
      apply lintegral_congr
      intro x
      dsimp only [F, H, collisionPair]
      rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), mul_assoc]
    _ = ∫⁻ x : Z, H (collisionPair x).swap ∂T.collisionMeasure := hswitch
    _ = _ := by
      apply lintegral_congr
      intro x
      dsimp only [H, collisionPair, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub (g (postVel x.1.1 x.1.2 x.2)), neg_sq]

/-- The weighted difference energy is bounded by the energy of the weighted function and the
increment of the weight. -/
private theorem lintegral_bracket_mul_difference_split (K : CollisionKernel d) (a : ℝ)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let w (v : Vel d) := bracket v ^ a
    let u (v : Vel d) := w v * g v
    let q (x : Z) := postVel x.1.1 x.1.2 x.2
    let E (x : Z) := ENNReal.ofReal (f x.1.2 ^ 2 * (u (q x) - u x.1.1) ^ 2)
    let F (x : Z) := ENNReal.ofReal ((w (q x) - w x.1.1) ^ 2 * (f x.1.2 ^ 2 * g x.1.1 ^ 2))
    (∫⁻ x : Z, ENNReal.ofReal (bracket (q x) ^ (2 * a) * f x.1.2 ^ 2 *
        (g (q x) - g x.1.1) ^ 2) ∂K.collisionMeasure) ≤
      2 * ((∫⁻ x : Z, E x ∂K.collisionMeasure) + ∫⁻ x : Z, F x ∂K.collisionMeasure) := by
  intro w u q E F
  have hw : Measurable w := (continuous_bracket_rpow a).measurable
  have hu : Measurable u := hw.mul hg
  have hq : Measurable q := by unfold q; fun_prop
  have hE : Measurable E := by unfold E; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hpt (x : Z) :
      ENNReal.ofReal (bracket (q x) ^ (2 * a) *
          f x.1.2 ^ 2 * (g (q x) - g x.1.1) ^ 2) ≤ 2 * (E x + F x) := by
    have hw₂ : w (q x) ^ 2 = bracket (q x) ^ (2 * a) := by
      unfold w
      rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le]
      norm_num
      rw [mul_comm]
    have heq : w (q x) * (g (q x) - g x.1.1) =
        u (q x) - u x.1.1 - (w (q x) - w x.1.1) * g x.1.1 := by
      unfold u
      ring
    have he₀ : 0 ≤ f x.1.2 ^ 2 * (u (q x) - u x.1.1) ^ 2 := by positivity
    have hf₀ : 0 ≤ (w (q x) - w x.1.1) ^ 2 * (f x.1.2 ^ 2 * g x.1.1 ^ 2) := by positivity
    dsimp only [E, F]
    rw [← ENNReal.ofReal_add he₀ hf₀]
    have hcast (y : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal y = ENNReal.ofReal (2 * y) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    rw [hcast, ← hw₂]
    apply ENNReal.ofReal_le_ofReal
    rw [show w (q x) ^ 2 * f x.1.2 ^ 2 * (g (q x) - g x.1.1) ^ 2 =
      f x.1.2 ^ 2 * (w (q x) * (g (q x) - g x.1.1)) ^ 2 by ring, heq]
    have hsq : (u (q x) - u x.1.1 - (w (q x) - w x.1.1) * g x.1.1) ^ 2 ≤
        2 * ((u (q x) - u x.1.1) ^ 2 + ((w (q x) - w x.1.1) * g x.1.1) ^ 2) := by
      nlinarith [sq_nonneg (u (q x) - u x.1.1 + (w (q x) - w x.1.1) * g x.1.1)]
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq ?_
    ring
  refine (lintegral_mono hpt).trans_eq ?_
  have hEF : Measurable (fun x : Z ↦ E x + F x) := hE.add hF
  rw [lintegral_const_mul _ hEF, lintegral_add_left hE]

/-- The weighted second-input difference splits into a collision energy
of the weighted input and a lower-order polynomial commutator. -/
theorem HasAngularTailBound.exists_lintegral_postVel_bracket_mul_difference_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs : s < 1) (hfwd : IsForwardSupported K)
    (hk : ∀ r, K.kin r = 1) (a : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (bracket (postVel x.1.1 x.1.2 x.2) ^ (2 * a) *
        f x.1.2 ^ 2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
        ∂K.collisionMeasure) ≤
      2 * (collisionDifferenceEnergyWith K (fun v ↦ f v ^ 2) (fun v ↦ bracket v ^ a * g v) +
        D * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (2 * a) * g v ^ 2)) *
          (∫⁻ vs : Vel d, ENNReal.ofReal (bracket vs ^ (2 * |a - 1| + 2) * f vs ^ 2))) := by
  obtain ⟨D, hD, hmoment⟩ := h.exists_lintegral_sphere_bracket_rpow_sub_sq_le hfwd hd hs a
  refine ⟨D, hD, fun {f g} hf hg ↦ ?_⟩
  let S := sphere (0 : Vel d) 1
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure d)
  let w (v : Vel d) := bracket v ^ a
  let u (v : Vel d) := w v * g v
  let q (x : Z) := postVel x.1.1 x.1.2 x.2
  let E (x : Z) := ENNReal.ofReal (f x.1.2 ^ 2 * (u (q x) - u x.1.1) ^ 2)
  let F (x : Z) := ENNReal.ofReal ((w (q x) - w x.1.1) ^ 2 * (f x.1.2 ^ 2 * g x.1.1 ^ 2))
  have hw : Measurable w := (continuous_bracket_rpow a).measurable
  have hq : Measurable q := by unfold q; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hsplit := lintegral_bracket_mul_difference_split K a hf hg
  have hEeq : (∫⁻ x : Z, E x ∂K.collisionMeasure) =
      collisionDifferenceEnergyWith K (fun v ↦ f v ^ 2) u := rfl
  have hkin : Measurable K.kin := by
    rw [show K.kin = fun _ ↦ 1 from funext hk]
    exact measurable_const
  let B (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let Q (x : Z) := ENNReal.ofReal ((w (q x) - w x.1.1) ^ 2)
  let V (v : Vel d) := ENNReal.ofReal (bracket v ^ (2 * a) * g v ^ 2)
  let W (vs : Vel d) := ENNReal.ofReal (bracket vs ^ (2 * |a - 1| + 2) * f vs ^ 2)
  let X (v : Vel d) := ENNReal.ofReal (g v ^ 2)
  let Y (vs : Vel d) := ENNReal.ofReal (f vs ^ 2)
  have hB : Measurable B :=
    (K.measurable_B_comp hkin h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hQ : Measurable Q := (((hw.comp hq).sub (hw.comp (by fun_prop))).pow_const 2).ennreal_ofReal
  have hBQ : Measurable (fun x : Z ↦ B x * Q x) := hB.mul hQ
  have hV : Measurable V := ((continuous_bracket_rpow _).measurable.mul
    (hg.pow_const 2)).ennreal_ofReal
  have hW : Measurable W := ((continuous_bracket_rpow _).measurable.mul
    (hf.pow_const 2)).ennreal_ofReal
  have hFbound : (∫⁻ x : Z, F x ∂K.collisionMeasure) ≤
      D * (∫⁻ v, V v) * ∫⁻ vs, W vs := by
    unfold CollisionKernel.collisionMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hB hF, lintegral_prod _ (hB.mul hF).aemeasurable,
      lintegral_prod _ (hB.mul hF).lintegral_prod_right'.aemeasurable]
    have hpt (v vs : Vel d) :
        (∫⁻ σ : S, B ((v, vs), σ) * F ((v, vs), σ) ∂sphereMeasure d) ≤
          D * (V v * W vs) := by
      have he (σ : S) : B ((v, vs), σ) * F ((v, vs), σ) =
          (X v * Y vs) * (B ((v, vs), σ) * Q ((v, vs), σ)) := by
        dsimp only [F, Q, X, Y]
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
        have hmul (p q r t : ℝ≥0∞) : p * (q * (r * t)) = (t * r) * (p * q) := by
          ac_rfl
        exact hmul _ _ _ _
      simp_rw [he]
      have hM : Measurable (fun σ : S ↦ B ((v, vs), σ) * Q ((v, vs), σ)) :=
        hBQ.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hM]
      have hrel (σ : S) : B ((v, vs), σ) * Q ((v, vs), σ) =
          ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
            (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) := by
        dsimp only [B, Q, w, q, CollisionKernel.B]
        simp only [hk, one_mul]
        exact (ENNReal.ofReal_mul (K.ang_nonneg _)).symm
      simp_rw [hrel]
      refine (mul_le_mul_right (hmoment v vs) _).trans_eq ?_
      dsimp only [V, W]
      rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
      dsimp only [X, Y]
      ac_rfl
    refine (lintegral_mono fun v ↦ lintegral_mono (hpt v)).trans_eq ?_
    simp_rw [← mul_assoc D, lintegral_const_mul _ hW]
    have hm (v : Vel d) : D * V v * (∫⁻ vs, W vs) =
        (D * ∫⁻ vs, W vs) * V v := by ac_rfl
    simp_rw [hm]
    rw [lintegral_const_mul _ hV, mul_assoc,
      mul_comm (∫⁻ vs, W vs) (∫⁻ v, V v), ← mul_assoc]
  refine hsplit.trans ?_
  rw [hEeq]
  exact mul_le_mul_right (add_le_add_right hFbound _) _

/-- A Gaussian in the post-collisional velocity absorbs a power of the relative velocity. -/
private theorem exists_postMaxwellian_bracket_envelope (β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v vs : Vel d) (σ : sphere (0 : Vel d) 1),
      bracket (v - vs) ^ β * stdMaxwellian d (postVelStar v vs σ) ^ ρ ≤
        M * (if 0 ≤ β then bracket v ^ β * bracket vs ^ β
          else min (bracket v ^ β) (bracket vs ^ β)) := by
  obtain ⟨L, hL, hRgauss⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d 0 hρ
  have hRg (w : Vel d) : stdMaxwellian d w ^ ρ ≤ L := by simpa using hRgauss 0 w
  by_cases hβ : 0 ≤ β
  · refine ⟨2 ^ (|β| / 2) * L, by positivity, fun v vs σ ↦ ?_⟩
    have he := rpow_bracket_le_mul (v - vs) v β
    rw [sub_sub_cancel_left, bracket_neg, abs_of_nonneg hβ] at he
    rw [ite_eq_left hβ, abs_of_nonneg hβ]
    exact (mul_le_mul he (hRg _) (Real.rpow_nonneg (stdMaxwellian_pos _).le _)
      (mul_nonneg (mul_nonneg (by positivity) (bracket_rpow_nonneg _ _))
        (bracket_rpow_nonneg _ _))).trans_eq (by ring)
  · obtain ⟨M, hM, hneg⟩ := exists_bracket_rpow_mul_maxwellian_rpow_le_of_norm_sub_le
      d (le_of_not_ge hβ) hρ
    refine ⟨M, hM, fun v vs σ ↦ ?_⟩
    rw [ite_eq_right hβ, mul_min_of_nonneg _ _ hM]
    have hσ := norm_eq_of_mem_sphere σ
    have hv : ‖v - postVelStar v vs σ‖ ≤ ‖v - vs‖ := by
      rw [sub_postVelStar]
      exact norm_postVel_zero_le hσ
    have hvs : ‖vs - postVelStar v vs σ‖ ≤ ‖v - vs‖ := by
      rw [norm_sub_rev, postVelStar_sub_self, norm_neg, postVel_sub_self_eq_neg, norm_neg]
      exact norm_postVelStar_zero_le _ hσ
    exact le_min (hneg _ _ _ hv) (hneg _ _ _ hvs)

/-- Angular estimate for the Gaussian difference in the third regularized
input term. At negative total weight, the outgoing Gaussian yields either
of the two one-sided velocity weights. -/
theorem HasAngularTailBound.exists_lintegral_postMaxwellian_rpow_diff_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (γ : ℝ) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) :
    let β := γ + 2 * s
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v vs : Vel d,
      (∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
        (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * bracket (v - vs) ^ γ *
          stdMaxwellian d (postVelStar v vs σ) ^ ρ *
          (stdMaxwellian d vs ^ a - stdMaxwellian d (postVelStar v vs σ) ^ a) ^ 2)
          ∂sphereMeasure d) ≤
        D * ENNReal.ofReal (if 0 ≤ β then bracket v ^ β * bracket vs ^ β
          else min (bracket v ^ β) (bracket vs ^ β)) := by
  let β := γ + 2 * s
  obtain ⟨A, hA, haDiff⟩ := exists_stdMaxwellian_rpow_sub_sq_le_min (d := d) ha
  obtain ⟨B, hB, hAgauss⟩ := exists_bracket_sub_rpow_mul_maxwellian_rpow_le d 0 ha
  have hAg (w : Vel d) : stdMaxwellian d w ^ a ≤ B := by simpa using hAgauss 0 w
  have hbound := exists_postMaxwellian_bracket_envelope (d := d) β hρ
  obtain ⟨M, hM, hMbound⟩ := hbound
  let J := angularMomentConst d s
  have hJ : 0 ≤ J := angularMomentConst_nonneg hs
  dsimp only
  refine ⟨(C : ℝ≥0∞) * ENNReal.ofReal (A * (2 * B) * M * J), by finiteness, fun v vs ↦ ?_⟩
  let z := v - vs
  let S := sphere (0 : Vel d) 1
  let b (σ : S) := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
  let m (σ : S) := min (‖postVelStar z 0 σ‖ ^ 2) 1
  let W := if 0 ≤ β then bracket v ^ β * bracket vs ^ β
    else min (bracket v ^ β) (bracket vs ^ β)
  let D := A * (2 * B) * M * W * bracket z ^ (-(2 * s))
  have hW : 0 ≤ W := by
    unfold W
    split_ifs
    · exact mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
    · exact le_min (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg hA (mul_nonneg (by norm_num) hB)) hM) hW) (bracket_rpow_nonneg _ _)
  have hm : Measurable (fun σ : S ↦ ENNReal.ofReal (b σ * m σ)) :=
    ((h.measurable_ang.comp (by fun_prop)).mul (by unfold m; fun_prop)).ennreal_ofReal
  have hpt (σ : S) :
      ENNReal.ofReal (b σ * bracket z ^ γ * stdMaxwellian d (postVelStar v vs σ) ^ ρ *
        (stdMaxwellian d vs ^ a - stdMaxwellian d (postVelStar v vs σ) ^ a) ^ 2) ≤
      ENNReal.ofReal D * ENNReal.ofReal (b σ * m σ) := by
    let w := postVelStar v vs σ
    have hdiff := haDiff w vs
    have hdif : ‖vs - w‖ = ‖postVelStar z 0 σ‖ := by
      unfold w
      rw [norm_sub_rev, postVelStar_sub_self, norm_neg, postVel_sub_self_eq_neg, norm_neg]
    rw [hdif] at hdiff
    change _ ≤ A * m σ * _ at hdiff
    have hsq : (stdMaxwellian d vs ^ a - stdMaxwellian d w ^ a) ^ 2 ≤
        A * m σ * (2 * B) :=
      hdiff.trans (mul_le_mul_of_nonneg_left (by linarith [hAg vs, hAg w])
        (mul_nonneg hA (le_min (sq_nonneg _) zero_le_one)))
    have hfactor : bracket z ^ γ * stdMaxwellian d w ^ ρ ≤
        (M * W) * bracket z ^ (-(2 * s)) := by
      have hv := mul_le_mul_of_nonneg_right (hMbound v vs σ) (bracket_rpow_nonneg z (-(2 * s)))
      rw [mul_right_comm, ← Real.rpow_add (bracket_pos z)] at hv
      simpa only [β, add_neg_cancel_right] using hv
    rw [← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (b σ * bracket z ^ γ), mul_assoc (b σ)]
    rw [← mul_assoc (bracket z ^ γ)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hfactor hsq (sq_nonneg _)
        (mul_nonneg (mul_nonneg hM hW) (bracket_rpow_nonneg _ _))) (K.ang_nonneg _)).trans_eq ?_
    unfold D
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ hm]
  have hbnd := h.lintegral_sphere_min_postVelStar_le hd hs z one_pos
  simp only [one_pow, Real.one_rpow, mul_one] at hbnd
  refine (mul_le_mul_right hbnd _).trans ?_
  have hh : bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s) ≤ 1 := by
    have h := Real.rpow_le_rpow (norm_nonneg z) (norm_le_bracket z) (by positivity : 0 ≤ 2 * s)
    refine (mul_le_mul_of_nonneg_left h (bracket_rpow_nonneg _ _)).trans_eq ?_
    rw [← Real.rpow_add (bracket_pos z), neg_add_cancel, Real.rpow_zero]
  rw [mul_left_comm, ← ENNReal.ofReal_mul hD]
  simp only [mul_assoc]
  have hC₀ : 0 ≤ A * (2 * (B * (M * J))) := by positivity
  rw [← ENNReal.ofReal_mul hC₀]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = A * (2 * B) * M * J * W * (bracket z ^ (-(2 * s)) * ‖z‖ ^ (2 * s)) := by
      unfold D J
      ring
    _ ≤ _ := by
      have hcoef : 0 ≤ A * (2 * B) * M * J * W :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA
          (mul_nonneg (by norm_num) hB)) hM) hJ) hW
      refine (mul_le_of_le_one_right hcoef hh).trans_eq ?_
      change A * (2 * B) * M * J * W = A * (2 * (B * (M * J))) * W
      ring

/-- A bound for the angular integral gives a bound for the product of the two inputs. -/
private theorem lintegral_angular_inputProduct_le {β : ℝ} {D : ℝ≥0∞}
    {B : Vel d → Vel d → sphere (0 : Vel d) 1 → ℝ≥0∞}
    (hB : ∀ v u, Measurable (B v u))
    (weightAll : Prop) [Decidable weightAll]
    (hangular : ∀ v u : Vel d, (∫⁻ σ, B v u σ ∂sphereMeasure d) ≤ D * ENNReal.ofReal
        (if weightAll then bracket v ^ β * bracket u ^ β
          else min (bracket v ^ β) (bracket u ^ β)))
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let L (b : ℝ) (f : Vel d → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    (∫⁻ v, ∫⁻ u, ∫⁻ σ, (ENNReal.ofReal (g v ^ 2) * ENNReal.ofReal (f u ^ 2)) * B v u σ
      ∂sphereMeasure d) ≤
        D * (if weightAll then L β f * L β g else min (L 0 f * L β g) (L β f * L 0 g)) := by
  intro L
  let S := sphere (0 : Vel d) 1
  let U (b : ℝ) (v : Vel d) := ENNReal.ofReal (bracket v ^ b * g v ^ 2)
  let V (b : ℝ) (vs : Vel d) := ENNReal.ofReal (bracket vs ^ b * f vs ^ 2)
  have hU (b : ℝ) : Measurable (U b) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  have hV (b : ℝ) : Measurable (V b) :=
    ((continuous_bracket_rpow _).measurable.mul (hf.pow_const 2)).ennreal_ofReal
  suffices (∫⁻ v, ∫⁻ u, ∫⁻ σ : S, (U 0 v * V 0 u) * B v u σ ∂sphereMeasure d) ≤
      D * (if weightAll then L β f * L β g else min (L 0 f * L β g) (L β f * L 0 g)) by
    simpa only [U, V, Real.rpow_zero, one_mul] using this
  suffices hmain : ∀ b c : ℝ,
      (∀ v vs : Vel d, (∫⁻ σ : S, (U 0 v * V 0 vs) * B v vs σ ∂sphereMeasure d) ≤
        D * (U b v * V c vs)) →
      (∫⁻ v, ∫⁻ vs, ∫⁻ σ : S, (U 0 v * V 0 vs) * B v vs σ ∂sphereMeasure d) ≤
        D * ((∫⁻ vs, V c vs) * ∫⁻ v, U b v) by
    by_cases hβ : weightAll
    · rw [ite_eq_left hβ]
      apply hmain β β
      intro v vs
      rw [lintegral_const_mul _ (hB v vs)]
      have hAng := hangular v vs
      change (∫⁻ σ : S, B v vs σ ∂sphereMeasure d) ≤ D * ENNReal.ofReal
        (if weightAll then bracket v ^ β * bracket vs ^ β else _) at hAng
      rw [ite_eq_left hβ] at hAng
      refine (mul_le_mul_right hAng _).trans_eq ?_
      dsimp only [U, V]
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul,
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
      ac_rfl
    · rw [ite_eq_right hβ, mul_min]
      apply le_min
      · apply hmain β 0
        intro v vs
        rw [lintegral_const_mul _ (hB v vs)]
        have hAng := hangular v vs
        change (∫⁻ σ : S, B v vs σ ∂sphereMeasure d) ≤ D * ENNReal.ofReal
          (if weightAll then _ else min (bracket v ^ β) (bracket vs ^ β)) at hAng
        rw [ite_eq_right hβ] at hAng
        refine (mul_le_mul_right (hAng.trans
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) D)) _).trans_eq ?_
        dsimp only [U, V]
        simp only [Real.rpow_zero, one_mul]
        rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
        ac_rfl
      · apply hmain 0 β
        intro v vs
        rw [lintegral_const_mul _ (hB v vs)]
        have hAng := hangular v vs
        change (∫⁻ σ : S, B v vs σ ∂sphereMeasure d) ≤ D * ENNReal.ofReal
          (if weightAll then _ else min (bracket v ^ β) (bracket vs ^ β)) at hAng
        rw [ite_eq_right hβ] at hAng
        refine (mul_le_mul_right (hAng.trans
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) D)) _).trans_eq ?_
        dsimp only [U, V]
        simp only [Real.rpow_zero, one_mul]
        rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _)]
        ac_rfl
  intro b c hpt
  refine (lintegral_mono fun v ↦ lintegral_mono (hpt v)).trans_eq ?_
  have hl (v : Vel d) : (∫⁻ vs, D * (U b v * V c vs)) =
      (D * (∫⁻ vs, V c vs)) * U b v := by
    simp_rw [← mul_assoc D]
    rw [lintegral_const_mul _ (hV c), mul_assoc,
      mul_comm (U b v) (∫⁻ vs, V c vs), ← mul_assoc]
  simp_rw [hl]
  rw [lintegral_const_mul _ (hU b), mul_assoc]

/-- Lifts an angular Gaussian difference estimate to the incoming velocity integrals. -/
theorem HasAngularTailBound.exists_lintegral_regularized_maxwellian_rpow_difference_le_of_angular
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (γ : ℝ) {ρ a : ℝ}
    (weightAll : Prop) [Decidable weightAll]
    (hangular : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v u : Vel d,
      (∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
        (K.ang (⟪v - u, (σ : Vel d)⟫ / ‖v - u‖) * bracket (v - u) ^ γ *
          stdMaxwellian d (postVelStar v u σ) ^ ρ *
          (stdMaxwellian d u ^ a - stdMaxwellian d (postVelStar v u σ) ^ a) ^ 2)
          ∂sphereMeasure d) ≤ D * ENNReal.ofReal
        (if weightAll then bracket v ^ (γ + 2 * s) * bracket u ^ (γ + 2 * s)
          else min (bracket v ^ (γ + 2 * s)) (bracket u ^ (γ + 2 * s)))) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : Vel d → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ *
        ((stdMaxwellian d x.1.2 ^ a - stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) ^ a) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (if weightAll then L β f * L β g else min (L 0 f * L β g) (L β f * L 0 g)) := by
  let β := γ + 2 * s
  let R := K.regularizedPower γ
  let S := sphere (0 : Vel d) 1
  obtain ⟨D, hD, hangular⟩ := hangular
  refine ⟨D, hD, fun {f g} hf hg ↦ ?_⟩
  let m (v : Vel d) := stdMaxwellian d v ^ ρ
  let q (v : Vel d) := stdMaxwellian d v ^ a
  have hm : Continuous m :=
    continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')
  have hq : Continuous q :=
    continuous_maxwellian.rpow_const (fun v ↦ Or.inl (stdMaxwellian_pos v).ne')
  let P (p : (Vel d × Vel d) × (Vel d × Vel d)) :=
    ENNReal.ofReal (m p.1.2 * ((q p.1.2 - q p.2.2) * f p.2.2 * g p.2.1) ^ 2)
  have hP : Measurable P := by unfold P; fun_prop
  have hr : Measurable R.kin := by
    change Measurable (fun t : ℝ ↦ (1 + t ^ 2) ^ (γ / 2))
    fun_prop
  have hsw :
      (∫⁻ x : Z, P (collisionPair x) ∂(R.collisionMeasure)) =
        ∫⁻ x : Z, P (collisionPair x).swap ∂(R.collisionMeasure) := by
    rw [← lintegral_map hP continuous_collisionPair.measurable,
      map_collisionPair_eq R hr h.measurable_ang, lintegral_map hP
        (continuous_swap.comp continuous_collisionPair).measurable]
    rfl
  change (∫⁻ x : Z, P (collisionPair x) ∂(R.collisionMeasure)) ≤ _
  rw [hsw]
  let G (x : Z) := ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2)
  let T (x : Z) := P (collisionPair x).swap
  have hG : Measurable G :=
    (R.measurable_B_comp hr h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hT : Measurable T := hP.comp (continuous_swap.comp continuous_collisionPair).measurable
  have hGT : Measurable (fun x : Z ↦ G x * T x) := hG.mul hT
  change (∫⁻ x : Z, T x ∂(R.collisionMeasure)) ≤ _
  unfold CollisionKernel.collisionMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hT]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hGT.aemeasurable,
    lintegral_prod _ hGT.lintegral_prod_right'.aemeasurable]
  let U (b : ℝ) (v : Vel d) := ENNReal.ofReal (bracket v ^ b * g v ^ 2)
  let V (b : ℝ) (vs : Vel d) := ENNReal.ofReal (bracket vs ^ b * f vs ^ 2)
  let B (v vs : Vel d) (σ : S) := ENNReal.ofReal
    (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * bracket (v - vs) ^ γ *
      m (postVelStar v vs σ) * (q vs - q (postVelStar v vs σ)) ^ 2)
  have hB (v vs : Vel d) : Measurable (B v vs) := by
    have hb : Measurable (fun σ : S ↦ K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) :=
      h.measurable_ang.comp (by fun_prop)
    unfold B
    fun_prop
  have heq (v vs : Vel d) (σ : S) : G ((v, vs), σ) * T ((v, vs), σ) =
      (U 0 v * V 0 vs) * B v vs σ := by
    have hB' : R.B (v - vs) σ =
        bracket (v - vs) ^ γ * K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) := by
      simp only [R, CollisionKernel.B, CollisionKernel.regularizedPower, bracket_rpow_eq]
    dsimp only [G, T, U, V, P, B, collisionPair, Prod.fst_swap, Prod.snd_swap]
    rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul,
      ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (R.B_nonneg _ _), hB']
    congr 1
    ring
  simp_rw [heq]
  simpa only [U, V, Real.rpow_zero, one_mul] using
    lintegral_angular_inputProduct_le hB weightAll hangular hf hg

/-- The Gaussian commutator term in the regularized input square.
At nonnegative total weight the product of weighted norms can be
absorbed by the non-isotropic-energy terms. -/
theorem HasAngularTailBound.exists_lintegral_regularized_maxwellian_rpow_difference_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (γ : ℝ) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 0 < a) :
    let β := γ + 2 * s
    let L (b : ℝ) (f : Vel d → ℝ) := ∫⁻ v, ENNReal.ofReal (bracket v ^ b * f v ^ 2)
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {f g : Vel d → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (stdMaxwellian d x.1.2 ^ ρ *
        ((stdMaxwellian d x.1.2 ^ a - stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) ^ a) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
          ∂(K.regularizedPower γ).collisionMeasure) ≤
        D * (if 0 ≤ β then L β f * L β g else min (L 0 f * L β g) (L β f * L 0 g)) :=
  h.exists_lintegral_regularized_maxwellian_rpow_difference_le_of_angular γ (0 ≤ γ + 2 * s)
    (h.exists_lintegral_postMaxwellian_rpow_diff_sq_le hd hs₀ hs γ hρ ha)

end KineticTheory.Boltzmann.NonCutoff

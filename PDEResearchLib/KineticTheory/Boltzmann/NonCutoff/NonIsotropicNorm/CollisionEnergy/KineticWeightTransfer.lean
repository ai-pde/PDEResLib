import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.CollisionDifferenceEnergy
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.MultiplicationCommutator
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

set_option synthInstance.maxSize 512

/-!
# Velocity weights in the first collision energy

The error from moving a polynomial velocity weight through the collision
difference in AMUXY JFA (2012), Proposition 2.4.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

open NonCutoff

variable {d : ℕ}

/-- Forward collision kinematics compares the two brackets up to a
polynomial factor of the partner velocity. -/
private theorem postVel_bracket_comparable {v vs σ : Vel d} (hσ : ‖σ‖ = 1)
    (hf : 0 ≤ ⟪v - vs, σ⟫) :
    bracket (postVel v vs σ) ≤ (6 * bracket vs) * bracket v ∧
      bracket v ≤ (6 * bracket vs) * bracket (postVel v vs σ) := by
  let w := postVel v vs σ
  have hu := norm_postVel_zero_le (u := v - vs) hσ
  have hl := half_norm_le_norm_postVel_zero hσ hf
  rw [← postVel_sub] at hu hl
  have hw := norm_le_norm_sub_add w vs
  have hv := norm_le_norm_sub_add v vs
  have hδ := norm_sub_le v vs
  have hδ' := norm_sub_le w vs
  have hp (x y : Vel d) (h : ‖x‖ ≤ 2 * ‖y‖ + 3 * ‖vs‖) :
      bracket x ≤ (6 * bracket vs) * bracket y := by
    have hmy : bracket y ≤ bracket vs * bracket y :=
      le_mul_of_one_le_left (bracket_pos y).le (one_le_bracket vs)
    have hmvs : bracket vs ≤ bracket vs * bracket y :=
      le_mul_of_one_le_right (bracket_pos vs).le (one_le_bracket y)
    have hm1 : 1 ≤ bracket vs * bracket y := (one_le_bracket vs).trans hmvs
    linarith [bracket_le_one_add x, norm_le_bracket y, norm_le_bracket vs]
  exact ⟨hp w v (by linarith [norm_nonneg v]), hp v w (by linarith)⟩

/-- Assume `0 < x`, `0 < y`, `1 ≤ R`, `x ≤ R * y`, and `y ≤ R * x`. Then `x ^ a` is bounded above
by `R ^ |a| * y ^ a`. -/
private theorem rpow_le_of_comparable {x y R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hR : 1 ≤ R) (hxy : x ≤ R * y) (hyx : y ≤ R * x) (a : ℝ) :
    x ^ a ≤ R ^ |a| * y ^ a := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  rcases le_or_gt 0 a with ha | ha
  · simpa only [Real.mul_rpow hRp.le hy.le, abs_of_nonneg ha] using
      Real.rpow_le_rpow hx.le hxy ha
  · have hh : y / R ≤ x := (div_le_iff₀ hRp).2 (by rwa [mul_comm])
    have he := Real.rpow_le_rpow_of_nonpos (div_pos hy hRp) hh ha.le
    rw [Real.div_rpow hy.le hRp.le, div_eq_mul_inv, ← Real.rpow_neg hRp.le, mul_comm] at he
    simpa only [abs_of_neg ha] using he

/-- The bracket difference loses one power of the incoming velocity.
All remaining polynomial losses are in the partner velocity, where the
Gaussian can absorb them. -/
theorem abs_bracket_rpow_postVel_sub_le {v vs σ : Vel d} (hσ : ‖σ‖ = 1)
    (hf : 0 ≤ ⟪v - vs, σ⟫) (a : ℝ) :
    |bracket (postVel v vs σ) ^ a - bracket v ^ a| ≤
      (|a| * 6 ^ |a - 1|) * bracket vs ^ |a - 1| *
        bracket v ^ (a - 1) * ‖postVel v vs σ - v‖ := by
  let w := postVel v vs σ
  let R := 6 * bracket vs
  have hR : 1 ≤ R := by dsimp only [R]; linarith [one_le_bracket vs]
  have ⟨h₁, h₂⟩ := postVel_bracket_comparable hσ hf
  let p := a - 1
  have hmax : max (bracket w ^ p) (bracket v ^ p) ≤ R ^ |p| * bracket v ^ p := by
    refine max_le
      (rpow_le_of_comparable (bracket_pos w) (bracket_pos v) hR h₁ h₂ p) ?_
    exact le_mul_of_one_le_left (bracket_rpow_nonneg _ _)
      (Real.one_le_rpow hR (abs_nonneg _))
  have habs : |bracket w - bracket v| ≤ ‖w - v‖ := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [bracket_le_add_norm_sub w v],
      by linarith [bracket_le_add_norm_sub v w, norm_sub_rev v w]⟩
  calc
    _ ≤ |a| * max (bracket w ^ p) (bracket v ^ p) * |bracket w - bracket v| :=
      abs_rpow_sub_rpow_le (bracket_pos w) (bracket_pos v) a
    _ ≤ |a| * (R ^ |p| * bracket v ^ p) * ‖w - v‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmax (abs_nonneg _)) habs
        (abs_nonneg _) (mul_nonneg (abs_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hR).le _) (bracket_rpow_nonneg _ _)))
    _ = _ := by
      dsimp only [R, p]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos vs).le]
      ring

/-- At fixed incoming velocities the angular polynomial commutator is
controlled by a weight on each particle. This form allows a general
integrable background instead of a Gaussian convolution. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_sphere_bracket_rpow_sub_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hf : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1) (a : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ v vs : Vel d,
      (∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) ∂sphereMeasure d) ≤
        D * ENNReal.ofReal (bracket v ^ (2 * a) * bracket vs ^ (2 * |a - 1| + 2)) := by
  let A : ℝ := (|a| * 6 ^ |a - 1|) ^ 2
  let J := angularMomentConst d s
  let D : ℝ≥0∞ := (C : ℝ≥0∞) * ENNReal.ofReal (4 * A * J)
  refine ⟨D, by unfold D; finiteness, fun v vs => ?_⟩
  let z := v - vs
  let S := sphere (0 : Vel d) 1
  let W (σ : S) := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
  let F (σ : S) := ENNReal.ofReal (W σ * ‖postVelStar z 0 σ‖ ^ 2)
  let b : ℝ := bracket v ^ (2 * (a - 1)) * bracket vs ^ (2 * |a - 1|)
  have hb : 0 ≤ b := mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hA : 0 ≤ A := sq_nonneg _
  have hJ : 0 ≤ J := angularMomentConst_nonneg hs
  have hF : Measurable F := by
    unfold F W
    exact ((h.measurable_ang.comp (by fun_prop)).mul (by fun_prop)).ennreal_ofReal
  have hpoint (σ : S) :
      ENNReal.ofReal (W σ * (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) ≤
        ENNReal.ofReal (A * b) * F σ := by
    by_cases hσ : 0 ≤ ⟪z, (σ : Vel d)⟫
    · have he := pow_le_pow_left₀ (abs_nonneg _)
        (abs_bracket_rpow_postVel_sub_le (norm_eq_of_mem_sphere σ) hσ a) 2
      have hpow (x : Vel d) (p : ℝ) : (bracket x ^ p) ^ 2 = bracket x ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos _).le]
        norm_num
        rw [mul_comm]
      rw [sq_abs, mul_pow, mul_pow, mul_pow, hpow, hpow, postVel_sub_self_eq_neg, norm_neg] at he
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (mul_nonneg hA hb)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left he (K.ang_nonneg _)).trans_eq ?_
      unfold A b
      ring
    · have hzero : W σ = 0 := hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere σ)
        (lt_of_not_ge hσ)
      simp only [hzero, zero_mul, ENNReal.ofReal_zero, zero_le]
  have hz : ‖z‖ ≤ 2 * (bracket v * bracket vs) := by
    have hv := (norm_le_bracket v).trans
      (le_mul_of_one_le_right (bracket_pos v).le (one_le_bracket vs))
    have hvs := (norm_le_bracket vs).trans
      (le_mul_of_one_le_left (bracket_pos vs).le (one_le_bracket v))
    linarith [norm_sub_le v vs]
  have hbr : b * ‖z‖ ^ 2 ≤ 4 *
      (bracket v ^ (2 * a) * bracket vs ^ (2 * |a - 1| + 2)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hb).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_two (bracket v), ← Real.rpow_two (bracket vs)]
    dsimp only [b]
    have he (x : Vel d) (r : ℝ) : bracket x ^ r * bracket x ^ (2 : ℝ) =
        bracket x ^ (r + 2) := (Real.rpow_add (bracket_pos x) _ _).symm
    calc
      _ = 4 * ((bracket v ^ (2 * (a - 1)) * bracket v ^ (2 : ℝ)) *
          (bracket vs ^ (2 * |a - 1|) * bracket vs ^ (2 : ℝ))) := by ring
      _ = _ := by rw [he, he, show 2 * (a - 1) + 2 = 2 * a by ring]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hF]
  have hmoment : (∫⁻ σ : S, F σ ∂sphereMeasure d) ≤
      C * ENNReal.ofReal (J * ‖z‖ ^ 2) := h.lintegral_sphere_postVelStar_sq_le hd hs z
  refine (mul_le_mul_right hmoment _).trans ?_
  unfold D
  rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg hA hb)]
  simp only [mul_assoc]
  have hcoef : 0 ≤ 4 * (A * J) := mul_nonneg (by norm_num) (mul_nonneg hA hJ)
  rw [← ENNReal.ofReal_mul hcoef]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = A * J * (b * ‖z‖ ^ 2) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hbr (mul_nonneg hA hJ)).trans_eq ?_
      ring

/-- The angular integral of the polynomial commutator is lower order.
This isolates the error term for transferring a velocity weight through
the first collision difference. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_bracket_rpow_postVel_sub_sq_le
    [NeZero d] {K : CollisionKernel d} {s α β a ρ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1)
    (hα : -(d : ℝ) < α + 2) (hρ : 0 < ρ)
    (hk : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ v : Vel d,
      (∫⁻ vs : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ * Real.exp (-(ρ * ‖vs‖ ^ 2)) *
          (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) ∂sphereMeasure d) ≤
        B * ENNReal.ofReal (bracket v ^ (α + β + 2 * a)) := by
  let p := 2 * |a - 1|
  let q := 2 * (a - 1)
  let L : ℝ := (|a| * 6 ^ |a - 1|) ^ 2
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) (α + 2) β p (by simpa only [finrank_euclideanSpace_fin] using hα) hρ
  let A := ENNReal.ofReal (L * angularMomentConst d s) * C
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  refine ⟨A * B₀, ENNReal.mul_ne_top hA hB₀, fun v => ?_⟩
  let U (vs : Vel d) : ℝ :=
    ‖v - vs‖ ^ (α + 2) * bracket (v - vs) ^ β * bracket vs ^ p *
      Real.exp (-(ρ * ‖vs‖ ^ 2))
  have hU : Measurable U := by
    change Measurable (fun vs => ‖v - vs‖ ^ (α + 2) * bracket (v - vs) ^ β *
      bracket vs ^ p * Real.exp (-(ρ * ‖vs‖ ^ 2)))
    exact (((show Measurable (fun vs : Vel d => ‖v - vs‖ ^ (α + 2)) by fun_prop).mul
      ((continuous_bracket_rpow β).measurable.comp (by fun_prop))).mul
      (continuous_bracket_rpow p).measurable).mul (by fun_prop)
  have hpoint (vs : Vel d) :
      (∫⁻ σ : sphere (0 : Vel d) 1,
        ENNReal.ofReal (K.B (v - vs) σ * Real.exp (-(ρ * ‖vs‖ ^ 2)) *
          (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) ∂sphereMeasure d) ≤
        (A * ENNReal.ofReal (bracket v ^ q)) * ENNReal.ofReal (U vs) := by
    let z := v - vs
    rcases eq_or_ne z 0 with hz | hz
    · have he : v = vs := sub_eq_zero.mp hz
      subst vs
      have hh (σ : sphere (0 : Vel d) 1) : postVel v v σ = v := by
        apply sub_eq_zero.mp
        rw [postVel_sub, sub_self]
        simp [postVel]
      simp [hh]
    have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let S := sphere (0 : Vel d) 1
    let b (σ : S) := K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖)
    let F (σ : S) := ENNReal.ofReal (b σ * ‖postVelStar z 0 σ‖ ^ 2)
    let V := ‖z‖ ^ α * bracket z ^ β * bracket vs ^ p * Real.exp (-(ρ * ‖vs‖ ^ 2))
    have hV : 0 ≤ V := by
      dsimp only [V]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (bracket_rpow_nonneg _ _)) (bracket_rpow_nonneg _ _)) (Real.exp_nonneg _)
    have hVF : Measurable F := by
      unfold F b postVelStar
      exact ((h.measurable_ang.comp (by fun_prop)).mul (by fun_prop)).ennreal_ofReal
    have haux (σ : S) :
        ENNReal.ofReal (K.B z σ * Real.exp (-(ρ * ‖vs‖ ^ 2)) *
          (bracket (postVel v vs σ) ^ a - bracket v ^ a) ^ 2) ≤
          ENNReal.ofReal (L * bracket v ^ q * V) * F σ := by
      by_cases hh : 0 ≤ ⟪z, (σ : Vel d)⟫
      · have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (abs_bracket_rpow_postVel_sub_le (norm_eq_of_mem_sphere σ) hh a) 2
        have hsquare (u : Vel d) (b : ℝ) : (bracket u ^ b) ^ 2 = bracket u ^ (2 * b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos u).le]
          norm_num
          rw [mul_comm]
        rw [sq_abs, mul_pow, mul_pow, mul_pow, hsquare, hsquare,
          postVel_sub_self_eq_neg, norm_neg] at hsq
        rw [← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg (sq_nonneg _) (bracket_rpow_nonneg _ _)) hV)]
        apply ENNReal.ofReal_le_ofReal
        have hh' := mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (K.B_nonneg z σ) (Real.exp_nonneg (-(ρ * ‖vs‖ ^ 2))))
        refine hh'.trans_eq ?_
        unfold CollisionKernel.B
        rw [hk _ hz₀]
        dsimp only [L, V, p, q, b]
        have hbr : bracket ‖z‖ ^ β = bracket z ^ β := by
          rw [bracket_rpow_eq, bracket_rpow_eq, Real.norm_eq_abs, abs_of_pos hz₀]
        rw [hbr]
        ring
      · have hzang := hf.ang_div_norm_eq_zero_of_inner_neg (norm_eq_of_mem_sphere σ)
          (lt_of_not_ge hh)
        simp only [CollisionKernel.B, hzang, mul_zero, zero_mul, ENNReal.ofReal_zero, zero_le]
    have hb : (∫⁻ σ : S, F σ ∂sphereMeasure d) ≤
        C * ENNReal.ofReal (angularMomentConst d s * ‖z‖ ^ 2) :=
      h.lintegral_sphere_postVelStar_sq_le hd hs z
    refine (lintegral_mono haux).trans ?_
    rw [lintegral_const_mul _ hVF]
    refine (mul_le_mul_right hb _).trans_eq ?_
    let J := angularMomentConst d s
    have hJ : 0 ≤ J := angularMomentConst_nonneg hs
    have hL : 0 ≤ L := sq_nonneg _
    have he : (L * bracket v ^ q * V) * (J * ‖z‖ ^ 2) =
        (L * J) * (bracket v ^ q * U vs) := by
      dsimp only [U, V, z]
      rw [Real.rpow_add hz₀, Real.rpow_two]
      ring
    have hprod : ENNReal.ofReal (L * bracket v ^ q * V) *
        ENNReal.ofReal (J * ‖z‖ ^ 2) =
        ENNReal.ofReal (L * J) * (ENNReal.ofReal (bracket v ^ q) * ENNReal.ofReal (U vs)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hL (bracket_rpow_nonneg _ _)) hV),
        he, ENNReal.ofReal_mul (mul_nonneg hL hJ), ENNReal.ofReal_mul
          (bracket_rpow_nonneg _ _)]
    unfold A
    rw [show angularMomentConst d s = J from rfl, mul_left_comm _ (C : ℝ≥0∞), hprod]
    ac_rfl
  have hconv :
      (∫⁻ vs : Vel d, ENNReal.ofReal (U vs)) ≤
        B₀ * ENNReal.ofReal (bracket v ^ (α + 2 + β)) := by
    rw [← (measurePreserving_add_right (volume : Measure (Vel d)) v).lintegral_comp
      hU.ennreal_ofReal]
    simpa only [U, sub_add_cancel_right, norm_neg, bracket_neg] using hb₀ v
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hU.ennreal_ofReal]
  refine (mul_le_mul_right hconv _).trans_eq ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
    ← Real.rpow_add (bracket_pos _)]
  congr 3
  dsimp only [q]
  ring

/-- The error term from multiplying the test by a velocity weight in (J_1)
is bounded by weighted squared (L^2), without a derivative of the test. -/
theorem NonCutoff.HasAngularTailBound.exists_lintegral_gaussian_bracket_difference_le
    [NeZero d] {K : CollisionKernel d} {s α β a ρ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1)
    (hα : -(d : ℝ) < α + 2) (hρ : 0 < ρ) (hm : Measurable K.kin)
    (hk : ∀ r > 0, K.kin r = r ^ α * bracket r ^ β) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      (∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
        ENNReal.ofReal (collisionGaussian d ρ x.1.2 * g x.1.1 ^ 2 *
          (bracket (postVel x.1.1 x.1.2 x.2) ^ a - bracket x.1.1 ^ a) ^ 2)
          ∂K.collisionMeasure) ≤
        B * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (α + β + 2 * a) * g v ^ 2)) := by
  obtain ⟨D, hD, hbound⟩ :=
    h.exists_lintegral_bracket_rpow_postVel_sub_sq_le hf hd hs hα hρ hk (a := a)
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨ENNReal.ofReal c * D, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD, fun g hg => ?_⟩
  let S := sphere (0 : Vel d) 1
  let Z := (Vel d × Vel d) × S
  let W (x : Z) := ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2)
  let U (x : Z) := ENNReal.ofReal (Real.exp (-(ρ * ‖x.1.2‖ ^ 2)) *
    (bracket (postVel x.1.1 x.1.2 x.2) ^ a - bracket x.1.1 ^ a) ^ 2)
  let G (x : Z) := ENNReal.ofReal (g x.1.1 ^ 2)
  have hW : Measurable W :=
    (K.measurable_B_comp hm h.measurable_ang (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hU : Measurable U := by
    unfold U
    have hpost := (continuous_bracket_rpow (E := Vel d) a).measurable.comp
      (show Measurable (fun x : Z => postVel x.1.1 x.1.2 x.2) by fun_prop)
    have hpre := (continuous_bracket_rpow (E := Vel d) a).measurable.comp
      (measurable_fst.comp (measurable_fst : Measurable (Prod.fst : Z → Vel d × Vel d)))
    exact ((show Measurable (fun x : Z => Real.exp (-(ρ * ‖x.1.2‖ ^ 2))) by fun_prop).mul
      ((hpost.sub hpre).pow_const 2)).ennreal_ofReal
  have hG : Measurable G := by unfold G; fun_prop
  have he (x : Z) :
      ENNReal.ofReal (collisionGaussian d ρ x.1.2 * g x.1.1 ^ 2 *
        (bracket (postVel x.1.1 x.1.2 x.2) ^ a - bracket x.1.1 ^ a) ^ 2) =
      ENNReal.ofReal c * (U x * G x) := by
    unfold collisionGaussian U G
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul hc]
    congr 1
    dsimp only [c]
    ring
  simp_rw [he]
  have hUG : Measurable fun x => U x * G x := hU.mul hG
  have hWUG : Measurable fun x => W x * (U x * G x) := hW.mul hUG
  rw [lintegral_const_mul _ hUG, mul_assoc]
  apply mul_le_mul_right
  change (∫⁻ x : Z, U x * G x ∂((volume.prod volume).prod (sphereMeasure d)).withDensity W) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hUG]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hWUG.aemeasurable, lintegral_prod _ hWUG.lintegral_prod_right'.aemeasurable]
  have hM : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (α + β + 2 * a) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const 2)).ennreal_ofReal
  rw [← lintegral_const_mul _ hM]
  apply lintegral_mono
  intro v
  let F (vs : Vel d) (σ : S) := W ((v, vs), σ) * U ((v, vs), σ)
  have hF : Measurable (Function.uncurry F) :=
    (hW.mul hU).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ vs : Vel d, ∫⁻ σ : S, W ((v, vs), σ) * (U ((v, vs), σ) *
      ENNReal.ofReal (g v ^ 2)) ∂sphereMeasure d) ≤ _
  simp_rw [← mul_assoc (W _) (U _)]
  change (∫⁻ vs : Vel d, ∫⁻ σ : S, F vs σ * ENNReal.ofReal (g v ^ 2) ∂sphereMeasure d) ≤ _
  have hinner (vs : Vel d) :
      (∫⁻ σ : S, F vs σ * ENNReal.ofReal (g v ^ 2) ∂sphereMeasure d) =
        (∫⁻ σ : S, F vs σ ∂sphereMeasure d) * ENNReal.ofReal (g v ^ 2) :=
    lintegral_mul_const _ (hF.of_uncurry_left (x := vs))
  have houter : Measurable fun vs => ∫⁻ σ : S, F vs σ ∂sphereMeasure d :=
    hF.lintegral_prod_right'
  simp_rw [hinner]
  rw [lintegral_mul_const _ houter, ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
  apply mul_le_mul_left
  refine (le_of_eq (lintegral_congr fun vs => lintegral_congr fun σ => ?_)).trans (hbound v)
  unfold F W U
  rw [← ENNReal.ofReal_mul (K.B_nonneg _ _), mul_assoc]

/-- Transfer a velocity weight into the regularized kinetic power. A wider
Gaussian absorbs the polynomial of the partner velocity. The remainder is
controlled by weighted L². The reverse direction is obtained by using the
opposite weight and interchanging the kinetic exponents. -/
theorem NonCutoff.HasAngularTailBound.exists_collisionDifferenceEnergyWith_bracket_rpow_le
    [NeZero d] {K : CollisionKernel d} {s β a ρ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K) (hd : 2 ≤ d)
    (hs : s < 1) (hρ : 0 < ρ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      collisionDifferenceEnergyWith (K.regularizedPower β) (collisionGaussian d ρ)
          (fun v => bracket v ^ a * g v) ≤
        D * (collisionDifferenceEnergyWith (K.regularizedPower (β + 2 * a))
          (collisionGaussian d (ρ / 2)) g +
          ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (β + 2 * a) * g v ^ 2)) := by
  let R := K.regularizedPower β
  let T := K.regularizedPower (β + 2 * a)
  have htail : HasAngularTailBound R s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hR : Measurable R.kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ (β / 2)
    fun_prop
  have hT : Measurable T.kin := by
    change Measurable fun r : ℝ => (1 + r ^ 2) ^ ((β + 2 * a) / 2)
    fun_prop
  have hprofile (r : ℝ) (hr : 0 < r) : R.kin r = r ^ (0 : ℝ) * bracket r ^ β := by
    change (1 + r ^ 2) ^ (β / 2) = _
    rw [Real.rpow_zero, one_mul, bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
  have hd' : -(d : ℝ) < (0 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨B, hB, herror⟩ := htail.exists_lintegral_gaussian_bracket_difference_le hf hd hs
    hd' hρ hR hprofile (a := a)
  obtain ⟨N, hN⟩ := exists_nat_ge |2 * a|
  obtain ⟨L, hL, habsorb⟩ := bracket_pow_mul_exp_le (E := Vel d) N hρ
  let A := ENNReal.ofReal (6 ^ |2 * a| * L)
  let D := 2 * (A + B)
  refine ⟨D, ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hB⟩), fun g hg => ?_⟩
  let Z := (Vel d × Vel d) × sphere (0 : Vel d) 1
  let E (J : CollisionKernel d) (x : Z) := ENNReal.ofReal (J.B (x.1.1 - x.1.2) x.2)
  let m := collisionGaussian d ρ
  let n := collisionGaussian d (ρ / 2)
  let q (v : Vel d) := bracket v ^ a
  let F (x : Z) := ENNReal.ofReal (n x.1.2 * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1) ^ 2)
  let G (x : Z) := ENNReal.ofReal (m x.1.2 * g x.1.1 ^ 2 *
    (q (postVel x.1.1 x.1.2 x.2) - q x.1.1) ^ 2)
  let P (x : Z) := ENNReal.ofReal (m x.1.2 *
    (q (postVel x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2) - q x.1.1 * g x.1.1) ^ 2)
  have he (J : CollisionKernel d) (hj : Measurable J.kin) (hb : Measurable J.ang) :
      Measurable (E J) :=
    (J.measurable_B_comp hj hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  have hF : Measurable F := by simp only [F, n, collisionGaussian]; fun_prop
  have hq : Measurable q := (continuous_bracket_rpow _).measurable
  have hG : Measurable G := by simp only [G, m, collisionGaussian]; fun_prop
  have hP : Measurable P := by simp only [P, m, collisionGaussian]; fun_prop
  have hpt (x : Z) : E R x * P x ≤ 2 * (A * (E T x * F x) + E R x * G x) := by
    let v := x.1.1
    let vs := x.1.2
    let w := postVel v vs x.2
    let z := v - vs
    have hm : 0 ≤ m vs := by unfold m collisionGaussian; positivity
    have hn : 0 ≤ n vs := by unfold n collisionGaussian; positivity
    have hpoint : R.B z x.2 * m vs * q w ^ 2 ≤ (6 ^ |2 * a| * L) * (T.B z x.2 * n vs) := by
      by_cases hfront : 0 ≤ ⟪z, (x.2 : Vel d)⟫
      · have hσ := norm_eq_of_mem_sphere x.2
        have hh := half_norm_le_norm_postVel_zero hσ hfront
        have hu := norm_postVel_zero_le (u := z) hσ
        have hh' : ‖z‖ / 2 ≤ ‖w - vs‖ := by rwa [postVel_sub]
        have hu' : ‖w - vs‖ ≤ ‖z‖ := by rwa [postVel_sub]
        have hx (x y : Vel d) (hxy : ‖x‖ ≤ 2 * ‖y‖ + 2 * ‖vs‖) :
            bracket x ≤ (6 * bracket vs) * bracket y := by
          have h₁ := le_mul_of_one_le_left (bracket_pos y).le (one_le_bracket vs)
          have h₂ := le_mul_of_one_le_right (bracket_pos vs).le (one_le_bracket y)
          have h₃ := (one_le_bracket y).trans h₁
          linarith [bracket_le_one_add x, norm_le_bracket y, norm_le_bracket vs]
        have hzw : bracket z ≤ (6 * bracket vs) * bracket w :=
          hx z w (by linarith [norm_sub_le w vs])
        have hwz : bracket w ≤ (6 * bracket vs) * bracket z :=
          hx w z (by linarith [norm_le_norm_sub_add w vs, norm_nonneg z, norm_nonneg vs])
        have hq' : q w ^ 2 ≤ 6 ^ |2 * a| * bracket vs ^ |2 * a| * bracket z ^ (2 * a) := by
          have hh := rpow_le_of_comparable (bracket_pos w) (bracket_pos z)
            (show 1 ≤ 6 * bracket vs by linarith [one_le_bracket vs]) hwz hzw (2 * a)
          unfold q
          rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos w).le,
            show a * ((2 : ℕ) : ℝ) = 2 * a by norm_num; ring]
          rwa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (bracket_pos vs).le] at hh
        have hmn : bracket vs ^ |2 * a| * m vs ≤ L * n vs := by
          unfold m n collisionGaussian
          have hh := (mul_le_mul_of_nonneg_right (bracket_rpow_mono hN)
            (Real.exp_nonneg (-(ρ * ‖vs‖ ^ 2)))).trans (by
              simpa only [Real.rpow_natCast] using habsorb vs)
          have hh' := mul_le_mul_of_nonneg_left hh
            (Real.rpow_nonneg (by positivity : 0 ≤ 2 * Real.pi) (-(d : ℝ) / 2))
          simpa only [mul_left_comm, mul_comm, mul_assoc] using hh'
        have hkin (t : ℝ) : (K.regularizedPower t).kin ‖z‖ = bracket z ^ t := by
          change (1 + ‖z‖ ^ 2) ^ (t / 2) = _
          rw [bracket_rpow_eq]
        have hb : 0 ≤ K.ang (⟪z, (x.2 : Vel d)⟫ / ‖z‖) := K.ang_nonneg _
        unfold CollisionKernel.B
        rw [hkin, hkin, Real.rpow_add (bracket_pos z)]
        calc
          _ ≤ R.ang (⟪z, (x.2 : Vel d)⟫ / ‖z‖) * bracket z ^ β * m vs *
              (6 ^ |2 * a| * bracket vs ^ |2 * a| * bracket z ^ (2 * a)) := by
            rw [mul_comm (R.ang _) (bracket z ^ β)]
            exact mul_le_mul_of_nonneg_left hq' (mul_nonneg
              (mul_nonneg (bracket_rpow_nonneg _ _) hb) hm)
          _ = (6 ^ |2 * a| * (bracket z ^ β * bracket z ^ (2 * a)) *
              R.ang (⟪z, (x.2 : Vel d)⟫ / ‖z‖)) * (bracket vs ^ |2 * a| * m vs) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hmn (by
              exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _))) hb)).trans_eq
              (by change _ = (6 ^ |2 * a| * L) * (_ * R.ang _ * n vs); ring)
      · have hz := hf.ang_div_norm_eq_zero_of_inner_neg
          (norm_eq_of_mem_sphere x.2) (lt_of_not_ge hfront)
        change K.ang (⟪z, (x.2 : Vel d)⟫ / ‖z‖) = 0 at hz
        simp only [CollisionKernel.B, R, T, CollisionKernel.regularizedPower, hz,
          mul_zero, zero_mul, le_refl]
    let u := q w * (g w - g v)
    let t := g v * (q w - q v)
    have hsum : q w * g w - q v * g v = u + t := by dsimp only [u, t]; ring
    have hx : (u + t) ^ 2 ≤ 2 * (u ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (u - t)]
    have hB₀ := R.B_nonneg z x.2
    have hB₁ := T.B_nonneg z x.2
    change ENNReal.ofReal (R.B z x.2) * ENNReal.ofReal (m vs * (q w * g w - q v * g v) ^ 2)
      ≤ 2 * (A * (ENNReal.ofReal (T.B z x.2) * ENNReal.ofReal (n vs * (g w - g v) ^ 2)) +
        ENNReal.ofReal (R.B z x.2) * ENNReal.ofReal (m vs * g v ^ 2 * (q w - q v) ^ 2))
    have hA : 0 ≤ 6 ^ |2 * a| * L := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hL
    rw [hsum, ← ENNReal.ofReal_mul hB₀, ← ENNReal.ofReal_mul hB₁, ← ENNReal.ofReal_mul hB₀]
    unfold A
    rw [← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show ∀ y : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal y = ENNReal.ofReal (2 * y) from
        fun y => by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc (R.B z x.2) (m vs)]
    refine (mul_le_mul_of_nonneg_left hx (mul_nonneg hB₀ hm)).trans ?_
    rw [mul_left_comm (R.B z x.2 * m vs), mul_add]
    · dsimp only [u, t]
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add
      · simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_right hpoint (sq_nonneg (g w - g v))
      · apply le_of_eq
        ring
  let ν : Measure Z := ((volume : Measure (Vel d)).prod volume).prod (sphereMeasure d)
  let J := collisionDifferenceEnergyWith T n g
  let W : ℝ≥0∞ := ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (β + 2 * a) * g v ^ 2)
  have hG' : (MeasureTheory.lintegral R.collisionMeasure G) ≤ B * W := by
    simpa only [zero_add] using herror g hg
  change (∫⁻ x : Z, P x ∂ν.withDensity (E R)) ≤ D * (J + W)
  rw [lintegral_withDensity_eq_lintegral_mul _ (he R hR h.measurable_ang) hP]
  refine (lintegral_mono hpt).trans ?_
  have hET : Measurable fun x => E T x * F x := (he T hT h.measurable_ang).mul hF
  have hER : Measurable fun x => E R x * G x := (he R hR h.measurable_ang).mul hG
  have hAF : Measurable fun x => A * (E T x * F x) := measurable_const.mul hET
  have hsum : Measurable fun x => A * (E T x * F x) + E R x * G x := hAF.add hER
  rw [lintegral_const_mul _ hsum, lintegral_add_left hAF, lintegral_const_mul _ hET]
  have hJ : (∫⁻ x : Z, E T x * F x ∂ν) = J :=
    (lintegral_withDensity_eq_lintegral_mul _ (he T hT h.measurable_ang) hF).symm
  have hG'': (∫⁻ x : Z, E R x * G x ∂ν) ≤ B * W :=
    (lintegral_withDensity_eq_lintegral_mul _ (he R hR h.measurable_ang) hG).symm.le.trans hG'
  rw [hJ]
  have hfinal : A * J + B * W ≤ (A + B) * (J + W) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
  rw [show D * (J + W) = 2 * ((A + B) * (J + W)) by unfold D; rw [mul_assoc]]
  exact mul_le_mul_right ((add_le_add le_rfl hG'').trans hfinal) 2

end KineticTheory.Boltzmann

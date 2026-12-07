import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacement
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Maxwellian.PowerGaussian

/-! # The loss-frequency lower bound for the bounded-displacement model -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The loss frequency of the small-displacement model with a standard Maxwellian partner. -/
def smallDisplacementFrequency (q θ₀ : ℝ) (v : Vel d) : ℝ≥0∞ :=
  ∫⁻ vs, (∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ ((v, vs), σ)
    ∂sphereMeasure d) * ENNReal.ofReal (stdMaxwellian d vs)

/-- For distinct incoming velocities the small-displacement angular mass is bounded below by a
positive constant times the relative speed to power `q` divided by the relative velocity bracket
to power `d - 1`. -/
private theorem exists_smallDisplacementAngularMass_ge (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ v vs : Vel d, 0 < ‖v - vs‖ →
      ENNReal.ofReal (A * (‖v - vs‖ ^ q * bracket (v - vs) ^ (-((d - 1 : ℕ) : ℝ)))) ≤
        ∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ ((v, vs), σ)
          ∂sphereMeasure d := by
  let a := min θ₀ 1 / 2
  let S := UnitSphereArea.unitSphereArea (d - 1)
  have ha : 0 < a := half_pos (lt_min hθ₀ one_pos)
  have hS : 0 < S := by
    dsimp [S]
    rw [UnitSphereArea.unitSphereArea_eq _ (by omega)]
    have hdp : (0 : ℝ) < (d - 1 : ℕ) := by
      exact_mod_cast (show 0 < d - 1 by omega)
    have hΓ := Real.Gamma_pos_of_pos (half_pos hdp)
    positivity
  refine ⟨S * (a / 2 * (a / Real.pi) ^ (d - 2)), by positivity, fun v vs hr => ?_⟩
  let b := bracket (v - vs)
  let δ := min θ₀ 1 / (1 + ‖v - vs‖)
  have hb : 0 < b := bracket_pos _
  have hδ : a / b ≤ δ := by
    dsimp [a, δ]
    rw [div_div]
    exact div_le_div_of_nonneg_left (lt_min hθ₀ one_pos).le (by positivity)
      (by simpa [b] using one_add_norm_le_two_bracket (v - vs))
  have hp : d - 1 = (d - 2) + 1 := by omega
  refine le_trans ?_ (smallDisplacementAngularMass_lower hd q hθ₀ hr)
  change ENNReal.ofReal (S * (a / 2 * (a / Real.pi) ^ (d - 2)) *
    (‖v - vs‖ ^ q * b ^ (-((d - 1 : ℕ) : ℝ)))) ≤
    ENNReal.ofReal S * (ENNReal.ofReal (δ / 2) *
      (ENNReal.ofReal ((δ / Real.pi) ^ (d - 2)) * ENNReal.ofReal (‖v - vs‖ ^ q)))
  calc
    _ = ENNReal.ofReal S * (ENNReal.ofReal ((a / b) / 2) *
        (ENNReal.ofReal (((a / b) / Real.pi) ^ (d - 2)) * ENNReal.ofReal (‖v - vs‖ ^ q))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ((a / b) / Real.pi) ^ (d - 2)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a / b) / 2),
        ← ENNReal.ofReal_mul hS.le, Real.rpow_neg hb.le, Real.rpow_natCast, hp, pow_succ]
      congr 1
      rw [show (a / b) / Real.pi = (a / Real.pi) * b⁻¹ by ring, mul_pow, mul_inv_rev,
        ← inv_pow]
      ring
    _ ≤ _ := by
      gcongr

/-- The loss frequency has the expected lower weight in Mouhot–Strain, §4.
The estimate holds for all kinetic exponents of the model. -/
theorem exists_smallDisplacementFrequency_ge (hd : 2 ≤ d) (q : ℝ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ v : Vel d,
      C * ENNReal.ofReal (bracket v ^ (q - ((d - 1 : ℕ) : ℝ))) ≤
        smallDisplacementFrequency q θ₀ v := by
  haveI : NeZero d := ⟨by omega⟩
  let β : ℝ := -((d - 1 : ℕ) : ℝ)
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨A, hA, ha⟩ := exists_smallDisplacementAngularMass_ge hd q hθ₀
  obtain ⟨D, hD, hDt, hdconv⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_ge (E := Vel d) q β
      (by norm_num : 0 < (1 / 2 : ℝ))
  refine ⟨ENNReal.ofReal (A * m) * D, by positivity,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt, fun v => ?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_right (hdconv v) _).trans ?_
  let f (z : Vel d) := ENNReal.ofReal (‖z‖ ^ q * bracket z ^ β *
    Real.exp (-(1 / 2 * ‖z + v‖ ^ 2)))
  change ENNReal.ofReal (A * m) * (∫⁻ z, f z) ≤ _
  rw [← lintegral_sub_right_eq_self (fun z => f z) v,
    ← lintegral_const_mul _ (by unfold f bracket; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton v)] with vs hvs
  have hr : 0 < ‖v - vs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvs))
  have hbound := mul_le_mul_left (ha v vs hr) (ENNReal.ofReal (stdMaxwellian d vs))
  refine Eq.trans_le ?_ hbound
  rw [← ENNReal.ofReal_mul (mul_nonneg hA.le hm.le),
    ← ENNReal.ofReal_mul (mul_nonneg hA.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (bracket_pos _).le _)) :
      0 ≤ A * (‖v - vs‖ ^ q * bracket (v - vs) ^ β))]
  rw [stdMaxwellian_def, sub_add_cancel, norm_sub_rev vs v, bracket_sub_comm]
  congr 1
  change A * m * (_ * Real.exp (-(1 / 2 * ‖vs‖ ^ 2))) =
    A * _ * (m * Real.exp (-‖vs‖ ^ 2 / 2))
  rw [show -(1 / 2 * ‖vs‖ ^ 2) = -‖vs‖ ^ 2 / 2 by ring]
  ring

/-- The loss-frequency lower bound with the kinetic exponent used in Proposition 4.1
of Mouhot–Strain. The angular order is denoted by α. -/
theorem exists_smallDisplacementFrequency_ge_weight (hd : 2 ≤ d) (γ α : ℝ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ v : Vel d,
      C * ENNReal.ofReal (bracket v ^ (γ + α)) ≤
        smallDisplacementFrequency (γ + α + (d : ℝ) - 1) θ₀ v := by
  have hd₁ : 1 ≤ d := by omega
  have he : γ + α + (d : ℝ) - 1 - ((d - 1 : ℕ) : ℝ) = γ + α := by
    rw [Nat.cast_sub hd₁, Nat.cast_one]
    ring
  simpa only [he] using
    (exists_smallDisplacementFrequency_ge hd (γ + α + (d : ℝ) - 1) hθ₀)

/-- The angular mass of collisions with small displacement admits a pointwise bound in terms of
the relative speed. -/
theorem smallDisplacementAngularMass_le (hd : 2 ≤ d) (q θ₀ : ℝ)
    {v vs : Vel d} (hr : 0 < ‖v - vs‖) :
    let C := UnitSphereArea.unitSphereArea (d - 1) * (2 * Real.pi) ^ (d - 1)
    ENNReal.ofReal (C * (‖v - vs‖ ^ q * bracket (v - vs) ^ (-((d - 1 : ℕ) : ℝ)))) ≥
      ∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ ((v, vs), σ)
        ∂sphereMeasure d := by
  let r := ‖v - vs‖
  let B := bracket (v - vs)
  let a := 2 * Real.pi / B
  let S := UnitSphereArea.unitSphereArea (d - 1)
  have hB : 0 < B := bracket_pos _
  have ha : 0 < a := by dsimp [a]; positivity
  have hS : 0 ≤ S := UnitSphereArea.unitSphereArea_nonneg _
  have hangle {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
      (hstep : r * Real.sin (θ / 2) ≤ 1) : θ ≤ a := by
    have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
      convert Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2]) using 1
      ring
    have hrθ : r * θ ≤ Real.pi := by
      have h := (mul_le_mul_of_nonneg_left hsin hr.le).trans hstep
      rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos, one_mul] at h
      exact h
    dsimp [a]
    apply (le_div_iff₀ hB).2
    have hBr : B ≤ 1 + r := bracket_le_one_add _
    calc
      θ * B ≤ θ * (1 + r) := mul_le_mul_of_nonneg_left hBr hθ.1.le
      _ = θ + r * θ := by ring
      _ ≤ 2 * Real.pi := by linarith [hθ.2]
  dsimp only
  rw [lintegral_smallDisplacementDensity_sphere hd q θ₀ hr]
  let U := ENNReal.ofReal (a ^ (d - 2)) * ENNReal.ofReal (r ^ q)
  let F (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
    (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ≤ 1 then ENNReal.ofReal (r ^ q) else 0)
  have hF : (∫⁻ θ in Ioo 0 Real.pi, F θ) ≤ ENNReal.ofReal a * U := by
    calc
      _ ≤ ∫⁻ θ in Ioo 0 Real.pi, (Ioc (0 : ℝ) a).indicator (fun _ => U) θ := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro θ hθ
        unfold F
        split
        · next h =>
          rw [indicator_of_mem (show θ ∈ Ioc 0 a from ⟨hθ.1, hangle hθ h.2⟩)]
          apply mul_le_mul_left
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
            (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
            ((Real.sin_le hθ.1.le).trans (hangle hθ h.2)) _)
        · simp
      _ ≤ ENNReal.ofReal a * U := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
        rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero, mul_comm]
  change ENNReal.ofReal S * (∫⁻ θ in Ioo 0 Real.pi, F θ) ≤ _
  refine (mul_le_mul_right hF _).trans_eq ?_
  dsimp only [U]
  rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_mul hS]
  congr 1
  have hpow : a ^ (d - 2) * a = a ^ (d - 1) := by
    rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
  rw [← mul_assoc a, mul_comm a (a ^ (d - 2)), hpow, Real.rpow_neg hB.le, Real.rpow_natCast]
  dsimp [a]
  rw [div_pow]
  ring

/-- Upper bound for the model loss frequency. Together with the lower bound this makes
the weight conjugation a bounded positive multiplication term on unweighted L². -/
theorem exists_smallDisplacementFrequency_le (hd : 2 ≤ d) {q : ℝ}
    (hq : -(d : ℝ) < q) (θ₀ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Vel d, smallDisplacementFrequency q θ₀ v ≤
      C * ENNReal.ofReal (bracket v ^ (q - ((d - 1 : ℕ) : ℝ))) := by
  haveI : NeZero d := ⟨by omega⟩
  let β : ℝ := -((d - 1 : ℕ) : ℝ)
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let A := UnitSphereArea.unitSphereArea (d - 1) * (2 * Real.pi) ^ (d - 1)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hA : 0 ≤ A := mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _) (by positivity)
  obtain ⟨D, hDt, hdconv⟩ :=
    exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le (E := Vel d) q β 0
      (by simpa using hq) (by norm_num : 0 < (1 / 2 : ℝ))
  refine ⟨ENNReal.ofReal (A * m) * D,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt, fun v => ?_⟩
  let f (z : Vel d) := ENNReal.ofReal (‖z‖ ^ q * bracket z ^ β *
    Real.exp (-(1 / 2 * ‖z + v‖ ^ 2)))
  have hf : (∫⁻ z, f z) ≤ D * ENNReal.ofReal (bracket v ^ (q + β)) := by
    simpa only [f, Real.rpow_zero, mul_one] using hdconv v
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hf _)
  rw [← lintegral_sub_right_eq_self (fun z => f z) v,
    ← lintegral_const_mul _ (by unfold f bracket; fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton v)] with vs hvs
  have hr : 0 < ‖v - vs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvs))
  have hbound := mul_le_mul_left (smallDisplacementAngularMass_le hd q θ₀ hr)
    (ENNReal.ofReal (stdMaxwellian d vs))
  refine hbound.trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hA (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (bracket_pos _).le _)) : 0 ≤ A * (‖v - vs‖ ^ q * bracket (v - vs) ^ β)),
    ← ENNReal.ofReal_mul (mul_nonneg hA hm), stdMaxwellian_def,
    sub_add_cancel, norm_sub_rev vs v, bracket_sub_comm]
  congr 1
  change A * _ * (m * Real.exp (-‖vs‖ ^ 2 / 2)) =
    A * m * (_ * Real.exp (-(1 / 2 * ‖vs‖ ^ 2)))
  rw [show -(1 / 2 * ‖vs‖ ^ 2) = -‖vs‖ ^ 2 / 2 by ring]
  ring

/-- For sufficiently large relative speed, collisions in a fixed displacement interval
have angular mass bounded below by the corresponding scale to the power d − 1. -/
theorem lintegral_sin_pow_displacementWindow_ge (d : ℕ) {r R θ₀ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (ht : 6 * R / r ≤ min θ₀ 1) :
    ENNReal.ofReal (2 * R / r) * ENNReal.ofReal ((8 * R / (Real.pi * r)) ^ (d - 2)) ≤
      ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
        (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ∈ Icc R (4 * R) then 1 else 0) := by
  let a := 4 * R / r
  let b := 6 * R / r
  let U := ENNReal.ofReal ((8 * R / (Real.pi * r)) ^ (d - 2))
  let F (θ : ℝ) := ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
    (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ∈ Icc R (4 * R) then 1 else 0)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbt : b ≤ θ₀ := ht.trans (min_le_left _ _)
  have hb : b ≤ 1 := ht.trans (min_le_right _ _)
  have hsub : Ioo a b ⊆ Ioo 0 Real.pi := fun θ h =>
    ⟨ha.trans h.1, h.2.trans_le (hb.trans (by linarith [Real.pi_gt_three]))⟩
  have hIn : (∫⁻ _ in Ioo a b, U) ≤ ∫⁻ θ in Ioo a b, F θ := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro θ hθ
    have hθpos := (hsub hθ).1
    have hθ₁ := hθ.2.le.trans hb
    have hθhalf := half_pos hθpos
    have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
      convert Real.mul_le_sin hθhalf.le (by linarith [Real.pi_gt_three]) using 1
      ring
    have hmin : R ≤ r * Real.sin (θ / 2) := by
      calc
        R ≤ 4 * R / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          nlinarith [Real.pi_lt_four]
        _ = r * (a / Real.pi) := by dsimp [a]; field_simp
        _ ≤ r * (θ / Real.pi) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hθ.1.le Real.pi_pos.le) hr.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hsin hr.le
    have hmax : r * Real.sin (θ / 2) ≤ 4 * R := by
      calc
        _ ≤ r * (θ / 2) := mul_le_mul_of_nonneg_left (Real.sin_le hθhalf.le) hr.le
        _ ≤ r * (b / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hθ.2.le (by norm_num)) hr.le
        _ = 3 * R := by dsimp [b]; field_simp; ring
        _ ≤ _ := by linarith
    have hsine : 8 * R / (Real.pi * r) ≤ Real.sin θ := by
      calc
        _ = 2 / Real.pi * a := by dsimp [a]; field_simp; ring
        _ ≤ 2 / Real.pi * θ := mul_le_mul_of_nonneg_left hθ.1.le (by positivity)
        _ ≤ _ := Real.mul_le_sin hθpos.le (by linarith [Real.pi_gt_three])
    unfold F
    rw [if_pos ⟨⟨hθpos, hθ.2.le.trans hbt⟩, ⟨hmin, hmax⟩⟩, mul_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hsine _)
  have hab : b - a = 2 * R / r := by dsimp [a, b]; ring
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, hab, mul_comm] at hIn
  exact hIn.trans (lintegral_mono_set hsub)

/-- The angular mass on a displacement window is at most a constant times the
displacement radius to the power d − 1 times the relative speed to the power q − d + 1. -/
theorem displacementWindowAngularMass_le (hd : 2 ≤ d) (q θ₀ lo : ℝ) {hi : ℝ}
    (hhi : 0 < hi) {v vs : Vel d} (hr : 0 < ‖v - vs‖) :
    (∫⁻ σ : sphere (0 : Vel d) 1, displacementWindowDensity q θ₀ lo hi ((v, vs), σ)
      ∂sphereMeasure d) ≤
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1) *
        (Real.pi * hi / ‖v - vs‖) ^ (d - 1) * ‖v - vs‖ ^ q) := by
  let r := ‖v - vs‖
  let a := Real.pi * hi / r
  let U := ENNReal.ofReal (a ^ (d - 2)) * ENNReal.ofReal (r ^ q)
  have ha : 0 < a := by dsimp [a]; positivity
  rw [lintegral_displacementWindowDensity_sphere hd q θ₀ lo hi hr]
  have hInt : (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
      (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ∈ Icc lo hi then ENNReal.ofReal (r ^ q) else 0)) ≤
        ENNReal.ofReal a * U := by
    calc
      _ ≤ ∫⁻ θ in Ioo 0 Real.pi, (Ioc (0 : ℝ) a).indicator (fun _ => U) θ := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro θ hθ
        split
        · next h =>
          have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
            convert Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1])
              (by linarith [hθ.2]) using 1
            ring
          have hθa : θ ≤ a := by
            apply (le_div_iff₀ hr).2
            have hle := (mul_le_mul_of_nonneg_left hsin hr.le).trans h.2.2
            rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos] at hle
            simpa only [mul_comm] using hle
          rw [indicator_of_mem (show θ ∈ Ioc 0 a from ⟨hθ.1, hθa⟩)]
          apply mul_le_mul_left
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
            (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
            ((Real.sin_le hθ.1.le).trans hθa) _)
        · simp
      _ ≤ _ := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
        rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero, mul_comm]
  refine (mul_le_mul_right hInt _).trans_eq ?_
  dsimp only [U]
  rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_mul (UnitSphereArea.unitSphereArea_nonneg _)]
  congr 1
  rw [← mul_assoc a, mul_comm a (a ^ (d - 2)), ← pow_succ,
    show d - 2 + 1 = d - 1 by omega, ← mul_assoc]

/-- When the cap contains the aperture for jumps between R and 4R, the angular mass
has a lower bound with the same powers of the radius and relative speed as the upper bound. -/
theorem displacementWindowAngularMass_ge (hd : 2 ≤ d) (q : ℝ) {θ₀ R : ℝ}
    (hR : 0 < R) {v vs : Vel d} (hr : 0 < ‖v - vs‖)
    (ht : 6 * R / ‖v - vs‖ ≤ min θ₀ 1) :
    let r := ‖v - vs‖
    ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ((ENNReal.ofReal (2 * R / r) * ENNReal.ofReal ((8 * R / (Real.pi * r)) ^ (d - 2))) *
          ENNReal.ofReal (r ^ q)) ≤
      ∫⁻ σ : sphere (0 : Vel d) 1, displacementWindowDensity q θ₀ R (4 * R) ((v, vs), σ)
        ∂sphereMeasure d := by
  dsimp only
  rw [lintegral_displacementWindowDensity_sphere hd q θ₀ R _ hr]
  apply mul_le_mul_right
  let r := ‖v - vs‖
  let F (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sin θ ^ (d - 2)) *
    (if θ ∈ Ioc 0 θ₀ ∧ r * Real.sin (θ / 2) ∈ Icc R (4 * R) then 1 else 0)
  have hl := mul_le_mul_left (lintegral_sin_pow_displacementWindow_ge d hr hR ht)
    (ENNReal.ofReal (r ^ q))
  refine hl.trans_eq ?_
  rw [← lintegral_mul_const' _ F ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro θ
  unfold F
  split <;> simp [r]

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.CancellationEstimate
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev

/-! # Gaussian damping in the scalar cancellation term of Lemma 2.15 -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The square root of the standard Maxwellian. -/
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)
/-- Local notation for `fun (g : V → ℝ) v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v`. -/
local notation "damp" => fun (g : V → ℝ) v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v

/-- Any polynomial factor in the Gaussian remainder is absorbed by the
difference between its width and the width of the paper's (L^2) norm. -/
theorem exists_damped_weightedVelocityEnergy_le (p : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : V → ℝ,
      weightedVelocityEnergy p (damp g) ≤
        C * weightedVelocityEnergy 0 (fun v => stdMaxwellian 3 v ^ (1 / 103 : ℝ) * g v) := by
  let δ : ℝ := 1 / 40 - 2 / 103
  have hδ : 0 < δ := by norm_num [δ]
  let f := stdMaxwellianPowerRealSchwartz 3 δ hδ
  let Φ := SchwartzMap.smulLeftCLM ℝ (fun v : V => bracket v ^ p) f
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  let D := SchwartzMap.seminorm ℝ 0 0 Φ
  have hD₀ : 0 ≤ D := apply_nonneg _ _
  refine ⟨ENNReal.ofReal ((c ^ (1 / 40 : ℝ))⁻¹ * D), ENNReal.ofReal_ne_top, fun g => ?_⟩
  unfold weightedVelocityEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  have hΦ : Φ v = bracket v ^ p * stdMaxwellian 3 v ^ δ := by
    dsimp only [Φ]
    have hw : (fun v : V => bracket v ^ p).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      fun_prop
    rw [SchwartzMap.smulLeftCLM_apply_apply hw]
    simp only [f, stdMaxwellianPowerRealSchwartz_apply, smul_eq_mul]
  have h1 := SchwartzMap.norm_le_seminorm (𝕜 := ℝ) Φ v
  have hM := (stdMaxwellian_pos v : 0 < stdMaxwellian 3 v)
  rw [hΦ, Real.norm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _)
    (Real.rpow_nonneg hM.le _))] at h1
  have he : Real.exp (-(1 / 160 * ‖v‖ ^ 2)) ^ 2 =
      (c ^ (1 / 40 : ℝ))⁻¹ * stdMaxwellian 3 v ^ (1 / 40 : ℝ) := by
    rw [stdMaxwellian_def, Nat.cast_ofNat, Real.mul_rpow hc.le (Real.exp_nonneg _),
      ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul,
      ← Real.exp_nat_mul, ← Real.exp_mul]
    congr 1
    ring
  have hs : (stdMaxwellian 3 v ^ (1 / 103 : ℝ)) ^ (2 : ℕ) =
      stdMaxwellian 3 v ^ (2 / 103 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
  rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hD₀), Real.rpow_zero, one_mul,
    mul_pow, mul_pow, he, hs]
  apply ENNReal.ofReal_le_ofReal
  have heM : (1 / 40 : ℝ) = δ + 2 / 103 := by norm_num [δ]
  have hpow := (Real.rpow_add hM δ (2 / 103)).symm
  rw [← heM] at hpow
  rw [← hpow]
  calc
    _ = (c ^ (1 / 40 : ℝ))⁻¹ * (bracket v ^ p * stdMaxwellian 3 v ^ δ) *
        stdMaxwellian 3 v ^ (2 / 103 : ℝ) * g v ^ 2 := by ring
    _ ≤ (c ^ (1 / 40 : ℝ))⁻¹ * D * stdMaxwellian 3 v ^ (2 / 103 : ℝ) * g v ^ 2 := by
      gcongr
    _ = _ := by ring

/-- Pass the weighted cancellation estimate to the angular limit. -/
private theorem dampedCancellation_weighted_limit :
    ∀ {K : CollisionKernel 3} {γ : ℝ} (A : ℝ≥0∞),
      (∀ ε ≥ 0, ∀ r ≥ 0, ‖cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε r‖ₑ ≤ A *
        ENNReal.ofReal (r ^ γ)) →
        let c := (2 * Real.pi) ^ (-3 / 2 : ℝ);
        let H := fun v => c * Real.exp (-(39 / 80 * ‖v‖ ^ 2));
        (∀ (v : V), 0 ≤ H v) →
          ∀ ε ≥ 0,
            ∀ {g : V → ℝ},
              let Q := fun v => √(H v);
              let G := (fun g v => Real.exp (-(1 / 160 * ‖v‖ ^ 2)) * g v) g;
              (∀ (v : V), (fun v => √(stdMaxwellian 3 v)) v * g v = Q v * G v) →
                let P := fun v => (fun v => √(stdMaxwellian 3 v)) v * g v;
                let S := fun v w => cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖;
                let T := fun v w => ENNReal.ofReal (‖v - w‖ ^ γ * H v * G w ^ 2);
                ∀ (v w : V), ‖P w * (P v * S v w)‖ₑ ≤ A * (T v w + T w v) := by
  intro K γ A hker c H hH₀ ε hε g Q G hP P S T v w
  have hsq : |Q w * G v| * |Q v * G w| ≤ H v * G w ^ 2 + H w * G v ^ 2 := by
    have he (u : V) (x : ℝ) : |Q u * x| ^ 2 = H u * x ^ 2 := by
      dsimp only [Q]
      rw [sq_abs, mul_pow, Real.sq_sqrt (hH₀ _)]
    nlinarith only [sq_nonneg (|Q w * G v| - |Q v * G w|), he w (G v), he v (G w)]
  have hprod : ‖P w‖ₑ * ‖P v‖ₑ ≤ ENNReal.ofReal (H v * G w ^ 2 + H w * G v ^ 2) := by
    have he (u : V) : P u = Q u * G u := hP u
    simp only [he]
    simp only [← ofReal_norm, Real.norm_eq_abs]
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [abs_mul]; ring) |>.trans hsq)
  rw [enorm_mul (P w) (P v * S v w), enorm_mul (P v) (S v w), ← mul_assoc]
  refine (mul_le_mul' hprod (hker ε hε ‖v - w‖ (norm_nonneg _))).trans_eq ?_
  have hM (u : V) : 0 ≤ H u :=
    hH₀ _
  rw [show T v w + T w v = ENNReal.ofReal
    (‖v - w‖ ^ γ * (H v * G w ^ 2 + H w * G v ^ 2)) by
      dsimp only [T]
      rw [norm_sub_rev w v, ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hM v)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hM w)) (sq_nonneg _))]
      congr 1
      ring]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  ac_rfl

/-- Identify the limit of the cutoff pairings. -/
private theorem dampedCancellation_cutoff_tendsto :
    ∀ {γ : ℝ} (B₀ : ℝ≥0∞),
      (∀ (u : V),
          ∫⁻ (z : V), ENNReal.ofReal (‖z‖ ^ γ * bracket z ^ (0 : ℝ) * bracket (z + u) ^ (0 :
            ℝ) * Real.exp
            (-(39 / 80 * ‖z + u‖ ^ 2))) ≤
            B₀ * ENNReal.ofReal (bracket u ^ (γ + 0))) →
        let c := (2 * Real.pi) ^ (-3 / 2 : ℝ);
        let H := fun v => c * Real.exp (-(39 / 80 * ‖v‖ ^ 2));
        let B := ENNReal.ofReal c * B₀;
        0 ≤ c → ∀ (w : V), ∫⁻ (v : V), ENNReal.ofReal (‖v - w‖ ^ γ * H v) ≤ B * ENNReal.ofReal
          (bracket w ^ γ) := by
  intro γ B₀ hb c H B hc w
  let F (v : V) := ENNReal.ofReal (‖v - w‖ ^ γ * H v)
  change (∫⁻ v, F v) ≤ _
  rw [← lintegral_add_right_eq_self F w]
  have he (z : V) : F (z + w) = ENNReal.ofReal c *
      ENNReal.ofReal (‖z‖ ^ γ * Real.exp (-(39 / 80 * ‖z + w‖ ^ 2))) := by
    rw [← ENNReal.ofReal_mul hc]
    simp only [F, H, add_sub_cancel_right]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  exact mul_le_mul_right (by simpa only [Real.rpow_zero, mul_one, add_zero] using hb w) _

/-- AMUXY's signed cancellation kernel with the Gaussian factors retained. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_damped_mixedCancellation_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ {g : V → ℝ}, Measurable g →
      ‖(∫ w : V, (q w * g w) * ∫ v : V, (q v * g v) *
        cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖)‖ₑ ≤
          D * weightedVelocityEnergy γ (damp g) := by
  obtain ⟨A₀, hA₀⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hker⟩ := hA₀.exists_enorm_cancellationKernel_power_le hK.s_lt_one γ
  obtain ⟨B₀, hB₀, hb⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := V) γ 0 0 (by simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
      using hK.neg_three_lt_gamma) (ρ := 39 / 80) (by norm_num)
  let c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  let H (v : V) := c * Real.exp (-(39 / 80 * ‖v‖ ^ 2))
  let B := ENNReal.ofReal c * B₀
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hB : B ≠ ⊤ := by dsimp only [B]; finiteness
  have hH : Measurable H := by dsimp only [H]; fun_prop
  have hH₀ (v : V) : 0 ≤ H v := mul_nonneg hc (Real.exp_nonneg _)
  have hconv (w : V) : (∫⁻ v, ENNReal.ofReal (‖v - w‖ ^ γ * H v)) ≤
      B * ENNReal.ofReal (bracket w ^ γ) := by
    exact @dampedCancellation_cutoff_tendsto γ B₀ hb hc w
  refine ⟨A * (2 * B), by finiteness, fun ε hε {g} hg => ?_⟩
  let Q (v : V) := Real.sqrt (H v)
  let G := damp g
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hP (v : V) : q v * g v = Q v * G v := by
    dsimp only [Q, G]
    have heH : H v = c * Real.exp (-(39 / 80 * ‖v‖ ^ 2)) := rfl
    rw [← mul_assoc, ← Real.sqrt_sq (Real.exp_nonneg (-(1 / 160 * ‖v‖ ^ 2))),
      ← Real.sqrt_mul (hH₀ _), heH, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add,
      stdMaxwellian_def, Nat.cast_ofNat]
    congr 3
    push_cast
    ring_nf
  let P (v : V) := q v * g v
  let S (v w : V) := cancellationKernel 3 (fun u t => u ^ γ * K.ang t) ε ‖v - w‖
  let T (v w : V) := ENNReal.ofReal (‖v - w‖ ^ γ * H v * G w ^ 2)
  have hT : Measurable (Function.uncurry T) := by
    have hsub : Measurable (fun x : V × V => x.1 - x.2) :=
      measurable_fst.sub measurable_snd
    have hn : Measurable (fun x : V × V => ‖x.1 - x.2‖ ^ γ) :=
      hsub.norm.pow_const γ
    have hm : Measurable (fun x : V × V => H x.1) :=
      hH.comp measurable_fst
    have hg' : Measurable (fun x : V × V => G x.2 ^ 2) :=
      (hG.comp measurable_snd).pow_const _
    have hm' : Measurable (fun x : V × V =>
        ENNReal.ofReal (‖x.1 - x.2‖ ^ γ * H x.1 * G x.2 ^ 2)) := by
      exact ((hn.mul hm).mul hg').ennreal_ofReal
    exact hm'
  have hTflip : Measurable (Function.uncurry fun w v => T v w) := by
    change Measurable (Function.uncurry T ∘ (Prod.swap : V × V → V × V))
    exact hT.comp continuous_swap.measurable
  have hPT (v w : V) : ‖P w * (P v * S v w)‖ₑ ≤ A * (T v w + T w v) := by
    exact @dampedCancellation_weighted_limit K γ A hker hH₀ ε hε g hP v w
  have hsym : (∫⁻ w, ∫⁻ v, T w v) = ∫⁻ w, ∫⁻ v, T v w :=
    lintegral_lintegral_swap (μ := volume) (ν := volume) hT.aemeasurable
  have hslice (w : V) : (∫⁻ v, T v w) ≤
      B * ENNReal.ofReal (bracket w ^ γ * G w ^ 2) := by
    have he (v : V) : T v w =
        ENNReal.ofReal (‖v - w‖ ^ γ * H v) * ENNReal.ofReal (G w ^ 2) := by
      have hm : 0 ≤ H v := hH₀ _
      exact ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hm)
    simp_rw [he]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← mul_assoc]
    exact mul_le_mul_left (hconv w) _
  calc
    _ = ‖(∫ w, ∫ v, P w * (P v * S v w))‖ₑ := by simp_rw [integral_const_mul]; rfl
    _ ≤ ∫⁻ w, ∫⁻ v, ‖P w * (P v * S v w)‖ₑ := by
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _)
    _ ≤ ∫⁻ w, ∫⁻ v, A * (T v w + T w v) :=
      lintegral_mono fun w => lintegral_mono fun v => hPT v w
    _ ≤ _ := by
      have h₁ (w : V) : Measurable (fun v => T v w) := hT.of_uncurry_right
      have hI : Measurable (fun w : V => ∫⁻ v : V, T v w ∂volume) :=
        hTflip.lintegral_prod_right'
      simp_rw [lintegral_const_mul' _ _ hA, lintegral_add_left (h₁ _)]
      rw [lintegral_add_left hI, ← hsym, ← two_mul]
      rw [hsym, mul_assoc]
      apply mul_le_mul_right
      rw [mul_assoc 2]
      apply mul_le_mul_right
      unfold weightedVelocityEnergy
      rw [← lintegral_const_mul' _ _ hB]
      exact lintegral_mono hslice

end KineticTheory.Boltzmann.AMUXY.JFA

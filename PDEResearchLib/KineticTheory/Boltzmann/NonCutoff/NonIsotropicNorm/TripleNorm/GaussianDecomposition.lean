import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.Perturbation

/-!
# The quartic Gaussian decomposition

The choice of order four in AMUXY JFA (2012), Lemma 3.6, used to split
the perturbation pairing in Section 3.3.
-/

open MeasureTheory Metric
open scoped ENNReal Real RealInnerProductSpace NNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- Equal powers of the two Maxwellians satisfy detailed balance.
This identifies the terms with a common Maxwellian factor on both inputs. -/
theorem stdMaxwellian_rpow_mul_post (v vs σ : Vel d) (hσ : ‖σ‖ = 1) (a : ℝ) :
    stdMaxwellian d (postVel v vs σ) ^ a * stdMaxwellian d (postVelStar v vs σ) ^ a =
      stdMaxwellian d v ^ a * stdMaxwellian d vs ^ a := by
  have hw (v : Vel d) : 0 ≤ stdMaxwellian d v := (stdMaxwellian_pos v).le
  have he := congrArg (fun x : ℝ => x ^ (2 : ℕ)) (sqrt_stdMaxwellian_mul_post v vs σ hσ)
  simp only [mul_pow, Real.sq_sqrt (hw _)] at he
  rw [← Real.mul_rpow (hw _) (hw _), ← Real.mul_rpow (hw _) (hw _), he]

/-- A fixed-order instance of AMUXY JFA (2012), Lemma 3.6. The first
polynomial contains a fourth-order difference. In the remainder each
term contains an equal power of the two Maxwellians and an additional
positive power on the first velocity. -/
theorem sqrt_stdMaxwellian_eq_quartic_difference_add (v vs : Vel d) :
    let A := stdMaxwellian d vs ^ (1 / 20 : ℝ)
    let B := stdMaxwellian d v ^ (1 / 20 : ℝ)
    Real.sqrt (stdMaxwellian d vs) =
      (A - B) ^ 4 * (A ^ 6 + 4 * A ^ 5 * B + 10 * A ^ 4 * B ^ 2 +
        20 * A ^ 3 * B ^ 3 + 35 * A ^ 2 * B ^ 4 + 56 * A * B ^ 5) +
      (84 * (A * B) ^ 4 * B ^ 2 - 216 * (A * B) ^ 3 * B ^ 4 +
        189 * (A * B) ^ 2 * B ^ 6 - 56 * (A * B) * B ^ 8) := by
  let A := stdMaxwellian d vs ^ (1 / 20 : ℝ)
  let B := stdMaxwellian d v ^ (1 / 20 : ℝ)
  have he : A ^ 10 = Real.sqrt (stdMaxwellian d vs) := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (stdMaxwellian_pos vs).le, Real.sqrt_eq_rpow]
    norm_num
  change Real.sqrt (stdMaxwellian d vs) =
    (A - B) ^ 4 * (A ^ 6 + 4 * A ^ 5 * B + 10 * A ^ 4 * B ^ 2 +
      20 * A ^ 3 * B ^ 3 + 35 * A ^ 2 * B ^ 4 + 56 * A * B ^ 5) +
    (84 * (A * B) ^ 4 * B ^ 2 - 216 * (A * B) ^ 3 * B ^ 4 +
      189 * (A * B) ^ 2 * B ^ 6 - 56 * (A * B) * B ^ 8)
  rw [← he]
  ring

/-- Positive powers of the standard Maxwellian are globally Lipschitz. -/
theorem exists_lipschitzWith_stdMaxwellian_rpow {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ≥0, LipschitzWith C (fun v : Vel d => stdMaxwellian d v ^ a) := by
  let c := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let m (v : Vel d) := c * Real.exp (-(a / 2) * ‖v‖ ^ 2)
  have hm (v : Vel d) : stdMaxwellian d v ^ a = m v := by
    rw [stdMaxwellian_def, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    change c * Real.exp (-‖v‖ ^ 2 / 2 * a) = c * Real.exp (-(a / 2) * ‖v‖ ^ 2)
    rw [show -‖v‖ ^ 2 / 2 * a = -(a / 2) * ‖v‖ ^ 2 by ring]
  have hd (v : Vel d) : HasFDerivAt m
      ((c * Real.exp (-(a / 2) * ‖v‖ ^ 2)) •
        (-(a / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ v))) v := by
    have h := ((hasFDerivAt_id v).norm_sq.const_mul (-(a / 2 : ℝ))).exp.const_mul c
    simpa only [m, id_eq, ContinuousLinearMap.comp_id, two_smul, two_nsmul, smul_add,
      smul_smul, mul_assoc] using h
  refine ⟨(c * (a + 2)).toNNReal, ?_⟩
  simp_rw [hm]
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun v => (hd v).differentiableAt)
  intro v
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), (hd v).fderiv]
  have hv : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  have hE : 1 + (a / 2) * ‖v‖ ^ 2 ≤ Real.exp ((a / 2) * ‖v‖ ^ 2) :=
    by simpa only [add_comm] using Real.add_one_le_exp ((a / 2) * ‖v‖ ^ 2)
  have hbounded : a * ‖v‖ * Real.exp (-(a / 2) * ‖v‖ ^ 2) ≤ a + 2 := by
    have hp := Real.exp_pos ((a / 2) * ‖v‖ ^ 2)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hp]
    have he := mul_le_mul_of_nonneg_left hE (show 0 ≤ a + 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hv ha.le, sq_nonneg a, sq_nonneg ‖v‖,
      mul_nonneg (sq_nonneg a) (sq_nonneg ‖v‖)]
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg (Real.exp_pos _).le, abs_neg, abs_of_nonneg (show 0 ≤ a / 2 by positivity),
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), innerSL_apply_norm]
  calc
    _ = c * (a * ‖v‖ * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbounded hc

/-- The difference of two values of a positive Maxwellian power is
bounded both by the displacement and by a constant. -/
theorem exists_abs_stdMaxwellian_rpow_sub_le_min {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v w : Vel d,
      |stdMaxwellian d w ^ a - stdMaxwellian d v ^ a| ≤ L * min ‖w - v‖ 1 := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_stdMaxwellian_rpow (d := d) ha
  let M := ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ a
  have hM : 0 ≤ M := by unfold M; positivity
  have hm (v : Vel d) : stdMaxwellian d v ^ a ≤ M := by
    unfold M
    apply Real.rpow_le_rpow (stdMaxwellian_pos v).le _ ha.le
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖v‖]))
  let L := max (C : ℝ) (2 * M)
  have hL : 0 ≤ L := (NNReal.coe_nonneg C).trans (le_max_left _ _)
  refine ⟨L, hL, fun v w => ?_⟩
  rw [mul_min_of_nonneg _ _ hL, mul_one]
  refine le_min ?_ ?_
  · have he := hC.dist_le_mul w v
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith [hm v, hm w, Real.rpow_nonneg (stdMaxwellian_pos v).le a,
      Real.rpow_nonneg (stdMaxwellian_pos w).le a]

/-- The change of the fourth-order Gaussian difference retains three
powers of the relative velocity and one of the collision displacement. -/
theorem exists_abs_maxwellian_rpow_sub_pow_four_post_sub_le {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v vs : Vel d, ∀ σ : sphere (0 : Vel d) 1,
      |(stdMaxwellian d (postVel v vs σ) ^ a - stdMaxwellian d (postVelStar v vs σ) ^ a) ^ 4 -
        (stdMaxwellian d v ^ a - stdMaxwellian d vs ^ a) ^ 4| ≤
        L * (min ‖v - vs‖ 1) ^ 3 * min ‖postVel v vs σ - v‖ 1 := by
  obtain ⟨L, hL, hb⟩ := exists_abs_stdMaxwellian_rpow_sub_le_min (d := d) ha
  refine ⟨8 * L ^ 4, by positivity, fun v vs σ => ?_⟩
  let m (v : Vel d) := stdMaxwellian d v ^ a
  let w := postVel v vs σ
  let ws := postVelStar v vs σ
  let R := min ‖v - vs‖ 1
  let T := min ‖w - v‖ 1
  let x := m w - m ws
  let y := m v - m vs
  have hpost : ‖w - ws‖ = ‖v - vs‖ :=
    norm_postVel_sub_postVelStar (norm_eq_of_mem_sphere σ)
  have hdis : ‖ws - vs‖ = ‖w - v‖ := by
    unfold ws w
    rw [postVelStar_sub_self, norm_neg]
  have hxy : |x - y| ≤ 2 * L * T := by
    have he : x - y = (m w - m v) - (m ws - m vs) := by unfold x y; ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    have h₁ := hb v w
    have h₂ := hb vs ws
    rw [hdis] at h₂
    change |m w - m v| ≤ L * T at h₁
    change |m ws - m vs| ≤ L * T at h₂
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hmax : max |x| |y| ≤ L * R := by
    apply max_le
    · have he := hb ws w
      rwa [hpost] at he
    · exact hb vs v
  have hR : 0 ≤ R := le_min (norm_nonneg _) zero_le_one
  have hT : 0 ≤ T := le_min (norm_nonneg _) zero_le_one
  change |x ^ 4 - y ^ 4| ≤ 8 * L ^ 4 * R ^ 3 * T
  refine (abs_pow_sub_pow_le (a := x) (b := y) (n := 4)).trans ?_
  norm_num
  calc
    _ ≤ (2 * L * T) * 4 * (L * R) ^ 3 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hxy (by norm_num)
      · exact pow_le_pow_left₀ ((abs_nonneg x).trans (le_max_left _ _)) hmax _
      · positivity
      · positivity
    _ = _ := by ring

/-- The fourth-order Maxwellian difference removes four powers of the
relative-velocity singularity in (3.4). -/
theorem exists_kineticPower_mul_stdMaxwellian_rpow_sub_pow_four_le
    {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v vs : Vel d, v ≠ vs →
      ‖v - vs‖ ^ γ * (stdMaxwellian d v ^ a - stdMaxwellian d vs ^ a) ^ 4 ≤
        C * ‖v - vs‖ ^ (γ + 4) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_stdMaxwellian_rpow (d := d) ha
  refine ⟨(L : ℝ) ^ 4, by positivity, fun v vs hne => ?_⟩
  have hdiff := hL.dist_le_mul v vs
  rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm] at hdiff
  have hp := pow_le_pow_left₀ (abs_nonneg _) hdiff 4
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul, ←
    show (4 : ℕ) = 2 * 2 by decide, mul_pow] at hp
  refine (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [← Real.rpow_natCast ‖v - vs‖ 4, mul_left_comm, ← Real.rpow_add
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  norm_num

/-- An ordered pair of velocities. -/
local notation "P" => (Vel d × Vel d)
/-- Local notation for `(P × sphere (0 : Vel d) 1)`. -/
local notation "Z" => (P × sphere (0 : Vel d) 1)

/-- Equal Maxwellian powers on the two inputs turn the gain-minus-loss
remainder of Lemma 3.6 into a cutoff weak collision. This is the change
of variables in equation (3.5). -/
theorem integral_perturbationInputDifference_mul_maxwellian_eq_cutoff_weakCollision
    (K : CollisionKernel d) (hk : Measurable K.kin) (hb : Measurable K.ang)
    (a : ℝ) {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hloss : Integrable (fun x : Z =>
      (stdMaxwellian d x.1.2 ^ a * f x.1.2) *
        (stdMaxwellian d x.1.1 ^ a * g x.1.1) * h x.1.1) K.collisionMeasure)
    (hgain : Integrable (fun x : Z =>
      (stdMaxwellian d (postVelStar x.1.1 x.1.2 x.2) ^ a *
        f (postVelStar x.1.1 x.1.2 x.2)) *
        (stdMaxwellian d (postVel x.1.1 x.1.2 x.2) ^ a *
          g (postVel x.1.1 x.1.2 x.2)) * h x.1.1) K.collisionMeasure) :
    (∫ x : Z, perturbationInputDifference f g (collisionPair x) *
      (stdMaxwellian d x.1.2 ^ a * stdMaxwellian d x.1.1 ^ a * h x.1.1)
      ∂K.collisionMeasure) =
      Cutoff.weakCollision K (fun v => stdMaxwellian d v ^ a * f v)
        (fun v => stdMaxwellian d v ^ a * g v) h := by
  let F (v : Vel d) := stdMaxwellian d v ^ a * f v
  let G (v : Vel d) := stdMaxwellian d v ^ a * g v
  let A (p : P × P) := F p.2.2 * G p.2.1 * h p.1.1
  let L (p : P × P) := F p.1.2 * G p.1.1 * h p.1.1
  have hμ : Continuous (stdMaxwellian d) := continuous_maxwellian
  have hpow : Continuous (fun v : Vel d => stdMaxwellian d v ^ a) :=
    hμ.rpow_const fun v => Or.inl (stdMaxwellian_pos v).ne'
  have hA : Measurable A := by unfold A F G; fun_prop
  have hgain' : Integrable (fun x : Z => A (collisionPair x).swap) K.collisionMeasure :=
    (integrable_comp_collisionPair_iff K hk hb hA.stronglyMeasurable).mp hgain
  have hEq (x : Z) :
      perturbationInputDifference f g (collisionPair x) *
        (stdMaxwellian d x.1.2 ^ a * stdMaxwellian d x.1.1 ^ a * h x.1.1) =
        A (collisionPair x) - L (collisionPair x) := by
    have he := stdMaxwellian_rpow_mul_post x.1.1 x.1.2 x.2 (norm_eq_of_mem_sphere x.2) a
    unfold A L F G perturbationInputDifference collisionPair
    dsimp only
    calc
      _ = (f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) *
          ((stdMaxwellian d x.1.1 ^ a * stdMaxwellian d x.1.2 ^ a) * h x.1.1) -
          (stdMaxwellian d x.1.2 ^ a * f x.1.2) *
            (stdMaxwellian d x.1.1 ^ a * g x.1.1) * h x.1.1 := by ring
      _ = _ := by rw [← he]; ring
  calc
    _ = ∫ x : Z, A (collisionPair x) - L (collisionPair x) ∂K.collisionMeasure :=
      integral_congr_ae (ae_of_all _ hEq)
    _ = ∫ x : Z, A (collisionPair x).swap - L (collisionPair x) ∂K.collisionMeasure := by
      rw [integral_sub (show Integrable (fun x : Z => A (collisionPair x)) _ from hgain)
        (show Integrable (fun x : Z => L (collisionPair x)) _ from hloss),
        integral_sub hgain' (show Integrable (fun x : Z => L (collisionPair x)) _ from hloss),
        integral_comp_collisionPair_eq K hk hb hA.stronglyMeasurable]
    _ = _ := by
      rw [integral_collisionMeasure K hk hb]
      have hI : Integrable (fun x : Z => K.B (x.1.1 - x.1.2) x.2 •
          (A (collisionPair x).swap - L (collisionPair x)))
          ((volume.prod volume).prod (sphereMeasure d)) :=
        (integrable_collisionMeasure_iff K hk hb).mp (hgain'.sub hloss)
      rw [← integral_integral_integral_eq_integral_prod hI]
      unfold Cutoff.weakCollision
      refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs =>
        integral_congr_ae (ae_of_all _ fun σ => ?_)))
      simp only [A, L, Prod.fst_swap, Prod.snd_swap, collisionPair, F, G, smul_eq_mul]
      ring

end KineticTheory.Boltzmann

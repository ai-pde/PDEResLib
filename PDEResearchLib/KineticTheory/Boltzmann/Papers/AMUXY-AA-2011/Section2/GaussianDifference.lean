import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Section2.ClippedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Density.ComponentNorm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Leibniz.MaxwellianDerivatives
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicSobolev
/-! # The integrable Gaussian difference in AA Proposition 2.4 -/
open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "P" => V × V
local notation "Z" => P × sphere (0 : V) 1
local notation "m" => stdMaxwellianPowerRealSchwartz 3 (1 / 4) (by norm_num)
local notation "Qhalf" => fun v : V => stdMaxwellian 3 v ^ (1 / 2 : ℝ)
local notation "E" => fun (K : CollisionKernel 3) (f : V → ℝ) =>
  nonIsotropicEnergy K f ^ (1 / 2 : ℝ)
/-- The (D_1) integrand after the Gaussian correction is split into two
terms. Both the Gaussian and the test have a collision difference. -/
def gaussianDifferenceIntegrand (f g u : V → ℝ) (p : P × P) : ℝ :=
  (Qhalf p.1.2 - Qhalf p.2.2) * f p.2.2 * g p.2.1 * (u p.1.1 - u p.2.1)
/-- Pre/post exchange for a nonnegative collision-pair integrand. -/
private theorem lintegral_swapCollisionPairs {K : CollisionKernel 3} (hk : Measurable K.kin)
    (hb : Measurable K.ang) {F : P × P → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Z, F (collisionPair x).swap ∂K.collisionMeasure) =
      ∫⁻ x : Z, F (collisionPair x) ∂K.collisionMeasure := by
  change (∫⁻ x : Z, F ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) = _
  rw [← lintegral_map hF (continuous_swap.comp continuous_collisionPair).measurable,
    ← map_collisionPair_eq K hk hb, lintegral_map hF continuous_collisionPair.measurable]
/-- The quarter power squares to the half-power Maxwellian. -/
private theorem quarterGaussian_sq (v : V) : m v ^ 2 = Qhalf v := by
  rw [stdMaxwellianPowerRealSchwartz_apply, ← Real.rpow_two,
    ← Real.rpow_mul (stdMaxwellian_pos v).le]
  norm_num
/-- The square of the difference of the quarter-power Gaussian is
bounded by the clipped displacement. -/
private theorem exists_quarterGaussian_difference_sq_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v w : V,
      (m w - m v) ^ 2 ≤ B * min (‖w - v‖ ^ 2) 1 := by
  let M : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 m, apply_nonneg _ _⟩
  let D := SchwartzMap.fderivCLM ℝ V ℝ m
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 D, apply_nonneg _ _⟩
  have hL : LipschitzWith L (m : V → ℝ) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (SchwartzMap.differentiable m) ?_
    intro v
    change ‖D v‖₊ ≤ L
    exact_mod_cast (SchwartzMap.norm_le_seminorm ℝ D v)
  let B := max ((L : ℝ) ^ 2) ((2 * (M : ℝ)) ^ 2)
  refine ⟨B, le_max_of_le_left (sq_nonneg _), fun v w => ?_⟩
  exact sq_velocityDifference_le (q := fun z : Phase => m z.2) (A := M)
    (fun z => by
      rw [← Real.norm_eq_abs]
      exact SchwartzMap.norm_le_seminorm ℝ m z.2) (fun _ => hL) 0 v w
/-- The first square in the Cauchy–Schwarz estimate for (D_1). -/
private theorem exists_gaussianDifference_input_sq_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hhard : HardPotential s γ) (hk : Measurable K.kin) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (((m (collisionPair x).1.2 - m (collisionPair x).2.2) *
        f (collisionPair x).2.2 * g (collisionPair x).2.1) ^ 2) ∂K.collisionMeasure) ≤
        A * weightedVelocityEnergy (γ + 2 * s) g * weightedVelocityEnergy (γ + 2 * s) f := by
  obtain ⟨B, hB, hDiff⟩ := exists_quarterGaussian_difference_sq_le
  obtain ⟨A, hA, hClipped⟩ := exists_lintegral_clipped_pair_le hK hhard
  refine ⟨ENNReal.ofReal B * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,
    fun {f g} hf hg => ?_⟩
  let F (p : P × P) := ENNReal.ofReal (((m p.1.2 - m p.2.2) * f p.2.2 * g p.2.1) ^ 2)
  have hF : Measurable F := by unfold F; fun_prop
  change (∫⁻ x, F (collisionPair x) ∂K.collisionMeasure) ≤ _
  rw [← lintegral_swapCollisionPairs hk hK.measurable_angular hF]
  have he (x : Z) : F (collisionPair x).swap ≤ ENNReal.ofReal B *
      ENNReal.ofReal (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        g x.1.1 ^ 2 * f x.1.2 ^ 2) := by
    rw [← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have h := hDiff (postVelStar x.1.1 x.1.2 x.2) x.1.2
    rw [norm_sub_rev, postVelStar_sub_self, norm_neg, sub_sq_comm] at h
    dsimp only [F, collisionPair, Prod.fst_swap, Prod.snd_swap]
    rw [mul_pow, mul_pow]
    calc
      _ ≤ B * min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * f x.1.2 ^ 2 * g x.1.1 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
          (sq_nonneg (f x.1.2))) (sq_nonneg (g x.1.1))
      _ = _ := by ring
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_right (hClipped hf hg) _).trans_eq (by ring)
/-- The second square in the Cauchy–Schwarz estimate for (D_1). -/
private theorem exists_gaussianDifference_test_sq_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {u : V → ℝ}, Measurable u → nonIsotropicEnergy K u ≠ ⊤ →
      (∫⁻ x : Z, ENNReal.ofReal (((m (collisionPair x).1.2 + m (collisionPair x).2.2) *
        (u (collisionPair x).1.1 - u (collisionPair x).2.1)) ^ 2) ∂K.collisionMeasure) ≤
        B * nonIsotropicEnergy K u := by
  obtain ⟨B, hB, hBg⟩ := hK.exists_collisionDifferenceEnergyWith_maxwellianPower_le
    (ρ := 1 / 2) (by norm_num)
  refine ⟨4 * B, by finiteness, fun {u} hu huE => ?_⟩
  let F (p : P × P) := ENNReal.ofReal (Qhalf p.1.2 * (u p.2.1 - u p.1.1) ^ 2)
  have hF : Measurable F := by unfold F; simp only [stdMaxwellian_def]; fun_prop
  have h (x : Z) : ENNReal.ofReal (((m (collisionPair x).1.2 + m (collisionPair x).2.2) *
      (u (collisionPair x).1.1 - u (collisionPair x).2.1)) ^ 2) ≤
      2 * (F (collisionPair x) + F (collisionPair x).swap) := by
    have hq (v : V) : 0 ≤ Qhalf v := Real.rpow_nonneg (stdMaxwellian_pos v).le _
    simp only [F, Prod.fst_swap, Prod.snd_swap, ← ENNReal.ofReal_add
      (mul_nonneg (hq (collisionPair x).1.2) (sq_nonneg _))
      (mul_nonneg (hq (collisionPair x).2.2) (sq_nonneg _)),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have H (a b : ℝ) : (a + b) ^ 2 ≤ (2 : ℝ) * (a ^ 2 + b ^ 2) :=
      by nlinarith [sq_nonneg (a - b)]
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (H _ _) (sq_nonneg _)).trans_eq ?_
    rw [quarterGaussian_sq, quarterGaussian_sq]
    ring
  refine (lintegral_mono h).trans ?_
  have hFC : Measurable (fun x : Z => F (collisionPair x)) :=
    hF.comp continuous_collisionPair.measurable
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left hFC,
    lintegral_swapCollisionPairs hk hK.measurable_angular hF, ← two_mul]
  change 2 * (2 * collisionDifferenceEnergyWith K Qhalf u) ≤ _
  exact (mul_le_mul_right (mul_le_mul_right (hBg hu huE) _) _).trans_eq (by ring)
/-- The (D_1) term is absolutely integrable, with a bound uniform over
angular truncations, by the clipped pair moment and Proposition 2.2. -/
theorem exists_gaussianDifferenceMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin) :
    let L (f : V → ℝ) := weightedVelocityEnergy (γ + 2 * s) f ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      nonIsotropicEnergy K u ≠ ⊤ →
      (∫⁻ x : Z, ‖gaussianDifferenceIntegrand f g u (collisionPair x)‖ₑ
        ∂K.collisionMeasure) ≤ C * L f * L g * E K u := by
  intro L
  obtain ⟨A, hA, hInput⟩ := exists_gaussianDifference_input_sq_le hK hhard hk
  obtain ⟨B, hB, hTest⟩ := exists_gaussianDifference_test_sq_le hK hk
  let C := A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB), fun {f g u} hf hg hu huE => ?_⟩
  let F (p : P × P) := (m p.1.2 - m p.2.2) * f p.2.2 * g p.2.1
  let G (p : P × P) := (m p.1.2 + m p.2.2) * (u p.1.1 - u p.2.1)
  have hF : Measurable (F ∘ collisionPair) := by unfold F; fun_prop
  have hG : Measurable (G ∘ collisionPair) := by unfold G; fun_prop
  have he (x : Z) : gaussianDifferenceIntegrand f g u (collisionPair x) =
      F (collisionPair x) * G (collisionPair x) := by
    unfold gaussianDifferenceIntegrand F G
    rw [← quarterGaussian_sq, ← quarterGaussian_sq]
    ring
  simp_rw [he, enorm_mul]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq K.collisionMeasure Real.HolderConjugate.two_two
    hF.enorm.aemeasurable hG.enorm.aemeasurable
  refine h.trans ?_
  have hg₂ (a : ℝ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  simp_rw [hg₂]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (hInput hf hg) (by norm_num))
    (ENNReal.rpow_le_rpow (hTest hu huE) (by norm_num))).trans_eq ?_
  simp only [C, L, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  ring
/-- The product of the two jumps with both inputs at incoming velocity. -/
def backgroundDifferenceIntegrand (b f g u : V → ℝ) (p : P × P) : ℝ :=
  f p.1.2 * g p.1.1 * ((b p.2.2 - b p.1.2) * (u p.2.1 - u p.1.1))
/-- The Gaussian controls a strictly faster decaying exponential profile. -/
theorem backgroundGaussian_le_quarterMaxwellian {a : ℝ} (ha : 1 / 8 ≤ a) (v : V) :
    backgroundGaussian a v ≤ (2 * Real.pi) ^ (3 / 8 : ℝ) * m v := by
  rw [stdMaxwellianPowerRealSchwartz_apply, stdMaxwellian_def,
    Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.rpow_mul (by positivity),
    ← Real.exp_mul, ← mul_assoc, ← Real.rpow_add (by positivity)]
  have hExp : (3 / 8 : ℝ) + -((3 : ℕ) : ℝ) / 2 * (1 / 4) = 0 := by norm_num
  rw [hExp, Real.rpow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖v‖)]
/-- The differentiated Maxwellian correction has the same clipped
relative moment estimate as the undifferentiated one. -/
theorem exists_backgroundDifferenceMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) (hk : Measurable K.kin)
    (dirs : List V) :
    let b := maxwellianDerivative dirs
    let L (f : V → ℝ) := weightedVelocityEnergy (γ + 2 * s) f ^ (1 / 2 : ℝ)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f g u : V → ℝ}, Measurable f → Measurable g → Measurable u →
      nonIsotropicEnergy K u ≠ ⊤ →
      (∫⁻ x : Z, ‖backgroundDifferenceIntegrand b f g u (collisionPair x)‖ₑ
        ∂K.collisionMeasure) ≤ C * L f * L g * E K u := by
  intro b L
  obtain ⟨A, hA, hAmp, hDeriv⟩ := exists_maxwellianDerivative_bounds dirs
  obtain ⟨B, hB, hClipped⟩ := exists_lintegral_clipped_pair_le hK hhard
  obtain ⟨T, hT, hTest⟩ := exists_gaussianDifference_test_sq_le hK hk
  let a := A * Real.exp 1 * (2 * Real.pi) ^ (3 / 8 : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨ENNReal.ofReal a * B ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ), by finiteness,
    fun {f g u} hf hg hu huE => ?_⟩
  let F (x : Z) := min ‖(collisionPair x).2.1 - x.1.1‖ 1 * f x.1.2 * g x.1.1
  let G (x : Z) :=
    (m x.1.2 + m (collisionPair x).2.2) * (u x.1.1 - u (collisionPair x).2.1)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hPosMin (x : Z) : 0 ≤ min ‖(collisionPair x).2.1 - x.1.1‖ 1 :=
    le_min (norm_nonneg _) zero_le_one
  have he (x : Z) : ‖backgroundDifferenceIntegrand b f g u (collisionPair x)‖ₑ ≤
      ENNReal.ofReal a * (‖F x‖ₑ * ‖G x‖ₑ) := by
    simp only [← ofReal_norm, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (norm_nonneg (F x))]
    apply ENNReal.ofReal_le_ofReal
    have hGeom : ‖(collisionPair x).2.2 - x.1.2‖ = ‖(collisionPair x).2.1 - x.1.1‖ := by
      simp only [collisionPair, postVelStar_sub_self, norm_neg]
    have h := gaussianProfile_sub_le_min hA hAmp hDeriv x.1.2 (collisionPair x).2.2
    rw [hGeom] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (add_le_add (backgroundGaussian_le_quarterMaxwellian (by norm_num) _)
        (backgroundGaussian_le_quarterMaxwellian (by norm_num) _)) (by positivity))
    rw [← mul_add, ← mul_assoc, mul_right_comm (A * Real.exp 1)] at h'
    have hna (v : V) : 0 ≤ m v := by
      rw [stdMaxwellianPowerRealSchwartz_apply]
      exact Real.rpow_nonneg (stdMaxwellian_pos v).le _
    simp only [backgroundDifferenceIntegrand, F, G, norm_mul,
      Real.norm_of_nonneg (hPosMin x), Real.norm_of_nonneg (add_nonneg (hna _) (hna _))]
    rw [norm_sub_rev (u x.1.1)]
    calc
      _ ≤ ‖f x.1.2‖ * ‖g x.1.1‖ *
          ((a * min ‖(collisionPair x).2.1 - x.1.1‖ 1 *
            (m x.1.2 + m (collisionPair x).2.2)) * ‖u (collisionPair x).2.1 - u x.1.1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq K.collisionMeasure Real.HolderConjugate.two_two
    hF.enorm.aemeasurable hG.enorm.aemeasurable
  have hSq (r : ℝ) : ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  simp only [Pi.mul_apply, hSq] at hCS
  refine (mul_le_mul' le_rfl hCS).trans ?_
  have hF₂ : (∫⁻ x : Z, ENNReal.ofReal (F x ^ 2) ∂K.collisionMeasure) ≤
      B * weightedVelocityEnergy (γ + 2 * s) g * weightedVelocityEnergy (γ + 2 * s) f := by
    refine (le_of_eq (lintegral_congr fun x => ?_)).trans (hClipped hf hg)
    dsimp only [F, collisionPair]
    congr 1
    set r := ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖
    have hr : 0 ≤ r := norm_nonneg _
    rw [mul_pow, mul_pow]
    by_cases h : r ≤ 1
    · rw [min_eq_left h, min_eq_left (pow_le_one₀ hr h)]
      ring
    · have hr' : 1 ≤ r := le_of_not_ge h
      rw [min_eq_right hr', min_eq_right (one_le_pow₀ hr'), one_pow]
      ring
  have hup := ENNReal.rpow_le_rpow hF₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htest := ENNReal.rpow_le_rpow (hTest hu huE) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hup htest
  change _ ≤ ENNReal.ofReal a * B ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) * L f * L g * E K u
  calc
    _ ≤ ENNReal.ofReal a * ((B ^ (1 / 2 : ℝ) * L g * L f) * (T ^ (1 / 2 : ℝ) * E K u)) :=
      mul_le_mul' le_rfl (mul_le_mul' hup htest)
    _ = _ := by ring
end KineticTheory.Boltzmann.AMUXY.AA

import
PDEResLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.KineticRegularization

/-!
# Gaussian redistribution in the perturbation estimate

The Cauchy–Schwarz step on p. 955 of AMUXY JFA (2012) moves a quarter power
of the Maxwellian to the input difference and splits the kinetic weight
between the two squared factors.
-/

open MeasureTheory Metric PDEResLib
open scoped ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The standard Maxwellian in dimension `d`. -/
local notation "M" => stdMaxwellian d

/-- The fourth root of the standard Maxwellian. -/
local notation "q₄" => (fun v : Vel d ↦ Real.sqrt (Real.sqrt (stdMaxwellian d v)))

/-- An ordered pair of velocities. -/
local notation "P" => (Vel d × Vel d)

/-- Local notation for `(P × sphere (0 : Vel d) 1)`. -/
local notation "Z" => (P × sphere (0 : Vel d) 1)

/-- The test difference after one quarter power of the Maxwellian is
moved to the input side of Cauchy–Schwarz. -/
def quarterMaxwellianTestDifference (h : Vel d → ℝ) (p : P × P) : ℝ :=
  q₄ p.1.2 * h p.1.1 - q₄ p.2.2 * h p.2.1

/-- The difference of the quarter-Maxwellian on the second particle,
multiplied by the test on the first particle. -/
def quarterMaxwellianDifferenceMul (h : Vel d → ℝ) (p : P × P) : ℝ :=
  (q₄ p.1.2 - q₄ p.2.2) * h p.1.1

/-- `perturbationTest h p.1 - perturbationTest h p.2` equals `q₄ p.2.2 *
quarterMaxwellianTestDifference h p + q₄ p.1.2 * quarterMaxwellianDifferenceMul h p`. -/
theorem perturbationTest_sub_eq_quarterMaxwellian (h : Vel d → ℝ) (p : P × P) :
    perturbationTest h p.1 - perturbationTest h p.2 =
      q₄ p.2.2 * quarterMaxwellianTestDifference h p +
        q₄ p.1.2 * quarterMaxwellianDifferenceMul h p := by
  unfold perturbationTest quarterMaxwellianTestDifference quarterMaxwellianDifferenceMul
  have h₁ : q₄ p.1.2 ^ 2 = Real.sqrt (M p.1.2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h₂ : q₄ p.2.2 ^ 2 = Real.sqrt (M p.2.2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  dsimp only at h₁ h₂ ⊢
  calc
    _ = q₄ p.1.2 ^ 2 * h p.1.1 - q₄ p.2.2 ^ 2 * h p.2.1 := by rw [h₁, h₂]
    _ = _ := by dsimp only; ring

/-- The input energy after Gaussian redistribution, with the additional
radial weight placed on the kinetic factor. -/
def gaussianWeightedInputEnergy (K : CollisionKernel d) (w : ℝ → ℝ) (f g : Vel d → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * Real.sqrt (M x.1.2) *
    perturbationInputDifference f g (collisionPair x) ^ 2) ∂K.collisionMeasure

/-- The weighted input square splits after inserting a multiplier and its square. -/
theorem lintegral_weighted_perturbationInputDifference_sq_le (K : CollisionKernel d)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ r ≥ 0, 0 ≤ w r)
    {q m : Vel d → ℝ} (hq : Measurable q) (hm : Measurable m)
    (hqm : ∀ v, q v ^ 2 = m v)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let F (v : Vel d) := q v * f v
    (∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * (m x.1.2) ^ 2 *
      perturbationInputDifference f g (collisionPair x) ^ 2) ∂K.collisionMeasure) ≤ 3 *
      ((∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * m x.1.2 *
        ((F (postVelStar x.1.1 x.1.2 x.2) - F x.1.2) * g x.1.1) ^ 2)
        ∂K.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * m x.1.2 *
        (F (postVelStar x.1.1 x.1.2 x.2) * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)) ^ 2)
        ∂K.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * m x.1.2 *
        ((q x.1.2 - q (postVelStar x.1.1 x.1.2 x.2)) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
        ∂K.collisionMeasure)) := by
  dsimp only
  let F (v : Vel d) := q v * f v
  let W (x : Z) := w ‖x.1.1 - x.1.2‖ * m x.1.2
  let A (x : Z) := (F (postVelStar x.1.1 x.1.2 x.2) - F x.1.2) * g x.1.1
  let B (x : Z) := F (postVelStar x.1.1 x.1.2 x.2) *
    (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)
  let C (x : Z) := (q x.1.2 - q (postVelStar x.1.1 x.1.2 x.2)) *
    f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)
  let a (x : Z) := ENNReal.ofReal (W x * A x ^ 2)
  let b (x : Z) := ENNReal.ofReal (W x * B x ^ 2)
  let c (x : Z) := ENNReal.ofReal (W x * C x ^ 2)
  have hW : Measurable W := by unfold W; fun_prop
  have ha : Measurable a := by unfold a A F; fun_prop
  have hb : Measurable b := by unfold b B F; fun_prop
  have hc : Measurable c := by unfold c C; fun_prop
  calc
    _ ≤ ∫⁻ x : Z, 3 * (a x + b x + c x) ∂K.collisionMeasure := by
      apply lintegral_mono
      intro x
      have hW₀ : 0 ≤ W x := mul_nonneg (hw₀ _ (norm_nonneg _)) (by rw [← hqm]; exact sq_nonneg _)
      have hA₀ : 0 ≤ W x * A x ^ 2 := mul_nonneg hW₀ (sq_nonneg _)
      have hB₀ : 0 ≤ W x * B x ^ 2 := mul_nonneg hW₀ (sq_nonneg _)
      have hC₀ : 0 ≤ W x * C x ^ 2 := mul_nonneg hW₀ (sq_nonneg _)
      have hsum : q x.1.2 * perturbationInputDifference f g (collisionPair x) =
          A x + B x + C x := by
        dsimp only [perturbationInputDifference, collisionPair, A, B, C, F]
        ring
      have he : w ‖x.1.1 - x.1.2‖ * (m x.1.2) ^ 2 *
          perturbationInputDifference f g (collisionPair x) ^ 2 =
          W x * (A x + B x + C x) ^ 2 := by
        rw [← hsum, mul_pow, hqm]
        dsimp only [W]
        ring
      dsimp only [a, b, c]
      rw [he, ← ENNReal.ofReal_add hA₀ hB₀, ← ENNReal.ofReal_add (add_nonneg hA₀ hB₀) hC₀]
      have hthree : ENNReal.ofReal 3 = (3 : ℝ≥0∞) := by norm_num
      rw [← hthree, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_add, ← mul_add, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hW₀
      nlinarith [sq_nonneg (A x - B x), sq_nonneg (A x - C x), sq_nonneg (B x - C x)]
    _ = _ := by
      have hab : Measurable (fun x : Z ↦ a x + b x) := ha.add hb
      have habc : Measurable (fun x : Z ↦ a x + b x + c x) := hab.add hc
      rw [lintegral_const_mul _ habc, lintegral_add_left hab, lintegral_add_left ha]

/-- The input-side square splits into two localized collision differences
and a difference of the Gaussian. This is the expansion used for the
regularized input energy in AMUXY JFA (2012), §3.1 and §3.2. -/
theorem gaussianWeightedInputEnergy_le_localized_differences (K : CollisionKernel d)
    {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ r ≥ 0, 0 ≤ w r)
    {f g : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let q (v : Vel d) := Real.sqrt (q₄ v)
    let F (v : Vel d) := q v * f v
    gaussianWeightedInputEnergy K w f g ≤ 3 *
      ((∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * q₄ x.1.2 *
        ((F (postVelStar x.1.1 x.1.2 x.2) - F x.1.2) * g x.1.1) ^ 2)
        ∂K.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * q₄ x.1.2 *
        (F (postVelStar x.1.1 x.1.2 x.2) * (g (postVel x.1.1 x.1.2 x.2) - g x.1.1)) ^ 2)
        ∂K.collisionMeasure) +
      (∫⁻ x : Z, ENNReal.ofReal (w ‖x.1.1 - x.1.2‖ * q₄ x.1.2 *
        ((q x.1.2 - q (postVelStar x.1.1 x.1.2 x.2)) *
          f (postVelStar x.1.1 x.1.2 x.2) * g (postVel x.1.1 x.1.2 x.2)) ^ 2)
        ∂K.collisionMeasure)) := by
  have hM : Continuous M := continuous_maxwellian
  have hm : Measurable q₄ := by fun_prop
  have hq : Measurable (fun v : Vel d ↦ Real.sqrt (q₄ v)) := hm.sqrt
  have hqm (v : Vel d) : Real.sqrt (q₄ v) ^ 2 = q₄ v := Real.sq_sqrt (Real.sqrt_nonneg _)
  have he (v : Vel d) : (q₄ v) ^ 2 = Real.sqrt (M v) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h := lintegral_weighted_perturbationInputDifference_sq_le K hw hw₀ hq hm hqm hf hg
  dsimp only at h ⊢
  simpa only [he, gaussianWeightedInputEnergy] using h

/-- The two test energies after Gaussian redistribution, with the inverse
radial weight on the kinetic factor. -/
def gaussianWeightedTestEnergy (K : CollisionKernel d) (w : ℝ → ℝ) (h : Vel d → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x : Z, ENNReal.ofReal ((w ‖x.1.1 - x.1.2‖)⁻¹ *
    (quarterMaxwellianTestDifference h (collisionPair x) ^ 2 +
      quarterMaxwellianDifferenceMul h (collisionPair x) ^ 2)) ∂K.collisionMeasure

/-- Gaussian redistribution with a positive radial multiplier. The angular
factor is kept fixed and the multiplier can depend on the relative speed.
No angular size or power-law assumption is needed for this step. -/
theorem lintegral_enorm_perturbationDifferences_le_gaussianWeighted (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {w : ℝ → ℝ} (hw : Measurable w) (hwpos : ∀ r ≥ 0, 0 < w r)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (∫⁻ x : Z, ‖perturbationInputDifference f g (collisionPair x) *
      (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)‖ₑ
      ∂K.collisionMeasure) ≤
      (2 * gaussianWeightedInputEnergy K w f g) ^ (1 / 2 : ℝ) *
        (gaussianWeightedTestEnergy K w h) ^ (1 / 2 : ℝ) := by
  let C (p : P × P) := w ‖p.1.1 - p.1.2‖ * Real.sqrt (M p.1.2) *
    perturbationInputDifference f g p ^ 2
  let F (x : Z) := C (collisionPair x) + C (collisionPair x).swap
  let G (x : Z) := (w ‖x.1.1 - x.1.2‖)⁻¹ *
    (quarterMaxwellianTestDifference h (collisionPair x) ^ 2 +
      quarterMaxwellianDifferenceMul h (collisionPair x) ^ 2)
  have hM : Continuous M := continuous_maxwellian
  have hp := (continuous_collisionPair (d := d)).measurable
  have hC : Measurable C := by unfold C perturbationInputDifference; fun_prop
  have hcs : Measurable fun x : Z ↦ C (collisionPair x).swap := by
    exact hC.comp (measurable_swap.comp hp)
  have hF : Measurable F := (hC.comp hp).add hcs
  have hG : Measurable G := by
    unfold G quarterMaxwellianTestDifference quarterMaxwellianDifferenceMul
    fun_prop
  have hC₀ (p : P × P) : 0 ≤ C p :=
    mul_nonneg (mul_nonneg (hwpos _ (norm_nonneg _)).le (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hF₀ (x : Z) : 0 ≤ F x := add_nonneg (hC₀ _) (hC₀ _)
  have hG₀ (x : Z) : 0 ≤ G x :=
    mul_nonneg (inv_nonneg.mpr (hwpos _ (norm_nonneg _)).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hFe (x : Z) : F x =
      w ‖x.1.1 - x.1.2‖ * (q₄ (collisionPair x).1.2 ^ 2 + q₄ (collisionPair x).2.2 ^ 2) *
        perturbationInputDifference f g (collisionPair x) ^ 2 := by
    have he := norm_postVel_sub_postVelStar (v := x.1.1) (vs := x.1.2) (norm_eq_of_mem_sphere x.2)
    have hD (p : P × P) :
        perturbationInputDifference f g p.swap = -perturbationInputDifference f g p := by
      simp [perturbationInputDifference]
    unfold F C
    simp only [Prod.fst_swap, hD, neg_sq,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hrel : ‖(collisionPair x).2.1 - (collisionPair x).2.2‖ = ‖x.1.1 - x.1.2‖ := he
    rw [hrel]
    change w ‖x.1.1 - x.1.2‖ * _ * _ + w ‖x.1.1 - x.1.2‖ * _ * _ = _
    ring
  have hpoint (x : Z) :
      ‖perturbationInputDifference f g (collisionPair x) *
        (perturbationTest h (collisionPair x).1 - perturbationTest h (collisionPair x).2)‖ₑ ≤
        ENNReal.ofReal (F x) ^ (1 / 2 : ℝ) * ENNReal.ofReal (G x) ^ (1 / 2 : ℝ) := by
    let p := collisionPair x
    let a := q₄ p.1.2
    let b := q₄ p.2.2
    let U := quarterMaxwellianTestDifference h p
    let V := quarterMaxwellianDifferenceMul h p
    let D := perturbationInputDifference f g p
    have hquad : (b * U + a * V) ^ 2 ≤ (a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2) := by
      nlinarith [sq_nonneg (a * U - b * V)]
    rw [ENNReal.ofReal_rpow_of_nonneg (hF₀ x) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hG₀ x) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (hF₀ x), ← ofReal_norm, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg (hF₀ x) (hG₀ x)), sq_abs,
      perturbationTest_sub_eq_quarterMaxwellian]
    change (D * (b * U + a * V)) ^ 2 ≤ _
    calc
      _ ≤ D ^ 2 * ((a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
      _ = F x * G x := by
        rw [hFe]
        change D ^ 2 * ((a ^ 2 + b ^ 2) * (U ^ 2 + V ^ 2)) =
          (w ‖x.1.1 - x.1.2‖ * (a ^ 2 + b ^ 2) * D ^ 2) *
            ((w ‖x.1.1 - x.1.2‖)⁻¹ * (U ^ 2 + V ^ 2))
        have hne := (hwpos _ (norm_nonneg (x.1.1 - x.1.2))).ne'
        field_simp [hne]
  have hfInt : (∫⁻ x : Z, ENNReal.ofReal (F x) ∂K.collisionMeasure) =
      2 * gaussianWeightedInputEnergy K w f g := by
    have hm : Measurable (ENNReal.ofReal ∘ C) := ENNReal.measurable_ofReal.comp hC
    have hswap : (∫⁻ x : Z, ENNReal.ofReal (C (collisionPair x).swap) ∂K.collisionMeasure) =
        ∫⁻ x : Z, ENNReal.ofReal (C (collisionPair x)) ∂K.collisionMeasure := by
      change (∫⁻ x, (ENNReal.ofReal ∘ C) ((Prod.swap ∘ collisionPair) x) ∂K.collisionMeasure) =
        ∫⁻ x, (ENNReal.ofReal ∘ C) (collisionPair x) ∂K.collisionMeasure
      rw [← lintegral_map hm (measurable_swap.comp hp), ← map_collisionPair_eq K hk hb,
        lintegral_map hm hp]
    simp_rw [F, ENNReal.ofReal_add (hC₀ _) (hC₀ _)]
    have hm' : Measurable fun x : Z ↦ ENNReal.ofReal (C (collisionPair x)) := hm.comp hp
    rw [lintegral_add_left hm', hswap, ← two_mul]
    rfl
  have hc := Inequalities.lintegral_rpow_mul_rpow_le
    (μ := K.collisionMeasure) (θ := 1 / 2) (ENNReal.measurable_ofReal.comp hF).aemeasurable
    (ENNReal.measurable_ofReal.comp hG).aemeasurable (by norm_num) (by norm_num)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [hhalf, Function.comp_apply] at hc
  exact (lintegral_mono hpoint).trans (hc.trans_eq (by rw [hfInt]; rfl))

/-- The redistributed bound for the symmetric pairing. -/
theorem enorm_symmetricPerturbationPairing_le_gaussianWeighted (K : CollisionKernel d)
    (hk : Measurable K.kin) (hb : Measurable K.ang)
    {w : ℝ → ℝ} (hw : Measurable w) (hwpos : ∀ r ≥ 0, 0 < w r)
    {f g h : Vel d → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ‖symmetricPerturbationPairing K f g h‖ₑ ≤ ENNReal.ofReal (1 / 2) *
      ((2 * gaussianWeightedInputEnergy K w f g) ^ (1 / 2 : ℝ) *
        (gaussianWeightedTestEnergy K w h) ^ (1 / 2 : ℝ)) := by
  unfold symmetricPerturbationPairing
  rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  exact mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_perturbationDifferences_le_gaussianWeighted K hk hb hw hwpos hf hg hh)) _

/-- Ratio of the regularized kinetic power to the original kinetic power.
The value on the diagonal is chosen positive for the weighted inequality. -/
def regularizedKineticRatio (γ r : ℝ) : ℝ :=
  if r = 0 then 1 else (1 + r ^ 2) ^ (γ / 2) / |r| ^ γ

/-- `regularizedKineticRatio γ` is measurable. -/
theorem measurable_regularizedKineticRatio (γ : ℝ) : Measurable (regularizedKineticRatio γ) := by
  unfold regularizedKineticRatio
  exact measurable_const.ite (measurableSet_singleton 0)
    ((by fun_prop : Measurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (γ / 2))).div
      (continuous_abs.measurable.pow_const γ))

/-- `regularizedKineticRatio γ r` is positive. -/
theorem regularizedKineticRatio_pos (γ r : ℝ) : 0 < regularizedKineticRatio γ r := by
  unfold regularizedKineticRatio
  split_ifs with hr
  · exact one_pos
  · exact div_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hr) _)

/-- The two radial factors in (3.3) and the Cauchy–Schwarz step preceding it. -/
theorem kineticPower_mul_regularizedKineticRatio (γ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ γ * regularizedKineticRatio γ r = (1 + r ^ 2) ^ (γ / 2) ∧
    r ^ γ * (regularizedKineticRatio γ r)⁻¹ = r ^ (2 * γ) / (1 + r ^ 2) ^ (γ / 2) := by
  have hn := (Real.rpow_pos_of_pos hr γ).ne'
  have hn' := (Real.rpow_pos_of_pos (by positivity : 0 < 1 + r ^ 2) (γ / 2)).ne'
  simp only [regularizedKineticRatio, ite_eq_right hr.ne', abs_of_pos hr]
  constructor
  · field_simp [hn]
  · rw [show 2 * γ = γ + γ by ring, Real.rpow_add hr]
    field_simp [hn, hn']

/-- The Gaussian-weighted test energy as an integral for the redistributed kernel. -/
private theorem gaussianWeightedTestEnergy_transfer
    (K : CollisionKernel d) (γ : ℝ) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) {h : Vel d → ℝ} (hh : Measurable h) :
    gaussianWeightedTestEnergy K (regularizedKineticRatio γ) h =
      ∫⁻ x : Z, ENNReal.ofReal (quarterMaxwellianTestDifference h (collisionPair x) ^ 2 +
        quarterMaxwellianDifferenceMul h (collisionPair x) ^ 2)
        ∂(K.redistributedTestPower γ).collisionMeasure := by
  let R := K.redistributedTestPower γ
  let F (p : P × P) := ENNReal.ofReal (quarterMaxwellianTestDifference h p ^ 2 +
    quarterMaxwellianDifferenceMul h p ^ 2)
  have hR : Measurable R.kin := by
    change Measurable fun r : ℝ ↦ |r| ^ (2 * γ) * bracket r ^ (-γ)
    exact (continuous_abs.measurable.pow_const _).mul (continuous_bracket_rpow _).measurable
  have hk₀ : Measurable fun r : ℝ ↦ if r = 0 then K.kin 0 else |r| ^ γ :=
    Measurable.ite (measurableSet_singleton _) measurable_const
      (continuous_abs.measurable.pow_const _)
  have hkRel : Measurable fun x : Z ↦ K.kin ‖x.1.1 - x.1.2‖ := by
    convert hk₀.comp (show Measurable fun x : Z ↦ ‖x.1.1 - x.1.2‖ by fun_prop) using 1
    funext x
    let r := ‖x.1.1 - x.1.2‖
    change K.kin r = (if r = 0 then K.kin 0 else |r| ^ γ)
    rcases (norm_nonneg (x.1.1 - x.1.2)).eq_or_lt with hr | hr
    · simp [show r = 0 from hr.symm]
    · have hr' : 0 < r := hr
      rw [ite_eq_right hr'.ne', abs_of_pos hr', hkin r hr']
  have hmK : Measurable fun x : Z ↦ ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) :=
    (hkRel.mul (hb.comp (by fun_prop))).ennreal_ofReal
  have hmR : Measurable fun x : Z ↦ ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2) :=
    (R.measurable_B_comp hR hb (by fun_prop) (by fun_prop)).ennreal_ofReal
  unfold gaussianWeightedTestEnergy CollisionKernel.collisionMeasure
  have hw : Measurable fun x : Z ↦ (regularizedKineticRatio γ ‖x.1.1 - x.1.2‖)⁻¹ :=
    ((measurable_regularizedKineticRatio γ).comp (by fun_prop)).inv
  have hm : Measurable (fun p : P × P ↦ quarterMaxwellianTestDifference h p ^ 2 +
      quarterMaxwellianDifferenceMul h p ^ 2) := by
    simp only [quarterMaxwellianTestDifference, quarterMaxwellianDifferenceMul,
      stdMaxwellian_def]
    fun_prop
  have hmc := hm.comp continuous_collisionPair.measurable
  have hG : Measurable fun x : Z ↦ ENNReal.ofReal
      ((regularizedKineticRatio γ ‖x.1.1 - x.1.2‖)⁻¹ *
        (quarterMaxwellianTestDifference h (collisionPair x) ^ 2 +
          quarterMaxwellianDifferenceMul h (collisionPair x) ^ 2)) :=
    (hw.mul hmc).ennreal_ofReal
  have hFc : Measurable fun x : Z ↦ F (collisionPair x) := hmc.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hmK hG,
    lintegral_withDensity_eq_lintegral_mul _ hmR hFc]
  apply lintegral_congr
  intro x
  let r := ‖x.1.1 - x.1.2‖
  change ENNReal.ofReal (K.B (x.1.1 - x.1.2) x.2) *
    ENNReal.ofReal ((regularizedKineticRatio γ r)⁻¹ *
      (quarterMaxwellianTestDifference h (collisionPair x) ^ 2 +
        quarterMaxwellianDifferenceMul h (collisionPair x) ^ 2)) =
    ENNReal.ofReal (R.B (x.1.1 - x.1.2) x.2) * F (collisionPair x)
  have hw₀ := (regularizedKineticRatio_pos γ r).le
  by_cases hr : 0 < r
  · have he : K.kin r * (regularizedKineticRatio γ r)⁻¹ = R.kin r := by
      rw [hkin r hr, (kineticPower_mul_regularizedKineticRatio γ hr).2]
      change r ^ (2 * γ) / (1 + r ^ 2) ^ (γ / 2) = |r| ^ (2 * γ) * bracket r ^ (-γ)
      rw [abs_of_pos hr, Real.rpow_neg (bracket_pos r).le, div_eq_mul_inv,
        bracket_rpow_eq, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hw₀), ← mul_assoc,
      ← ENNReal.ofReal_mul (K.B_nonneg _ _)]
    dsimp only [F, CollisionKernel.B]
    change ENNReal.ofReal (K.kin r * _ * _) * _ = _
    rw [mul_right_comm (K.kin r), he]
    rfl
  · have hv : x.1.1 = x.1.2 := sub_eq_zero.mp
      (norm_eq_zero.mp ((le_of_not_gt hr).antisymm (norm_nonneg _)))
    simp [F, collisionPair, postVel, postVelStar, hv, ← two_smul ℝ, smul_smul,
      quarterMaxwellianTestDifference, quarterMaxwellianDifferenceMul]

/-- The redistributed test energy is bounded by the two collision differences
with kinetic factor `r ^ (2 * γ) * ⟨r⟩ ^ (-γ)` and Gaussian background `√μ`.
This is the test-side splitting immediately after (3.3) in AMUXY JFA (2012).
The bound is purely algebraic and imposes no restriction on `γ`. -/
theorem gaussianWeightedTestEnergy_regularizedKineticRatio_le
    (K : CollisionKernel d) (γ : ℝ) (hb : Measurable K.ang)
    (hkin : ∀ r > 0, K.kin r = r ^ γ) {h : Vel d → ℝ} (hh : Measurable h) :
    let R := K.redistributedTestPower γ
    let J₁ := ∫⁻ x : Z, ENNReal.ofReal (Real.sqrt (M x.1.2) *
      (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) ^ 2) ∂ R.collisionMeasure
    let J₂ := ∫⁻ x : Z, ENNReal.ofReal (h x.1.2 ^ 2 *
      (q₄ (postVel x.1.1 x.1.2 x.2) - q₄ x.1.1) ^ 2) ∂ R.collisionMeasure
    gaussianWeightedTestEnergy K (regularizedKineticRatio γ) h ≤ 2 * J₁ + 3 * J₂ := by
  let R := K.redistributedTestPower γ
  let F (p : P × P) := ENNReal.ofReal (quarterMaxwellianTestDifference h p ^ 2 +
    quarterMaxwellianDifferenceMul h p ^ 2)
  have hR : Measurable R.kin := by
    change Measurable fun r : ℝ ↦ |r| ^ (2 * γ) * bracket r ^ (-γ)
    exact (continuous_abs.measurable.pow_const _).mul (continuous_bracket_rpow _).measurable
  have htransfer := gaussianWeightedTestEnergy_transfer K γ hb hkin hh
  let A (p : P × P) := ENNReal.ofReal (Real.sqrt (M p.2.2) * (h p.2.1 - h p.1.1) ^ 2)
  let B (p : P × P) := ENNReal.ofReal (h p.1.1 ^ 2 * (q₄ p.2.2 - q₄ p.1.2) ^ 2)
  have hp₁ : Measurable (fun p : P × P ↦ p.1.1) := measurable_fst.fst
  have hp₂ : Measurable (fun p : P × P ↦ p.1.2) := measurable_fst.snd
  have hp₃ : Measurable (fun p : P × P ↦ p.2.1) := measurable_snd.fst
  have hp₄ : Measurable (fun p : P × P ↦ p.2.2) := measurable_snd.snd
  have hM : Measurable (fun v : Vel d ↦ Real.sqrt (M v)) :=
    continuous_maxwellian.sqrt.measurable
  have hq : Measurable (fun v : Vel d ↦ q₄ v) :=
    continuous_maxwellian.sqrt.sqrt.measurable
  have hA : Measurable A :=
    ((hM.comp hp₄).mul (((hh.comp hp₃).sub (hh.comp hp₁)).pow_const 2)).ennreal_ofReal
  have hB : Measurable B :=
    (((hh.comp hp₁).pow_const 2).mul
      (((hq.comp hp₄).sub (hq.comp hp₂)).pow_const 2)).ennreal_ofReal
  have hpoint (p : P × P) : F p ≤ 2 * A p + 3 * B p := by
    let u := q₄ p.2.2 * (h p.1.1 - h p.2.1)
    let v := (q₄ p.1.2 - q₄ p.2.2) * h p.1.1
    have he : quarterMaxwellianTestDifference h p = u + v := by
      unfold quarterMaxwellianTestDifference u v
      ring
    have hA' : A p = ENNReal.ofReal (u ^ 2) := by
      simp only [A, u, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      congr 2
      ring
    have hB' : B p = ENNReal.ofReal (v ^ 2) := by
      simp only [B, v, mul_pow]
      congr 1
      ring
    unfold F
    rw [he, hA', hB', ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    change ENNReal.ofReal ((u + v) ^ 2 + v ^ 2) ≤ _
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u - v)])
  dsimp only
  rw [htransfer]
  refine (lintegral_mono fun x ↦ hpoint (collisionPair x)).trans_eq ?_
  have hAc : Measurable fun x : Z ↦ A (collisionPair x) :=
    hA.comp continuous_collisionPair.measurable
  have hBc : Measurable fun x : Z ↦ B (collisionPair x) :=
    hB.comp continuous_collisionPair.measurable
  have h2A : Measurable fun x : Z ↦ 2 * A (collisionPair x) := measurable_const.mul hAc
  rw [lintegral_add_left h2A, lintegral_const_mul _ hAc, lintegral_const_mul _ hBc]
  have hAswap :
      (∫⁻ x : Z, A (collisionPair x) ∂ R.collisionMeasure) =
        ∫⁻ x : Z, A (collisionPair x).swap ∂ R.collisionMeasure := by
    change _ = ∫⁻ x : Z, A ((Prod.swap ∘ collisionPair) x) ∂ R.collisionMeasure
    rw [← lintegral_map hA (measurable_swap.comp continuous_collisionPair.measurable),
      ← map_collisionPair_eq R hR hb, lintegral_map hA continuous_collisionPair.measurable]
  rw [hAswap, lintegral_collisionPair_swap_labels R hR hb hB]
  refine congrArg₂ (fun a b : ℝ≥0∞ ↦ 2 * a + 3 * b) ?_ rfl
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (Real.sqrt (M x.1.2) *
    (h x.1.1 - h (postVel x.1.1 x.1.2 x.2)) ^ 2) = _
  rw [← neg_sub (h (postVel x.1.1 x.1.2 x.2)), neg_sq]

end KineticTheory.Boltzmann

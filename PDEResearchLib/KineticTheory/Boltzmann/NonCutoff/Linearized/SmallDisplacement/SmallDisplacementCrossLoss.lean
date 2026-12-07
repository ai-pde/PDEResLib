import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.SmallDisplacement.SmallDisplacementFrequency
import PDEResearchLib.Toolkit.MeasureTheory.Kernels.SquareIntegrableKernel

/-! # The weighted cross-loss term of the bounded-displacement model -/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal InnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- An ordered pair of velocities. -/
local notation "P" => Vel d × Vel d
/-- Lebesgue measure on velocity space. -/
local notation "μ" => (volume : Measure (Vel d))

/-- The kernel of the cross-loss term after conjugating by the velocity weight. -/
def smallDisplacementCrossLossKernel (q θ₀ p : ℝ) (x : P) : ℝ :=
  (∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ (x, σ)
    ∂sphereMeasure d).toReal *
    (Real.sqrt (stdMaxwellian d x.1) * bracket x.1 ^ (-(p / 2))) *
    (Real.sqrt (stdMaxwellian d x.2) * bracket x.2 ^ (-(p / 2)))

/-- `(fun v : Vel d => bracket v ^ p)` is continuous and grows at most polynomially in velocity.
-/
private theorem polyGrowth_bracket_rpow (p : ℝ) : PolyGrowth (fun v : Vel d => bracket v ^ p) := by
  refine ⟨continuous_bracket_rpow p, 1, ⌈max p 0⌉₊, fun v => ?_⟩
  have hp : p ≤ (⌈max p 0⌉₊ : ℕ) := (le_max_left _ _).trans (Nat.le_ceil _)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _)]
  calc
    _ ≤ bracket v ^ (⌈max p 0⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hp
    _ = bracket v ^ ⌈max p 0⌉₊ := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (bracket_pos v).le (bracket_le_one_add v) _

/-- If `-(d : ℝ) < a`, then `(fun x : P => ‖x.1 - x.2‖ ^ a * (bracket x.1 ^ p * stdMaxwellian d
x.1) * (bracket x.2 ^ p * stdMaxwellian d x.2))` is integrable with respect to `(μ).prod μ`. -/
private theorem integrable_weighted_relativePower_mul_maxwellians {a : ℝ}
    (ha : -(d : ℝ) < a) (p : ℝ) :
    Integrable (fun x : P => ‖x.1 - x.2‖ ^ a * (bracket x.1 ^ p * stdMaxwellian d x.1) *
      (bracket x.2 ^ p * stdMaxwellian d x.2)) ((μ).prod μ) := by
  let m : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let G (x : P) := ‖x.1 - x.2‖ ^ a * (bracket x.1 ^ p * stdMaxwellian d x.1) *
    (bracket x.2 ^ p * stdMaxwellian d x.2)
  let W (v : Vel d) := bracket v ^ p * stdMaxwellian d v
  have hW : Continuous W := (continuous_bracket_rpow _).mul continuous_maxwellian
  have hW₀ (v : Vel d) : 0 ≤ W v :=
    mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (stdMaxwellian_pos v).le
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hG : Measurable G :=
    (((measurable_fst.sub measurable_snd).norm.pow measurable_const).mul
      (hW.measurable.comp measurable_fst)).mul (hW.measurable.comp measurable_snd)
  have hpG (x : P) : 0 ≤ G x :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hW₀ _)) (hW₀ _)
  obtain ⟨C, hCt, hC⟩ := exists_lintegral_norm_rpow_mul_bracket_mul_gaussian_le
    (E := Vel d) a 0 p (by simpa using ha) (by norm_num : 0 < (1 / 2 : ℝ))
  have hrow (v : Vel d) : (∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ a * W w) ∂μ) ≤
      ENNReal.ofReal m * C * ENNReal.ofReal (bracket v ^ a) := by
    let F (z : Vel d) := ENNReal.ofReal
      (‖z‖ ^ a * bracket (z + v) ^ p * Real.exp (-(1 / 2 * ‖z + v‖ ^ 2)))
    have hf : Measurable F := by unfold F bracket; fun_prop
    have hF : (∫⁻ z, F z ∂μ) ≤ C * ENNReal.ofReal (bracket v ^ a) := by
      simpa only [F, Real.rpow_zero, mul_one, add_zero] using hC v
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hF _)
    rw [← lintegral_const_mul _ hf]
    have he : (∫⁻ w, ENNReal.ofReal m * F (w - v) ∂μ) =
        ∫⁻ w, ENNReal.ofReal m * F w ∂μ :=
      lintegral_sub_right_eq_self (fun z => ENNReal.ofReal m * F z) v
    rw [← he]
    apply lintegral_mono
    intro w
    change ENNReal.ofReal (‖v - w‖ ^ a * W w) ≤ ENNReal.ofReal m * F (w - v)
    dsimp only [F]
    rw [← ENNReal.ofReal_mul hm]
    dsimp only [W]
    rw [sub_add_cancel, norm_sub_rev w v, stdMaxwellian_def]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    change ‖v - w‖ ^ a * (bracket w ^ p * (m * Real.exp (-‖w‖ ^ 2 / 2))) =
      m * (‖v - w‖ ^ a * bracket w ^ p * Real.exp (-(1 / 2 * ‖w‖ ^ 2)))
    rw [show -(1 / 2 * ‖w‖ ^ 2) = -‖w‖ ^ 2 / 2 by ring]
    ring
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpG),
    lintegral_prod _ hG.ennreal_ofReal.aemeasurable]
  have hint : Integrable (fun v => bracket v ^ (a + p) * stdMaxwellian d v) μ := by
    simpa only [stdMaxwellian, mul_comm] using
      (polyGrowth_bracket_rpow (d := d) (a + p)).integrable_maxwellian_mul
        (ρ := 1) (u := 0) (θ := 1) one_pos
  have hL (v : Vel d) : (∫⁻ w, ENNReal.ofReal (G (v, w)) ∂μ) ≤
      (ENNReal.ofReal m * C) * ENNReal.ofReal (bracket v ^ (a + p) * stdMaxwellian d v) := by
    have hf : Measurable (fun w : Vel d => ENNReal.ofReal (‖v - w‖ ^ a * W w)) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_id).norm.pow measurable_const).mul hW.measurable)
    calc
      _ = ENNReal.ofReal (W v) * ∫⁻ w, ENNReal.ofReal (‖v - w‖ ^ a * W w) ∂μ := by
        rw [← lintegral_const_mul _ hf]
        apply lintegral_congr
        intro w
        rw [← ENNReal.ofReal_mul (hW₀ v)]
        change ENNReal.ofReal (‖v - w‖ ^ a * W v * W w) =
          ENNReal.ofReal (W v * (‖v - w‖ ^ a * W w))
        ring_nf
      _ ≤ ENNReal.ofReal (W v) *
          (ENNReal.ofReal m * C * ENNReal.ofReal (bracket v ^ a)) :=
        mul_le_mul_right (hrow v) _
      _ = _ := by
        rw [show ENNReal.ofReal (W v) * (ENNReal.ofReal m * C * ENNReal.ofReal (bracket v ^ a)) =
          (ENNReal.ofReal m * C) * (ENNReal.ofReal (bracket v ^ a) * ENNReal.ofReal (W v))
          by ac_rfl, ← ENNReal.ofReal_mul (Real.rpow_nonneg (bracket_pos v).le _)]
        unfold W
        rw [← mul_assoc, ← Real.rpow_add (bracket_pos v)]
  refine lt_of_le_of_lt (lintegral_mono hL) ?_
  have hf : Measurable (fun v : Vel d =>
      ENNReal.ofReal (bracket v ^ (a + p) * stdMaxwellian d v)) :=
    ((continuous_bracket_rpow (a + p)).mul continuous_maxwellian).measurable.ennreal_ofReal
  rw [lintegral_const_mul _ hf]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCt.lt_top)
    hint.lintegral_lt_top

/-- The cross-loss kernel is square-integrable for the model exponents needed in B2. -/
theorem memLp_smallDisplacementCrossLossKernel (hd : 2 ≤ d) {q : ℝ}
    (hq : -(d : ℝ) < 2 * q) (θ₀ p : ℝ) :
    MemLp (smallDisplacementCrossLossKernel (d := d) q θ₀ p) 2 ((μ).prod μ) := by
  let k := smallDisplacementCrossLossKernel (d := d) q θ₀ p
  let S := UnitSphereArea.unitSphereArea (d - 1) * (2 * Real.pi) ^ (d - 1)
  have hS : 0 ≤ S := mul_nonneg (UnitSphereArea.unitSphereArea_nonneg _) (by positivity)
  have hk : Measurable k := by
    have hW : Measurable (fun v : Vel d =>
        Real.sqrt (stdMaxwellian d v) * bracket v ^ (-(p / 2))) :=
      (continuous_maxwellian.sqrt.mul (continuous_bracket_rpow _)).measurable
    have hA := (measurable_smallDisplacementDensity (d := d) q θ₀).lintegral_prod_right'
      (ν := sphereMeasure d)
    exact ((hA.ennreal_toReal.mul (hW.comp measurable_fst)).mul (hW.comp measurable_snd))
  apply (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).2
  have hI := integrable_weighted_relativePower_mul_maxwellians (d := d) hq (-p)
  refine (hI.const_mul (S ^ 2)).mono' (hk.pow_const _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ha :
      (∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ (x, σ)
        ∂sphereMeasure d).toReal ≤ S * ‖x.1 - x.2‖ ^ q := by
    by_cases hr : 0 < ‖x.1 - x.2‖
    · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (smallDisplacementAngularMass_le hd q θ₀ hr)
      have hnon : 0 ≤ S * (‖x.1 - x.2‖ ^ q * bracket (x.1 - x.2) ^ (-((d - 1 : ℕ) : ℝ))) :=
        mul_nonneg hS (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (bracket_pos _).le _))
      rw [ENNReal.toReal_ofReal hnon] at h
      have hb : bracket (x.1 - x.2) ^ (-((d - 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr (by positivity))
      exact h.trans (by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hS (Real.rpow_nonneg (norm_nonneg _) _)) hb)
    · simp [smallDisplacementDensity, hr, mul_nonneg hS (Real.rpow_nonneg (norm_nonneg _) _)]
  unfold k smallDisplacementCrossLossKernel
  rw [mul_pow, mul_pow]
  simp_rw [mul_pow, Real.sq_sqrt (stdMaxwellian_pos _).le,
    ← Real.rpow_two (bracket _ ^ (-(p / 2))), ← Real.rpow_mul (bracket_pos _).le,
    show -(p / 2) * 2 = -p by ring]
  have hA := pow_le_pow_left₀ ENNReal.toReal_nonneg ha 2
  rw [mul_pow, ← Real.rpow_two (‖x.1 - x.2‖ ^ q), ← Real.rpow_mul (norm_nonneg _),
    mul_comm q] at hA
  calc
    _ ≤ S ^ 2 * ‖x.1 - x.2‖ ^ (2 * q) *
        (stdMaxwellian d x.1 * bracket x.1 ^ (-p)) *
        (stdMaxwellian d x.2 * bracket x.2 ^ (-p)) := by
      have hg (v : Vel d) : 0 ≤ stdMaxwellian d v * bracket v ^ (-p) :=
        mul_nonneg (stdMaxwellian_pos v).le (Real.rpow_nonneg (bracket_pos v).le _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (hg _)) (hg _)
    _ = _ := by ring

/-- The weighted cross-loss kernel defines a compact operator on velocity L². -/
theorem isCompactOperator_smallDisplacementCrossLoss (hd : 2 ≤ d) {q : ℝ}
    (hq : -(d : ℝ) < 2 * q) (θ₀ p : ℝ) :
    IsCompactOperator (squareIntegrableKernelOperator
      (memLp_smallDisplacementCrossLossKernel hd hq θ₀ p)) :=
  by
    letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    letI : SecondCountableTopology (Lp ℝ 2 μ) := MeasureTheory.Lp.SecondCountableTopology
    exact isCompactOperator_squareIntegrableKernelOperator _

/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (Vel d × Vel d) × sphere (0 : Vel d) 1

/-- The total small-displacement density at a fixed velocity pair, integrated over scattering
directions. -/
private def angularMass (q θ₀ : ℝ) (x : P) : ℝ≥0∞ :=
  ∫⁻ σ : sphere (0 : Vel d) 1, smallDisplacementDensity q θ₀ (x, σ) ∂sphereMeasure d

/-- `angularMass (d := d) q θ₀` is measurable. -/
private theorem measurable_angularMass (q θ₀ : ℝ) : Measurable (angularMass (d := d) q θ₀) :=
  (measurable_smallDisplacementDensity _ _).lintegral_prod_right' (ν := sphereMeasure d)

/-- `angularMass q θ₀ x` is finite. -/
private theorem angularMass_lt_top (q θ₀ : ℝ) (x : P) : angularMass q θ₀ x < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun σ => ?_)
    (show (∫⁻ _ : sphere (0 : Vel d) 1, ENNReal.ofReal (‖x.1 - x.2‖ ^ q)
      ∂sphereMeasure d) < ⊤ from by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  unfold smallDisplacementDensity
  split <;> simp

/-- `(smallDisplacementMeasure (d := d) q θ₀).map Prod.fst` equals `((μ).prod μ).withDensity
(angularMass q θ₀)`. -/
private theorem map_fst_smallDisplacementMeasure (q θ₀ : ℝ) :
    (smallDisplacementMeasure (d := d) q θ₀).map Prod.fst =
      ((μ).prod μ).withDensity (angularMass q θ₀) :=
  map_fst_collision_withDensity (measurable_smallDisplacementDensity q θ₀)

/-- The cross-loss term in the normalized split is the bilinear pairing with the kernel
proved square-integrable above. -/
theorem integral_smallDisplacement_crossLoss_eq_kernel (q θ₀ p : ℝ)
    {u : Vel d → ℝ} (hu : Measurable u) :
    (∫ x : Z, perturbationTest (fun v => bracket v ^ (-(p / 2)) * u v) x.1 *
      perturbationTest (fun v => bracket v ^ (-(p / 2)) * u v) x.1.swap
        ∂smallDisplacementMeasure q θ₀) =
    ∫ x : P, smallDisplacementCrossLossKernel q θ₀ p x * (u x.1 * u x.2) ∂(μ).prod μ := by
  let g (v : Vel d) := bracket v ^ (-(p / 2)) * u v
  let F (x : P) := perturbationTest g x * perturbationTest g x.swap
  have hg : Measurable g := (continuous_bracket_rpow _).measurable.mul hu
  have hq : Continuous (fun w : Vel d => Real.sqrt (stdMaxwellian d w)) :=
    continuous_maxwellian.sqrt
  have hP : Measurable (perturbationTest g) :=
    (hq.measurable.comp measurable_snd).mul (hg.comp measurable_fst)
  have hF : Measurable F := hP.mul (hP.comp measurable_swap)
  change (∫ x : Z, F x.1 ∂smallDisplacementMeasure q θ₀) = _
  rw [← integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
    map_fst_smallDisplacementMeasure, integral_withDensity_eq_integral_toReal_smul
      (measurable_angularMass _ _) (Filter.Eventually.of_forall (angularMass_lt_top _ _))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp [F, perturbationTest, angularMass, smallDisplacementCrossLossKernel, g]
    ring

/-- The cross-loss term of the normalized form is the quadratic form of the compact
cross-loss operator. -/
theorem integral_smallDisplacement_crossLoss_eq_inner (hd : 2 ≤ d) {q : ℝ}
    (hq : -(d : ℝ) < 2 * q) (θ₀ p : ℝ) (u : Lp ℝ 2 μ) :
    (∫ x : Z, perturbationTest (fun v => bracket v ^ (-(p / 2)) * u v) x.1 *
      perturbationTest (fun v => bracket v ^ (-(p / 2)) * u v) x.1.swap
        ∂smallDisplacementMeasure q θ₀) =
    ⟪u, squareIntegrableKernelOperator
      (memLp_smallDisplacementCrossLossKernel hd hq θ₀ p) u⟫_ℝ := by
  rw [integral_smallDisplacement_crossLoss_eq_kernel q θ₀ p (Lp.stronglyMeasurable u).measurable,
    inner_squareIntegrableKernelOperator]

end KineticTheory.Boltzmann

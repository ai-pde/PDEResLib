import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.AngularPolynomial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.CutoffPolynomialPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Projection.GaussianMomentBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.CollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».VelocityEstimates
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Energy.WeightedL2
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.BoundedInput
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.WeightTransfer
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.FormApproximation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.Comparisons
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Spaces.Dissipation.CollisionGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Velocity.GaussianIntegration

/-!
# Velocity moment estimate (6.7)

Estimate (6.7) (p. 993): for every Gaussian polynomial test `q μ^{1/2}` and all real weights `l, m`,
`|H(f, g)| ≲ ‖f‖_{L²_l} ‖g‖_{L²_m}`, where `H(f, g) = (Γ(f, g), e)`. The proof follows the paper:
write `H` in the weak form with the polynomial increment `q(v') − q(v)`, average it in the angular
variable (`AngularPolynomial`, bounded by `|v − v_*| + |v − v_*|²`), and absorb the polynomial
growth and the kinetic factor `|v − v_*|^{γ+1}`, `|v − v_*|^{γ+2}` into the Gaussian factors
(`GaussianMomentBound`). The bound is uniform in the angular truncation, so it passes to the
non-cutoff kernel.

## Main results

* `IsPowerLawNonCutoff.exists_collisionForm_macroMoment_le`: (6.7) on Schwartz inputs.
-/

open Filter MeasureTheory Metric PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "q" => fun v : V => Real.sqrt (stdMaxwellian 3 v)
local notation "J" => fun a (f : V → ℝ) v => bracket v ^ a * f v

/-- `μ^{1/2} ⟨v⟩^r ≤ A e^{−|v|²/8}` for every `r`. -/
private theorem exists_sqrtMaxwellian_bracket_le (r : ℝ) :
    ∃ A > (0 : ℝ), ∀ v : V, q v * bracket v ^ r ≤ A * Real.exp (-(1 / 8 * ‖v‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := bracket_pow_mul_exp_le (E := V) (2 * ⌈|r|⌉₊)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let m : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  refine ⟨Real.sqrt m * (C + 1), by positivity, fun v => ?_⟩
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hq : q v = Real.sqrt m * Real.exp (-(1 / 4 * ‖v‖ ^ 2)) := by
    change Real.sqrt (stdMaxwellian 3 v) = _
    rw [stdMaxwellian_def]
    change Real.sqrt (m * Real.exp (-‖v‖ ^ 2 / 2)) = _
    rw [Real.sqrt_mul hm, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    congr 2
    ring
  rw [hq, mul_right_comm, mul_assoc, mul_assoc (Real.sqrt m) (C + 1)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_right (bracket_rpow_le_pow v r) (Real.exp_nonneg _)).trans
    ((h v).trans ?_)
  rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

/-- The polynomial growth of the angular bound is dominated by `12 ⟨v⟩² ⟨w⟩² (|v − w| + |v − w|²)`.
-/
private theorem polynomialGrowth_bracket (v w : V) :
    3 * (1 + ‖v‖) ^ 2 * ‖v - w‖ + (1 + 3 * ‖v‖ + ‖v - w‖) * ‖v - w‖ ^ 2 ≤
      (12 * bracket v ^ 2 * bracket w ^ 2) * (‖v - w‖ + ‖v - w‖ ^ 2) := by
  have hv := one_le_bracket v
  have hw := one_le_bracket w
  have hvn := norm_le_bracket v
  have hwn := norm_le_bracket w
  have h₁ : 3 * (1 + ‖v‖) ^ 2 ≤ 12 * bracket v ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖v‖)
      (by linarith only [hv, hvn] : 1 + ‖v‖ ≤ 2 * bracket v) 2
    nlinarith only [h]
  have h₂ : 1 + 3 * ‖v‖ + ‖v - w‖ ≤ 12 * bracket v ^ 2 * bracket w ^ 2 := by
    have hV : bracket v ≤ bracket v ^ 2 * bracket w ^ 2 := by
      exact (le_self_pow₀ hv (by decide : 2 ≠ 0)).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hw))
    have hW : bracket w ≤ bracket v ^ 2 * bracket w ^ 2 := by
      exact (le_self_pow₀ hw (by decide : 2 ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hv))
    have hOne : 1 ≤ bracket v ^ 2 * bracket w ^ 2 := hv.trans hV
    linarith only [norm_sub_le v w, hvn, hwn, hV, hW, hOne]
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (h₁.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

/-- `|z|^γ (|z| + |z|²) ≤ |z|^{γ+1} + |z|^{γ+2}`. -/
private theorem relativeMoment_rpow_le (γ : ℝ) (z : V) :
    ‖z‖ ^ γ * (‖z‖ + ‖z‖ ^ 2) ≤ ‖z‖ ^ (γ + 1) + ‖z‖ ^ (γ + 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [norm_zero, zero_pow two_ne_zero, add_zero, mul_zero]
    positivity
  · rw [mul_add, Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_add (norm_pos_iff.mpr hz),
      Real.rpow_one, Real.rpow_two]

/-- The angular-integrated integrand of the cutoff moment is bounded by Gaussian relative kernels
with exponents `γ + 1` and `γ + 2`, uniformly in the truncation. -/
private theorem exists_polynomialMoment_angular_bound {K : CollisionKernel 3} {s : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1) (a b : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (i : MacroMomentIdx) (f g : V → ℝ) (v w : V),
      let A := ∫ σ : S, (K.angularTruncation ε).ang (⟪v - w, (σ : V)⟫ / ‖v - w‖) *
        (macroMomentPolynomial i (v - postVelStar (v - w) 0 σ) -
          macroMomentPolynomial i v) ∂sphereMeasure 3
      ∀ γ : ℝ, ‖(q w * f w) * (q v * g v) * ‖v - w‖ ^ γ * A‖ₑ ≤
        D * ((gaussianRelativeKernel (γ + 1) (1 / 8) v w +
          gaussianRelativeKernel (γ + 2) (1 / 8) v w) * ‖J a f w‖ₑ * ‖J b g v‖ₑ) := by
  obtain ⟨C₁, hC₁, hF⟩ := exists_sqrtMaxwellian_bracket_le (2 - a)
  obtain ⟨C₂, hC₂, hG⟩ := exists_sqrtMaxwellian_bracket_le (2 - b)
  let D := (C : ℝ) * angularMomentConst 3 s * 12 * C₁ * C₂
  have hD : 0 ≤ D := by
    unfold D
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs)) (by norm_num)) hC₁.le) hC₂.le
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, ?_⟩
  intro ε hε i f g v w A γ
  have hA := abs_integral_angularPolynomial_increment_le h hs hε i v (v - w)
  have hA' : |A| ≤ (C : ℝ) * angularMomentConst 3 s *
      ((12 * bracket v ^ 2 * bracket w ^ 2) * (‖v - w‖ + ‖v - w‖ ^ 2)) := by
    refine (by simpa only [A, sub_eq_add_neg] using hA : |A| ≤ _).trans ?_
    exact mul_le_mul_of_nonneg_left (polynomialGrowth_bracket v w)
      (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs))
  have hF' (r : ℝ) (u : V → ℝ) (z : V) :
      q z * |u z| * bracket z ^ 2 = (q z * bracket z ^ (2 - r)) * ‖J r u z‖ := by
    have he : bracket z ^ 2 = bracket z ^ (2 - r) * bracket z ^ r := by
      rw [← Real.rpow_add (bracket_pos z), sub_add_cancel, Real.rpow_two]
    rw [norm_mul, Real.norm_eq_abs (u z), Real.norm_of_nonneg (bracket_rpow_pos _ _).le, he]
    ring
  let E (z : V) := Real.exp (-(1 / 8 * ‖z‖ ^ 2))
  have hQ (r : ℝ) : 0 ≤ ‖v - w‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
  have h₀ : 0 ≤ (C : ℝ) * angularMomentConst 3 s * 12 :=
    mul_nonneg (mul_nonneg C.coe_nonneg (angularMomentConst_nonneg hs)) (by norm_num)
  have hE (z : V) : 0 ≤ E z := Real.exp_nonneg _
  rw [← ofReal_norm, Real.norm_eq_abs]
  simp only [abs_mul, abs_of_nonneg (hQ γ), abs_of_nonneg (Real.sqrt_nonneg (stdMaxwellian 3 w)),
    abs_of_nonneg (Real.sqrt_nonneg (stdMaxwellian 3 v))]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA' (by positivity))).trans ?_
  have hReorder :
      q w * |f w| * (q v * |g v|) * ‖v - w‖ ^ γ *
          ((C : ℝ) * angularMomentConst 3 s *
            (12 * bracket v ^ 2 * bracket w ^ 2 * (‖v - w‖ + ‖v - w‖ ^ 2))) =
        ((C : ℝ) * angularMomentConst 3 s * 12) *
          ((q w * |f w| * bracket w ^ 2) * (q v * |g v| * bracket v ^ 2)) *
          (‖v - w‖ ^ γ * (‖v - w‖ + ‖v - w‖ ^ 2)) := by ring
  rw [hReorder, hF' a f w, hF' b g v]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (hF w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hG v) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (bracket_rpow_pos _ _).le) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hC₁.le (hE w)) (norm_nonneg _))) h₀)
    (relativeMoment_rpow_le γ (v - w)) (by positivity)
    (mul_nonneg h₀ (mul_nonneg
      (mul_nonneg (mul_nonneg hC₁.le (hE w)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hC₂.le (hE v)) (norm_nonneg _)))))).trans_eq ?_
  have hr :
      ((C : ℝ) * angularMomentConst 3 s * 12) *
          ((C₁ * E w * ‖J a f w‖) * (C₂ * E v * ‖J b g v‖)) *
          (‖v - w‖ ^ (γ + 1) + ‖v - w‖ ^ (γ + 2)) =
        D * ((‖v - w‖ ^ (γ + 1) * E v * E w + ‖v - w‖ ^ (γ + 2) * E v * E w) *
          ‖J a f w‖ * ‖J b g v‖) := by dsimp only [D]; ring
  have hP (t : ℝ) : 0 ≤ ‖v - w‖ ^ t * E v * E w :=
    mul_nonneg (mul_nonneg (hQ t) (hE v)) (hE w)
  have hS := add_nonneg (hP (γ + 1)) (hP (γ + 2))
  rw [hr, ENNReal.ofReal_mul hD, ENNReal.ofReal_mul (mul_nonneg hS (norm_nonneg _)),
    ENNReal.ofReal_mul hS, ENNReal.ofReal_add (hP _) (hP _), ofReal_norm, ofReal_norm]
  rfl

/-- Schur bounds for two kernels add. -/
private theorem lintegral_add_gaussianRelativeKernel_mul_le
    {α β ρ : ℝ} {C₁ C₂ : ℝ≥0∞} {f g : V → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h₁ : (∫⁻ v : V, ∫⁻ w : V, gaussianRelativeKernel α ρ v w * ‖f w‖ₑ * ‖g v‖ₑ) ≤
      C₁ * eLpNorm f 2 volume * eLpNorm g 2 volume)
    (h₂ : (∫⁻ v : V, ∫⁻ w : V, gaussianRelativeKernel β ρ v w * ‖f w‖ₑ * ‖g v‖ₑ) ≤
      C₂ * eLpNorm f 2 volume * eLpNorm g 2 volume) :
    (∫⁻ v : V, ∫⁻ w : V, (gaussianRelativeKernel α ρ v w + gaussianRelativeKernel β ρ v w) *
      ‖f w‖ₑ * ‖g v‖ₑ) ≤ (C₁ + C₂) * eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hM (r : ℝ) : Measurable (fun z : V × V =>
      gaussianRelativeKernel r ρ z.1 z.2 * ‖f z.2‖ₑ * ‖g z.1‖ₑ) := by
    refine ((?_: Measurable (fun z : V × V => gaussianRelativeKernel r ρ z.1 z.2)).mul
      (hf.enorm.comp measurable_snd)).mul (hg.enorm.comp measurable_fst)
    unfold gaussianRelativeKernel
    fun_prop
  let B (r : ℝ) (z : V × V) := gaussianRelativeKernel r ρ z.1 z.2 * ‖f z.2‖ₑ * ‖g z.1‖ₑ
  have hInner (v : V) :
      (∫⁻ w : V, B α (v, w) + B β (v, w)) =
        (∫⁻ w : V, B α (v, w)) + ∫⁻ w : V, B β (v, w) :=
    lintegral_add_left ((hM α).comp (measurable_const.prodMk measurable_id)) _
  have hEq (v w : V) :
      (gaussianRelativeKernel α ρ v w + gaussianRelativeKernel β ρ v w) * ‖f w‖ₑ * ‖g v‖ₑ =
        B α (v, w) + B β (v, w) := by simp only [B, add_mul]
  simp_rw [hEq, hInner]
  rw [lintegral_add_left (hM α).lintegral_prod_right', add_mul, add_mul]
  exact add_le_add h₁ h₂

/-- (6.7) for the angular-truncated kernel on Schwartz inputs, with a constant independent of the
truncation parameter. -/
private theorem exists_cutoff_polynomialMoment_le {K : CollisionKernel 3} {s γ : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (a b : ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (i : MacroMomentIdx) (f g : 𝓢(V, ℝ)),
      ‖symmetricPerturbationPairing (K.angularTruncation ε) f g (macroMomentSchwartz i)‖ₑ ≤
        M * eLpNorm (J a f) 2 volume * eLpNorm (J b g) 2 volume := by
  obtain ⟨D, hD, hB⟩ := exists_polynomialMoment_angular_bound h hs a b
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lintegral_gaussianRelativeKernel_mul_le
    (by linarith : -3 < γ + 1) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegral_gaussianRelativeKernel_mul_le
    (by linarith : -3 < γ + 2) (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨D * (C₁ + C₂), by finiteness, fun {ε} hε i f g => ?_⟩
  rw [symmetricPairing_angularTruncation_macroMoment_eq h hγ hk hkin hε]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hF : Measurable (J a f) :=
    (continuous_bracket_rpow a).measurable.mul f.continuous.measurable
  have hG : Measurable (J b g) :=
    (continuous_bracket_rpow b).measurable.mul g.continuous.measurable
  refine (lintegral_mono fun v => (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun w => hB hε i f g v w γ)).trans ?_
  simp_rw [lintegral_const_mul' D _ hD]
  have hBound := mul_le_mul_right
    (lintegral_add_gaussianRelativeKernel_mul_le hF hG (h₁ _ _ hF hG) (h₂ _ _ hF hG)) D
  simpa only [mul_assoc] using hBound

/-- The Schwartz velocity estimate (6.7) holds for every pair of real
velocity weights and all thirteen Gaussian polynomial tests. -/
theorem
    _root_.KineticTheory.Boltzmann.NonCutoff.IsPowerLawNonCutoff.exists_collisionForm_macroMoment_le
    {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (a b : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (i : MacroMomentIdx) (f g : 𝓢(V, ℝ)),
      ‖collisionForm K f g (macroMomentSchwartz i)‖ₑ ≤
        C * eLpNorm (J a f) 2 volume * eLpNorm (J b g) 2 volume := by
  obtain ⟨R, hR, hk, hkin, hμ⟩ := hK.exists_measurable_kinetic_representative
  obtain ⟨A, hA⟩ := hR.exists_angular_tail_bound
  obtain ⟨C, hC, h⟩ := exists_cutoff_polynomialMoment_le hA hR.s_lt_one
    hR.neg_three_lt_gamma hk hkin a b
  refine ⟨C, hC, fun i f g => ?_⟩
  rw [hK.collisionForm_eq_symmetricPairing]
  have hEq : symmetricPerturbationPairing K f g (macroMomentSchwartz i) =
      symmetricPerturbationPairing R f g (macroMomentSchwartz i) := by
    unfold symmetricPerturbationPairing
    rw [hμ]
  rw [hEq]
  refine le_of_tendsto (hR.tendsto_symmetricPairing_schwartz f g (macroMomentSchwartz i)).enorm ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h hε i f g

end KineticTheory.Boltzmann.AMUXY.JFA

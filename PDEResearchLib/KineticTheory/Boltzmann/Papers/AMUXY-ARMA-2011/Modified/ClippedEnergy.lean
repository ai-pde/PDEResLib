import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Gaussian
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.Linearized.TripleNormCoercivity.MixedGaussianEstimate
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicEnergyBounds
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Kernel

/-! # Clipped angular moments for the modified collision estimates -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "W" => V × S
local notation "Z" => (V × V) × S

/-- The clipped displacement compensates the kinetic power `-2s`. It
controls the pair of squared inputs at the incoming partner and anywhere
on the segment between the incoming and outgoing test velocities. -/
theorem exists_lintegral_clipped_segment_sq_le
    {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0} (hB : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ (-2 * s)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ {f h : V → ℝ},
      Measurable f → Continuous h →
      (∫⁻ x : Z, ENNReal.ofReal (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        h (AffineMap.lineMap x.1.1 (postVel x.1.1 x.1.2 x.2) τ) ^ 2 * f x.1.2 ^ 2)
        ∂K.collisionMeasure) ≤
        A * weightedVelocityEnergy 0 h * weightedVelocityEnergy 0 f := by
  let A : ℝ≥0∞ :=
    2 ^ (3 : ℕ) * (C * ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst 3 s))
  refine ⟨A, by dsimp only [A]; finiteness, fun τ hτ {f h} hf hh => ?_⟩
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let a (x : Z) := min (‖w x - x.1.1‖ ^ 2) 1 * h (AffineMap.lineMap x.1.1 (w x) τ) ^ 2
  have hw : Continuous w := by unfold w postVel; fun_prop
  have hline : Continuous (fun x : Z => AffineMap.lineMap x.1.1 (w x) τ) := by
    simp_rw [AffineMap.lineMap_apply_module']
    fun_prop
  have ha : Measurable a := by unfold a; fun_prop
  have hnonneg (x : Z) : 0 ≤ a x := mul_nonneg (le_min (sq_nonneg _) zero_le_one) (sq_nonneg _)
  refine JFA.lintegral_mul_partner_sq_le_of_slice_le K hk hB.measurable_ang
    ha hnonneg (β := 0) ?_ hf
  intro u
  let F (v : V) := ENNReal.ofReal (h v ^ 2)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (hh.pow 2)
  have hmoment := hB.lintegral_lintegral_relative_min_comp_postVel_le hfwd (by decide)
    hs₀ hs u one_pos hF hτ
  have he (v : V) (σ : S) :
      ENNReal.ofReal (K.B (v - u) σ * a ((v, u), σ)) =
      ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        min (‖postVel v u σ - v‖ ^ 2) (1 ^ 2)) *
        (ENNReal.ofReal (‖v - u‖ ^ (-2 * s)) *
          F (AffineMap.lineMap v (postVel v u σ) τ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (mul_nonneg (K.ang_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _)))]
    simp only [a, w, CollisionKernel.B, hkin _ (norm_nonneg _), one_pow]
    congr 1
    ring
  simp_rw [he]
  simpa only [A, F, one_pow, Real.one_rpow, ENNReal.ofReal_one, mul_one, weightedVelocityEnergy,
    Real.rpow_zero, one_mul] using hmoment

/-- A clipped Gaussian angular moment with an unweighted L² background.
The background and the Gaussian can each be at either end of the collision
segment. The test is at the fixed partner velocity. -/
theorem exists_lintegral_clipped_gaussian_background_slice_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (hB : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (o p : Bool) (u : V) {f : V → ℝ}, Continuous f →
      (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal (K.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) *
        min (‖postVel v u σ - v‖ ^ 2) 1 * ‖v - u‖ ^ γ *
        Real.exp (-(ρ * ‖if o then postVel v u σ else v‖ ^ 2)) *
        |f (if p then postVel v u σ else v)|) ∂sphereMeasure 3) ≤
        A * ENNReal.ofReal (bracket u ^ (γ + 2 * s)) * eLpNorm f 2 (volume : Measure V) := by
  let δ := γ + 2 * s
  let η := γ + δ
  let J : CollisionKernel 3 := { K with
    kin := fun r => |r| ^ η
    kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hJkin (r : ℝ) (hr : 0 ≤ r) : J.kin r = r ^ η := by simp only [J, abs_of_nonneg hr]
  have hJtail : HasAngularTailBound J s C := ⟨hB.measurable_ang, hB.lintegral_Ioc_le⟩
  have hη : -(3 : ℝ) < η + 2 * s := by dsimp [η, δ]; linarith
  have hρ₂ : 0 < 2 * ρ := by positivity
  obtain ⟨A₀, hA₀, hAin⟩ := hJtail.exists_lintegral_min_mul_gaussian_le
    (by decide) hs (by simpa only [Nat.cast_ofNat] using hη) hJkin hρ₂
  obtain ⟨A₁, hA₁, hAout⟩ := hJtail.exists_lintegral_min_mul_postGaussian_le
    hfwd (by decide) hs₀ hs (by simpa only [Nat.cast_ofNat] using hη) hJkin hρ₂
  let B : ℝ≥0∞ :=
    2 ^ (3 : ℕ) * (C * ENNReal.ofReal ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst 3 s))
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨(A₀ + A₁) ^ q * B ^ q, by dsimp only [B]; finiteness,
    fun o p u {f} hf => ?_⟩
  let μ : Measure W := volume.prod (sphereMeasure 3)
  let w (x : W) := postVel x.1 u x.2
  let r (x : W) := ‖x.1 - u‖
  let a (x : W) := K.ang (⟪x.1 - u, (x.2 : V)⟫ / r x) * min (‖w x - x.1‖ ^ 2) 1
  let g (x : W) := Real.exp (-(ρ * ‖if o then w x else x.1‖ ^ 2))
  let F (x : W) := f (if p then w x else x.1)
  let U (x : W) := ENNReal.ofReal (a x * r x ^ η * g x ^ 2)
  let Y (x : W) := ENNReal.ofReal (a x * r x ^ (-2 * s) * F x ^ 2)
  have hv : Continuous (fun x : W => x.1) := continuous_fst
  have hw : Continuous w := by
    change Continuous (fun x : V × S => postVel x.1 u x.2)
    unfold postVel
    fun_prop
  have hr : Continuous r := (hv.sub continuous_const).norm
  have hangle : Continuous (fun x : W => ⟪x.1 - u, (x.2 : V)⟫) := by
    fun_prop
  have ha : Measurable a := (hB.measurable_ang.comp (hangle.measurable.div hr.measurable)).mul
    (((hw.sub hv).norm.measurable.pow_const _).min measurable_const)
  have hg : Measurable g := by cases o <;> unfold g <;> simp only [Bool.false_eq_true,
    if_false, if_true] <;> fun_prop
  have hF : Measurable F := by cases p <;> unfold F <;> simp only [Bool.false_eq_true,
    if_false, if_true] <;> fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have ha₀ (x : W) : 0 ≤ a x :=
    mul_nonneg (K.ang_nonneg _) (le_min (sq_nonneg _) zero_le_one)
  have he (x : W) : ENNReal.ofReal (a x * r x ^ γ * g x * |F x|) =
      U x ^ q * Y x ^ q := by
    have hg₀ : 0 ≤ g x := Real.exp_nonneg _
    have hr₀ : 0 ≤ r x := norm_nonneg _
    have hsquare : (ENNReal.ofReal (a x * r x ^ γ * g x * |F x|)) ^ 2 = U x * Y x := by
      rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg (mul_nonneg (ha₀ x)
        (Real.rpow_nonneg hr₀ _)) hg₀) (abs_nonneg _))]
      unfold U Y
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg (ha₀ x) (Real.rpow_nonneg hr₀ _)) (sq_nonneg _))]
      rcases (norm_nonneg (x.1 - u)).eq_or_lt with hzero | hpos
      · have hx : x.1 = u := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        have hW : w x = x.1 := by
          dsimp only [w]
          rw [hx]
          simp [postVel, ← add_smul]
          norm_num
        simp only [a, hW, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), mul_zero, zero_mul]
      · congr 1
        have hp : (r x ^ γ) ^ 2 = r x ^ (η + (-2 * s)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hpos.le]
          congr 1
          dsimp only [η, δ]
          ring
        rw [mul_pow, mul_pow, mul_pow, sq_abs, hp, Real.rpow_add hpos]
        ring
    have hsquare' := congrArg (fun z : ℝ≥0∞ => z ^ q) hsquare
    change ((ENNReal.ofReal (a x * r x ^ γ * g x * |F x|)) ^ (2 : ℕ)) ^ q =
      (U x * Y x) ^ q at hsquare'
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * q = 1 by norm_num [q], ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq] at hsquare'
    exact hsquare'
  have hUa : (∫⁻ x, U x ∂μ)
    ≤ (A₀ + A₁) * ENNReal.ofReal (bracket u ^ (η + 2 * s)) := by
    rw [lintegral_prod _ hU.aemeasurable]
    cases o
    · let G (v : V) := ∫⁻ σ : S, ENNReal.ofReal (J.B (v - u) σ *
          min (‖postVel v u σ - v‖ ^ 2) 1 * Real.exp (-((2 * ρ) * ‖v‖ ^ 2)))
            ∂sphereMeasure 3
      have hEq (v : V) (σ : S) : U (v, σ) = ENNReal.ofReal (J.B (v - u) σ *
          min (‖postVel v u σ - v‖ ^ 2) 1 * Real.exp (-((2 * ρ) * ‖v‖ ^ 2))) := by
        simp only [U, a, w, g, r, Bool.false_eq_true, if_false, J, CollisionKernel.B]
        rw [abs_of_nonneg (norm_nonneg _)]
        rw [pow_two (Real.exp _), ← Real.exp_add]
        have he : -(ρ * ‖v‖ ^ 2) + -(ρ * ‖v‖ ^ 2) =
            -((2 * ρ) * ‖v‖ ^ 2) := by ring
        rw [he]
        congr 1
        ring
      simp_rw [hEq]
      change (∫⁻ v, G v) ≤ _
      rw [← lintegral_add_right_eq_self G u]
      simp only [G, add_sub_cancel_right, postVel_sub_self_eq_neg, norm_neg]
      exact (hAin u).trans (mul_le_mul_left le_self_add _)
    · have hEq (v : V) (σ : S) : U (v, σ) = ENNReal.ofReal (J.B (v - u) σ *
          min (‖postVel v u σ - v‖ ^ 2) 1 * Real.exp (-((2 * ρ) * ‖postVel v u σ‖ ^
            2))) := by
        simp only [U, a, w, g, r, if_true, J, CollisionKernel.B]
        rw [abs_of_nonneg (norm_nonneg _)]
        rw [pow_two (Real.exp _), ← Real.exp_add]
        have he : -(ρ * ‖postVel v u σ‖ ^ 2) + -(ρ * ‖postVel v u σ‖ ^ 2) =
            -((2 * ρ) * ‖postVel v u σ‖ ^ 2) := by ring
        rw [he]
        congr 1
        ring
      simp_rw [hEq]
      exact (hAout u).trans (mul_le_mul_left le_add_self _)
  have hYa : (∫⁻ x, Y x ∂μ) ≤ B * weightedVelocityEnergy 0 f := by
    rw [lintegral_prod _ hY.aemeasurable]
    let H (v : V) := ENNReal.ofReal (f v ^ 2)
    have hH : Continuous H := ENNReal.continuous_ofReal.comp (hf.pow 2)
    have hτ (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :=
      hB.lintegral_lintegral_relative_min_comp_postVel_le hfwd (by decide) hs₀ hs u
        one_pos hH hτ
    have hprod (v : V) (σ : S) : Y (v, σ) =
        ENNReal.ofReal (a (v, σ)) * (ENNReal.ofReal (r (v, σ) ^ (-2 * s)) *
          H (if p then w (v, σ) else v)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul (ha₀ _)]
      dsimp only [Y, H, F]
      rw [mul_assoc]
    simp_rw [hprod]
    cases p
    · simpa only [B, H, a, w, r, Bool.false_eq_true, if_false, AffineMap.lineMap_apply_zero,
        one_pow, Real.one_rpow, mul_one, weightedVelocityEnergy, Real.rpow_zero, one_mul]
        using hτ 0 (left_mem_Icc.mpr zero_le_one)
    · simpa only [B, H, a, w, r, if_true, AffineMap.lineMap_apply_one,
        one_pow, Real.one_rpow, mul_one, weightedVelocityEnergy, Real.rpow_zero, one_mul]
        using hτ 1 (right_mem_Icc.mpr zero_le_one)
  have hroot (N : ℝ≥0∞) : (N ^ (2 : ℕ)) ^ q = N := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * q = 1 by norm_num [q],
      ENNReal.rpow_one]
  have hbar : ENNReal.ofReal (bracket u ^ (η + 2 * s)) =
      (ENNReal.ofReal (bracket u ^ δ)) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow (bracket_rpow_nonneg _ _), ← Real.rpow_two,
      ← Real.rpow_mul (bracket_pos _).le]
    congr 2
    dsimp only [η, δ]
    ring
  have hnorm : weightedVelocityEnergy 0 f = (eLpNorm f 2 (volume : Measure V)) ^ 2 := by
    rw [weightedVelocityEnergy_eq_eLpNorm_sq]
    simp only [zero_div, Real.rpow_zero, one_mul]
  have hf₀ : Measurable (fun x => ENNReal.ofReal (a x * r x ^ γ * g x * |F x|)) := by
    fun_prop
  change (∫⁻ v : V, ∫⁻ σ : S, ENNReal.ofReal
    (a (v, σ) * r (v, σ) ^ γ * g (v, σ) * |F (v, σ)|) ∂sphereMeasure 3) ≤ _
  rw [← lintegral_prod _ hf₀.aemeasurable]
  simp_rw [he]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hU.pow_const q).aemeasurable (hY.pow_const q).aemeasurable
  have hpow (N : ℝ≥0∞) : (N ^ q) ^ (2 : ℝ) = N := by
    rw [← ENNReal.rpow_mul, show q * (2 : ℝ) = 1 by norm_num [q], ENNReal.rpow_one]
  simp only [Pi.mul_apply, hpow] at hCS
  refine hCS.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hUa hq)
    (ENNReal.rpow_le_rpow hYa hq)).trans_eq ?_)
  rw [hbar, hnorm, ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    hroot, hroot]
  simp only [δ]
  ac_rfl

/-- Lift the clipped Gaussian slice estimate to the collision measure. -/
theorem exists_lintegral_clipped_gaussian_background_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (o p : Bool) {f h : V → ℝ}, Continuous f → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (
        min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        Real.exp (-(ρ * ‖if o then postVel x.1.1 x.1.2 x.2 else x.1.1‖ ^ 2)) *
        |f (if p then postVel x.1.1 x.1.2 x.2 else x.1.1)| * h x.1.2 ^ 2)
        ∂K.collisionMeasure) ≤
        A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h := by
  obtain ⟨J, hJ, hk, hkin, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨B, hB⟩ := hJ.exists_angular_tail_bound
  obtain ⟨A, hA, hslice⟩ := exists_lintegral_clipped_gaussian_background_slice_le
    hB hJ.forward_supported hJ.s_pos.le hJ.s_lt_one hβ hρ
  refine ⟨A, hA, fun o p {f h} hf hh => ?_⟩
  rw [he]
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let a (x : Z) := min (‖w x - x.1.1‖ ^ 2) 1 *
    Real.exp (-(ρ * ‖if o then w x else x.1.1‖ ^ 2)) *
      |f (if p then w x else x.1.1)|
  have hw : Continuous w := by unfold w postVel; fun_prop
  have ha : Measurable a := by
    cases o <;> cases p <;> simp only [a, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have ha₀ (x : Z) : 0 ≤ a x := mul_nonneg (mul_nonneg
    (le_min (sq_nonneg _) zero_le_one) (Real.exp_nonneg _)) (abs_nonneg _)
  refine JFA.lintegral_mul_partner_sq_le_of_slice_le J hk hJ.measurable_angular
    ha ha₀ (β := γ + 2 * s) ?_ hh
  intro u
  have hEq (v : V) (σ : S) : J.B (v - u) σ * a ((v, u), σ) =
      J.ang (⟪v - u, (σ : V)⟫ / ‖v - u‖) * min (‖postVel v u σ - v‖ ^ 2) 1 *
        ‖v - u‖ ^ γ * Real.exp (-(ρ * ‖if o then postVel v u σ else v‖ ^ 2)) *
        |f (if p then postVel v u σ else v)| := by
    simp only [a, w, CollisionKernel.B, hkin _ (norm_nonneg _)]
    ring
  simp_rw [hEq]
  exact (hslice o p u hf).trans_eq (mul_right_comm _ _ _)

/-- For a background at the incoming partner, the clipped Gaussian
coefficient controls a squared test at either its incoming or outgoing velocity. -/
theorem exists_lintegral_clipped_gaussian_test_le
    {K : CollisionKernel 3} {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (o b : Bool) {f h : V → ℝ}, Continuous f → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (
        min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        Real.exp (-(ρ * ‖if o then postVelStar x.1.1 x.1.2 x.2 else x.1.2‖ ^ 2)) *
        |f x.1.2| * h (if b then postVel x.1.1 x.1.2 x.2 else x.1.1) ^ 2)
        ∂K.collisionMeasure) ≤
        A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h := by
  obtain ⟨J, hJ, hk, _, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_clipped_gaussian_background_le hJ hβ hρ
  refine ⟨A, hA, fun o b {f h} hf hh => ?_⟩
  rw [he]
  let G (p : (V × V) × (V × V)) :=
    ENNReal.ofReal (min (‖p.2.1 - p.1.1‖ ^ 2) 1 *
      Real.exp (-(ρ * ‖if o then p.2.2 else p.1.2‖ ^ 2)) *
        |f p.1.2| * h (if b then p.2.1 else p.1.1) ^ 2)
  have hG : Measurable G := by
    cases o <;> cases b <;> simp only [G, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  change (∫⁻ x : Z, G (collisionPair x) ∂J.collisionMeasure) ≤ _
  have hd (x : Z) :
      ‖postVelStar x.1.1 x.1.2 x.2 - x.1.2‖ =
        ‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ := by rw [postVelStar_sub_self, norm_neg]
  cases b
  · rw [lintegral_collisionPair_swap_labels J hk hJ.measurable_angular hG]
    simpa only [G, collisionPair, Prod.fst_swap, Prod.snd_swap, hd,
      Bool.false_eq_true, if_false] using hbound o false hf hh
  · rw [← lintegral_collisionPair_reverse_eq J hk hJ.measurable_angular hG]
    cases o
    · simpa only [G, collisionPair, Prod.fst_swap, Prod.snd_swap, hd, norm_sub_rev,
        Bool.false_eq_true, if_false, if_true] using hbound true true hf hh
    · simpa only [G, collisionPair, Prod.fst_swap, Prod.snd_swap, hd, norm_sub_rev,
        Bool.false_eq_true, if_false, if_true] using hbound false true hf hh

/-- The squared Gaussian increment term in (4.7), with a uniform constant
on the interval and with either the incoming or the outgoing test. -/
theorem exists_lintegral_muKappa_increment_sq_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ (b : Bool) {f h : V → ℝ},
      Continuous f → Measurable h →
      (∫⁻ x : Z, ENNReal.ofReal (
        (muKappa ρ κ t (postVelStar x.1.1 x.1.2 x.2) - muKappa ρ κ t x.1.2) ^ 2 *
        |f x.1.2| * h (if b then postVel x.1.1 x.1.2 x.2 else x.1.1) ^ 2)
        ∂K.collisionMeasure) ≤
        A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h := by
  obtain ⟨C, hC, hclip⟩ := exists_muKappa_sub_sq_le_clipped hκ hT₀ hT
  obtain ⟨A, hA, hbound⟩ := exists_lintegral_clipped_gaussian_test_le hK hβ hT
  refine ⟨ENNReal.ofReal C * (A + A), by finiteness, fun t ht b {f h} hf hh => ?_⟩
  let w (x : Z) := postVel x.1.1 x.1.2 x.2
  let u' (x : Z) := postVelStar x.1.1 x.1.2 x.2
  let Q (x : Z) := min (‖w x - x.1.1‖ ^ 2) 1
  let H (x : Z) := |f x.1.2| * h (if b then w x else x.1.1) ^ 2
  let G (o : Bool) (x : Z) := Real.exp (-((ρ - κ * T) * ‖if o then u' x else x.1.2‖ ^ 2))
  let F (o : Bool) (x : Z) := ENNReal.ofReal (Q x * G o x * H x)
  have hF (o : Bool) : Measurable (F o) := by
    cases o <;> cases b <;> simp only [F, Q, G, H, Bool.false_eq_true, if_true, if_false]
      <;> simp only [w, u', postVel, postVelStar] <;> fun_prop
  have hH (x : Z) : 0 ≤ H x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hQ (x : Z) : 0 ≤ Q x := le_min (sq_nonneg _) zero_le_one
  have hμ (v : V) : muKappa ρ κ T v ≤ Real.exp (-((ρ - κ * T) * ‖v‖ ^ 2)) :=
    Real.exp_le_exp.mpr (by
      linarith only [hT])
  have hpoint (x : Z) :
      ENNReal.ofReal ((muKappa ρ κ t (u' x) - muKappa ρ κ t x.1.2) ^ 2 * H x) ≤
        ENNReal.ofReal C * (F true x + F false x) := by
    have hd : ‖u' x - x.1.2‖ = ‖w x - x.1.1‖ := by
      dsimp only [u', w]
      rw [postVelStar_sub_self, norm_neg]
    have h := hclip t ht x.1.2 (u' x)
    rw [hd] at h
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (hH x))).trans ?_
    have he : C * Q x * (G true x + G false x) * H x =
        C * (Q x * G true x * H x + Q x * G false x * H x) := by ring
    calc
      _ ≤ ENNReal.ofReal (C * Q x * (G true x + G false x) * H x) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (hμ _) (hμ _)) (mul_nonneg hC (hQ x))) (hH x)
      _ = _ := by
        rw [he, ENNReal.ofReal_mul hC, ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (hQ x) (Real.exp_nonneg _)) (hH x))
          (mul_nonneg (mul_nonneg (hQ x) (Real.exp_nonneg _)) (hH x))]
  have hi (o : Bool) : (∫⁻ x, F o x ∂K.collisionMeasure) ≤
      A * eLpNorm f 2 (volume : Measure V) * weightedVelocityEnergy (γ + 2 * s) h := by
    simpa only [F, Q, G, H, w, u', mul_assoc] using hbound o b hf hh
  simp_rw [mul_assoc]
  refine (lintegral_mono hpoint).trans ?_
  change (∫⁻ x, ENNReal.ofReal C * (F true + F false) x ∂K.collisionMeasure) ≤ _
  rw [lintegral_const_mul _ ((hF true).add (hF false))]
  simp only [Pi.add_apply]
  rw [lintegral_add_left (hF true)]
  exact (mul_le_mul_right (add_le_add (hi true) (hi false)) _).trans_eq (by
    rw [add_mul]
    ac_rfl)

end KineticTheory.Boltzmann.AMUXY.ARMA

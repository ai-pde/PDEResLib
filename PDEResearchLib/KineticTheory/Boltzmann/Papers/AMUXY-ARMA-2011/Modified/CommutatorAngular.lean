import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.ScaledMomentumTransfer
import PDEResearchLib.Toolkit.Calculus.Differentiation.TaylorSegment

/-! # Signed angular average of the spatial-velocity weight increment -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1

private def velocityDirection : V →L[ℝ] HilbertPhase :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V V)

private theorem velocityDirection_apply (u : V) :
    velocityDirection u = WithLp.toLp 2 ((0 : V), u) := rfl

private theorem velocityDirection_norm (u : V) : ‖velocityDirection u‖ = ‖u‖ := by
  rw [velocityDirection_apply]
  exact WithLp.norm_toLp_snd 2 V V u

/-- A uniform Taylor bound in velocity with the spatial coordinate fixed. -/
private theorem exists_spatialVelocityWeight_taylor_le (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x v u : V) (σ : S), 0 ≤ ⟪v - u, (σ : V)⟫ →
      let W := spatialVelocityWeight α ℓ
      let z := WithLp.toLp 2 (x, v)
      let d := postVel v u σ - v
      ‖W (WithLp.toLp 2 (x, postVel v u σ)) - W z -
        fderiv ℝ W z (velocityDirection d)‖ₑ ≤
        ENNReal.ofReal (A * bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W z * ‖d‖
          ^ 2) := by
  obtain ⟨A, hA, hess⟩ :=
    exists_norm_secondFDeriv_spatialVelocityWeight_on_collision_segment α ℓ hα
  refine ⟨A, hA, ?_⟩
  intro x v u σ hs W z d
  have hW : ContDiff ℝ ∞ W :=
    ((contDiff_bracket_rpow ℓ).comp (WithLp.sndL 2 ℝ V V).contDiff).mul
      (contDiff_bracket_rpow (-α))
  let b := A * bracket u ^ (α + |ℓ - 2|) * (bracket v ^ (-2 : ℝ) * W z)
  have hb : 0 ≤ b := by
    dsimp only [b, W, spatialVelocityWeight, spatialWeight]
    exact mul_nonneg (mul_nonneg hA (bracket_rpow_nonneg _ _))
      (mul_nonneg (bracket_rpow_nonneg _ _) (mul_nonneg
        (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)))
  have hx : z + velocityDirection d = WithLp.toLp 2 (x, postVel v u σ) := by
    rw [velocityDirection_apply]
    apply WithLp.ofLp_injective 2
    change (x + 0, v + (postVel v u σ - v)) = (x, postVel v u σ)
    simp [add_sub_cancel]
  have hseg (t : ℝ) : z + t • velocityDirection d =
      WithLp.toLp 2 (x, AffineMap.lineMap v (postVel v u σ) t) := by
    rw [velocityDirection_apply, AffineMap.lineMap_apply_module']
    apply WithLp.ofLp_injective 2
    change (x + t • (0 : V), v + t • d) = (x, t • d + v)
    simp [add_comm]
  have hH : (∫⁻ t in Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ W) (z + t • velocityDirection d)‖ₑ) ≤ ENNReal.ofReal b := by
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal b :=
        setLIntegral_mono' measurableSet_Icc fun t ht => by
          rw [← ofReal_norm, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hseg]
          exact ENNReal.ofReal_le_ofReal
            (hess (norm_eq_of_mem_sphere σ) hs (lineMap_mem_segment ℝ v _ ht) x)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, mul_one]
  rw [← hx]
  have hW₂ : ContDiff ℝ 2 W := contDiff_infty.mp hW 2
  refine ((enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hW₂ z
    (velocityDirection d)).trans (mul_le_mul_right hH _)).trans_eq ?_
  rw [velocityDirection_norm, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  dsimp only [b]
  ring

/-- The azimuthal average of the weight increment gains the second angular
moment. Its linear and quadratic kinetic factors are kept separately. -/
theorem exists_enorm_integral_spatialVelocityWeight_increment_le
    {s : ℝ} (hs : s < 1) (C : ℝ≥0) (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {K : CollisionKernel 3},
      HasAngularTailBound K s C → IsForwardSupported K → ∀ (x v u : V), v ≠ u →
      let z := v - u
      let b (σ : S) := K.ang (⟪z, (σ : V)⟫ / ‖z‖)
      let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      let X (σ : S) := b σ * (W (postVel v u σ) - W v)
      Integrable X (sphereMeasure 3) →
      Integrable (fun σ : S => b σ • postVelStar z 0 σ) (sphereMeasure 3) →
      ‖∫ σ : S, X σ ∂sphereMeasure 3‖ₑ ≤ A * ENNReal.ofReal
        (bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W v * ‖z‖ ^ 2 +
          bracket v ^ (-1 : ℝ) * W v * ‖z‖) := by
  obtain ⟨D, hD, htaylor⟩ := exists_spatialVelocityWeight_taylor_le α ℓ hα
  obtain ⟨E, hE, hgrad⟩ := exists_norm_iteratedFDeriv_spatialVelocityWeight_le α ℓ 1
  let J := (C : ℝ≥0∞) * ENNReal.ofReal (angularMomentConst 3 s)
  refine ⟨(ENNReal.ofReal D + ENNReal.ofReal E) * J, by dsimp only [J]; finiteness, ?_⟩
  intro K hB hfw x v u hv z b W X hX hV
  let μ := sphereMeasure 3
  let L := (fderiv ℝ (spatialVelocityWeight α ℓ) (WithLp.toLp 2 (x, v))).comp velocityDirection
  let d (σ : S) := postVelStar z 0 σ
  let Y (σ : S) := -(L (b σ • d σ))
  let τ (σ : S) := (1 - ⟪z, (σ : V)⟫ / ‖z‖) / 2
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hY : Integrable Y μ := (L.integrable_comp hV).neg
  have hd (σ : S) : postVel v u σ - v = -d σ := postVel_sub_self_eq_neg v u σ
  have hτ (σ : S) : ‖d σ‖ ^ 2 = ‖z‖ ^ 2 * τ σ := by
    dsimp only [d, τ]
    rw [norm_postVelStar_zero_sq_eq _ (norm_eq_of_mem_sphere σ)]
    field_simp [hz.ne']
  have hτ₀ (σ : S) : 0 ≤ τ σ := by
    have hle := (abs_le.mp (abs_inner_div_norm_le_one z (norm_eq_of_mem_sphere σ))).2
    dsimp only [τ]
    linarith
  have hd₂ : (∫⁻ σ : S, ENNReal.ofReal (b σ * ‖d σ‖ ^ 2) ∂μ) ≤
      J * ENNReal.ofReal (‖z‖ ^ 2) := by
    simpa only [J, ENNReal.ofReal_mul (angularMomentConst_nonneg hs), mul_assoc] using
      hB.lintegral_sphere_postVelStar_sq_le (by decide) hs z
  have hmoment : (∫⁻ σ : S, ENNReal.ofReal (b σ * τ σ) ∂μ) ≤ J := by
    have he (σ : S) : ENNReal.ofReal (b σ * ‖d σ‖ ^ 2) =
        ENNReal.ofReal (‖z‖ ^ 2) * ENNReal.ofReal (b σ * τ σ) := by
      rw [hτ, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    have h := hd₂
    simp_rw [he] at h
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm J] at h
    exact (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (‖z‖ ^ 2) ≠ 0)
      ENNReal.ofReal_ne_top).mp h
  let U := bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W v
  let G := bracket v ^ (-1 : ℝ) * W v
  have hW₀ : 0 ≤ W v := mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)) hW₀
  have hG : 0 ≤ G := mul_nonneg (bracket_rpow_nonneg _ _) hW₀
  have hr : ‖∫ σ : S, (X σ - Y σ) ∂μ‖ₑ ≤ ENNReal.ofReal D * J *
      ENNReal.ofReal (U * ‖z‖ ^ 2) := by
    have he (σ : S) : ‖X σ - Y σ‖ₑ ≤
        ENNReal.ofReal (D * U) * ENNReal.ofReal (b σ * ‖d σ‖ ^ 2) := by
      by_cases hσ : 0 ≤ ⟪z, (σ : V)⟫
      · have hXY : X σ - Y σ =
            b σ * (W (postVel v u σ) - W v - L (postVel v u σ - v)) := by
          simp only [X, Y, hd, map_smul, map_neg, smul_eq_mul]
          ring
        rw [hXY, enorm_mul, Real.enorm_of_nonneg (K.ang_nonneg _)]
        have hh := htaylor x v u σ hσ
        change ‖W (postVel v u σ) - W v - L (postVel v u σ - v)‖ₑ ≤ _ at hh
        refine (mul_le_mul_right hh _).trans_eq ?_
        rw [hd, norm_neg, ENNReal.ofReal_mul (K.ang_nonneg _), ← mul_assoc]
        rw [show D * bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W v * ‖d σ‖ ^ 2 =
          (D * U) * ‖d σ‖ ^ 2 by dsimp only [U]; ring]
        rw [ENNReal.ofReal_mul (mul_nonneg hD hU)]
        ac_rfl
      · have hzero : b σ = 0 := hfw.ang_div_norm_eq_zero_of_inner_neg
          (norm_eq_of_mem_sphere σ) (lt_of_not_ge hσ)
        simp only [X, Y, hzero, zero_mul, zero_smul, map_zero, neg_zero, sub_self, enorm_zero]
        exact bot_le
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono he).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right hd₂ _).trans_eq (by
      rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hU]; ac_rfl)
  have hy : ‖∫ σ : S, Y σ ∂μ‖ₑ
    ≤ ENNReal.ofReal E * J * ENNReal.ofReal (G * ‖z‖) := by
    have he : (∫ σ : S, Y σ ∂μ) = -((∫ σ : S, b σ * τ σ ∂μ) * L z) := by
      unfold Y
      rw [integral_neg, L.integral_comp_comm (φ := fun σ => b σ • d σ) hV]
      change -(L (∫ σ : S, b σ • postVelStar z 0 σ ∂sphereMeasure 3)) = _
      rw [integral_smul_postVelStar_zero_eq z hV, map_smul]
      rfl
    rw [he, enorm_neg, enorm_mul]
    have hscalar : ‖∫ σ : S, b σ * τ σ ∂μ‖ₑ ≤ J := by
      refine (enorm_integral_le_lintegral_enorm _).trans
        ((lintegral_congr fun σ => ?_).le.trans hmoment)
      exact Real.enorm_of_nonneg (mul_nonneg (K.ang_nonneg _) (hτ₀ σ))
    have hL : ‖L z‖ₑ ≤ ENNReal.ofReal E * ENNReal.ofReal (G * ‖z‖) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hE]
      apply ENNReal.ofReal_le_ofReal
      unfold L
      rw [ContinuousLinearMap.comp_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [velocityDirection_norm, ← norm_iteratedFDeriv_one, ← mul_assoc]
      have hg := hgrad (WithLp.toLp 2 (x, v))
      rw [show (WithLp.toLp 2 (x, v)).snd = v from rfl, Nat.cast_one] at hg
      change ‖iteratedFDeriv ℝ 1 (spatialVelocityWeight α ℓ) (WithLp.toLp 2 (x, v))‖ ≤
        E * bracket v ^ (-(1 : ℝ)) * W v at hg
      exact mul_le_mul_of_nonneg_right (by simpa only [G, mul_assoc] using hg)
        (norm_nonneg _)
    exact (mul_le_mul' hscalar hL).trans_eq (by ac_rfl)
  have he : (∫ σ : S, X σ ∂μ) =
      (∫ σ : S, (X σ - Y σ) ∂μ) + ∫ σ : S, Y σ ∂μ := by
    rw [integral_sub hX hY, sub_add_cancel]
  rw [he]
  refine (enorm_add_le _ _).trans ((add_le_add hr hy).trans ?_)
  change _ ≤ _ * ENNReal.ofReal (U * ‖z‖ ^ 2 + G * ‖z‖)
  rw [ENNReal.ofReal_add (mul_nonneg hU (sq_nonneg _)) (mul_nonneg hG (norm_nonneg _)), mul_add]
  gcongr
  · exact le_self_add
  · exact le_add_self

end KineticTheory.Boltzmann.AMUXY.ARMA

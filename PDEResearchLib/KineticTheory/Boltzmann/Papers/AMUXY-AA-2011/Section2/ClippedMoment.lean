import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-AA-2011».Kernel
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.GaussianIntegration
/-! # The clipped collision moment for the Gaussian difference term -/
open MeasureTheory Metric PDEResLib
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.AA
open JFA NonCutoff
local notation "V" => Vel 3
local notation "S" => sphere (0 : V) 1
local notation "Z" => (V × V) × S
/-- The clipped displacement moment with one factor at each incoming
velocity, as required for the (D_1) term of Proposition 2.4. -/
theorem exists_lintegral_clipped_pair_le {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hhard : HardPotential s γ) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f g : V → ℝ}, Measurable f → Measurable g →
      (∫⁻ x : Z, ENNReal.ofReal (min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 *
        g x.1.1 ^ 2 * f x.1.2 ^ 2) ∂K.collisionMeasure) ≤
      A * weightedVelocityEnergy (γ + 2 * s) g * weightedVelocityEnergy (γ + 2 * s) f := by
  obtain ⟨J, hJ, hkm, hkin, he, _⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨C, hC⟩ := hJ.exists_angular_tail_bound
  let β := γ + 2 * s
  have hβ : 0 < β := hhard
  let B := angularMomentConst 3 s
  have hB : 0 ≤ B := angularMomentConst_nonneg hJ.s_lt_one
  let D := (2 : ℝ) ^ β
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  let A := C * ENNReal.ofReal (B * D)
  refine ⟨A, by unfold A; finiteness, fun {f g} hf hg => ?_⟩
  rw [he]
  let a (x : Z) := min (‖postVel x.1.1 x.1.2 x.2 - x.1.1‖ ^ 2) 1 * g x.1.1 ^ 2
  have ha : Measurable a := by unfold a; fun_prop
  have h₀ (x : Z) : 0 ≤ a x := mul_nonneg (le_min (sq_nonneg _) zero_le_one) (sq_nonneg _)
  have hMoment (v w : V) :
      (∫⁻ σ : S, ENNReal.ofReal (J.B (v - w) σ * a ((v, w), σ)) ∂sphereMeasure 3) ≤
        A * ENNReal.ofReal (bracket w ^ β) * ENNReal.ofReal (bracket v ^ β * g v ^ 2) := by
    let z := v - w
    have hz (σ : S) : ‖postVel v w σ - v‖ = ‖postVelStar z 0 σ‖ := by
      rw [postVel_sub_self_eq_neg, norm_neg]
    have hc (σ : S) : ENNReal.ofReal (J.B (v - w) σ * a ((v, w), σ)) =
        ENNReal.ofReal (J.kin ‖z‖ * g v ^ 2) *
          ENNReal.ofReal (J.ang (⟪z, (σ : V)⟫ / ‖z‖) * min (‖postVelStar z 0 σ‖ ^ 2) 1) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (J.kin_nonneg _) (sq_nonneg _))]
      simp only [a, CollisionKernel.B, hz, z]
      congr 1
      ring
    simp_rw [hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hθ := hC.lintegral_sphere_min_postVelStar_le (by decide) hJ.s_lt_one z one_pos
    simp only [one_pow, Real.one_rpow, mul_one] at hθ
    refine (mul_le_mul_right hθ _).trans ?_
    have hb : ‖z‖ ^ β ≤ D * bracket w ^ β * bracket v ^ β := by
      have hn : ‖z‖ ≤ 2 * bracket w * bracket v := by
        have hw := le_mul_of_one_le_right (bracket_pos w).le (one_le_bracket v)
        have hv := le_mul_of_one_le_left (bracket_pos v).le (one_le_bracket w)
        calc
          _ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ _ := (add_le_add ((norm_le_bracket _).trans hv)
            ((norm_le_bracket _).trans hw)).trans_eq (by ring)
      have hr := Real.rpow_le_rpow (norm_nonneg _) hn hβ.le
      rwa [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos w).le) (bracket_pos v).le,
        Real.mul_rpow (by norm_num) (bracket_pos w).le] at hr
    have hk : J.kin ‖z‖ * ‖z‖ ^ (2 * s) = ‖z‖ ^ β := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz₀ | hz₀
      · rw [← hz₀, Real.zero_rpow (by linarith [hJ.s_pos]), mul_zero, Real.zero_rpow hβ.ne']
      · rw [hkin _ hz₀.le, ← Real.rpow_add hz₀]
    unfold A
    calc
      _ = C * ENNReal.ofReal (B * ‖z‖ ^ β * g v ^ 2) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg (J.kin_nonneg _) (sq_nonneg _))]
        congr 2
        rw [← hk]
        dsimp only [B]
        ring
      _ ≤ C * ENNReal.ofReal (B * D * bracket w ^ β * (bracket v ^ β * g v ^ 2)) := by
        apply mul_le_mul_right _ _
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hB) (sq_nonneg _)).trans_eq
          (by ring)
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB hD) (bracket_rpow_nonneg _ _)),
          ENNReal.ofReal_mul (mul_nonneg hB hD)]
        simp only [mul_assoc, le_refl]
  refine lintegral_mul_partner_sq_le_of_slice_le J hkm hJ.measurable_angular ha h₀ ?_ hf
  intro w
  have hmg : Measurable (fun v => ENNReal.ofReal (bracket v ^ β * g v ^ 2)) :=
    (((continuous_bracket_rpow _).measurable).mul (hg.pow_const _)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ v, (A * ENNReal.ofReal (bracket w ^ β)) *
        ENNReal.ofReal (bracket v ^ β * g v ^ 2) := lintegral_mono fun v => hMoment v w
    _ = _ := by rw [lintegral_const_mul _ hmg]; unfold weightedVelocityEnergy; ring
end KineticTheory.Boltzmann.AMUXY.AA

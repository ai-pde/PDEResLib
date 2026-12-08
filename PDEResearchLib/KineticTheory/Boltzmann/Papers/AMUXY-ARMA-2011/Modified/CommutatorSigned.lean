import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.CommutatorAngular
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.Cancellation
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.CommutatorAngularCancellation

/-! # The signed part of the modified weight commutator -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1

/-- The incoming test and Gaussian term of Lemma 4.9 is bounded after
performing the angular integral. -/
theorem exists_enorm_modified_commutator_signed_le
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT : 0 < ρ - κ * T) (hs' : 0 < s') (hss' : s' < s)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s') (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ t ≤ T, ∀ ε > 0, ∀ (x : V) (f G h : S),
      let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
      let N := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (max (2 * s' - 1) 0) 2)‖ₑ
      ‖∫ v : V, ∫ u : V, f u * muKappa ρ κ t u * G v * h v * (W v)⁻¹ *
        (∫ σ : Ω, (K.angularTruncation ε).B (v - u) σ *
          (W (postVel v u σ) - W v) ∂sphereMeasure 3)‖ₑ ≤
        A * N * weightedVelocityEnergy γ G ^ (1 / 2 : ℝ) *
          weightedVelocityEnergy (γ + 2 * s) h ^ (1 / 2 : ℝ) := by
  let j := max (2 * s' - 1) 0
  have hj₀ : 0 ≤ j := le_max_right _ _
  have hj₁ : j < s := by
    dsimp only [j]
    exact max_lt (by linarith [hK.s_lt_one]) hK.s_pos
  have hj₁' : j < 3 / 2 := by linarith [hK.s_lt_one]
  have hβ₁ : -(3 / 2 : ℝ) < γ + 1 + j := by
    have hj := le_max_left (2 * s' - 1) (0 : ℝ)
    change 2 * s' - 1 ≤ j at hj
    linarith
  have hβ₂ : -(3 / 2 : ℝ) < γ + 2 + j := by linarith
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  obtain ⟨C, hC, hAngular⟩ :=
    exists_enorm_integral_spatialVelocityWeight_increment_le hK.s_lt_one B α ℓ hα
  obtain ⟨D, hD, hlin⟩ := exists_lintegral_muKappa_relativePower_le hκ hT hj₀ hj₁' hβ₁ 0
  obtain ⟨E, hE, hquad⟩ := exists_lintegral_muKappa_relativePower_le hκ hT hj₀ hj₁' hβ₂
    (α + |ℓ - 2|)
  refine ⟨C * (D + E), by finiteness, ?_⟩
  intro t ht ε hε x f G h W N
  let m := muKappa ρ κ t
  let R (v u : V) := ∫ σ : Ω, (K.angularTruncation ε).B (v - u) σ *
    (W (postVel v u σ) - W v) ∂sphereMeasure 3
  have hW (v : V) : 0 < W v := mul_pos (bracket_rpow_pos _ _) (bracket_rpow_pos _ _)
  have hR (v u : V) (hu : u ≠ v) : ‖R v u‖ₑ ≤ C * ENNReal.ofReal
      (bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W v * ‖u - v‖ ^ (γ + 2) +
        bracket v ^ (-1 : ℝ) * W v * ‖u - v‖ ^ (γ + 1)) := by
    let b (σ : Ω) := (K.angularTruncation ε).ang (⟪v - u, (σ : V)⟫ / ‖v - u‖)
    have hz : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    have hb : Integrable b (sphereMeasure 3) :=
      JFA.integrable_cutoff_angularWeight hB hε (sub_ne_zero.mpr hu.symm)
    let Q (σ : Ω) := W (postVel v u σ) - W v
    let P (σ : Ω) := postVelStar (v - u) 0 σ
    have hWc : Continuous W := by
      change Continuous (fun v : V => bracket v ^ ℓ * bracket (WithLp.toLp 2 (x, v)) ^ (-α))
      exact (continuous_bracket_rpow ℓ).mul ((continuous_bracket_rpow (-α)).comp (by fun_prop))
    have hQ : Continuous Q := by unfold Q; fun_prop
    have hP : Continuous P := by unfold P; fun_prop
    obtain ⟨U₁, hU₁⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
    obtain ⟨U₂, hU₂⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
    have hQ' := hb.mul_bdd (c := U₁) hQ.aestronglyMeasurable
      (ae_of_all _ fun σ => hU₁ σ (mem_univ σ))
    have hP' := hb.smul_bdd U₂ hP.aestronglyMeasurable (ae_of_all _ fun σ => hU₂ σ
      (mem_univ σ))
    have hS := hAngular (hB.angularTruncation ε) (hK.forward_supported.angularTruncation ε)
      x v u hu.symm hQ' hP'
    have hEq : R v u = ‖v - u‖ ^ γ * ∫ σ : Ω, b σ * Q σ ∂sphereMeasure 3 := by
      rw [← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun σ => ?_)
      change K.kin ‖v - u‖ * b σ * Q σ = _
      rw [hK.kinetic_power _ hz, mul_assoc]
    rw [hEq, enorm_mul, Real.enorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (mul_le_mul_right hS _).trans_eq ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    congr 2
    rw [norm_sub_rev u v, Real.rpow_add hz, Real.rpow_add hz, Real.rpow_one, Real.rpow_two]
    ring
  let F (p a : ℝ) (v u : V) := ENNReal.ofReal
    (‖u - v‖ ^ p * (bracket u ^ a * m u)) * ‖f u‖ₑ
  have hF (p a : ℝ) (v : V) : Measurable (F p a v) := by
    have hbr := (continuous_bracket_rpow (E := V) a).measurable
    have hf := f.continuous.measurable
    unfold F m muKappa
    fun_prop
  let w (a : ℝ) (v : V) := ENNReal.ofReal (bracket v ^ a)
  have had (v : V) :
      ‖∫ u : V, f u * m u * G v * h v * (W v)⁻¹ * R v u‖ₑ ≤
        C * (D + E) * N * w (γ + s) v * ‖G v * h v‖ₑ := by
    have hpoint : ∀ᵐ u : V ∂volume,
        ‖f u * m u * G v * h v * (W v)⁻¹ * R v u‖ₑ ≤
          (C * ‖G v * h v‖ₑ) *
            (w (-2) v * F (γ + 2) (α + |ℓ - 2|) v u + w (-1) v * F (γ + 1) 0 v u) := by
      filter_upwards [Measure.ae_ne volume v] with u hu
      rw [show f u * m u * G v * h v * (W v)⁻¹ * R v u =
        (f u * (G v * h v)) * (m u * (W v)⁻¹) * R v u by ring,
        enorm_mul, enorm_mul, enorm_mul,
        Real.enorm_of_nonneg (mul_nonneg (muKappa_pos ρ κ t u).le (inv_nonneg.mpr (hW v).le))]
      refine (mul_le_mul_right (hR v u hu) _).trans_eq ?_
      simp only [w, F, Real.rpow_zero, one_mul]
      have hw₁ : 0 ≤ bracket v ^ (-1 : ℝ) * W v :=
        mul_nonneg (bracket_rpow_nonneg _ _) (hW v).le
      have hw₂ : 0 ≤ bracket u ^ (α + |ℓ - 2|) * bracket v ^ (-2 : ℝ) * W v :=
        mul_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)) (hW v).le
      rw [ENNReal.ofReal_add (mul_nonneg hw₂ (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg hw₁ (Real.rpow_nonneg (norm_nonneg _) _))]
      rw [ENNReal.ofReal_mul hw₂, ENNReal.ofReal_mul hw₁,
        ENNReal.ofReal_mul (mul_nonneg (bracket_rpow_nonneg u (α + |ℓ - 2|))
          (bracket_rpow_nonneg v (-2)))]
      simp only [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (u - v)) _),
        ENNReal.ofReal_mul (hW v).le, ENNReal.ofReal_mul (muKappa_pos ρ κ t u).le, mul_add]
      have hCancel : ENNReal.ofReal (W v)⁻¹ * ENNReal.ofReal (W v) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hW v).le), inv_mul_cancel₀ (hW v).ne',
          ENNReal.ofReal_one]
      dsimp only [m]
      let P₂ := C * ‖G v * h v‖ₑ *
        (ENNReal.ofReal (bracket v ^ (-2 : ℝ)) *
          (ENNReal.ofReal (‖u - v‖ ^ (γ + 2)) *
            (ENNReal.ofReal (bracket u ^ (α + |ℓ - 2|)) *
              ENNReal.ofReal (muKappa ρ κ t u)) * ‖f u‖ₑ))
      let P₁ := C * ‖G v * h v‖ₑ *
        (ENNReal.ofReal (bracket v ^ (-1 : ℝ)) *
          (ENNReal.ofReal (‖u - v‖ ^ (γ + 1)) * ENNReal.ofReal (muKappa ρ κ t u) * ‖f
            u‖ₑ))
      calc
        _ = (ENNReal.ofReal (W v)⁻¹ * ENNReal.ofReal (W v)) * (P₂ + P₁) := by
          rw [mul_add]
          congr 1 <;> dsimp only [P₂, P₁] <;> ac_rfl
        _ = _ := by rw [hCancel, one_mul]
    have hF₁ : Measurable (fun u => w (-1) v * F (γ + 1) 0 v u) :=
      (hF (γ + 1) 0 v).const_mul (w (-1) v)
    have hF₂ : Measurable (fun u => w (-2) v * F (γ + 2) (α + |ℓ - 2|) v u) :=
      (hF (γ + 2) (α + |ℓ - 2|) v).const_mul (w (-2) v)
    have hFsum : Measurable (fun u =>
        w (-2) v * F (γ + 2) (α + |ℓ - 2|) v u + w (-1) v * F (γ + 1) 0 v u) :=
      hF₂.add hF₁
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hpoint).trans ?_)
    rw [lintegral_const_mul _ hFsum, lintegral_add_left hF₂,
      lintegral_const_mul _ (hF (γ + 2) (α + |ℓ - 2|) v),
      lintegral_const_mul _ (hF (γ + 1) 0 v)]
    have he (k : ℝ) : w (-k) v * w (γ + k + j) v = w (γ + j) v := by
      dsimp only [w]
      rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← Real.rpow_add (bracket_pos _)]
      congr 2
      ring
    have hE' : (∫⁻ u, F (γ + 2) (α + |ℓ - 2|) v u) ≤ E * N * w (γ + 2 + j) v :=
      hquad t ht f v
    have hD' : (∫⁻ u, F (γ + 1) 0 v u) ≤ D * N * w (γ + 1 + j) v :=
      hlin t ht f v
    have hw : w (γ + j) v ≤ w (γ + s) v :=
      ENNReal.ofReal_le_ofReal (bracket_rpow_mono (by linarith))
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right hE' _) (mul_le_mul_right hD' _)) _)
      |>.trans ?_
    calc
      _ = C * (D + E) * N * w (γ + j) v * ‖G v * h v‖ₑ := by
        rw [show w (-2) v * (E * N * w (γ + 2 + j) v) =
          E * N * (w (-2) v * w (γ + 2 + j) v) by ac_rfl, he 2,
          show w (-1) v * (D * N * w (γ + 1 + j) v) =
            D * N * (w (-1) v * w (γ + 1 + j) v) by ac_rfl, he 1]
        rw [add_comm (E * N * w (γ + j) v), ← add_mul, ← add_mul]
        ac_rfl
      _ ≤ _ := by gcongr
  let U (v : V) := bracket v ^ (γ / 2) * G v
  let Y (v : V) := bracket v ^ ((γ + 2 * s) / 2) * h v
  have hUY (v : V) : w (γ + s) v * ‖G v * h v‖ₑ = ‖U v * Y v‖ₑ := by
    dsimp only [w]
    rw [← show bracket v ^ (γ / 2) * bracket v ^ ((γ + 2 * s) / 2) = bracket v ^ (γ + s)
      by rw [← Real.rpow_add (bracket_pos _)]; congr 1; ring,
      ← Real.enorm_of_nonneg (mul_nonneg (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _)),
      ← enorm_mul]
    congr 1
    dsimp only [U, Y]
    ring
  have hU : Measurable U := (continuous_bracket_rpow _).measurable.mul G.continuous.measurable
  have hY : Measurable Y := (continuous_bracket_rpow _).measurable.mul h.continuous.measurable
  have hsq (b : ℝ) (F₀ : V → ℝ) :
      (∫⁻ v, ENNReal.ofReal ((bracket v ^ (b / 2) * F₀ v) ^ 2)) =
        weightedVelocityEnergy b F₀ := by
    unfold weightedVelocityEnergy
    apply lintegral_congr
    intro v
    rw [mul_pow, ← Real.rpow_two (bracket v ^ (b / 2)),
      ← Real.rpow_mul (bracket_pos _).le]
    congr 3
    ring
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono had).trans ?_)
  simp_rw [mul_assoc (C * (D + E) * N), hUY]
  have hPm : Measurable (fun v => ‖U v * Y v‖ₑ) := (hU.mul hY).enorm
  rw [lintegral_const_mul _ hPm]
  exact (mul_le_mul_right (lintegral_enorm_mul_le_of_sq hU hY
    (hsq γ G).le (hsq (γ + 2 * s) h).le) _).trans_eq (by ac_rfl)

end KineticTheory.Boltzmann.AMUXY.ARMA

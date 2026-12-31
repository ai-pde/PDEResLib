import PDEResLib.KineticTheory.Boltzmann.NonCutoff.CancellationLemma.CancellationPairing

/-!
# Quadratic angular cancellation for the local test estimate

The pure-power comparison kernel is used only in the proof of the
test-increment estimate, AMUXY ARMA 2011, Lemma 2.7.
-/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.JFA

open NonCutoff

/-- The bounds `0 ≤ cos (θ/2)^{-p} - 1 ≤ θ²` for `0 ≤ p ≤ 2` and `0 < θ ≤ π/2`. -/
private theorem cos_half_rpow_sub_one_bounds {p θ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 ≤ Real.cos (θ / 2) ^ (-p) - 1 ∧
      Real.cos (θ / 2) ^ (-p) - 1 ≤ θ ^ (2 : ℝ) := by
  let c := Real.cos (θ / 2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hc' : c ≤ 1 := Real.cos_le_one _
  refine ⟨sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc' (by linarith)), ?_⟩
  have hlow : Real.sqrt 2 / 2 ≤ c := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [Real.pi_pos])
      (by linarith [hθ.2])
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcsq : 1 / 2 ≤ c ^ 2 := by
    have he := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 2 / 2 by positivity) hlow 2
    nlinarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])) (Real.sin_le (by linarith [hθ.1])) 2
  have hi : c ^ (-p) ≤ c ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hc hc' (by linarith)
  change c ^ (-p) - 1 ≤ _
  refine (sub_le_sub_right hi _).trans ?_
  rw [Real.rpow_neg hc.le, Real.rpow_two, Real.rpow_two,
    show (c ^ 2)⁻¹ - 1 = (1 - c ^ 2) / c ^ 2 by field_simp]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).2
  have hc₁ : 1 - c ^ 2 = Real.sin (θ / 2) ^ 2 := by
    have he := Real.sin_sq_add_cos_sq (θ / 2)
    dsimp only [c]
    linarith
  rw [hc₁]
  exact hsin.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hcsq) (sq_nonneg θ)])

/-- The cancellation integrand for a power-law kernel. -/
private theorem cancellationIntegrand_power {γ r θ : ℝ} (b : ℝ → ℝ)
    (hr : 0 ≤ r) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    cancellationIntegrand 3 (fun u t ↦ u ^ γ * b t) r θ =
      r ^ γ * (Real.sin θ *
        (Real.cos (θ / 2) ^ (-(γ + 3)) - 1) * b (Real.cos θ)) := by
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  simp only [cancellationIntegrand, Nat.reduceSub, pow_one]
  rw [Real.div_rpow hr hc.le, Real.rpow_neg hc.le, Real.rpow_add hc, inv_pow]
  generalize Real.cos (θ / 2) = c at hc ⊢
  field_simp
  simp only [Real.rpow_ofNat]
  ring

/-- The cancellation coefficient is bounded uniformly in the angular cutoff by
the relative kinetic power. Used in AMUXY ARMA 2011, Lemma 2.7. -/
theorem exists_enorm_cancellationKernel_power_le
    {J : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound J s C)
    (hs : s < 1) (hγ : -3 ≤ γ) (hγ' : γ ≤ -1) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ r ≥ 0,
      ‖cancellationKernel 3 (fun u t ↦ u ^ γ * J.ang t) ε r‖ₑ ≤
        D * ENNReal.ofReal (r ^ γ) := by
  let A := (C : ℝ≥0∞) * ENNReal.ofReal (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s))
  let S := ENNReal.ofReal (UnitSphereArea.unitSphereArea (3 - 1))
  refine ⟨S * A, by finiteness, fun ε hε r hr ↦ ?_⟩
  let G (θ : ℝ) := ENNReal.ofReal (θ ^ (2 : ℝ)) *
    ENNReal.ofReal (Real.sin θ ^ (3 - 2) * J.ang (Real.cos θ))
  have hG : Measurable G := by
    unfold G
    exact (by fun_prop : Measurable fun θ : ℝ ↦ θ ^ (2 : ℝ)).ennreal_ofReal.mul
      ((Real.continuous_sin.measurable.pow_const _).mul
        (ht.measurable_ang.comp Real.continuous_cos.measurable)).ennreal_ofReal
  have hm : (∫⁻ θ in Ioc 0 (Real.pi / 2), G θ) ≤ A :=
    ht.lintegral_Ioc_rpow_mul_le (by norm_num) (by linarith)
      ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [cancellationKernel, eNorm_mul, ← ofReal_norm,
    Real.norm_of_nonneg (UnitSphereArea.unitSphereArea_nonneg _)]
  change S * _ ≤ _
  have hpt (θ : ℝ) (hθ : θ ∈ Ioc ε (Real.pi / 2)) :
      ‖cancellationIntegrand 3 (fun u t ↦ u ^ γ * J.ang t) r θ‖ₑ ≤
        ENNReal.ofReal (r ^ γ) * G θ := by
    have hθ' : θ ∈ Ioc 0 (Real.pi / 2) := ⟨hε.trans_lt hθ.1, hθ.2⟩
    obtain ⟨h₀, h₁⟩ := cos_half_rpow_sub_one_bounds (p := γ + 3) (by linarith)
      (by linarith) hθ'
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1.le (by linarith [hθ'.2, Real.pi_pos])
    have hright := J.ang_nonneg (Real.cos θ)
    rw [cancellationIntegrand_power J.ang hr hθ', ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr _) (by positivity)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hr _)]
    apply mul_le_mul_right
    simp only [G, Nat.reduceSub, pow_one, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg hθ'.1.le (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ Real.sin θ * θ ^ (2 : ℝ) * J.ang (Real.cos θ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hsin) hright
        _ = _ := by ring)
  calc
    _ ≤ S * ∫⁻ θ in Ioc ε (Real.pi / 2),
          ‖cancellationIntegrand 3 (fun u t ↦ u ^ γ * J.ang t) r θ‖ₑ :=
      mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
    _ ≤ S * ∫⁻ θ in Ioc ε (Real.pi / 2), ENNReal.ofReal (r ^ γ) * G θ :=
      mul_le_mul_right (lintegral_mono_ae (ae_restrict_mem measurableSet_Ioc |>.mono hpt)) _
    _ ≤ _ := by
      rw [lintegral_const_mul _ hG, mul_right_comm S A, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right
        ((lintegral_mono_set (Ioc_subset_Ioc_left hε)).trans hm) _) _

end KineticTheory.Boltzmann.AMUXY.JFA

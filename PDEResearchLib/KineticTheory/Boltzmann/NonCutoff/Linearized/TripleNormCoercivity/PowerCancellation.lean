import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-! # The uniform cutoff cancellation bound for an unlocalized kinetic power -/

open MeasureTheory Set PDEResLib
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- If `0 ≤ r` and `θ ∈ Ioc 0 (Real.pi / 2)`, then `cancellationIntegrand d (fun r t => r ^ γ * b
t) r θ` equals `(r ^ γ * (Real.cos (θ / 2) ^ (-(γ + d)) - 1)) * (Real.sin θ ^ (d - 2) * b
(Real.cos θ))`. -/
private theorem cancellationIntegrand_power_eq (γ : ℝ) (b : ℝ → ℝ)
    {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    cancellationIntegrand d (fun r t => r ^ γ * b t) r θ =
      (r ^ γ * (Real.cos (θ / 2) ^ (-(γ + d)) - 1)) *
        (Real.sin θ ^ (d - 2) * b (Real.cos θ)) := by
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  simp only [cancellationIntegrand]
  rw [Real.div_rpow hr hc.le, Real.rpow_neg hc.le, Real.rpow_add hc,
    Real.rpow_natCast, inv_pow]
  field_simp

/-- The cancellation kernel for the full relative power is bounded
uniformly in the angular truncation. Only the second angular moment is
used. -/
theorem HasAngularTailBound.exists_enorm_cancellationKernel_power_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hs : s < 1) (γ : ℝ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε ≥ 0, ∀ r ≥ 0,
      ‖cancellationKernel d (fun u t => u ^ γ * K.ang t) ε r‖ₑ ≤
        D * ENNReal.ofReal (r ^ γ) := by
  let p := -(γ + d)
  have hct : ContDiffOn ℝ 1 (fun u : ℝ => u ^ p) (Icc (1 / 2) 1) := by
    refine contDiffOn_id.rpow_const_of_ne ?_
    intro u hu
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)
  obtain ⟨L, hL⟩ := hct.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  let M := C * ENNReal.ofReal (2 / (2 - 2 * s) * (Real.pi / 2) ^ (2 - 2 * s))
  let A := UnitSphereArea.unitSphereArea (d - 1)
  let D := ENNReal.ofReal (A * ((L : ℝ) / 8)) * M
  refine ⟨D, by dsimp [D, M]; finiteness, fun ε hε r hr => ?_⟩
  let b (θ : ℝ) := Real.sin θ ^ (d - 2) * K.ang (Real.cos θ)
  have hbound (θ : ℝ) (ht : θ ∈ Ioc ε (Real.pi / 2)) :
      ‖cancellationIntegrand d (fun u t => u ^ γ * K.ang t) r θ‖ₑ ≤
        ENNReal.ofReal (r ^ γ * ((L : ℝ) / 8)) *
          (ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (b θ)) := by
    have ht' : θ ∈ Ioc 0 (Real.pi / 2) := ⟨hε.trans_lt ht.1, ht.2⟩
    have hb : 0 ≤ b θ := mul_nonneg (pow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1.le (by linarith [ht.2, Real.pi_pos])) _)
      (K.ang_nonneg _)
    have hc : 1 / 2 ≤ Real.cos (θ / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht'.1])
        (by linarith [Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
    have hf := hL.norm_sub_le ⟨hc, Real.cos_le_one _⟩ (show (1 : ℝ) ∈ Icc (1 / 2) 1
      from ⟨by norm_num, le_rfl⟩)
    simp only [Real.one_rpow, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
      (Real.cos_le_one (θ / 2)))] at hf
    have hf' : |Real.cos (θ / 2) ^ p - 1| ≤ (L : ℝ) * θ ^ 2 / 8 := by
      refine hf.trans ?_
      have hcos := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
      calc
        _ ≤ (L : ℝ) * (θ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (by nlinarith) L.2
        _ = _ := by ring
    rw [cancellationIntegrand_power_eq γ K.ang hr ht', enorm_mul, enorm_mul,
      ← ofReal_norm (r ^ γ), Real.norm_of_nonneg (Real.rpow_nonneg hr _),
      ← ofReal_norm (b θ), Real.norm_of_nonneg hb, ← ofReal_norm, Real.norm_eq_abs]
    have hh := ENNReal.ofReal_le_ofReal hf'
    refine (mul_le_mul_left (mul_le_mul_right hh _) _).trans_eq ?_
    rw [Real.rpow_two, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hI := (enorm_integral_le_lintegral_enorm
    (μ := volume.restrict (Ioc ε (Real.pi / 2)))
    (cancellationIntegrand d (fun u t => u ^ γ * K.ang t) r)).trans
      (setLIntegral_mono' measurableSet_Ioc hbound)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hI
  have hM : (∫⁻ θ in Ioc ε (Real.pi / 2),
      ENNReal.ofReal (θ ^ (2 : ℝ)) * ENNReal.ofReal (b θ)) ≤ M :=
    (lintegral_mono_set (Ioc_subset_Ioc_left hε)).trans
      (h.lintegral_Ioc_rpow_mul_le (by norm_num) (by linarith)
        ⟨by positivity, by linarith [Real.pi_pos]⟩)
  unfold cancellationKernel
  change ‖A * _‖ₑ ≤ _
  rw [enorm_mul, Real.enorm_eq_ofReal (UnitSphereArea.unitSphereArea_nonneg _)]
  refine (mul_le_mul_right ((hI.trans (mul_le_mul_right hM _))) _).trans_eq ?_
  unfold D
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr _),
    ENNReal.ofReal_mul (UnitSphereArea.unitSphereArea_nonneg _)]
  ac_rfl

end KineticTheory.Boltzmann.NonCutoff

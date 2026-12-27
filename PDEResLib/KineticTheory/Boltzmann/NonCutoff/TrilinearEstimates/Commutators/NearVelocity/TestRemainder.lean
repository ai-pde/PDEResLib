import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestFrozen
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.VelocityDomain.TrilinearRange
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.GaussianFactors
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.DensityComparison
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.RadialDensity
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Commutators.NearVelocity.TestDifference

/-! # The absolute remainder in the sharp local commutator -/

open MeasureTheory Metric PDEResLib Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann

open AMUXY.JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Y" => V × (V × Ω)
local notation "μ" => Measure.prod (volume : Measure V) (volume.prod (sphereMeasure 3))
local notation "cS" => SchwartzMap.postcompCLM (E := V) Complex.ofRealCLM
local notation "Hnorm(" s ", " h ")" =>
  ‖(BesselPotentialSpace.ofSchwartz (cS h) : PDEResLib.BesselPotentialSpace V ℂ s 2)‖ₑ

/-- The ordinary velocity (L^2) norm is controlled by (H^s) for (sge0). -/
theorem AMUXY.JFA.eLpNorm_two_le_sobolev {s : ℝ} (hs : 0 ≤ s) (h : S) :
    eLpNorm h 2 volume ≤ Hnorm(s, h) := by
  have hnorm : eLpNorm (cS h) 2 volume = eLpNorm h 2 volume :=
    eLpNorm_congr_norm_ae (cS h).continuous.aestronglyMeasurable h.continuous.aestronglyMeasurable
      (ae_of_all _ fun v => by simp [SchwartzMap.postcompCLM_apply])
  rw [← hnorm, ← BesselPotentialSpace.enorm_ofSchwartz_zero]
  exact BesselPotentialSpace.enorm_le_enorm_of_le hs
    (BesselPotentialSpace.ofSchwartz _) (BesselPotentialSpace.ofSchwartz _) (by simp)

private theorem AMUXY.JFA.exists_lintegral_localIncoming_product_le
    {K : CollisionKernel 3} {s γ : ℝ} {C : ℝ≥0} (ht : HasAngularTailBound K s C)
    (hs : s < 1) (hγ : -3 < γ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      (∫⁻ x : Y, localDensity (K.angularTruncation ε) γ x *
        ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2 *
        ‖f x.1‖ₑ * ‖g x.2.1‖ₑ * ‖h x.2.1‖ₑ ∂μ) ≤
        D * eLpNorm f 2 volume * eLpNorm g 2 volume * eLpNorm h 2 volume := by
  obtain ⟨D, hD, hsq⟩ := exists_lintegral_localIncoming_displacement_sq_le ht hs hγ
  refine ⟨D, hD, fun ε f g h => ?_⟩
  let w (x : Y) := localDensity K γ x * ‖postVel x.2.1 x.1 x.2.2 - x.2.1‖ₑ ^ 2 * ‖f x.1‖ₑ
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  have hw : Measurable w := by
    exact ((measurable_localDensity ht.measurable_ang _).mul
      ((show Measurable (fun x : Y => postVel x.2.1 x.1 x.2.2 - x.2.1) by
        unfold postVel; fun_prop).enorm.pow_const 2)).mul
      (f.continuous.measurable.enorm.comp measurable_fst)
  have hv : Measurable (fun x : Y => x.2.1) := measurable_fst.comp measurable_snd
  refine (lintegral_mono (g := fun x : Y => w x * ‖g x.2.1‖ₑ * ‖h x.2.1‖ₑ)
    fun x => ?_).trans ?_
  · unfold w
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_left (localDensity_truncation_le K ε γ x) _) _) _) _
  · refine (lintegral_weighted_product_le hw (g.continuous.measurable.comp hv).enorm
      (h.continuous.measurable.comp hv).enorm).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow (hsq f g) hq)
      (ENNReal.rpow_le_rpow (hsq f h) hq)).trans_eq ?_
    have hh (x : ℝ≥0∞) : (x ^ (2 : ℕ)) ^ q = x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [q]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq, hh]
    calc
      _ = (D * eLpNorm f 2 volume) ^ q * (D * eLpNorm f 2 volume) ^ q *
          eLpNorm g 2 volume * eLpNorm h 2 volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
        ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg q q hq hq, show q + q = 1 by norm_num [q],
          ENNReal.rpow_one]

/-- The difference of the two residual Gaussian factors has one
displacement, even when both arguments are frozen. -/
theorem AMUXY.JFA.exists_enorm_localCommutator_incoming_gain_factors (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (v u : V) (σ : Ω), ‖v - u‖ ≤ 1 →
      let w := postVel v u σ
      let y := postVelStar v u σ
      let Δ := bracket w ^ ℓ - bracket v ^ ℓ
      ‖localCommutatorGaussian w y * Δ‖ₑ ≤ D * ‖w - v‖ₑ ∧
      ‖(localCommutatorGaussian w y - localCommutatorGaussian v u) * Δ‖ₑ ≤
        D * ‖w - v‖ₑ ^ 2 := by
  obtain ⟨A, hA, hGauss⟩ := exists_enorm_localCommutator_gain_factors ℓ hℓ
  obtain ⟨B, hB, hdiff⟩ := exists_localCommutatorGaussian_first_difference_le ℓ
  obtain ⟨C, hC, hW⟩ := exists_enorm_bracket_increment_local ℓ hℓ
  refine ⟨A + ENNReal.ofReal B * C, by finiteness, ?_⟩
  intro v u σ hr w y Δ
  obtain ⟨h₁, h₂⟩ := hGauss v u σ hr
  refine ⟨h₁.trans (mul_le_mul_left le_self_add _), ?_⟩
  have hσ := norm_eq_of_mem_sphere σ
  have hwu : ‖w - u‖ ≤ 1 :=
    (norm_sub_le_of_mem_segment_postVel hσ.le (right_mem_segment ℝ v w)).trans hr
  have hwv : ‖v - w‖ ≤ 1 := by
    rw [norm_sub_rev, postVel_sub_self_eq_neg, norm_neg]
    exact (norm_postVelStar_zero_le _ hσ).trans hr
  have hW' : ‖Δ‖ₑ ≤ C * ENNReal.ofReal (bracket w ^ ℓ) * ‖w - v‖ₑ := by
    simpa only [Δ, enorm_sub_rev, ← ofReal_norm, norm_sub_rev] using hW w v hwv
  have hB' := ENNReal.ofReal_le_ofReal (hdiff w v u hwu hr)
  rw [ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ENNReal.ofReal_mul hB, ofReal_norm,
    ofReal_norm] at hB'
  have h₃ : ‖(localCommutatorGaussian w u - localCommutatorGaussian v u) * Δ‖ₑ ≤
      ENNReal.ofReal B * C * ‖w - v‖ₑ ^ 2 := by
    rw [enorm_mul]
    refine (mul_le_mul_right hW' _).trans ?_
    calc
      _ = C * ((ENNReal.ofReal (bracket w ^ ℓ) *
          ‖localCommutatorGaussian w u - localCommutatorGaussian v u‖ₑ) * ‖w - v‖ₑ) := by ac_rfl
      _ ≤ _ := (mul_le_mul_right (mul_le_mul_left hB' _) _).trans_eq (by rw [pow_two]; ac_rfl)
  rw [show (localCommutatorGaussian w y - localCommutatorGaussian v u) * Δ =
    (localCommutatorGaussian w y - localCommutatorGaussian w u) * Δ +
      (localCommutatorGaussian w u - localCommutatorGaussian v u) * Δ by ring]
  exact (enorm_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq (by rw [add_mul]))

/-- The two terms left after freezing the local gain at the incoming test
and the incoming residual Gaussian. -/
def AMUXY.JFA.localTestRemainder (ℓ : ℝ) (f g h : S) (x : Y) : ℝ :=
  let v := x.2.1
  let u := x.1
  let w := postVel v u x.2.2
  let y := postVelStar v u x.2.2
  let Δ := bracket w ^ ℓ - bracket v ^ ℓ
  f u * g v * (((h w - h v) * (localCommutatorGaussian w y * Δ)) +
    h v * ((localCommutatorGaussian w y - localCommutatorGaussian v u) * Δ))

/-- The absolute local remainder in JFA 2012, Proposition 3.13. -/
theorem NonCutoff.IsPowerLawNonCutoff.exists_lintegral_localTestRemainder_le
    {K : CollisionKernel 3}
    {s γ : ℝ} (hK : IsPowerLawNonCutoff K s γ) (hk : Measurable K.kin)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ε : ℝ, ∀ f g h : S,
      (∫⁻ x : Y, localDensity (K.angularTruncation ε) γ x * ‖localTestRemainder ℓ f g h x‖ₑ ∂μ) ≤
        D * (eLpNorm f 1 volume + eLpNorm f 2 volume) * eLpNorm g 2 volume * Hnorm(s, h) := by
  obtain ⟨C, hC⟩ := hK.exists_angular_tail_bound
  obtain ⟨A, hA, hTest⟩ := hK.exists_lintegral_local_test_gain_le hk hβ
  obtain ⟨B, hB, hProd⟩ := exists_lintegral_localIncoming_product_le hC
    hK.s_lt_one hK.neg_three_lt_gamma
  obtain ⟨D, hD, hFactors⟩ := exists_enorm_localCommutator_incoming_gain_factors ℓ hℓ
  refine ⟨D * (A + B), by finiteness, fun ε f g h => ?_⟩
  let j (x : Y) := localDensity (K.angularTruncation ε) γ x
  let w (x : Y) := postVel x.2.1 x.1 x.2.2
  let X (x : Y) := j x * ‖f x.1‖ₑ * ‖h (w x) - h x.2.1‖ₑ *
    (‖w x - x.2.1‖ₑ * ‖g x.2.1‖ₑ)
  let Y₀ (x : Y) := j x * ‖w x - x.2.1‖ₑ ^ 2 * ‖f x.1‖ₑ * ‖g x.2.1‖ₑ * ‖h x.2.1‖ₑ
  have he₀ (x : Y) : j x * ‖localTestRemainder ℓ f g h x‖ₑ ≤ D * (X x + Y₀ x) := by
    by_cases hr : ‖x.2.1 - x.1‖ ∈ Ioc 0 1
    · obtain ⟨h₁, h₂⟩ := hFactors x.2.1 x.1 x.2.2 hr.2
      dsimp only [localTestRemainder] at ⊢
      simp only [enorm_mul]
      refine (mul_le_mul_right (mul_le_mul_right (enorm_add_le _ _) _) _).trans ?_
      let v := x.2.1
      let y := postVelStar v x.1 x.2.2
      let Δ := bracket (w x) ^ ℓ - bracket v ^ ℓ
      let R₁ := localCommutatorGaussian (w x) y * Δ
      let R₂ := (localCommutatorGaussian (w x) y - localCommutatorGaussian v x.1) * Δ
      change j x * (‖f x.1‖ₑ * ‖g v‖ₑ * (‖(h (w x) - h v) * R₁‖ₑ + ‖h v * R₂‖ₑ)) ≤ _
      rw [enorm_mul (h (w x) - h v) R₁, enorm_mul (h v) R₂]
      have hb := add_le_add (mul_le_mul_right h₁ ‖h (w x) - h v‖ₑ)
        (mul_le_mul_right h₂ ‖h v‖ₑ)
      exact (mul_le_mul_right (mul_le_mul_right hb (‖f x.1‖ₑ * ‖g v‖ₑ)) (j x)).trans_eq
        (by dsimp only [X, Y₀, w, v]; ring)
    · simp only [X, Y₀, j, localDensity, if_neg hr, zero_mul, add_zero, mul_zero, le_rfl]
  have hj := measurable_localDensity
    (K.measurable_angularTruncation_ang hK.measurable_angular ε) γ
  have hw : Measurable w := by unfold w postVel; fun_prop
  have hv : Measurable (fun x : Y => x.2.1) := measurable_fst.comp measurable_snd
  have hf : Measurable (fun x : Y => ‖f x.1‖ₑ) :=
    (f.continuous.measurable.comp measurable_fst).enorm
  have hg := (g.continuous.measurable.comp hv).enorm
  have hh := (h.continuous.measurable.comp hv).enorm
  have hX : Measurable X := ((hj.mul hf).mul
    ((h.continuous.measurable.comp hw).sub (h.continuous.measurable.comp hv)).enorm).mul
      ((hw.sub hv).enorm.mul hg)
  have hY : Measurable Y₀ := (((hj.mul ((hw.sub hv).enorm.pow_const 2)).mul hf).mul hg).mul hh
  have hSum : Measurable (fun x => X x + Y₀ x) := hX.add hY
  refine (lintegral_mono he₀).trans ?_
  rw [lintegral_const_mul _ hSum, lintegral_add_left hX]
  have hProd' : (∫⁻ x, Y₀ x ∂μ) ≤ B * (eLpNorm f 1 volume + eLpNorm f 2 volume) *
      eLpNorm g 2 volume * Hnorm(s, h) :=
    (hProd ε f g h).trans (mul_le_mul'
      (mul_le_mul_left (mul_le_mul_right (le_add_left le_rfl) _) _)
      (eLpNorm_two_le_sobolev hK.s_pos.le h))
  exact (mul_le_mul_right (add_le_add (hTest ε f g h) hProd') D).trans_eq (by ring)

end KineticTheory.Boltzmann

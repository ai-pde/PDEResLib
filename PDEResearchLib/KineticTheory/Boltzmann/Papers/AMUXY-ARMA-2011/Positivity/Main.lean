import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.InitialData

/-! # AMUXY Propositions 5.1 and 5.2 -/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

/-- Proposition 5.1 for a frozen step of the perturbative iteration. -/
theorem ae_nonneg_frozen_soft
    {K : CollisionKernel 3} {s γ T ρ₀ a M N : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ < 2 - 2 * s)
    (hT : 0 < T) (hr : 0 < ρ₀) (ha : 4 ≤ a)
    {F G : ℝ → Phase → ℝ} {g₀ F₀ : Phase → ℝ}
    (hEq : IsWeakFrozenSolutionF K T F₀ F G)
    (hg₀ : MemLp g₀ 2 volume)
    (hF₀ : ∀ z, F₀ z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g₀ z)
    (h₀ : 0 ≤ᵐ[volume] F₀)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound a (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hPos : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] F t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  let ρ := min (ρ₀ / 2) (1 / 4)
  let κ := ρ / (2 * T)
  have hρ : 0 < ρ := lt_min (half_pos hr) (by norm_num)
  have hκ : 0 < κ := div_pos hρ (by positivity)
  have hrt : 0 < ρ - κ * T := by
    have he : κ * T = ρ / 2 := by
      dsimp only [κ]
      field_simp [hT.ne']
    rw [he]
    linarith
  exact ae_nonneg_frozen_soft_of_initialLp hK hγ (by linarith) hT hκ hrt
    ((min_le_left _ _).trans_lt (by linarith)) hEq h₀
    (memLp_spatialGaussian_initial (min_le_right _ _) (by norm_num) hg₀ hF₀)
    (hF.mono fun _ ht => ht.mono fun _ hx => hx.mono_order (by linarith [hK.s_lt_one]))
    (hG.mono fun _ ht => ht.mono fun _ hx => hx.mono_order (by linarith [hK.s_lt_one])) hPos

/-- Proposition 5.2 with the small non-isotropic energy of the perturbation
in the frozen input. -/
theorem exists_ae_nonneg_frozen_hard
    {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hβ : 2 - 2 * s ≤ γ) (hT : 0 < T) :
    ∃ ε > 0, ∀ {a M N : ℝ} {F G p : ℝ → Phase → ℝ} {g₀ F₀ : Phase → ℝ},
      4 ≤ a → IsWeakFrozenSolutionF K T F₀ F G →
      MemLp g₀ 2 volume →
      (∀ z, F₀ z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * g₀ z) →
      0 ≤ᵐ[volume] F₀ →
      (∀ t z, F t z = stdMaxwellian 3 z.2 + Real.sqrt (stdMaxwellian 3 z.2) * p t z) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound a (gaussianWeightedSlice (1 / 2) (F t) x) M) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound a (gaussianWeightedSlice (1 / 2) (G t) x) N) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] F t) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        nonIsotropicEnergy K (fun v => p t (x, v)) ≤ ENNReal.ofReal (ε ^ 2)) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  obtain ⟨δ, hδ, hStep⟩ := exists_ae_nonneg_frozen_hard_of_initialLp hK hγ
    (by linarith) hT (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  let c := frozenMaxwellianScale
  have hc := frozenMaxwellianScale_pos
  obtain ⟨ε, hε, hSmall⟩ := exists_eLpNorm_le_of_small_nonIsotropicEnergy hK
    (by linarith) (div_pos hδ hc)
  refine ⟨ε, hε, fun {a M N F G p g₀ F₀} ha hEq hg₀ hF₀ h₀ hAff hF hG hPos hE => ?_⟩
  refine hStep hEq h₀ (memLp_spatialGaussian_initial le_rfl (by norm_num) hg₀ hF₀)
    (hF.mono fun _ ht => ht.mono fun _ hx => hx.mono_order (by linarith))
    (hG.mono fun _ ht => ht.mono fun _ hx => hx.mono_order (by linarith [hK.s_lt_one]))
    hPos ?_
  filter_upwards [hE] with t ht
  filter_upwards [ht] with x hx
  have hDiff : (fun v => gaussianProfile (1 / 4) 0 F t (x, v) - c * q v) =
      c • (fun v => p t (x, v)) := by
    funext v
    simp only [frozen_gaussianProfile_of_perturbation hAff, Pi.smul_apply, smul_eq_mul, c]
    ring
  have hm : Measurable (fun v => p t (x, v)) := by
    have he : (fun v => p t (x, v)) =
        fun v => c⁻¹ * (gaussianProfile (1 / 4) 0 F t (x, v) - c * q v) := by
      funext v
      have huv := congrFun hDiff v
      dsimp only [Pi.smul_apply, smul_eq_mul] at huv
      rw [huv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [he]
    have hf := (contDiff_gaussianGauge (1 / 4) 0).continuous.measurable.mul hEq.2.1
    exact ((hf.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop)).sub
      ((q).continuous.measurable.const_mul c)).const_mul _
  rw [hDiff, eLpNorm_const_smul, Real.enorm_of_nonneg hc.le]
  exact (mul_le_mul_right (hSmall hm hx) _).trans_eq (by
    rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne'])

end KineticTheory.Boltzmann.AMUXY.ARMA

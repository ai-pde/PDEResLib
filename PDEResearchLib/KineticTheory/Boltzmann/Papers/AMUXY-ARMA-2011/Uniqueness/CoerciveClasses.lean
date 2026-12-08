import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveUniqueness

/-! # Physical and polynomial formulations of strong-coercivity uniqueness -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- Compact weak tests imply local integrability of the weighted initial datum. -/
theorem IsWeakSolutionF.locallyIntegrable_gaussianInitial
    {K : CollisionKernel 3} {T : ℝ} (hT : 0 < T)
    {F₀ : Phase → ℝ} {F : ℝ → Phase → ℝ} (hF : IsWeakSolutionF K T F₀ F) (ρ κ : ℝ) :
    LocallyIntegrable (fun z => gaussianGauge ρ κ (0, z) * F₀ z) volume := by
  intro z
  let χ : ContDiffBump ((0 : ℝ), z) := ⟨T / 4, T / 2, by positivity, by linarith⟩
  let φ : PhysicalTest T :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, T / 2, by linarith, fun t ht y => by
      apply χ.zero_of_le_dist
      rw [dist_eq_norm, Prod.norm_def]
      have h₀ : 0 ≤ t := by linarith
      have h₁ : T / 2 ≤ ‖t - (0 : ℝ)‖ := by
        simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg h₀] using ht
      exact h₁.trans (le_max_left _ _)⟩
  refine ⟨ball z (T / 4), ball_mem_nhds _ (by positivity), ?_⟩
  refine ((hF.2.2 (φ.mulGaussianGauge ρ κ)).2.1.integrableOn).congr_fun ?_ measurableSet_ball
  intro y hy
  change F₀ y * (gaussianGauge ρ κ (0, y) * χ (0, y)) = gaussianGauge ρ κ (0, y) * F₀ y
  have hχ : χ (0, y) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
    change max ‖(0 : ℝ) - 0‖ ‖y - z‖ ≤ T / 4
    simpa only [dist_eq_norm, sub_self, norm_zero, max_eq_right (norm_nonneg _)] using
      (mem_ball.mp hy).le)
  rw [hχ, mul_one, mul_comm]

private theorem exists_positive_gaussian_rate {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    ∃ ρ κ : ℝ, ρ < r ∧ 0 < κ ∧ 0 < ρ - κ * T := by
  let ρ := r / 2
  let κ := ρ / (2 * T)
  have hρ : 0 < ρ := half_pos hr
  have hκ : 0 < κ := div_pos hρ (by positivity)
  have hκT : κ * T = ρ / 2 := by dsimp only [κ]; field_simp
  exact ⟨ρ, κ, by dsimp only [ρ]; linarith, hκ, by rw [hκT]; linarith⟩

/-- The two coercivity branches of Theorem 4.1. -/
theorem Etilde.eq_of_coercivity (weak : Bool) {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s < 2)
    (hT : 0 < T) {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : Etilde T s F) (hG : Etilde T s G)
    (hC : if weak then
        HasRawCoercivityOnCompactTests K γ s T F (fun ψ => ‖jH s (γ / 2) ψ‖ ^ 2) ∧
          (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
      else HasRawCoercivityOnCompactTests K γ s T F (fun ψ => (nonIsotropicEnergy K ψ).toReal)) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t := by
  obtain ⟨hm, hc, ρF, hρF, NF, hFS⟩ := hF
  obtain ⟨ρG, hρG, hGS⟩ := hG.hasGaussianVelocitySlices hK.s_pos.le
  let r := min ρF ρG / 2
  obtain ⟨ρ, κ, hρ, hκ, hρκ⟩ := exists_positive_gaussian_rate
    (r := r) (half_pos (lt_min hρF hρG)) hT
  have hr : r < min ρF ρG := by dsimp only [r]; linarith [lt_min hρF hρG]
  obtain ⟨M, hM⟩ := exists_uniform_bound_lower_gaussian hK.s_pos.le
    (hr.trans_le (min_le_left _ _)) hFS
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hF' : HasGaussianVelocitySlices T s r F :=
    ⟨hm, M, fun _ => M, memLp_const _, hM.mono fun _ ht => ht.mono fun _ hx =>
      ⟨hx.mono_order hK.s_pos.le, hx⟩⟩
  exact hc.ae_eq_at_each_time hT hG.2.1
    (ae_eq_of_gaussian_coercivity weak hK hγ hβ hT hκ hρκ hρ hf hg hF'
      (hGS.lower_gaussian (hr.trans_le (min_le_right _ _))) hC ⟨M, fun _ => hM⟩
      (hf.locallyIntegrable_gaussianInitial hT ρ κ))

/-- The strong-coercivity branch of Theorem 4.1. -/
theorem Etilde.eq_of_strongCoercivity :
    type_of% (@Etilde.eq_of_coercivity false) := @Etilde.eq_of_coercivity false

/-- The nonnegative Sobolev-coercivity branch of Theorem 4.1. -/
theorem Etilde.eq_of_sobolevCoercivity :
    type_of% (@Etilde.eq_of_coercivity true) := @Etilde.eq_of_coercivity true

/-- Theorem 4.4 for distributionally continuous representatives. -/
theorem Btilde.eq_of_strongCoercivity {K : CollisionKernel 3} {s γ T : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s ≤ 0)
    (hT : 0 < T) {F₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakSolutionF K T F₀ F) (hg : IsWeakSolutionF K T F₀ G)
    (hF : Btilde T s F) (hG : Btilde T s G)
    (hC : HasRawCoercivityOnCompactTests K γ s T F (fun ψ => (nonIsotropicEnergy K ψ).toReal)) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[volume] G t := by
  obtain ⟨ρF, hρF, hFS⟩ := hF.hasGaussianVelocitySlices
  obtain ⟨ρG, hρG, hGS⟩ := hG.hasGaussianVelocitySlices
  let r := min ρF ρG / 2
  obtain ⟨ρ, κ, hρ, hκ, hρκ⟩ := exists_positive_gaussian_rate (r := r)
    (half_pos (lt_min hρF hρG)) hT
  have hr : r < min ρF ρG := by dsimp only [r]; linarith [lt_min hρF hρG]
  exact hF.2.1.ae_eq_at_each_time hT hG.2.1
    (ae_eq_of_gaussian_strongCoercivity hK hγ (by linarith) hT hκ hρκ hρ hf hg
      (hFS.lower_gaussian (hr.trans_le (min_le_left _ _)))
      (hGS.lower_gaussian (hr.trans_le (min_le_right _ _))) hC
      ⟨0, fun h => (not_lt_of_ge hβ h).elim⟩ (hf.locallyIntegrable_gaussianInitial hT ρ κ))

/-- The polynomial coercivity comparisons on the positive-gauge slab. -/
theorem ae_eq_of_polynomial_coercivity (weak : Bool) {K : CollisionKernel 3} {s γ T ρ κ w : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hβ : γ + 2 * s < 2)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hρT : 0 < ρ - κ * T) (hw : 0 ≤ w)
    {g₀ : Phase → ℝ} {F G : ℝ → Phase → ℝ}
    (hf : IsWeakGaussianSolution K T ρ κ g₀ F) (hg : IsWeakGaussianSolution K T ρ κ g₀ G)
    (hF : HasPolynomialVelocitySlices T s w F) (hG : HasPolynomialVelocitySlices T s w G)
    (hC : if weak then HasRawCoercivityOnCompactTests K γ s T
        (fun t z => muKappa ρ κ t z.2 * F t z) (fun ψ => ‖jH s (γ / 2) ψ‖ ^ 2) ∧
          (∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure Phase), 0 ≤ F p.1 p.2)
      else HasRawCoercivityOnCompactTests K γ s T (fun t z => muKappa ρ κ t z.2 * F t z)
        (fun ψ => (nonIsotropicEnergy K ψ).toReal))
    (hUniform : ∃ M : ℝ, 0 < γ + 2 * s → ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      WeightedVelocitySobolevBound s w (fun v => F t (x, v)) M) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), F t =ᵐ[volume] G t := by
  let σ := (ρ - κ * T) / 2
  have hσ := half_pos hρT
  have hσ' : σ < ρ - κ * T := by dsimp only [σ]; linarith
  obtain ⟨r, k, hr, hk, hrk⟩ := exists_positive_gaussian_rate hσ hT
  have hf' := hf.isWeakSolutionF
  have hg' := hg.isWeakSolutionF
  have hF' := hF.hasGaussianVelocitySlices_physical hK.s_pos.le hw hκ hσ'
  have hG' := hG.hasGaussianVelocitySlices_physical hK.s_pos.le hw hκ hσ'
  obtain ⟨M, hM⟩ := hUniform
  obtain ⟨C, _, hC'⟩ := exists_gaussianBound_of_polynomialSlice hK.s_pos.le hw hκ hσ'
  have he := ae_eq_of_gaussian_coercivity weak hK hγ hβ hT hk hrk hr hf' hg' hF' hG'
    (by
      cases weak
      · exact hC
      · obtain ⟨hRaw, hPos⟩ := hC
        exact ⟨hRaw, hPos.mono fun p hp => mul_nonneg (muKappa_pos ρ κ p.1 p.2.2).le hp⟩)
    ⟨C * M, fun h => ((hM h).and (ae_restrict_mem measurableSet_Ioo)).mono fun t ht =>
      ht.1.mono fun _ hx => hC' t (Ioo_subset_Icc_self ht.2) hx⟩
    (hf'.locallyIntegrable_gaussianInitial hT r k)
  exact he.mono fun t ht => ht.mono fun z hz =>
    mul_left_cancel₀ (muKappa_pos ρ κ t z.2).ne' hz

/-- The strong-coercivity comparisons of Propositions 4.10(3) and 4.11. -/
theorem ae_eq_of_polynomial_strongCoercivity :
    type_of% (@ae_eq_of_polynomial_coercivity false) := @ae_eq_of_polynomial_coercivity false

/-- Proposition 4.10(2), the nonnegative Sobolev-coercivity comparison. -/
theorem ae_eq_of_polynomial_sobolevCoercivity :
    type_of% (@ae_eq_of_polynomial_coercivity true) := @ae_eq_of_polynomial_coercivity true

end KineticTheory.Boltzmann.AMUXY.ARMA

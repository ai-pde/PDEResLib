import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.FrozenGaussianGraph
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Positivity.Diagonal

/-! # Nonnegativity of one frozen Boltzmann iterate -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

private theorem weightedVelocityEnergy_two_min_ne_top {s : ℝ} (hs : 0 ≤ s)
    {g : V → ℝ} {N : ℝ} (hG : WeightedVelocitySobolevBound s 1 g N) :
    weightedVelocityEnergy 2 (fun v => min (g v) 0) ≠ ⊤ := by
  obtain ⟨u, U, hu, hU, _⟩ := hG
  let A := weightedSobolevToL2 hs U.1
  have he := weightedRepresentation_of_distribution hs hu hU
  have h₂ : eLpNorm (fun v => bracket v * min (g v) 0) 2 volume ≤ ‖A‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_mono_ae
    filter_upwards [he] with v hv
    change ‖bracket v * min (g v) 0‖ ≤ ‖A v‖
    rw [hv, Complex.norm_real, Real.rpow_one, norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total (g v) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, norm_zero]
      exact norm_nonneg _
  rw [weightedVelocityEnergy_eq_eLpNorm_sq, show (2 : ℝ) / 2 = 1 by norm_num]
  simp only [Real.rpow_one]
  exact ENNReal.pow_ne_top (ne_top_of_le_ne_top enorm_ne_top h₂)

/-- The soft-potential step of Proposition 5.1 in a Gaussian gauge with
positive damping. -/
theorem ae_nonneg_frozen_soft_of_initialLp
    {K : CollisionKernel 3} {s γ T ρ κ ρ₀ M N : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hβ₂ : γ + 2 * s < 2) (hT : 0 < T) (hκ : 0 < κ)
    (hρT : 0 < ρ - κ * T) (hr : ρ < ρ₀)
    {F G : ℝ → Phase → ℝ} {g₀ : Phase → ℝ} (hEq : IsWeakFrozenSolutionF K T g₀ F G)
    (h₀ : 0 ≤ᵐ[volume] g₀)
    (h₀L : MemLp (fun z => spatialEnergyWeight (7 / 4) z *
      (gaussianGauge ρ κ (0, z) * g₀ z)) 2 volume)
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound (2 * s) (gaussianWeightedSlice ρ₀ (F t) x) M)
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
      VelocitySobolevBound s (gaussianWeightedSlice ρ₀ (G t) x) N)
    (hPos : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] F t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  let w := positivityTrialWeight s γ
  let W := positivityCoreWeight s γ
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨⟨d, hd₀, hds, hd₃, hdβ⟩, _⟩ := exists_diagonal_commutator_orders
    hK.s_pos hK.s_lt_one (max_lt_iff.mp hγ).1 hβ
  have hD : s + γ / 2 ≤ W := (le_max_left _ _).trans (le_max_right w _)
  have hz : γ / 2 - 0 ≤ W := by linarith [hK.s_pos]
  obtain ⟨C, hC, hDiag⟩ := exists_modified_diagonal_le_weighted_moment
    hK hκ.le hT.le hρT hd₀ hds hd₃ hdβ (le_max_left _ _) hz hD
  obtain ⟨B, hB, hLiftB⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (a := 2 * d) (by linarith : 2 * d ≤ 2 * s) hr 0
  obtain ⟨A, hA, hLiftA⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (a := 0) (show 0 ≤ 2 * s by linarith [hK.s_pos]) hr 0
  obtain ⟨D, _, hLiftG⟩ := exists_weightedVelocitySobolev_of_gaussianSlice_uniform
    (ρ₁ := ρ - κ * T) (a := s) le_rfl hr 1
  let coef := C * (max (A * M) 0 + max (B * M) 0)
  have hcoef : 0 ≤ coef := by dsimp [coef]; positivity
  obtain ⟨R, hR, hAbsorb⟩ := exists_soft_negativeWork_moment_le hβ₂ hκ hcoef
    (show 0 ≤ 3 * ‖(7 / 4 : ℝ)‖ by positivity)
  refine ae_nonneg_of_frozen_gaussian_diagonal hK hγ hT hκ.le hρT hr hR hEq h₀ h₀L
    (hF.mono fun _ ht => ht.mono fun _ hx => hx.mono_order (by linarith [hK.s_pos]))
    hG hPos ?_
  have hPos' := hPos.mono fun t ht => Measure.ae_ae_of_ae_prod ht
  filter_upwards [hF, hG, hPos', ae_restrict_mem measurableSet_Ioo] with t ht hgt hpt htI
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
  have hrt : ρ - κ * t ∈ Icc (ρ - κ * T) ρ :=
    ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left ht'.2 hκ.le) _,
      sub_le_self _ (mul_nonneg hκ.le ht'.1)⟩
  filter_upwards [ht, hgt, hpt] with x hx hgx hp
  intro Γ hΓ u v Z hww hzz hu hv hZ
  let f (v : V) := gaussianProfile ρ κ F t (x, v)
  let g (v : V) := gaussianProfile ρ κ G t (x, v)
  let n (v : V) := min (g v) 0
  have hgm : Measurable g :=
    ((contDiff_gaussianGauge ρ κ).continuous.measurable.mul hEq.2.2.1).comp
      (show Measurable (fun v : V => (t, x, v)) by fun_prop)
  obtain ⟨ub, U, hub, hU, hUB⟩ := hLiftB _ hrt hx
  obtain ⟨ua, V₀, hua, hV₀, hVA⟩ := hLiftA _ hrt hx
  have hFu : (u : V → ℝ) =ᵐ[volume] gaussianWeightedSlice (ρ - κ * t) (F t) x := by
    simpa only [gaussianProfile_eq_gaussianWeightedSlice] using hu
  rw [show ub = u from Lp.ext (hub.trans hFu.symm)] at hU
  have hUA : ‖u‖ ≤ max (A * M) 0 := by
    have he : u = ua := Lp.ext (hFu.trans hua.symm)
    rw [he]
    have hWb : WeightedVelocitySobolevBound 0 0 (ua : V → ℝ) (A * M) :=
      ⟨ua, V₀, Filter.EventuallyEq.rfl, hV₀, hVA⟩
    have hb := hWb.eLpNorm_le le_rfl le_rfl
    rw [← Lp.enorm_def] at hb
    simpa only [toReal_enorm, ENNReal.toReal_ofReal'] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hup : 0 ≤ᵐ[volume] (u : V → ℝ) := by
    filter_upwards [hu, hp] with v hv h
    rw [hv]
    exact mul_nonneg (Real.exp_nonneg _) h
  have hDg := hDiag t ht' Γ hΓ u U hup hU Z (hgm.min measurable_const) hv hZ
  have hM : WeightedVelocitySobolevBound s 1 g (D * N) := by
    simpa only [WeightedVelocitySobolevBound, g, gaussianProfile_eq_gaussianWeightedSlice]
      using hLiftG _ hrt hgx
  have h2 := weightedVelocityEnergy_two_min_ne_top hK.s_pos.le hM
  have hCg : C * (‖u‖ + ‖U‖) ≤ coef :=
    mul_le_mul_of_nonneg_left (add_le_add hUA (hUB.trans (le_max_left _ _))) hC
  refine hDg.trans ?_
  have hab := hAbsorb (hgm.min measurable_const) h2
  exact (mul_le_mul_of_nonneg_right hCg ENNReal.toReal_nonneg).trans hab

/-- The hard-potential step in the frozen Maxwellian gauge, with smallness
measured by the L² distance of the frozen input to the Gaussian. -/
theorem exists_ae_nonneg_frozen_hard_of_initialLp
    {K : CollisionKernel 3} {s γ T ρ₀ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ)
    (hβ : 2 ≤ γ + 2 * s) (hT : 0 < T) (hr : (1 / 4 : ℝ) < ρ₀) :
    ∃ ε > 0, ∀ {M N : ℝ} {F G : ℝ → Phase → ℝ} {g₀ : Phase → ℝ},
      IsWeakFrozenSolutionF K T g₀ F G → 0 ≤ᵐ[volume] g₀ →
      MemLp (fun z => spatialEnergyWeight (7 / 4) z *
        (gaussianGauge (1 / 4) 0 (0, z) * g₀ z)) 2 volume →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound 0 (gaussianWeightedSlice ρ₀ (F t) x) M) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        VelocitySobolevBound s (gaussianWeightedSlice ρ₀ (G t) x) N) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] F t) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x : V,
        eLpNorm (fun v => gaussianProfile (1 / 4) 0 F t (x, v) - frozenMaxwellianScale * q v)
          2 volume ≤ ENNReal.ofReal ε) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ᵐ[volume] G t := by
  let W := positivityCoreWeight s γ
  let w := positivityTrialWeight s γ
  have hW : 0 ≤ W := (positivityTrialWeight_nonneg hK.s_pos.le).trans (le_max_left _ _)
  have hD : s + γ / 2 ≤ W := (le_max_left _ _).trans (le_max_right w _)
  have hz : γ / 2 - 0 ≤ W := by linarith [hK.s_pos]
  obtain ⟨ε, C, hε, hC, hDiag⟩ := exists_frozen_diagonal_le_weighted hK hγ hT.le
    (le_max_left _ _) hz hD hW
  obtain ⟨B, hB, hAbsorb⟩ := exists_hard_negativeWork_moment_le hK hβ
    (show 0 ≤ 3 * ‖(7 / 4 : ℝ)‖ by positivity)
  refine ⟨ε, hε, fun {M N F G g₀} hEq h₀ h₀L hF hG hPos hSmall => ?_⟩
  refine ae_nonneg_of_frozen_gaussian_diagonal hK hγ hT le_rfl
    (by norm_num : 0 < 1 / 4 - 0 * T) hr (add_nonneg hC hB)
    hEq h₀ h₀L hF hG hPos ?_
  obtain ⟨A, hA, hbound⟩ := hK.exists_nonIsotropicEnergy_le_weightedSobolev
  filter_upwards [hSmall, ae_restrict_mem measurableSet_Ioo] with t ht htI
  filter_upwards [ht] with x hx
  intro Γ hΓ u v Z hww hzz hu hv hZ
  let g (v : V) := min (gaussianProfile (1 / 4) 0 G t (x, v)) 0
  let uM : L² := (frozenMaxwellianScale • q).toLp 2 volume
  have hg : Measurable g := by
    have hgf := (contDiff_gaussianGauge (1 / 4) 0).continuous.measurable.mul hEq.2.2.1
    exact (hgf.comp (show Measurable (fun v : V => (t, x, v)) by fun_prop)).min measurable_const
  have heM : (uM : V → ℝ) =ᵐ[volume] fun v => frozenMaxwellianScale * q v := by
    exact ((frozenMaxwellianScale • q).coeFn_toLp 2 (volume : Measure V)).mono
      fun v hv => hv.trans (by rw [SchwartzMap.smul_apply, smul_eq_mul])
  have hSmall' : ‖u - uM‖ ≤ ε := by
    have he : ‖u - uM‖ₑ ≤ ENNReal.ofReal ε := by
      rw [Lp.enorm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hu.sub heM))]
      exact hx
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  let Z' := velocitySobolevInclusion (a := s) le_rfl hD Z
  have hZ' : Z'.1.toDistribution =
      ((LpComplexification.ofRealLp v : Lp ℂ 2 volume) : 𝓢'(V, ℂ)) :=
    (toDistribution_velocitySobolevInclusion le_rfl hD Z).trans hZ
  have hE : nonIsotropicEnergy K g ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (hbound hg Z' (weightedRepresentation_of_distribution hK.s_pos.le hv hZ'))
  have hd := hDiag t (Ioo_subset_Icc_self htI) Γ hΓ u hSmall' Z hg hv hZ
  have hAbs := hAbsorb hg hE
  change Γ u (velocitySobolevInclusion le_rfl hww Z) (velocitySobolevInclusion le_rfl hzz Z) ≤
    -(1 / 40 : ℝ) * (nonIsotropicEnergy K g).toReal + C * (weightedVelocityEnergy 0 g).toReal at hd
  change _ ≤ (C + B) * (weightedVelocityEnergy 0 g).toReal +
    0 * (weightedVelocityEnergy 2 g).toReal -
      3 * ‖(7 / 4 : ℝ)‖ * (weightedVelocityEnergy 1 g).toReal
  rw [zero_mul, add_zero, add_mul]
  linarith only [hd, hAbs]

end KineticTheory.Boltzmann.AMUXY.ARMA

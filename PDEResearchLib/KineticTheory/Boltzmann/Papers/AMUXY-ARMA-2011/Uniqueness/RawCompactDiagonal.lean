import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.PolynomialSlices

/-! # Raw collision coercivity on compact velocity tests -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)

/-- For a compact velocity test, the raw diagonal with a Gaussian in the
background input extends continuously in the background L² norm. -/
theorem exists_rawCompactDiagonal
    {K : CollisionKernel 3} {s γ ρ κ T t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) (ht : t ∈ Icc 0 T)
    (ψ : S) (hψ : HasCompactSupport (ψ : V → ℝ)) :
    ∃ L : L² →L[ℝ] ℝ, ∀ {f : V → ℝ} (hf : Measurable f)
      {u : L²}, (u : V → ℝ) =ᵐ[volume] f →
      Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
        (fun v => muKappa ρ κ t v * f v) ψ ψ) (𝓝[>] 0) (𝓝 (L u)) := by
  let m := muKappa ρ κ t
  let w := max (γ + 2 * s) 0
  have hm : ContDiff ℝ ∞ m := by
    unfold m muKappa
    exact (contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ (E := V)))).neg.exp
  have hmi : ContDiff ℝ ∞ (fun v => (m v)⁻¹) :=
    hm.inv fun v => (muKappa_pos ρ κ t v).ne'
  have hg : HasCompactSupport (fun v => (m v)⁻¹ * ψ v) := hψ.mul_left
  have hq : HasCompactSupport (fun v => m v * ψ v) := hψ.mul_left
  let g := hg.toSchwartzMap (hmi.mul ψ.smooth')
  let q := hq.toSchwartzMap (hm.mul ψ.smooth')
  have hg' : ∀ v, m v * g v = ψ v := fun v => by
    change m v * ((m v)⁻¹ * ψ v) = ψ v
    rw [← mul_assoc, mul_inv_cancel₀ (muKappa_pos ρ κ t v).ne', one_mul]
  have hq' : ∀ v, (m v)⁻¹ * q v = ψ v := fun v => by
    change (m v)⁻¹ * (m v * ψ v) = ψ v
    rw [← mul_assoc, inv_mul_cancel₀ (muKappa_pos ρ κ t v).ne', one_mul]
  obtain ⟨Γ, hΓ⟩ := exists_diagonal_extension hK hγ hκ hT₀ hT ht
    (add_zero s) (sub_zero s) (zero_add w) neg_zero
  let L₁ := (ContinuousLinearMap.apply ℝ (Hᵣ s 0 →L[ℝ] ℝ) (jH s w g)).comp Γ
  let L := (ContinuousLinearMap.apply ℝ ℝ (jH s 0 q)).comp L₁
  refine ⟨L, ?_⟩
  intro f hf u hu
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  have hlim := modifiedCutoff_tendsto_of_polynomial_repr hK hβ hκ hT₀ hT ht
    hK.s_pos.le (le_max_right _ _) Γ hΓ hf g.continuous.measurable hu
    (g.coeFn_toLp 2 volume) (toDistribution_realSchwartz g) q hq
  change Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
    (fun v => m v * f v) (fun v => m v * g v) (fun v => (m v)⁻¹ * q v)) (𝓝[>] 0) (𝓝 (L u)) at hlim
  rwa [funext hg', funext hq'] at hlim

theorem rawCompactDiagonal_eq_schwartz
    {K : CollisionKernel 3} {s γ ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hρt : 0 < ρ - κ * t) {L : L² →L[ℝ] ℝ} {ψ : S}
    (hL : ∀ {f : V → ℝ}, Measurable f → ∀ {u : L²}, (u : V → ℝ) =ᵐ[volume] f →
      Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
        (fun v => muKappa ρ κ t v * f v) ψ ψ) (𝓝[>] 0) (𝓝 (L u))) (f : S) :
    L (f.toLp 2) = weakCollision K (fun v => muKappa ρ κ t v * f v) ψ ψ := by
  obtain ⟨F, hF⟩ := exists_schwartz_mul_muKappa hρt f
  rw [← funext hF]
  exact tendsto_nhds_unique
    (by simpa only [funext hF] using hL f.continuous.measurable (f.coeFn_toLp 2 volume))
    (tendsto_raw_cutoff_pairing hK F ψ ψ)

theorem rpow_half_mul_self (x : ℝ≥0∞) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_add_of_nonneg (x := x) (y := 1 / 2) (z := 1 / 2) (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

/-- The raw-to-modified diagonal error uses the non-isotropic energy of the
test and its moment of order γ + 2s. -/
theorem exists_enorm_schwartzDiagonal_sub_raw_le
    {K : CollisionKernel 3} {s γ ρ κ T : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ f h : S,
      let N := eLpNorm f 2 (volume : Measure V)
      let D := nonIsotropicEnergy K h
      let E := weightedVelocityEnergy (γ + 2 * s) h
      ‖modifiedWeakCollision K ρ κ t f h h - weakCollision K
        (fun v => muKappa ρ κ t v * f v) h h‖ₑ ≤
        A * N * D ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) + B * N * E := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_enorm_modifiedWeakCollision_sub_raw_weighted_le
    hK hβ hκ hT₀ hT 0
  obtain ⟨C, hC, hD⟩ := exists_modified_background_differenceEnergy_le hK hβ hκ hT
  refine ⟨A * C ^ (1 / 2 : ℝ), B, by finiteness, hB, ?_⟩
  intro t ht f g N D E
  have h₀ := h t ht f g g
  dsimp only at h₀
  have hg₀ : weightedSchwartzCLM 0 g = g := by
    ext v
    simp only [weightedSchwartzCLM_apply, Real.rpow_zero, one_mul]
  rw [hg₀, mul_zero, sub_zero, add_zero] at h₀
  refine h₀.trans ?_
  calc
    _ ≤ A * (C * N * D) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) +
        B * N * E ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
      apply add_le_add_left
      apply mul_le_mul_left
      apply mul_le_mul_left
      apply mul_le_mul_right
      exact ENNReal.rpow_le_rpow (hD t ht.2 f g) (by norm_num)
    _ = _ := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [show A * (C ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ)) *
          N ^ (1 / 2 : ℝ) = (A * C ^ (1 / 2 : ℝ)) * D ^ (1 / 2 : ℝ) *
            (N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) by ac_rfl,
        mul_assoc (B * N), rpow_half_mul_self, rpow_half_mul_self]
      ac_rfl

set_option maxHeartbeats 400000 in
/-- The compact raw diagonal estimate also holds for a measurable L² background. -/
theorem exists_modifiedDiagonal_sub_rawCompact_le
    {K : CollisionKernel 3} {s γ ρ κ T w z : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T)
    (hT : 0 < ρ - κ * T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ ψ : S,
      ∀ Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ,
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K ρ κ t f g h) →
      ∀ L : L² →L[ℝ] ℝ,
      (∀ {f : V → ℝ}, Measurable f → ∀ {u : L²}, (u : V → ℝ) =ᵐ[volume] f →
        Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε)
          (fun v => muKappa ρ κ t v * f v) ψ ψ) (𝓝[>] 0) (𝓝 (L u))) →
      ∀ u : L², let D := (nonIsotropicEnergy K ψ).toReal
        let E := (weightedVelocityEnergy (γ + 2 * s) ψ).toReal
        ‖Γ u (jH s w ψ) (jH s z ψ) - L u‖ ≤ A * ‖u‖ * √D * √E + B * ‖u‖ * E := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_enorm_schwartzDiagonal_sub_raw_le hK hβ hκ hT₀ hT
  obtain ⟨C, hC, hcore⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  refine ⟨A.toReal, B.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_⟩
  intro t ht ψ Γ hΓ L hL u D E
  have hD : nonIsotropicEnergy K ψ ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hcore ψ)
  have hE : weightedVelocityEnergy (γ + 2 * s) ψ ≠ ⊤ := weightedVelocityEnergy_ne_top_ofSchwartz _ _
  have hρt := hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  let q (v : L²) := ‖Γ v (jH s w ψ) (jH s z ψ) - L v‖
  let b (v : L²) := A.toReal * ‖v‖ * √D * √E + B.toReal * ‖v‖ * E
  have hq : Continuous q :=
    (((Γ.continuous.clm_apply continuous_const).clm_apply continuous_const).sub L.continuous).norm
  have hb : Continuous b := by dsimp only [b]; fun_prop
  let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
  have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hqi (f : S) : q (i f) ≤ b (i f) := by
    have hN := (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
    have h' := h t ht f ψ
    dsimp only at h'
    have he : (eLpNorm f 2 (volume : Measure V)).toReal = ‖i f‖ := by
      rw [← toReal_enorm, Lp.enorm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (f.coeFn_toLp 2 volume).symm)
    change ‖Γ (f.toLp 2) (jH s w ψ) (jH s z ψ) - L (f.toLp 2)‖ ≤ _
    rw [hΓ, rawCompactDiagonal_eq_schwartz hK hρt hL]
    have h₁ : A * eLpNorm f 2 volume * nonIsotropicEnergy K ψ ^ (1 / 2 : ℝ) *
        weightedVelocityEnergy (γ + 2 * s) ψ ^ (1 / 2 : ℝ) ≠ ⊤ := by finiteness
    have h₂ : B * eLpNorm f 2 volume * weightedVelocityEnergy (γ + 2 * s) ψ ≠ ⊤ := by finiteness
    have h'' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) h'
    rw [ENNReal.toReal_add h₁ h₂] at h''
    simpa only [b, D, E, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow, toReal_enorm, he] using h''
  exact hi.induction_on u (isClosed_le hq hb) hqi

end KineticTheory.Boltzmann.AMUXY.ARMA

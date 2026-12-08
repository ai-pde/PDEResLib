import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.CoerciveDiagonal
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section4.Coercivity.CompactParticleRemainder
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-JFA-2012».Section6.Moments.Conservation.CutoffPolynomialPairing

/-! # Particle coercivity at the fixed Maxwellian gauge -/

open Filter MeasureTheory PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "jH" => WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
local notation "q" => stdMaxwellianPowerRealSchwartz 3 (1 / 2) (by norm_num)

/-- The normalization relating the stationary Gaussian to the Maxwellian square root. -/
def frozenMaxwellianScale : ℝ :=
  ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 2 : ℝ) / Real.exp (-(1 / 4 : ℝ))

theorem frozenMaxwellianScale_pos : 0 < frozenMaxwellianScale := by
  unfold frozenMaxwellianScale
  positivity

theorem sqrt_maxwellian_eq_scaled_frozenGauge (t : ℝ) (v : V) :
    Real.sqrt (stdMaxwellian 3 v) = frozenMaxwellianScale * muKappa (1 / 4) 0 t v := by
  have h := muKappa_eq_maxwellianPower (1 / 4) 0 t v
  norm_num only [zero_mul, sub_zero, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h
  rw [h, frozenMaxwellianScale, Real.sqrt_eq_rpow]
  field_simp [show ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ (1 / 2 : ℝ) ≠ 0 by positivity]

/-- The fixed modified collision form with its normalized first input is the
particle form's perturbative pairing. -/
theorem modifiedWeakCollision_frozen_eq_collisionForm
    {K : CollisionKernel 3} {s γ T t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (f g h : S) :
    modifiedWeakCollision K (1 / 4) 0 t (frozenMaxwellianScale • f) g h =
      collisionForm K f g h := by
  obtain ⟨R, hR, hk, hkin, _, hang⟩ := hK.exists_kinetic_representative_eq_ang
  obtain ⟨b, hb⟩ := hR.exists_angular_tail_bound
  have hk' (r : ℝ) (hr : 0 < r) : K.kin r = R.kin r :=
    (hK.kinetic_power r hr).trans (hkin r hr.le).symm
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  have htend := tendsto_modifiedWeakCollision hK hβ le_rfl hT (by norm_num : 0 < 1 / 4 - 0 * T)
    t ht (frozenMaxwellianScale • f) g h
  rw [hK.collisionForm_eq_symmetricPairing]
  apply tendsto_nhds_unique htend
  refine (hK.tendsto_symmetricPairing_schwartz f g h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hang' : (K.angularTruncation η).ang = (R.angularTruncation η).ang := by
    change angularTruncation (fun _ θ => K.ang θ) η 0 =
      angularTruncation (fun _ θ => R.ang θ) η 0
    rw [hang]
  have he := collisionMeasure_congr_kin_of_pos (K := K.angularTruncation η)
    (J := R.angularTruncation η) hk' hang'
  have hsym : symmetricPerturbationPairing (K.angularTruncation η) f g h =
      symmetricPerturbationPairing (R.angularTruncation η) f g h := by
    rw [symmetricPerturbationPairing, symmetricPerturbationPairing, he]
  rw [hsym, symmetricPairing_angularTruncation_eq_weakCollision hb hR.neg_three_lt_gamma hk hkin hη]
  unfold modifiedCutoffWeakCollision
  rw [cutoffWeakCollision_congr_kin_of_pos (J := K.angularTruncation η)
    (K := R.angularTruncation η) hk' hang']
  unfold Cutoff.weakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u =>
    integral_congr_ae (ae_of_all _ fun ω => ?_)))
  simp only [sqrt_maxwellian_eq_scaled_frozenGauge t, smul_apply, smul_eq_mul, div_eq_mul_inv]
  field_simp [frozenMaxwellianScale_pos.ne', (muKappa_pos (1 / 4) 0 t _).ne']

set_option maxHeartbeats 400000 in
/-- The hard perturbative diagonal retains a fixed share of the collision
norm with a remainder in ordinary L². Smallness is in the first input's L² norm. -/
theorem exists_frozenPerturbativeDiagonal_le {K : CollisionKernel 3} {s γ T w z : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (hγ : AdmissibleGamma s γ) (hT : 0 ≤ T) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ t ∈ Icc 0 T,
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s z →L[ℝ] ℝ),
      (∀ f g h : S, Γ (f.toLp 2) (jH s w g) (jH s z h) =
        modifiedWeakCollision K (1 / 4) 0 t f g h) →
      ∀ (u : L²), ‖u - (frozenMaxwellianScale • q).toLp 2 volume‖ ≤ ε → ∀ h : S,
      Γ u (jH s w h) (jH s z h) ≤ -(1 / 40 : ℝ) * (nonIsotropicEnergy K h).toReal +
        C * (weightedVelocityEnergy 0 h).toReal := by
  have hβ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith [(max_lt_iff.mp hγ).2]
  obtain ⟨A, hA, hPert⟩ := exists_enorm_modifiedWeakCollision_diagonal_le hK hβ le_rfl hT
    (by norm_num : 0 < 1 / 4 - 0 * T)
  obtain ⟨R, C, _, hC, hPart⟩ := hK.exists_weightedParticleForm_coercive_compact 0
  obtain ⟨B, hB, hSch⟩ := hK.exists_schwartz_energy_le_weightedSobolev
  let ε := 1 / (40 * (A.toReal + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, C, hε, hC, ?_⟩
  intro t ht Γ hΓ u hu h
  let E := (nonIsotropicEnergy K h).toReal
  let M := (weightedVelocityEnergy 0 h).toReal
  have hE : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hSch h)
  let Γh : L² →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (jH s z h)).comp
    ((ContinuousLinearMap.apply ℝ (Hᵣ s z →L[ℝ] ℝ) (jH s w h)).comp Γ)
  have hPert' (v : L²) : ‖Γh v‖ ≤ A.toReal * ‖v‖ * E := by
    let i := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure V)
    have hi : DenseRange i := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    refine hi.induction_on v (isClosed_le Γh.continuous.norm (by fun_prop)) fun f => ?_
    have hf := (f.memLp 2 (volume : Measure V)).eLpNorm_ne_top
    have hn := hPert t ht f h
    have hr := ENNReal.toReal_mono (by finiteness) hn
    change ‖Γ (f.toLp 2) (jH s w h) (jH s z h)‖ ≤ _
    rw [hΓ]
    have hi' : i f = f.toLp 2 volume := rfl
    simpa only [ENNReal.toReal_mul, toReal_enorm, E, ofReal_norm, hi',
      ← eLpNorm_congr_ae (f.coeFn_toLp 2 volume), ← Lp.enorm_def] using hr
  have hBase := hPart h.continuous.measurable (by simpa only [Real.rpow_zero, one_mul] using hE)
  simp only [Real.rpow_zero, one_mul] at hBase
  have hWeight : weightedSchwartzCLM (2 * (0 : ℝ)) h = h := by
    ext v
    simp [weightedSchwartzCLM_apply]
  rw [hK.weightedParticleForm_eq_collisionForm, hWeight,
    ← modifiedWeakCollision_frozen_eq_collisionForm hK hγ hT ht q h h, ← hΓ] at hBase
  have hLoc : (∫⁻ v in Metric.closedBall (0 : V) R, ENNReal.ofReal (h v ^ 2)).toReal ≤ M := by
    rw [show M = _ from rfl]
    apply ENNReal.toReal_mono (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
    simp only [weightedVelocityEnergy, Real.rpow_zero, one_mul]
    exact setLIntegral_le_lintegral _ _
  have hPert'' := (le_abs_self _).trans (hPert' (u - (frozenMaxwellianScale • q).toLp 2 volume))
  rw [map_sub] at hPert''
  have hSmall : A.toReal * ε ≤ 1 / 40 := by
    dsimp only [ε]
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
  have hLin := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg).trans hSmall)
    (show 0 ≤ E from ENNReal.toReal_nonneg)
  change Γh u ≤ _
  have hBase' : (1 / 20 : ℝ) * E - C * M ≤ -Γh ((frozenMaxwellianScale • q).toLp 2) :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hLoc hC) _).trans hBase
  linarith only [hBase', hPert'', hLin]

end KineticTheory.Boltzmann.AMUXY.ARMA

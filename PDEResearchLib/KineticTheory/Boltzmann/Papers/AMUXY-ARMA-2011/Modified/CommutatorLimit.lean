import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.AngularLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.CommutatorBounds
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.CommutatorSigned

/-! # The non-cutoff spatial-velocity weight commutator -/

open Filter MeasureTheory Metric PDEResLib Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Ω" => sphere (0 : V) 1
local notation "Z" => (V × V) × Ω

private theorem modifiedCutoffWeakCollision_congr_kin
    {K R : CollisionKernel 3} {ε ρ κ t : ℝ}
    (hk : ∀ r > 0, K.kin r = R.kin r) (ha : K.ang = R.ang) (f g h : S) :
    modifiedCutoffWeakCollision (K.angularTruncation ε) ρ κ t f g h =
      modifiedCutoffWeakCollision (R.angularTruncation ε) ρ κ t f g h := by
  unfold modifiedCutoffWeakCollision
  apply cutoffWeakCollision_congr_kin_of_pos (J := K.angularTruncation ε)
    (K := R.angularTruncation ε) hk
  change angularTruncation (fun _ θ => K.ang θ) ε 0 =
    angularTruncation (fun _ θ => R.ang θ) ε 0
  rw [ha]

/-- Lemma 4.9 for real Schwartz inputs, with constants independent of the
spatial position. The estimate uses the angular cutoff limit. -/
theorem exists_enorm_modifiedWeakCollision_weight_commutator_le
    {K : CollisionKernel 3} {s γ ρ κ T s' : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T) (hT : 0 < ρ - κ * T)
    (hs' : max (2 * s - 1) 0 < s') (hss' : s' < s)
    (hβ' : -(3 / 2 : ℝ) < γ + 2 * s') (α ℓ : ℝ) (hα : 3 / 2 < α) (hℓ : 0 ≤ ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ (x : V) (f g h G H : S),
      (∀ v, G v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g v) →
      (∀ v, H v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * h v) →
      let m := muKappa ρ κ t
      let D := collisionDifferenceEnergyWith K (fun v => m v * |f v|) h
      let N := eLpNorm f 2 (volume : Measure V)
      let N' := ‖(BesselPotentialSpace.ofSchwartz (f.postcompCLM Complex.ofRealCLM) :
        BesselPotentialSpace V ℂ (max (2 * s' - 1) 0) 2)‖ₑ
      ‖modifiedWeakCollision K ρ κ t f g H - modifiedWeakCollision K ρ κ t f G h‖ₑ ≤
        C * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * weightedVelocityEnergy γ G ^ (1 / 2 : ℝ) +
        C * N' * weightedVelocityEnergy (γ + 2 * s') G ^ (1 / 2 : ℝ) *
          weightedVelocityEnergy (γ + 2 * s) h ^ (1 / 2 : ℝ) := by
  obtain ⟨R, hR, hk, hkin, hμ, hang⟩ := hK.exists_kinetic_representative_eq_ang
  have hδ : -(3 / 2 : ℝ) < γ + 2 * s := by linarith
  have hp : 0 < s' := (le_max_right _ _).trans_lt hs'
  have ha : 0 ≤ α := by linarith
  obtain ⟨A, B, hA, hB, hdiff⟩ :=
    exists_lintegral_modified_commutator_difference_le hR hδ hκ hT₀ hT α ℓ ha
  obtain ⟨C, hC, hsig⟩ :=
    exists_enorm_modified_commutator_signed_le hR hκ hT hp hss' hβ' α ℓ ha
  refine ⟨A + B + C, by finiteness, ?_⟩
  intro t ht x f g h G H hG hH m D N N'
  have ht' : 0 < ρ - κ * t :=
    hT.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 hκ) ρ)
  let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
  let v' (z : Z) := postVel z.1.1 z.1.2 z.2
  let u' (z : Z) := postVelStar z.1.1 z.1.2 z.2
  let d (z : Z) := W (v' z) - W z.1.1
  let F (z : Z) := f z.1.2 * g z.1.1 * d z * (m (u' z) * h (v' z) - m z.1.2 * h z.1.1)
  let L (z : Z) := f z.1.2 * g z.1.1 * m (u' z) * h (v' z) * d z
  let P (z : Z) := f z.1.2 * g z.1.1 * m z.1.2 * h z.1.1 * d z
  have hW (v : V) : 0 < W v := mul_pos (bracket_rpow_pos _ _) (bracket_rpow_pos _ _)
  have hF : Measurable F := by unfold F d W spatialVelocityWeight spatialWeight bracket
                                              m muKappa v' u'; fun_prop
  have hD : D ≠ ⊤ := by
    obtain ⟨E, hE, he⟩ := exists_modified_background_differenceEnergy_le hK hδ hκ hT
    obtain ⟨U, hU, hu⟩ := hK.exists_schwartz_energy_le_weightedSobolev
    have hN : N ≠ ⊤ := (f.memLp 2 _).eLpNorm_ne_top
    have hZ : nonIsotropicEnergy K h ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (hu h)
    exact ne_top_of_le_ne_top (by finiteness) (he t ht.2 f h)
  let E₁ := weightedVelocityEnergy γ G ^ (1 / 2 : ℝ)
  let E₂ := weightedVelocityEnergy (γ + 2 * s) h ^ (1 / 2 : ℝ)
  have hFbound : (∫⁻ z, ‖F z‖ₑ ∂ R.collisionMeasure) ≤
      A * D ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * E₁ + B * N * E₁ * E₂ := by
    have he := hdiff t ht x f.continuous g.continuous.measurable h.continuous.measurable
    dsimp only at he
    rw [show (fun v => W v * g v) = (G : V → ℝ) from (funext hG).symm] at he
    have hDR : collisionDifferenceEnergyWith R (fun v => m v * |f v|) h = D := by
      unfold D collisionDifferenceEnergyWith
      rw [hμ]
    rw [hDR] at he
    exact he
  have hN : N ≠ ⊤ := (f.memLp 2 _).eLpNorm_ne_top
  have hE₁ : E₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
  have hE₂ : E₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) (weightedVelocityEnergy_ne_top_ofSchwartz _ _)
  have hNN' : N ≤ N' := by
    have hn : eLpNorm (f.postcompCLM Complex.ofRealCLM : V → ℂ) 2 volume = N :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun v => Complex.norm_real _)
    rw [← hn, ← BesselPotentialSpace.enorm_ofSchwartz_zero]
    apply BesselPotentialSpace.enorm_le_enorm_of_le (le_max_right _ _)
    simp only [BesselPotentialSpace.toDistribution_ofSchwartz]
  have hEE : E₁ ≤ weightedVelocityEnergy (γ + 2 * s') G ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (bracket_rpow_mono (by linarith : γ ≤ γ + 2 * s'))
        (sq_nonneg _))) (by norm_num)
  apply le_of_tendsto ((tendsto_modifiedWeakCollision hK hδ hκ hT₀ hT t ht f g H).sub
    (tendsto_modifiedWeakCollision hK hδ hκ hT₀ hT t ht f G h)).enorm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let J := R.angularTruncation ε
  have hb := R.measurable_angularTruncation_ang hR.measurable_angular ε
  have hJR : J.collisionMeasure ≤ R.collisionMeasure := collisionMeasure_angularTruncation_le R ε
  have hFi : Integrable F J.collisionMeasure := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact ((lintegral_mono' hJR le_rfl).trans hFbound).trans_lt (by finiteness)
  have hprod (g h : S) :=
    integrable_modified_cutoff_density hR hk hkin hε ht'.le f g h
  have hLi : Integrable L J.collisionMeasure := by
    apply (integrable_collisionMeasure_iff J hk hb).2
    refine ((hprod g H).sub (hprod G h)).congr (ae_of_all _ fun z => ?_)
    simp only [L, d, v', u', W, m, smul_eq_mul, Pi.sub_apply, hG, hH]
    ring
  have hEq : L = F + P := by funext z; dsimp only [L, F, P, Pi.add_apply]; ring
  have hPi : Integrable P J.collisionMeasure := by
    refine (hLi.sub hFi).congr (ae_of_all _ fun z => ?_)
    rw [Pi.sub_apply, hEq, Pi.add_apply, add_sub_cancel_left]
  have hkin' (r : ℝ) (hr : 0 < r) : K.kin r = R.kin r :=
    (hK.kinetic_power r hr).trans (hkin r hr.le).symm
  rw [modifiedCutoffWeakCollision_congr_kin hkin' hang.symm,
    modifiedCutoffWeakCollision_congr_kin hkin' hang.symm]
  have hring := modifiedCutoffWeakCollision_weight_commutator_eq hR hε ht'.le f g h G H W hG hH
  rw [hring]
  have hBeq (Q : Z → ℝ) (hQ : Integrable Q J.collisionMeasure) :
      (∫ z, Q z ∂J.collisionMeasure) =
        ∫ v : V, ∫ u : V, ∫ σ : Ω, J.B (v - u) σ * Q ((v, u), σ) ∂sphereMeasure 3 := by
    rw [integral_collisionMeasure J hk hb]
    exact (integral_integral_integral_eq_integral_prod
      ((integrable_collisionMeasure_iff J hk hb).1 hQ)).symm
  have hLeq : (∫ v : V, ∫ u : V, ∫ σ : Ω, J.B (v - u) σ * f u * g v *
      m (postVelStar v u σ) * h (postVel v u σ) *
        (W (postVel v u σ) - W v) ∂sphereMeasure 3) = ∫ z, L z ∂J.collisionMeasure := by
    rw [hBeq L hLi]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    dsimp only [L, d, u', v']
    ring
  change ‖_‖ₑ ≤ _
  rw [hLeq, hEq]
  simp only [Pi.add_apply]
  rw [integral_add hFi hPi]
  have hpBound : ‖∫ z, P z ∂J.collisionMeasure‖ₑ ≤ C * N' * E₁ * E₂ := by
    rw [hBeq P hPi]
    have hs := hsig t ht.2 ε hε x f G h
    refine le_trans ?_ hs
    apply le_of_eq
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => ?_))
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only [P, d, v']
    change J.B (v - u) σ * (f u * g v * m u * h v * (W (postVel v u σ) - W v)) =
      (f u * m u * G v * h v * (W v)⁻¹) *
        (J.B (v - u) σ * (W (postVel v u σ) - W v))
    rw [show G v = W v * g v from hG v]
    field_simp [(hW v).ne']
  have hfBound := (enorm_integral_le_lintegral_enorm (μ := J.collisionMeasure) F).trans
    ((lintegral_mono' hJR le_rfl).trans hFbound)
  refine (enorm_add_le _ _).trans ((add_le_add hfBound hpBound).trans ?_)
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · gcongr
    exact le_self_add.trans le_self_add
  · have h₁ : B * N * E₁ * E₂ ≤ B * N' * E₁ * E₂ := by gcongr
    have he : B * N' * E₁ * E₂ + C * N' * E₁ * E₂ = (B + C) * N' * E₁ * E₂ := by
      simp only [add_mul]
    refine ((add_le_add h₁ le_rfl).trans_eq he).trans ?_
    exact mul_le_mul' (mul_le_mul' (mul_le_mul_left
      (add_le_add_left (le_add_self : B ≤ A + B) C) N') hEE) le_rfl

end KineticTheory.Boltzmann.AMUXY.ARMA

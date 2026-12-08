import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Collision.UpperExtension
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.CollisionEnergy.SchwartzCutoffPairing
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.SchwartzVelocityDecomposition

/-! # Polynomial weight commutator for the raw collision form -/

open Filter MeasureTheory Metric PDEResLib
open scoped NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "Z" => (V × V) × sphere (0 : V) 1
local notation "S" => 𝓢(V, ℝ)
local notation "W" => weightedSchwartzCLM

/-- The raw collision commutator tested against a Schwartz function. -/
def rawWeightCommutator (K : CollisionKernel 3) (ℓ : ℝ) (f g h : S) : ℝ :=
  weakCollision K f g (W ℓ h) - weakCollision K f (W ℓ g) h

private theorem cutoff_raw_pairing_eq_integral {J : CollisionKernel 3}
    (hk : Measurable J.kin) (hb : Measurable J.ang) (f g h : S)
    (hi : Integrable (fun x : Z => f x.1.2 * g x.1.1) J.collisionMeasure) :
    let F (x : Z) := f x.1.2 * g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1)
    Integrable F J.collisionMeasure ∧
      Cutoff.weakCollision J f g h = ∫ x : Z, F x ∂J.collisionMeasure := by
  intro F
  let A := SchwartzMap.seminorm ℝ 0 0 h
  have hm : Measurable F := by dsimp only [F]; fun_prop
  have hFi : Integrable F J.collisionMeasure := by
    refine (hi.norm.const_mul (2 * A)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hdiff : ‖h (postVel x.1.1 x.1.2 x.2) - h x.1.1‖ ≤ 2 * A := by
      calc
        _ ≤ ‖h (postVel x.1.1 x.1.2 x.2)‖ + ‖h x.1.1‖ := norm_sub_le _ _
        _ ≤ A + A := add_le_add (SchwartzMap.norm_le_seminorm ℝ h _)
          (SchwartzMap.norm_le_seminorm ℝ h _)
        _ = _ := by ring
    rw [show F x = _ from rfl, norm_mul, mul_comm (2 * A)]
    exact mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
  refine ⟨hFi, ?_⟩
  have hp := (integrable_collisionMeasure_iff J hk hb).mp hFi
  unfold Cutoff.weakCollision
  rw [integral_collisionMeasure J hk hb, integral_prod _ hp,
    integral_prod _ hp.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u =>
    integral_congr_ae (ae_of_all _ fun σ => ?_)))
  simp only [F, smul_eq_mul]
  ring

/-- The raw weight commutator at positive cutoff is the gain term times
the single weight difference. -/
theorem cutoff_rawWeightCommutator_eq_integral
    {K : CollisionKernel 3} {s γ ε : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hε : 0 < ε) (ℓ : ℝ) (f g h : S) :
    let J := K.angularTruncation ε
    let G (x : Z) := f x.1.2 * g x.1.1 * h (postVel x.1.1 x.1.2 x.2) *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ)
    Integrable G J.collisionMeasure ∧
      Cutoff.weakCollision J f g (W ℓ h) - Cutoff.weakCollision J f (W ℓ g) h =
        ∫ x : Z, G x ∂J.collisionMeasure := by
  intro J G
  let R : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hkm : Measurable R.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : R.kin r = r ^ γ := by
    simp only [R, abs_of_nonneg hr]
  have hAng : R.ang = K.ang := rfl
  have hR : IsPowerLawNonCutoff R s γ :=
    { hK with kinetic_power := fun r hr => hkin r hr.le }
  let T := R.angularTruncation ε
  have hmeas : T.collisionMeasure = J.collisionMeasure :=
    collisionMeasure_congr_kin_of_pos (fun r hr => (hkin r hr.le).trans
      (hK.kinetic_power r hr).symm) (by
        simp only [T, J, CollisionKernel.angularTruncation, hAng])
  obtain ⟨A, hA⟩ := hR.exists_angular_tail_bound
  have hb := R.measurable_angularTruncation_ang hR.measurable_angular ε
  have hi (g' : S) : Integrable (fun x : Z => f x.1.2 * g' x.1.1) T.collisionMeasure :=
    hA.integrable_incoming_schwartz_angularTruncation (by decide)
      (by simpa using hR.neg_three_lt_gamma) hkm zero_le_one
      (fun r hr => by rw [hkin r hr, one_mul]) hε f g'
  obtain ⟨hi₁, he₁⟩ := cutoff_raw_pairing_eq_integral (J := T) hkm hb f g
    (W ℓ h) (hi g)
  obtain ⟨hi₂, he₂⟩ := cutoff_raw_pairing_eq_integral (J := T) hkm hb f (W ℓ g)
    h (hi (W ℓ g))
  have hg (x : Z) : f x.1.2 * g x.1.1 *
      (W ℓ h (postVel x.1.1 x.1.2 x.2) - W ℓ h x.1.1) -
      f x.1.2 * W ℓ g x.1.1 * (h (postVel x.1.1 x.1.2 x.2) - h x.1.1) = G x := by
    simp only [G, weightedSchwartzCLM_apply]
    ring
  have hcut (g' h' : S) : Cutoff.weakCollision J f g' h' = Cutoff.weakCollision T f g' h' := by
    unfold Cutoff.weakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    apply integral_congr_ae (ae_of_all _ fun σ => ?_)
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    simp only [J, T, CollisionKernel.B, CollisionKernel.angularTruncation, hAng,
      hkin _ hr.le, hK.kinetic_power _ hr]
  refine ⟨hmeas ▸ (hi₁.sub hi₂).congr (ae_of_all _ hg), ?_⟩
  rw [hcut, hcut, he₁, he₂, ← hmeas]
  have hsub := (integral_sub hi₁ hi₂).symm
  rw [hsub]
  exact integral_congr_ae (ae_of_all _ hg)

/-- Angular truncation converges to the raw weak pairing on real Schwartz inputs. -/
theorem tendsto_raw_cutoff_pairing {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (f g h : S) :
    Tendsto (fun ε => Cutoff.weakCollision (K.angularTruncation ε) f g h)
      (𝓝[>] 0) (𝓝 (weakCollision K f g h)) := by
  let d₁ := SchwartzMap.fderivCLM ℝ V ℝ h
  let d₂ := SchwartzMap.fderivCLM ℝ V (V →L[ℝ] ℝ) d₁
  let A : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 d₂, apply_nonneg _ _⟩
  have hLip : LipschitzWith A (fderiv ℝ h) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) d₁.differentiable fun v => ?_
    change ‖d₂ v‖₊ ≤ A
    exact_mod_cast SchwartzMap.norm_le_seminorm ℝ d₂ v
  let R : CollisionKernel 3 :=
    { K with kin := fun r => |r| ^ γ,
             kin_nonneg := fun r => Real.rpow_nonneg (abs_nonneg r) _ }
  have hk : Measurable R.kin := continuous_abs.measurable.pow_const _
  have hkin (r : ℝ) (hr : 0 ≤ r) : R.kin r = r ^ γ := by simp [R, abs_of_nonneg hr]
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  have hR : HasAngularTailBound R s B := ⟨hB.measurable_ang, hB.lintegral_Ioc_le⟩
  have hγ₀ : -(3 : ℝ) < γ + 1 := by linarith [hK.neg_three_lt_gamma]
  have hγ₁ : -(3 : ℝ) < γ + 2 * s := by
    linarith [hK.neg_three_lt_gamma, hK.s_pos]
  have hint {a : ℝ} (ha : -(3 : ℝ) < a) :=
    integrable_schwartz_mul_schwartz_relative_rpow f g (γ := a)
      (by simpa only [Vel, finrank_euclideanSpace_fin, Nat.cast_ofNat] using ha)
  have hi : Integrable (fun p : V × V => f p.2 * g p.1 *
      (R.kin ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
    refine ((hint hγ₀).add (hint hγ₁)).congr ?_
    have hae : ∀ᵐ p : V × V ∂(volume.prod volume), p.1 ≠ p.2 :=
      Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl) |>.2
        (ae_of_all _ fun v => (Measure.ae_ne volume v).mono fun u hu => hu.symm)
    filter_upwards [hae] with p hp
    let r := ‖p.1 - p.2‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    change f p.2 * g p.1 * r ^ (γ + 1) + f p.2 * g p.1 * r ^ (γ + 2 * s) =
      f p.2 * g p.1 * (R.kin r * (r + r ^ (2 * s)))
    rw [hkin r hr.le, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
    ring
  have ht := hR.tendsto_weakCollision_angularTruncation (by decide) hK.s_lt_one hk
    f.continuous.measurable.aemeasurable g.continuous.measurable.aemeasurable h.differentiable
    (SchwartzMap.norm_le_seminorm ℝ h) (SchwartzMap.norm_le_seminorm ℝ d₁) hLip hi
  have hcut (ε : ℝ) : Cutoff.weakCollision (R.angularTruncation ε) f g h =
      Cutoff.weakCollision (K.angularTruncation ε) f g h := by
    unfold Cutoff.weakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    apply integral_congr_ae (ae_of_all _ fun σ => ?_)
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    simp only [R, CollisionKernel.B, CollisionKernel.angularTruncation, abs_of_nonneg hr.le,
      hK.kinetic_power _ hr]
  have hlim : weakCollision R f g h = weakCollision K f g h := by
    rw [weakCollision_eq_signedWeakCollision R,
      weakCollision_eq_signedWeakCollision_of_ang_eq (K := R) (K' := K) rfl]
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    rw [hkin _ hr.le, hK.kinetic_power _ hr]
  rw [← hlim]
  exact ht.congr hcut

/-- A uniform bound on the cutoff gain commutator passes to the raw form. -/
theorem tendsto_cutoff_rawWeightCommutator {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (ℓ : ℝ) (f g h : S) :
    Tendsto (fun ε => ∫ x : Z, f x.1.2 * g x.1.1 * h (postVel x.1.1 x.1.2 x.2) *
      (bracket (postVel x.1.1 x.1.2 x.2) ^ ℓ - bracket x.1.1 ^ ℓ)
      ∂(K.angularTruncation ε).collisionMeasure) (𝓝[>] 0)
      (𝓝 (rawWeightCommutator K ℓ f g h)) := by
  unfold rawWeightCommutator
  refine ((tendsto_raw_cutoff_pairing hK f g (W ℓ h)).sub
    (tendsto_raw_cutoff_pairing hK f (W ℓ g) h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff_rawWeightCommutator_eq_integral hK hε ℓ f g h).2

end KineticTheory.Boltzmann.AMUXY.ARMA

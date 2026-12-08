import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Modified.WeightGeometry
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.Forms.GaussianTestBound

/-! # The weighted commutator of the modified collision form -/

open MeasureTheory Metric PDEResLib
open scoped RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMUXY.ARMA

open NonCutoff

local notation "V" => Vel 3
local notation "S" => 𝓢(V, ℝ)
local notation "Z" => (V × V) × sphere (0 : V) 1

theorem integrable_modified_cutoff_density
    {K : CollisionKernel 3} {s γ ε ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hε : 0 < ε) (ht : 0 ≤ ρ - κ * t) (f g h : S) :
    let J := K.angularTruncation ε
    let m := muKappa ρ κ t
    Integrable (fun x : Z => J.B (x.1.1 - x.1.2) x.2 * f x.1.2 * g x.1.1 *
      (m (postVelStar x.1.1 x.1.2 x.2) * h (postVel x.1.1 x.1.2 x.2) -
        m x.1.2 * h x.1.1)) ((volume.prod volume).prod (sphereMeasure 3)) := by
  intro J m
  obtain ⟨B, hB⟩ := hK.exists_angular_tail_bound
  have hi : Integrable (fun x : V × V => f x.2 * g x.1 * J.kin ‖x.1 - x.2‖)
      (volume.prod volume) := by
    change Integrable (fun x : V × V => f x.2 * g x.1 * K.kin ‖x.1 - x.2‖) _
    simpa only [hkin _ (norm_nonneg _)] using
      integrable_schwartz_mul_schwartz_relative_rpow f g (by simpa using hK.neg_three_lt_gamma)
  have hprod := (K.isGradCutoff_angularTruncation
    (hB.hasFiniteMomentumTransfer (by decide) hK.s_lt_one) hε).integrable_B_mul_mul
    (K.measurable_angularTruncation_ang hK.measurable_angular ε)
    (hk.comp measurable_norm).aemeasurable.aestronglyMeasurable
    f.continuous.measurable.aemeasurable.aestronglyMeasurable
    g.continuous.measurable.aemeasurable.aestronglyMeasurable hi
  let C := SchwartzMap.seminorm ℝ 0 0 h
  have hm (v : V) : ‖m v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (muKappa_pos _ _ _ _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (by positivity)))
  have hterm (u v : V) : ‖m u * h v‖ ≤ C := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hm u) (SchwartzMap.norm_le_seminorm ℝ h v)
      (norm_nonneg _) zero_le_one
  refine hprod.mul_bdd (c := C + C) ?_ ?_
  · have hcont : Continuous (fun x : Z =>
        m (postVelStar x.1.1 x.1.2 x.2) * h (postVel x.1.1 x.1.2 x.2) -
          m x.1.2 * h x.1.1) := by unfold m muKappa postVel postVelStar; fun_prop
    exact hcont.measurable.aestronglyMeasurable
  · exact ae_of_all _ fun x => (norm_sub_le _ _).trans (add_le_add (hterm _ _) (hterm _ _))

/-- The loss terms cancel in the weighted commutator, leaving the gain
integral with the weight increment at the two test velocities. -/
theorem modifiedCutoffWeakCollision_weight_commutator_eq
    {K : CollisionKernel 3} {s γ ε ρ κ t : ℝ} (hK : IsPowerLawNonCutoff K s γ)
    (hε : 0 < ε) (ht : 0 ≤ ρ - κ * t) (f g h gW hW : S) (W : V → ℝ)
    (hgW : ∀ v, gW v = W v * g v) (hhW : ∀ v, hW v = W v * h v) :
    let J := K.angularTruncation ε
    let m := muKappa ρ κ t
    modifiedCutoffWeakCollision J ρ κ t f g hW -
      modifiedCutoffWeakCollision J ρ κ t f gW h =
      ∫ v : V, ∫ u : V, ∫ σ : sphere (0 : V) 1,
        J.B (v - u) σ * f u * g v * m (postVelStar v u σ) * h (postVel v u σ) *
          (W (postVel v u σ) - W v) ∂sphereMeasure 3 := by
  intro J m
  obtain ⟨R, hR, hk, hkin, _, ha⟩ := hK.exists_kinetic_representative_eq_ang
  let J' := R.angularTruncation ε
  let ν : Measure Z := (volume.prod volume).prod (sphereMeasure 3)
  let D (L : CollisionKernel 3) (G H : S) (v u : V) (σ : sphere (0 : V) 1) :=
    L.B (v - u) σ * f u * G v *
      (m (postVelStar v u σ) * H (postVel v u σ) - m u * H v)
  have hB (v u : V) (hu : u ≠ v) (σ : sphere (0 : V) 1) :
      J.B (v - u) σ = J'.B (v - u) σ := by
    have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
    simp only [J, J', CollisionKernel.B, CollisionKernel.angularTruncation,
      ha, hK.kinetic_power _ hz, hkin _ hz.le]
  have hi (G H : S) : Integrable (fun x : Z => D J' G H x.1.1 x.1.2 x.2) ν :=
    integrable_modified_cutoff_density hR hk hkin hε ht f G H
  have hform (G H : S) : modifiedCutoffWeakCollision J ρ κ t f G H =
      ∫ x : Z, D J' G H x.1.1 x.1.2 x.2 ∂ν := by
    rw [modifiedCutoffWeakCollision_eq_gain_loss,
      ← integral_integral_integral_eq_integral_prod (hi G H)]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume v] with u hu
    exact integral_congr_ae (ae_of_all _ fun σ => by
      change D J G H v u σ = D J' G H v u σ
      unfold D
      rw [hB v u hu σ])
  rw [hform, hform, ← integral_sub (hi g hW) (hi gW h)]
  have hsub : Integrable (fun x : Z =>
      D J' g hW x.1.1 x.1.2 x.2 - D J' gW h x.1.1 x.1.2 x.2) ν :=
    (hi g hW).sub (hi gW h)
  rw [← integral_integral_integral_eq_integral_prod hsub]
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae ?_)
  filter_upwards [Measure.ae_ne volume v] with u hu
  exact integral_congr_ae (ae_of_all _ fun σ => by
    simp only [D, hgW, hhW, hB v u hu σ]
    ring)

/-- At fixed position, the full spatial–velocity weight is a Schwartz multiplier. -/
theorem exists_schwartz_mul_spatialVelocityWeight (α ℓ : ℝ) (x : V) (g : S) :
    ∃ G : S, ∀ v, G v = spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v)) * g v := by
  let W (v : V) := spatialVelocityWeight α ℓ (WithLp.toLp 2 (x, v))
  have hW : W.HasTemperateGrowth := by
    have he (v : V) : W v = bracket v ^ ℓ * (1 + ‖v‖ ^ 2 + ‖x‖ ^ 2) ^ (-α / 2) := by
      simp only [W, spatialVelocityWeight, spatialWeight_apply]
      rfl
    rw [show W = _ from funext he]
    have hp (r : ℝ) : (fun v : V => bracket v ^ r).HasTemperateGrowth := by
      simp_rw [bracket_rpow_eq]
      fun_prop
    refine (hp ℓ).mul ?_
    let L := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ V V)
    have hL : (fun v : V => (WithLp.toLp 2 (x, v) : HilbertPhase)).HasTemperateGrowth := by
      have h : (fun v : V => L v + WithLp.toLp 2 (x, (0 : V))).HasTemperateGrowth :=
        L.hasTemperateGrowth.add (by fun_prop)
      convert h using 1
      ext v
      exact WithLp.ofLp_injective 2 (by simp [L])
    have h := (show (fun z : HilbertPhase => bracket z ^ (-α)).HasTemperateGrowth by
      simp_rw [bracket_rpow_eq]
      fun_prop).comp hL
    change (fun v => spatialWeight (-α) (WithLp.toLp 2 (x, v))).HasTemperateGrowth at h
    simpa only [spatialWeight_apply] using h
  refine ⟨SchwartzMap.smulLeftCLM ℝ W g, fun v => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hW, smul_eq_mul]

/-- The three terms of Lemma 4.9 before integration. The first has the
test difference, the second has the Gaussian increment, and the last
has only the weight increment in the angular integral. -/
theorem modified_weight_commutator_integrand_split
    (q g h W : V → ℝ) (v u σ : V) :
    let w := postVel v u σ
    let u' := postVelStar v u σ
    let D := W w - W v
    q u' ^ 2 * g v * h w * D =
      (q u' * h w - q u * h v) * q u' * g v * D +
      q u * h v * (q u' - q u) * g v * D + q u ^ 2 * g v * h v * D := by
  intro w u' D
  ring

end KineticTheory.Boltzmann.AMUXY.ARMA

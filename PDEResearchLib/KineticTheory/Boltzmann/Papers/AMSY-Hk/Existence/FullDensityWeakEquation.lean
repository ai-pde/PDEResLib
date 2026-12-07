import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.IterationLimit
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedCollision

/-! # The linear frozen equation written for the full density -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal ENNReal SchwartzMap Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

set_option synthInstance.maxHeartbeats 150000 in
/-- For almost every `x : Position` with respect to `volume`, `(f + maxwellianState 0 m₀
k).perturbation x` agrees with `f.density x` almost everywhere with respect to `volume`. -/
theorem WeightedJet.ae_perturbation_add_maxwellianState {m₀ : ℝ≥0} {k : ℝ}
    (f : WeightedJet 0 m₀ k) :
    ∀ᵐ x : Position ∂volume,
      (f + maxwellianState 0 m₀ k).perturbation x =ᵐ[volume] f.density x := by
  unfold WeightedJet.perturbation WeightedJet.density
  rw [map_add, maxwellianState_component_none]
  exact ae_velocityRepresentative_add_maxwellianPhase _ (f.component none)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- `(a + b).moment n φ` equals `a.moment n φ + b.moment n φ`. -/
private theorem moment_add_states {m₀ : ℝ≥0} {k : ℝ}
    (a b : WeightedJet 0 m₀ k) (n : Λ) (φ : S) :
    (a + b).moment n φ = a.moment n φ + b.moment n φ := by
  change phaseMomentCLM _ n φ ((a + b).component none) =
    phaseMomentCLM _ n φ (a.component none) + phaseMomentCLM _ n φ (b.component none)
  rw [map_add, map_add]

set_option synthInstance.maxHeartbeats 150000 in
/-- `(maxwellianState 0 m₀ k).moment n (transportTest n φ)` vanishes. -/
private theorem maxwellianState_moment_transport {m₀ : ℝ≥0} {k : ℝ}
    (n : Λ) (φ : S) : (maxwellianState 0 m₀ k).moment n (transportTest n φ) = 0 := by
  by_cases hn : n = 0
  · subst n
    have ht : transportTest 0 φ = 0 := by simp [transportTest]
    rw [ht, WeightedJet.moment, map_zero]
  · have h := hasSchwartzTopCoeffs_maxwellianState 0 m₀ k n
    change (maxwellianState 0 m₀ k).moment n (transportTest n φ) = _
    simp only [WeightedJet.moment, h, hn, if_false, map_zero,
      ContinuousLinearMap.zero_apply]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Restoring the Maxwellian state in the collision moment replaces the corresponding perturbation
by its full density. -/
private theorem collisionMoment_perturbation_add_maxwellianState {K : CollisionKernel 3}
    {s γ k : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (g f : WeightedJet 0 m₀ k) (n : Λ) (φ : S) :
    collisionMoment K n φ (g + maxwellianState 0 m₀ k).perturbation
      (f + maxwellianState 0 m₀ k).perturbation = collisionMoment K n φ g.density f.density := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hw
  unfold collisionMoment
  apply integral_congr_ae
  filter_upwards [g.ae_perturbation_add_maxwellianState,
    f.ae_perturbation_add_maxwellianState] with x hg hf
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·) <|
    weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hg hf
      ((Lp.memLp (J ((g + maxwellianState 0 m₀ k).component none x))).ae_eq (hJ _))
      ((Lp.memLp (J ((f + maxwellianState 0 m₀ k).component none x))).ae_eq (hJ _)) φ

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Adding the equilibrium to both frozen inputs absorbs the
Maxwellian source into the continuous weak collision. -/
theorem frozenWeakEquation_full_density_tests {K : CollisionKernel 3}
    {s γ k T : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (hT : 0 < T)
    {g f : ℝ → WeightedJet 0 m₀ k} {f₀ : WeightedJet 0 m₀ k}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hEq : FrozenWeakEquation K T g f f₀) :
    let ν := volume.restrict (Ioo 0 T)
    let M := maxwellianState 0 m₀ k
    let g₁ (t : ℝ) := g t + M
    let f₁ (t : ℝ) := f t + M
    ∀ (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)), HasCompactSupport η → tsupport η ⊆ Iio T →
      let r (t : ℝ) := -((deriv η t : ℝ) : ℂ) * (f₁ t).moment n φ -
        (η t : ℂ) * ((f₁ t).moment n (transportTest n φ) +
          collisionMoment K n φ (g₁ t).perturbation (f₁ t).perturbation)
      Integrable r ν ∧ (∫ t, r t ∂ν) = (η 0 : ℂ) * (f₀ + M).moment n φ := by
  intro ν M g₁ f₁ n φ η hη hηT r
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let R (t : ℝ) := frozenPhaseTestResidual K n φ η (fun t => (g t).component none)
    t ((f t).component none)
  let B (t : ℝ) := (η t : ℂ) * collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)
  let D (t : ℝ) := ((deriv η t : ℝ) : ℂ) * M.moment n φ
  have hg' := WeightedJet.memLp_top_component hg
  have hf' := WeightedJet.memLp_top_component hf
  obtain ⟨L, hL, hLe⟩ := exists_memLp_frozen_complex_residual hK hk hs hγ.le hγ₁ hkin hw n φ η hg'
  have hR : Integrable R ν :=
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.apply ℝ ℂ).memLp_of_bilin 1 hf' hL)).congr
      (ae_of_all _ fun t => hLe t ((f t).component none))
  obtain ⟨C, hC⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  have hηb : MemLp η ⊤ ν := memLp_top_of_bound η.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 η) (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ η))
  have hB : Integrable B ν :=
    ((C.integrable_comp (hg'.integrable (by norm_num))).mul_of_top_right hηb.ofReal).congr
      (ae_of_all _ fun t => by
        change (η t : ℂ) * C ((g t).component none) =
          (η t : ℂ) * collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)
        exact congrArg ((η t : ℂ) * ·) (hC ((g t).component none)).2)
  have hdC : Continuous (deriv (η : ℝ → ℝ)) := by
    convert (SchwartzMap.derivCLM ℝ ℝ η).continuous using 1
    exact funext (SchwartzMap.derivCLM_apply ℝ η)
  have hdi : IntervalIntegrable (deriv (η : ℝ → ℝ)) volume 0 T := hdC.intervalIntegrable 0 T
  have hdi' : Integrable (deriv (η : ℝ → ℝ)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hdi
  have hD : Integrable D ν := hdi'.ofReal.mul_const _
  have hDval : (∫ t, D t ∂ν) = -(η 0 : ℂ) * M.moment n φ := by
    have hη₀ : η T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl T) (hηT ht))
    have hdt := intervalIntegral.integral_deriv_eq_sub (fun x _ => η.differentiable x) hdi
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, hη₀, zero_sub] at hdt
    unfold D
    rw [integral_mul_const, integral_complex_ofReal]
    change _ * M.moment n φ = _
    rw [hdt, Complex.ofReal_neg]
  have hsplit (t : ℝ) : r t = R t - B t - D t := by
    have hm (ψ : S) : phaseMomentCLM _ n ψ ((f t).component none) = (f t).moment n ψ := rfl
    dsimp only [r, f₁, g₁, R, B, D, frozenPhaseTestResidual]
    rw [moment_add_states, moment_add_states, maxwellianState_moment_transport, add_zero,
      collisionMoment_perturbation_add_maxwellianState hK hk hs hγ.le hγ₁ hkin hw,
      (collisionMoment_density_eq_frozen hK hfwd hk hkin hs₀ hs hγ hγ₁ hw (g t) (f t) n φ).2,
      hm, hm]
    change _ = (-((deriv η t : ℝ) : ℂ) * (f t).moment n φ -
      (η t : ℂ) * ((f t).moment n (transportTest n φ) +
        collisionMoment K n φ (g t).density (f t).perturbation)) - B t - D t
    dsimp only [B, D]
    ring
  have h := hEq n φ η hη hηT
  change (∫ t, R t ∂ν) = _ + ∫ t, B t ∂ν at h
  refine ⟨((hR.sub hB).sub hD).congr (ae_of_all _ fun t => (hsplit t).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hsplit)]
  have hx : (∫ t, R t - B t - D t ∂ν) =
      ((∫ t, R t ∂ν) - ∫ t, B t ∂ν) - ∫ t, D t ∂ν :=
    (integral_sub (hR.sub hB) hD).trans (congrArg (· - ∫ t, D t ∂ν) (integral_sub hR hB))
  rw [hx, h, hDval, moment_add_states]
  ring

end KineticTheory.Boltzmann.AMSY

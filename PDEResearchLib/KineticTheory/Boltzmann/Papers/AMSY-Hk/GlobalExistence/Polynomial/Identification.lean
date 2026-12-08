import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.WeakEquation
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.FrozenCollisionTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Polynomial.CutoffForm
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedTestResiduals
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.VelocityForms
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeSchwartzApprox
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeCollisionForm
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeEnergyPivot
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.FiniteModeTimeTrace
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.SeparatedWeakEquation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Iteration.Limit

/-! # Physical collision moments of the Gaussian term inside the polynomial space -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

/-- The Gaussian collision primitive uses the same two Maxwellian
pairings after representing its unknown in the polynomial space. -/
theorem gaussianPhysicalCollisionMoment_eq_polynomial {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    (u : GaussianSpatialSpace) (n : Modes) (φ : S) :
    let z := gaussianSpatialEmbedding m₀ k u
    gaussianPhysicalCollisionMoment K n φ (u.derivative none) =
      collisionMoment K n φ (fun _ => stdMaxwellian 3) z.perturbation +
        collisionMoment K n φ z.perturbation (fun _ => stdMaxwellian 3) := by
  intro z
  let w := derivativeWeight m₀ k none
  let U := u.derivative none
  let f (x : Position) (v : V) := Real.sqrt (stdMaxwellian 3 v) * (U x v).re
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    let m := stdMaxwellianPowerRealSchwartz 3 1 one_pos
    refine (memLp_moment_schwartz m).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hr : ∀ᵐ x : Position ∂volume, z.perturbation x =ᵐ[volume] f x := by
    let I := gaussianEmbedding 3 w
    have he : z.derivative none = I.compLpL 2 volume U :=
      gaussianSpatialEmbedding_derivative m₀ k u none
    have he' : ⇑(z.derivative none) =ᵐ[(volume : Measure Position)] fun x => I (U x) :=
      he.symm ▸ I.coeFn_compLpL U
    filter_upwards [he'] with x hx
    have hs := ae_velocityRepresentative_gaussianEmbedding w (U x)
    filter_upwards [hs] with v hv
    change (velocityRepresentative (z.derivative none x) v).re = f x v
    rw [hx, hv]
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have he : (fun x : Position => weakCollision K (stdMaxwellian 3) (f x) φ +
      weakCollision K (f x) (stdMaxwellian 3) φ) =ᵐ[volume]
      fun x => weakCollision K (stdMaxwellian 3) (z.perturbation x) φ +
        weakCollision K (z.perturbation x) (stdMaxwellian 3) φ := by
    filter_upwards [hr] with x hx
    have hf : MemLp (fun v : V => bracket v ^ (3 : ℕ) * z.perturbation x v) 1 volume :=
      (Lp.memLp (J (z.derivative none x))).ae_eq (hJ (z.derivative none x))
    have hL := weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
      Filter.EventuallyEq.rfl hx hμ hf φ
    have hR := weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
      hx Filter.EventuallyEq.rfl hf hμ φ
    rw [hL, hR]
  unfold gaussianPhysicalCollisionMoment collisionMoment
  change (∫ x : Position, UnitAddTorus.mFourier (-n) x *
      (weakCollision K (stdMaxwellian 3) (f x) φ + weakCollision K (f x) (stdMaxwellian 3) φ)) = _
  rw [integral_congr_ae (he.mono fun x hx => congrArg (UnitAddTorus.mFourier (-n) x * ·) hx)]
  simp only [mul_add]
  obtain ⟨_, hL⟩ := exists_continuous_frozen_collisionMoment hK hk hs hγ hγ₁ hkin hw n φ
  obtain ⟨_, hR⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ hγ₁ hkin hw n φ
  have h₁ := (hL (maxwellianPhase w) (z.derivative none)).1
  have h₂ : Integrable (fun x : Position => weakCollision K (z.perturbation x)
      (stdMaxwellian 3) φ) := (hR (z.derivative none)).1
  have hA : Integrable (fun x : Position => weakCollision K (stdMaxwellian 3)
      (z.perturbation x) φ) := by
    let m := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
    let a : WeightedVelocitySpace 3 w := WeightedBesselPotentialSpace.ofSchwartz m
    have hM : ∀ᵐ x : Position ∂volume, maxwellianPhase w x = a :=
      (memLp_const a : MemLp (fun _ : Position => a) 2 volume).coeFn_toLp
    have hm : (fun v => (velocityRepresentative a v).re) =ᵐ[volume] stdMaxwellian 3 := by
      refine (velocityRepresentative_ofSchwartz (w := w) m).mono fun v hv => ?_
      change (velocityRepresentative a v).re = _
      rw [show velocityRepresentative a v = m v from hv]
      simp [m, SchwartzMap.postcompCLM_apply, stdMaxwellianPowerRealSchwartz_apply]
    refine h₁.congr ?_
    filter_upwards [hM] with x hx
    have hM₁ := (Lp.memLp (J (maxwellianPhase w x))).ae_eq (hJ (maxwellianPhase w x))
    have hz₁ := (Lp.memLp (J (z.derivative none x))).ae_eq (hJ (z.derivative none x))
    have hEq : (fun v => (velocityRepresentative (maxwellianPhase w x) v).re) =ᵐ[volume]
        stdMaxwellian 3 := hx.symm ▸ hm
    exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hEq
      Filter.EventuallyEq.rfl hM₁ hz₁ φ
  let χ := UnitAddTorus.mFourier (-n)
  have hi (q : Position → ℂ) (hq : Integrable q) : Integrable (fun x => χ x * q x) :=
    hq.bdd_mul χ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (χ.norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le)
  exact integral_add (hi _ hA) (hi _ h₂)

/-- `Q (u + μ) u + L u - (Q μ v + L v)` equals `Q (u + μ) (u - v) + L (u - v) + Q u v`. -/
private theorem affine_collision_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] ℂ) (L : E →L[ℝ] ℂ) (μ u v : E) :
    Q (u + μ) u + L u - (Q μ v + L v) =
      Q (u + μ) (u - v) + L (u - v) + Q u v := by
  simp only [map_add, map_sub, add_apply]
  abel

private theorem phase_maxwellian_collision_left {K : CollisionKernel 3} {s γ w : ℝ}
    {B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (n : Modes) (φ : S) (a : PhaseL2 0 w) :
    collisionMoment K n φ
        (fun x v => (velocityRepresentative (maxwellianPhase w x) v).re)
        (fun x v => (velocityRepresentative (a x) v).re) =
      collisionMoment K n φ (fun _ => stdMaxwellian 3)
        (fun x v => (velocityRepresentative (a x) v).re) := by
  let m := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let u : WeightedVelocitySpace 3 w := WeightedBesselPotentialSpace.ofSchwartz m
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  unfold collisionMoment
  apply integral_congr_ae
  filter_upwards [(memLp_const u : MemLp (fun _ : Position => u) 2 volume).coeFn_toLp] with x hx
  change maxwellianPhase w x = u at hx
  rw [hx]
  have hM : (fun v => (velocityRepresentative u v).re) =ᵐ[volume] stdMaxwellian 3 :=
    (velocityRepresentative_ofSchwartz m).mono fun v hv => by
      change (velocityRepresentative u v).re = _
      rw [show velocityRepresentative u v = m v from hv]
      simp [m, SchwartzMap.postcompCLM_apply, stdMaxwellianPowerRealSchwartz_apply]
  exact congrArg (UnitAddTorus.mFourier (-n) x * ·) <|
    weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin hM Filter.EventuallyEq.rfl
      ((Lp.memLp (J u)).ae_eq (hJ u)) ((Lp.memLp (J (a x))).ae_eq (hJ (a x))) φ

/-- Subtract the Gaussian linearized collision from the full collision.
After cancellation at equilibrium this gives the three collision moments of (S1). -/
theorem collisionMoment_polynomial_difference {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ B : ℝ≥0} (hK : NonCutoff.HasAngularTailBound K s B)
    (hfwd : NonCutoff.IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < derivativeWeight m₀ k none) (f z : PhaseSobolev 0 m₀ k)
    (n : Modes) (φ : S) :
    let w := f - z
    let μ := fun _ : Position => stdMaxwellian 3
    collisionMoment K n φ f.density f.density -
        (collisionMoment K n φ μ z.perturbation + collisionMoment K n φ z.perturbation μ) =
      collisionMoment K n φ f.density w.perturbation +
        collisionMoment K n φ w.perturbation μ +
        collisionMoment K n φ f.perturbation z.perturbation := by
  intro w μ
  let d := derivativeWeight m₀ k none
  let m := maxwellianPhase d
  let A := PhaseSobolev.derivative (s := 0) (m₀ := m₀) (k := k) none
  obtain ⟨Q, hp, hQ⟩ := exists_continuous_frozen_and_density_collisionMoment
    hK hk hs hγ.le hγ₁ hkin hw n φ
  obtain ⟨L, hL⟩ := exists_continuous_Maxwellian_sourceMoment hK hk hs hγ.le hγ₁ hkin hw n φ
  have hM : Q m (A z) = collisionMoment K n φ μ z.perturbation :=
    (hp m (A z)).trans (phase_maxwellian_collision_left hK hk hs hγ.le hγ₁ hkin hw n φ (A z))
  have hfull := (collisionMoment_self_eq_frozen hK hfwd hk hkin hs₀ hs hγ hγ₁ hw f n φ).2
  have hDensity (v : PhaseSobolev 0 m₀ k) :
      Q (A f + m) (A v) = collisionMoment K n φ f.density v.perturbation :=
    (hQ (A f) (A v)).2
  have hRight (v : PhaseSobolev 0 m₀ k) :
      L (A v) = collisionMoment K n φ v.perturbation μ := (hL (A v)).2
  have hMixed : Q (A f) (A z) = collisionMoment K n φ f.perturbation z.perturbation :=
    hp (A f) (A z)
  have hF : collisionMoment K n φ f.density f.density = Q (A f + m) (A f) + L (A f) :=
    hfull.trans (congrArg₂ (· + ·) (hDensity f).symm (hRight f).symm)
  have hG : collisionMoment K n φ μ z.perturbation + collisionMoment K n φ z.perturbation μ =
      Q m (A z) + L (A z) := congrArg₂ (· + ·) hM.symm (hRight z).symm
  have hOut := congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hDensity w) (hRight w)) hMixed
  have he : A w = A f - A z := A.map_sub f z
  rw [he] at hOut
  exact (congrArg₂ (· - ·) hF hG).trans
    ((affine_collision_difference Q L m (A f) (A z)).trans hOut)

end KineticTheory.Boltzmann.AMSY

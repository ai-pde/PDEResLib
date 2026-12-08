import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.FrozenWeakEquation
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.VelocityProfileNorms

/-! # Weak tests are independent of the chosen admissible velocity weight -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The high and low Sobolev lifts have the same reality property. -/
theorem PhaseSobolev.isReal_iff_of_sameFunction {m₀ : ℝ≥0} {s t k l : ℝ}
    {f : PhaseSobolev s m₀ k} {g : PhaseSobolev t m₀ l} (h : f.SameFunction g) :
    f.IsReal ↔ g.IsReal := by
  constructor
  · intro hf a
    filter_upwards [h.ae_derivative_toDistribution_eq a, hf a] with x hx hf'
    exact hx ▸ hf'
  · intro hg a
    filter_upwards [h.ae_derivative_toDistribution_eq a, hg a] with x hx hg'
    exact hx.symm ▸ hg'

theorem PhaseSobolev.ae_perturbation_eq_of_sameFunction {m₀ : ℝ≥0} {k l : ℝ}
    {f : PhaseSobolev 0 m₀ k} {g : PhaseSobolev 0 m₀ l} (h : f.SameFunction g) :
    ∀ᵐ x : Position ∂volume, f.perturbation x =ᵐ[volume] g.perturbation x := by
  filter_upwards [h.ae_derivative_toDistribution_eq none] with x hx
  exact (velocityRepresentative_congr (f.derivative none x) (g.derivative none x) hx).mono
    fun _ hs => congrArg Complex.re hs

theorem PhaseSobolev.hasNonnegativeDensity_iff_of_sameFunction {m₀ : ℝ≥0} {k l : ℝ}
    {f : PhaseSobolev 0 m₀ k} {g : PhaseSobolev 0 m₀ l} (h : f.SameFunction g) :
    f.HasNonnegativeDensity ↔ g.HasNonnegativeDensity := by
  constructor
  · intro hf
    filter_upwards [PhaseSobolev.ae_perturbation_eq_of_sameFunction h, hf] with x hx hxf
    filter_upwards [hx, hxf] with v hv hvf
    simpa only [PhaseSobolev.density, hv] using hvf
  · intro hg
    filter_upwards [PhaseSobolev.ae_perturbation_eq_of_sameFunction h, hg] with x hx hxg
    filter_upwards [hx, hxg] with v hv hvg
    simpa only [PhaseSobolev.density, ← hv] using hvg

private theorem moment_eq_of_sameFunction {m₀ : ℝ≥0} {k l : ℝ}
    {f : PhaseSobolev 0 m₀ k} {g : PhaseSobolev 0 m₀ l} (h : f.SameFunction g) (n : Λ) (φ : S) :
    f.moment n φ = g.moment n φ :=
  congrArg (fun T : 𝓢'(V, ℂ) => T φ) (h n)

private theorem collisionMoments_eq_of_sameFunction {K : CollisionKernel 3}
    {s γ k l : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    {g f : PhaseSobolev 0 m₀ k} {G F : PhaseSobolev 0 m₀ l}
    (hG : g.SameFunction G) (hF : f.SameFunction F) (n : Λ) (φ : S) :
    collisionMoment K n φ g.density f.perturbation =
        collisionMoment K n φ G.density F.perturbation ∧
      collisionMoment K n φ g.perturbation (fun _ => stdMaxwellian 3) =
        collisionMoment K n φ G.perturbation (fun _ => stdMaxwellian 3) := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment _ hw
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  have hμ : MemLp (fun v : V => bracket v ^ (3 : ℕ) * stdMaxwellian 3 v) 1 volume := by
    refine (memLp_moment_schwartz μ).ae_eq (ae_of_all _ fun v => ?_)
    rw [stdMaxwellianPowerRealSchwartz_apply, Real.rpow_one]
  have hp (a : PhaseSobolev 0 m₀ k) (x : Position) :
      MemLp (fun v : V => bracket v ^ (3 : ℕ) * a.perturbation x v) 1 volume :=
    (Lp.memLp (J (a.derivative none x))).ae_eq (hJ (a.derivative none x))
  have hd (x : Position) :
      MemLp (fun v : V => bracket v ^ (3 : ℕ) * g.density x v) 1 volume := by
    convert hμ.add (hp g x) using 1
    funext v
    exact mul_add _ _ _
  constructor <;> apply integral_congr_ae
  · filter_upwards [PhaseSobolev.ae_perturbation_eq_of_sameFunction hG,
      PhaseSobolev.ae_perturbation_eq_of_sameFunction hF]
      with x hx hy
    exact congrArg (UnitAddTorus.mFourier (-n) x * ·)
      (weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
        (hx.mono fun _ h => congrArg (stdMaxwellian 3 _ + ·) h) hy (hd x) (hp f x) φ)
  · filter_upwards [PhaseSobolev.ae_perturbation_eq_of_sameFunction hG] with x hx
    exact congrArg (UnitAddTorus.mFourier (-n) x * ·)
      (weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
        hx Filter.EventuallyEq.rfl (hp g x) hμ φ)

/-- Choosing representatives at different weights leaves the entire
frozen weak equation unchanged. -/
theorem frozenWeakEquation_iff_of_sameFunction {K : CollisionKernel 3}
    {s γ k l T : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < derivativeWeight m₀ k none)
    {g f : ℝ → PhaseSobolev 0 m₀ k} {G F : ℝ → PhaseSobolev 0 m₀ l}
    {f₀ : PhaseSobolev 0 m₀ k} {F₀ : PhaseSobolev 0 m₀ l}
    (hG : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameFunction (G t))
    (hF : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (f t).SameFunction (F t))
    (h₀ : f₀.SameFunction F₀) :
    FrozenWeakEquation K T g f f₀ ↔ FrozenWeakEquation K T G F F₀ := by
  have h (n : Λ) (φ : S) (η : 𝓢(ℝ, ℝ)) :
      ((∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (g r).derivative none)
        t ((f t).derivative none)) =
        (η 0 : ℂ) * f₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
            collisionMoment K n φ (g t).perturbation (fun _ => stdMaxwellian 3)) ↔
      ((∫ t in Ioo 0 T, frozenPhaseTestResidual K n φ η (fun r => (G r).derivative none)
        t ((F t).derivative none)) =
        (η 0 : ℂ) * F₀.moment n φ + ∫ t in Ioo 0 T, (η t : ℂ) *
            collisionMoment K n φ (G t).perturbation (fun _ => stdMaxwellian 3)) := by
    have hs₁ : (fun t => (η t : ℂ) * collisionMoment K n φ (g t).perturbation
        (fun _ => stdMaxwellian 3)) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t => (η t : ℂ) * collisionMoment K n φ (G t).perturbation
            (fun _ => stdMaxwellian 3) := by
      filter_upwards [hG, hF] with t hx hy
      exact congrArg ((η t : ℂ) * ·)
        (collisionMoments_eq_of_sameFunction hK hk hs hγ hγ₁ hkin hw hx hy n φ).2
    have hr : (fun t => frozenPhaseTestResidual K n φ η (fun r => (g r).derivative none)
        t ((f t).derivative none)) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t => frozenPhaseTestResidual K n φ η (fun r => (G r).derivative none)
            t ((F t).derivative none) := by
      filter_upwards [hG, hF] with t hx hy
      have hc := (collisionMoments_eq_of_sameFunction hK hk hs hγ hγ₁ hkin hw hx hy n φ).1
      change -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (f t).moment n φ -
          (η t : ℂ) * ((f t).moment n (transportTest n φ) +
            collisionMoment K n φ (g t).density (f t).perturbation) =
        -((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * (F t).moment n φ -
          (η t : ℂ) * ((F t).moment n (transportTest n φ) +
            collisionMoment K n φ (G t).density (F t).perturbation)
      rw [moment_eq_of_sameFunction hy, moment_eq_of_sameFunction hy, hc]
    rw [integral_congr_ae hr, integral_congr_ae hs₁, moment_eq_of_sameFunction h₀]
  exact ⟨fun he n φ η hc ht => (h n φ η).mp (he n φ η hc ht),
    fun he n φ η hc ht => (h n φ η).mpr (he n φ η hc ht)⟩

end KineticTheory.Boltzmann.AMSY

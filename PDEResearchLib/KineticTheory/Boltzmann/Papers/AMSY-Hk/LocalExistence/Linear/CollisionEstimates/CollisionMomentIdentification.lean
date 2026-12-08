import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.WeightedFourierTests
import
  PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.CollisionEstimates.SmoothTestCollisionForm

/-! # Identification of the collision term in the smooth weighted adjoint -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Local notation for `(fun (x : Position) (v : V) => Complex.re (velocityRepresentative (f x)
v))`. -/
local notation "u[" f "]" =>
  (fun (x : Position) (v : V) => Complex.re (velocityRepresentative (f x) v))

/-- Changing the velocity weights used to realize the two inputs leaves
the collision moment unchanged when the underlying distributions agree. -/
theorem integral_weakCollision_eq_of_phase_distributions {K : CollisionKernel 3}
    {s γ w a b : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (p q : PhaseL2 0 w)
    (F : Position → H 0 a 2) (f : Position → H 0 b 2) (ψ : Position → S)
    (hF : ∀ᵐ x ∂volume, (p x).toDistribution = (F x).toDistribution)
    (hf : ∀ᵐ x ∂volume, (q x).toDistribution = (f x).toDistribution) :
    (∫ x : Position, weakCollision K (u[p] x) (u[q] x) (ψ x)) =
      ∫ x : Position, weakCollision K (u[F] x) (u[f] x) (ψ x) := by
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment w hw
  have hvel (v : H 0 w 2) : MemLp
      (fun z => bracket z ^ (3 : ℕ) * (velocityRepresentative v z).re) 1 volume :=
    (Lp.memLp (J v)).ae_eq (hJ v)
  apply integral_congr_ae
  filter_upwards [hF, hf] with x hFx hfx
  exact weakCollision_congr_weighted_moments hK hk hs hγ hγ₁ hkin
    ((velocityRepresentative_congr (p x) (F x) hFx).mono fun _ hv => congrArg Complex.re hv)
    ((velocityRepresentative_congr (q x) (f x) hfx).mono fun _ hv => congrArg Complex.re hv)
    (hvel (p x)) (hvel (q x)) (ψ x)

/-- The adjoint velocity test adds the zeroth and second derivative
moments of the collision in the energy of (6.3). -/
theorem sum_collisionMoment_weightedAdjointModeTest {K : CollisionKernel 3}
    {s γ w : ℝ} {m₀ C : ℝ≥0} {k : ℝ}
    (hK : HasAngularTailBound K s C) (hk : Measurable K.kin)
    (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < w) (p q : PhaseL2 0 w) (D : Finset Λ) (P : Λ → S) :
    let L (a : SpatialDerivative) :=
      ∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) u[p] u[q]
    (∑ n ∈ D, collisionMoment K n (weightedAdjointModeTest m₀ k n (P n)) u[p] u[q]) =
      L none + ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, L (some (.inr ij)) := by
  intro L
  let Q (n : Λ) := collisionMomentPhaseTestₗ hK hk hs hγ hγ₁ hkin hw n p q
  have hQ (n : Λ) (φ : S) : Q n φ = collisionMoment K n φ u[p] u[q] :=
    collisionMomentPhaseTestₗ_apply hK hk hs hγ hγ₁ hkin hw n p q φ
  simp only [L, ← hQ, weightedAdjointModeTest, map_add, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := D)]

/-- The finite collision moments of each adjoint component are the
continuous collision form with the squared spatial derivative in the test.
The second collision input can be any real Schwartz velocity field. -/
theorem sum_adjointComponent_collisionMoment_eq_of_schwartz_second {K : CollisionKernel 3}
    {s γ σ τ w d e r k e' : ℝ} {m₀ C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hr : 9 / 2 < r) (hd : 9 / 2 < d) (hw : 0 ≤ w)
    (hkin : ∀ u ≥ 0, K.kin u = u ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ e' 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : S, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (p q : PhaseL2 0 r) (F : PhaseL2 σ d) (a : SpatialDerivative)
    (ha : w = derivativeWeight m₀ k a) (D : Finset Λ) (P : Λ → S)
    (f : Position → S)
    (hF : ∀ᵐ x ∂volume, (F x).toDistribution.IsReal)
    (hp : ∀ᵐ x ∂volume, (p x).toDistribution = (F x).toDistribution)
    (hq : ∀ᵐ x ∂volume, (q x).toDistribution = (f x : 𝓢'(V, ℂ)))
    (hf : ∀ᵐ x ∂volume, ∀ v, (f x v).im = 0) :
    (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) u[p] u[q]) =
      ∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
        (WeightedBesselPotentialSpace.ofSchwartz
          (finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) x)) := by
  subst w
  let h := finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n)
  let G (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hσ (F x)
  let f₀ (x : Position) : H 0 e 2 := WeightedBesselPotentialSpace.ofSchwartz (f x)
  have hg : ∀ᵐ x ∂volume, (p x).toDistribution = (G x).toDistribution := by
    filter_upwards [hp] with x hx
    rwa [WeightedBesselPotentialSpace.toDistribution_inclusion]
  have hq₀ : ∀ᵐ x ∂volume, (q x).toDistribution = (f₀ x).toDistribution := by
    filter_upwards [hq] with x hx
    exact hx.trans (WeightedBesselPotentialSpace.toDistribution_ofSchwartz (f x)).symm
  rw [sum_collisionMoment_eq_integral_weakCollision hK hk hs hγ.le hγ₁ hkin hr]
  have he (x : Position) := sum_modulated_adjointComponentTest m₀ k a D P x
  simp_rw [he]
  rw [integral_weakCollision_eq_of_phase_distributions hK hk hs hγ.le hγ₁ hkin hr p q G f₀ _ hg hq₀]
  rw [integral_adjoint_collision_form_eq_weak_conj hK hfwd hk hs₀ hs hγ hγ₁ hσ hd hw hkin
    Q hQ F f h hF hf]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment d hd
  have hG : MemLp (fun v => bracket v ^ (3 : ℕ) * u[G] x v) 1 volume :=
    (Lp.memLp (J (G x))).ae_eq (hJ (G x))
  have hfx : u[f₀] x =ᵐ[volume] ((f x).postcompCLM Complex.reCLM : V → ℝ) :=
    (velocityRepresentative_ofSchwartz (w := e) (f x)).mono fun v hv => congrArg Complex.re hv
  exact (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    Filter.EventuallyEq.rfl hfx.symm hG (memLp_moment_schwartz ((f x).postcompCLM Complex.reCLM))
    (SchwartzMap.smulLeftCLM ℂ (bracketWeight (2 * derivativeWeight m₀ k a))
      (SchwartzMap.conjCLM (h x)))).symm

/-- The finite collision moments of each adjoint component are the
continuous collision form with the squared spatial derivative in the test. -/
theorem sum_adjointComponent_collisionMoment_eq {K : CollisionKernel 3}
    {s γ σ τ w d e r k e' : ℝ} {m₀ C : ℝ≥0}
    (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hσ : 0 ≤ σ) (hr : 9 / 2 < r) (hd : 9 / 2 < d) (hw : 0 ≤ w)
    (hkin : ∀ u ≥ 0, K.kin u = u ^ γ)
    (Q : H σ d 2 →L[ℝ] H τ e 2 →L[ℝ] H τ e' 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : S, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (p q : PhaseL2 0 r) (F : PhaseL2 σ d) (a : SpatialDerivative)
    (ha : w = derivativeWeight m₀ k a) (D : Finset Λ) (P : Λ → S)
    (hF : ∀ᵐ x ∂volume, (F x).toDistribution.IsReal)
    (hp : ∀ᵐ x ∂volume, (p x).toDistribution = (F x).toDistribution)
    (hq : ∀ᵐ x ∂volume, (q x).toDistribution = (finiteSchwartzField D P x : 𝓢'(V, ℂ)))
    (hf : ∀ᵐ x ∂volume, ∀ v, (finiteSchwartzField D P x v).im = 0) :
    (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n)) u[p] u[q]) =
      ∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
        (WeightedBesselPotentialSpace.ofSchwartz
          (finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) x)) := by
  exact sum_adjointComponent_collisionMoment_eq_of_schwartz_second
    hK hfwd hk hs₀ hs hγ hγ₁ hσ hr hd hw hkin Q hQ p q F a ha D P
    (finiteSchwartzField D P) hF hp hq hf

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionBound

/-! # The zeroth spatial derivative in the smooth adjoint estimate -/

open MeasureTheory PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)

/-- The continuous velocity inclusion for the top adjoint component at weight $k+γ/2$. -/
private def adjointTopVelocityInclusion (s γ k : ℝ) (m₀ : ℝ≥0) :
    H s (derivativeWeight m₀ (k + γ / 2) none) 2 →L[ℂ] H s (k + γ / 2) 2 :=
  spatialCollisionWeakInclusion le_rfl (by simp [derivativeWeight, SpatialDerivative.order])

/-- The top Sobolev velocity component of the frozen perturbation. -/
def adjointTopPhase {s γ k : ℝ} {m₀ : ℝ≥0} (G : WeightedJet s m₀ (k + γ / 2)) :
    PhaseL2 s (k + γ / 2) :=
  (adjointTopVelocityInclusion s γ k m₀).compLpL 2 volume (G.component none)

/-- For almost every `x : Position` with respect to `volume`, `((adjointTopPhase G)
x).toDistribution` equals `(G.component none x).toDistribution`. -/
theorem adjointTopPhase_toDistribution {s γ k : ℝ} {m₀ : ℝ≥0}
    (G : WeightedJet s m₀ (k + γ / 2)) :
    ∀ᵐ x : Position ∂volume, ((adjointTopPhase G) x).toDistribution =
      (G.component none x).toDistribution := by
  let J := adjointTopVelocityInclusion s γ k m₀
  filter_upwards [J.coeFn_compLpL (G.component none)] with x hx
  change ((J.compLpL 2 volume (G.component none)) x).toDistribution = _
  rw [hx]
  exact toDistribution_spatialCollisionWeakInclusion _ _ _

/-- Restoring the background gives real velocity distributions with the same distributional
representatives almost everywhere in position. -/
private theorem adjointTop_density_distributions {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : WeightedJet 0 m₀ k} {G : WeightedJet s m₀ (k + γ / 2)}
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) :
    let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
    let F := adjointTopPhase G + maxwellianPhaseAt s (k + γ / 2)
    (∀ᵐ x : Position ∂volume, (p x).toDistribution = (F x).toDistribution) ∧
      (∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal) := by
  intro p F
  have hp := ae_toDistribution_add_maxwellianPhaseAt (g.component none)
  have hF := ae_toDistribution_add_maxwellianPhaseAt (adjointTopPhase G)
  refine ⟨?_, ?_⟩
  · filter_upwards [hp, hF, adjointTopPhase_toDistribution G,
      hg.ae_component_toDistribution_eq none] with x hpx hFx hdx hgx
    change (p x).toDistribution = _ at hpx
    change (F x).toDistribution = _ at hFx
    rw [hpx, hFx, hdx, hgx]
  · filter_upwards [hF, adjointTopPhase_toDistribution G, hG none] with x hFx hdx hx
    change (F x).toDistribution = _ at hFx
    rw [hFx, hdx]
    apply hx.add
    refine (TemperedDistribution.isReal_toTemperedDistribution_iff
      ((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM
        Complex.ofRealCLM).hasTemperateGrowth).mpr ?_
    intro v
    simp [SchwartzMap.postcompCLM_apply]

/-- The zeroth collision moment sum has the undifferentiated diagonal
form, with the full frozen density, in the smooth adjoint equation. -/
theorem sum_top_adjoint_collisionMoment_eq {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h) →
      ∀ (g h : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → h.SameTopCoeffs U → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
        let F := adjointTopPhase G + maxwellianPhaseAt s d
        (∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k none n (P n))
          (fun x v => (velocityRepresentative (p x) v).re) h.perturbation) =
          ∫ x : Position, Q (F x)
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x)) := by
  intro d e Q hQ g h G U hg hh hG hU D P hP hD p F
  obtain ⟨hp, hF⟩ := adjointTop_density_distributions hg hG
  have hnone (x : Position) :
      finiteSchwartzField D (fun n => SpatialDerivative.symbol none n • P n) x =
        finiteSchwartzField D P x := by simp only [SpatialDerivative.symbol, one_smul]
  have hf := (U.ae_real_finiteSchwartzField hU none D hP hD).mono (fun x hx => by
    simpa only [hnone x] using hx)
  have hq : ∀ᵐ x : Position ∂volume,
      (h.component none x).toDistribution = (finiteSchwartzField D P x : 𝓢'(V, ℂ)) := by
    filter_upwards [hh.ae_component_toDistribution_eq none,
      U.ae_component_finiteSchwartzField none D hP hD] with x hx hy
    rw [hx, hy, hnone, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hw
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  have he : k = derivativeWeight m₀ k none := by simp [derivativeWeight, SpatialDerivative.order]
  have hk₀ : 0 ≤ k := by linarith
  have hb := sum_adjointComponent_collisionMoment_eq hK hfwd hk hs₀ hs hγ hγ₁ hs₀.le hr hd
    hk₀ hkin Q hQ p (h.component none) F none he D P hF hp hq hf
  simp only [SpatialDerivative.symbol, norm_one, one_pow, Complex.ofReal_one, one_smul] at hb
  exact hb

/-- The top diagonal form and the physical weak pairing agree at
almost every spatial position. -/
theorem ae_top_adjoint_diagonal_eq_weak {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C)
    (hfwd : IsForwardSupported K) (hk : Measurable K.kin)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < k) :
    let d := k + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K k f g h) →
      ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let F := adjointTopPhase G + maxwellianPhaseAt s d
        let f (x : Position) := finiteSchwartzField D P x
        let z (x : Position) := (f x).postcompCLM Complex.reCLM
        let φ (x : Position) := (weightedSchwartzCLM k (weightedSchwartzCLM k (z x)))
          |>.postcompCLM Complex.ofRealCLM
        (fun x : Position => Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
          (WeightedBesselPotentialSpace.ofSchwartz (f x))) =ᵐ[volume]
          (fun x : Position => weakCollision K (g.density x) (z x) (φ x)) := by
  intro d e Q hQ g G U hg hG hU D P hP hD F f z φ
  obtain ⟨hFdist, hF⟩ := adjointTop_density_distributions hg hG
  let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  let F₀ (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (F x)
  have hf := U.ae_real_finiteSchwartzField hU none D hP hD
  simp only [SpatialDerivative.symbol, one_smul] at hf
  have hd : 9 / 2 < d := by dsimp [d]; linarith
  have hp := ae_velocityRepresentative_add_maxwellianPhase
    (derivativeWeight m₀ k none) (g.component none)
  filter_upwards [hp, hFdist, hF, hf] with x hx hdist hre hfx
  have hDist : (p x).toDistribution = (F₀ x).toDistribution :=
    hdist.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs₀.le (F x)).symm
  have hR : (fun v => (velocityRepresentative (F₀ x) v).re) =ᵐ[volume] g.density x := by
    filter_upwards [velocityRepresentative_congr (p x) (F₀ x) hDist, hx] with v hv hgv
    exact (congrArg Complex.re hv).symm.trans hgv
  obtain ⟨J, hJ⟩ := exists_weighted_velocity_moment d hd
  have hfz : (z x).postcompCLM Complex.ofRealCLM = f x := by
    ext v
    apply Complex.ext
    · simp [z, SchwartzMap.postcompCLM_apply]
    · simpa [z, SchwartzMap.postcompCLM_apply] using (hfx v).symm
  have hfQ (b : 𝓢(V, ℝ)) :
      Q ((WeightedBesselPotentialSpace.ofRealSchwartzₗ s d b :
          WeightedBesselPotentialSpace.realSubmodule V s d) : H s d 2)
        (WeightedBesselPotentialSpace.ofSchwartz (f x))
        (WeightedBesselPotentialSpace.ofSchwartz (f x)) =
        weakCollision K b (z x) (φ x) := by
    rw [← hfz]
    change Q (WeightedBesselPotentialSpace.ofSchwartz (b.postcompCLM Complex.ofRealCLM))
      (WeightedBesselPotentialSpace.ofSchwartz ((z x).postcompCLM Complex.ofRealCLM))
      (WeightedBesselPotentialSpace.ofSchwartz ((z x).postcompCLM Complex.ofRealCLM)) = _
    rw [hQ, weightedCollisionFourierTest_ofReal hK hfwd hs₀ hs hγ
      (le_of_lt (by linarith : 0 < k)) hkin]
  let T := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz (f x))).flip
    (WeightedBesselPotentialSpace.ofSchwartz (f x))
  have he := continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hs₀.le hd (z x) (φ x) T hfQ ⟨F x, hre⟩
  exact he.trans (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    hR Filter.EventuallyEq.rfl ((Lp.memLp (J (F₀ x))).ae_eq (hJ (F₀ x)))
    (memLp_moment_schwartz (z x)) (φ x))

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.LocalStatement
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointRoughCommutator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.FrozenCollisionTest

/-! # The spatial commutator for the full frozen density in (7.4) -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace V ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace V ℂ
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)
/-- Ordered pairs of coordinate indices for the distinct second derivatives. -/
local notation "Second" => Subtype (fun ij : Fin 3 × Fin 3 => Prod.fst ij ≤ Prod.snd ij)

/-- Adding the Maxwellian background leaves the difference of the two adjoint collision pairings
unchanged. -/
private theorem adjoint_collision_commutator_maxwellian {K : CollisionKernel 3}
    {s γ σ d e w : ℝ} {C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hw : 0 ≤ w)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (Q : H σ d 2 →L[ℝ] H σ e 2 →L[ℝ] H σ d 2 →L[ℝ] ℂ)
    (hQ : ∀ F f h : S, Q (WeightedBesselPotentialSpace.ofSchwartz F)
      (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h)
    (F : PhaseL2 σ d) (a : SpatialDerivative) (D : Finset Λ) (P : Λ → S) :
    let L (G : PhaseL2 σ d) (f h : Λ → S) :=
      ∫ x : Position, Q (G x) (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
    let p (n : Λ) := a.symbol n • P n
    let q (n : Λ) := ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n
    let G := F + maxwellianPhaseAt σ d
    L G P q - L G p p = L F P q - L F p p := by
  intro L p q G
  let μ := (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM
  let M : H σ d 2 := WeightedBesselPotentialSpace.ofSchwartz μ
  have hM : (⇑(maxwellianPhaseAt σ d)) =ᵐ[volume] fun _ : Position => M :=
    (memLp_const (μ := (volume : Measure Position)) (p := 2) M).coeFn_toLp
  have hEq (f h : Λ → S) : L G f h =
      ∫ x : Position, Q (F x + M)
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
        (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x)) := by
    apply integral_congr_ae
    filter_upwards [hM, Lp.coeFn_add F (maxwellianPhaseAt σ d)] with x hx hsum
    change Q ((F + maxwellianPhaseAt σ d) x) _ _ = _
    rw [hsum, Pi.add_apply, hx]
  rw [hEq, hEq]
  exact integral_adjoint_collision_commutator_add_const hK hfwd hs₀ hs hγ hw hkin Q hQ F μ a D P

/-- The off-diagonal estimate of (6.9) holds for the full frozen density
in the smooth adjoint pairing. -/
theorem exists_sum_adjoint_density_commutator_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
        (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let F := adjointFrozenPhase G + maxwellianPhaseAt s d
        let L (f h : Λ → S) :=
          ∫ x : Position, Q (F x)
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
        let B (a : SpatialDerivative) :=
          L P (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) -
            L (fun n => a.symbol n • P n) (fun n => a.symbol n • P n)
        ∀ ε > 0, ‖∑ ij : Second, B (some (.inr ij))‖ ≤
          (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
  intro w d e
  obtain ⟨Q, hQ, A, hA, hb⟩ :=
    exists_sum_integral_adjoint_rough_commutator_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q, hQ, A, hA, fun g h G U hg hh D P hP hD => ?_⟩
  intro F L B ε hε
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  let L₀ (f h : Λ → S) :=
    ∫ x : Position, Q ((adjointFrozenPhase G) x)
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D f x))
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D h x))
  have he (a : SpatialDerivative) :
      B a = L₀ P (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) -
        L₀ (fun n => a.symbol n • P n) (fun n => a.symbol n • P n) :=
    adjoint_collision_commutator_maxwellian hK hfwd hs₀ hs hγ hw₀
      hkin Q hQ (adjointFrozenPhase G) a D P
  simp only [he]
  exact hb g h G U hg hh D P hP hD ε hε

/-- The standard Maxwellian, viewed as a complex velocity distribution, is real. -/
private theorem maxwellian_velocityDistribution_real :
    (((stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM
      Complex.ofRealCLM : S) : 𝓢'(V, ℂ)).IsReal := by
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  refine (TemperedDistribution.isReal_toTemperedDistribution_iff
    (μ.postcompCLM Complex.ofRealCLM).hasTemperateGrowth).mpr ?_
  intro v
  simp [SchwartzMap.postcompCLM_apply]

/-- Restoring the background gives real velocity distributions with the same distributional
representatives almost everywhere in position. -/
private theorem adjoint_density_distributions {s γ k : ℝ} {m₀ : ℝ≥0}
    {g : WeightedJet 0 m₀ k} {G : WeightedJet s m₀ (k + γ / 2)}
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) :
    let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
    let F := adjointFrozenPhase G + maxwellianPhaseAt s (k - 2 * (m₀ : ℝ) + γ / 2)
    (∀ᵐ x : Position ∂volume, (p x).toDistribution = (F x).toDistribution) ∧
      (∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal) := by
  intro p F
  have hp := ae_toDistribution_add_maxwellianPhaseAt (g.component none)
  have hF := ae_toDistribution_add_maxwellianPhaseAt (adjointFrozenPhase G)
  refine ⟨?_, ?_⟩
  · filter_upwards [hp, hF, adjointFrozenPhase_toDistribution G,
      hg.ae_component_toDistribution_eq none] with x hpx hFx hdx hgx
    change (p x).toDistribution = _ at hpx
    change (F x).toDistribution = _ at hFx
    rw [hpx, hFx, hdx, hgx]
  · filter_upwards [hF, adjointFrozenPhase_isReal G hG] with x hFx hx
    change (F x).toDistribution = _ at hFx
    rw [hFx]
    exact hx.add maxwellian_velocityDistribution_real

/-- The order-zero realization of a frozen density at the common
weight has the physical representative of the weak solution. -/
theorem ae_adjointFrozen_density_representation {s γ k : ℝ} {m₀ : ℝ≥0}
    (hs : 0 ≤ s) (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) :
    let F := adjointFrozenPhase G + maxwellianPhaseAt s (k - 2 * (m₀ : ℝ) + γ / 2)
    let F₀ (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs (F x)
    ∀ᵐ x : Position ∂volume,
      (fun v => (velocityRepresentative (F₀ x) v).re) =ᵐ[volume] g.density x := by
  intro F F₀
  let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  obtain ⟨hD, _⟩ := adjoint_density_distributions hg hG
  filter_upwards [hD, ae_velocityRepresentative_add_maxwellianPhase
    (derivativeWeight m₀ k none) (g.component none)] with x hx hr
  have he : (p x).toDistribution = (F₀ x).toDistribution :=
    hx.trans (WeightedBesselPotentialSpace.toDistribution_inclusion hs (F x)).symm
  filter_upwards [velocityRepresentative_congr (p x) (F₀ x) he, hr] with v hv hvr
  exact (congrArg Complex.re hv).symm.trans hvr

/-- Positivity and the velocity moments of the energy jet certify the
diagonal coercivity class for a compatible Sobolev realization. -/
theorem ae_frozen_phase_mem_coercivity_class {s γ w k d δ : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hs : s < 1) (hwd : w ≤ d) (hp : 3 / 2 + (3 + γ + 2 * s) < d)
    (g : WeightedJet 0 m₀ k) (F : PhaseL2 s d)
    (hg : ∀ᵐ x : Position ∂volume, (g.component none x).toDistribution = (F x).toDistribution)
    (hF : ∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal)
    (hpos : g.HasNonnegativeDensity) (M₀ M₁ : Position → ℝ) :
    let N (r : ℝ) (p : ℝ≥0∞) (f : V → ℝ) :=
      (eLpNorm (fun v => bracket v ^ r * f v) p volume).toReal
    (∀ᵐ x : Position ∂volume, N (3 + γ + 2 * s) 1 (g.perturbation x) < δ ∧
      N w 2 (g.perturbation x) < M₀ x ∧ N d 2 (g.perturbation x) < M₁ x) →
    ∀ᵐ x : Position ∂volume, ∃ z : WeightedBesselPotentialSpace.realSubmodule V s d,
      (z : H s d 2) = F x ∧
      z ∈ closure (WeightedBesselPotentialSpace.ofRealSchwartzₗ s d '' {f : 𝓢(V, ℝ) |
        (∀ v, 0 ≤ stdMaxwellian 3 v + f v) ∧
        N (3 + γ + 2 * s) 1 f ≤ δ ∧ N w 2 f ≤ M₀ x ∧ N d 2 f ≤ M₁ x}) := by
  intro N hnorm
  let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  let A := F + maxwellianPhaseAt s d
  let J := WeightedBesselPotentialSpace.ofRealSchwartzₗ (E := V)
  let μ := stdMaxwellianPowerRealSchwartz 3 1 one_pos
  let M := J s d μ
  have hMx : ∀ᵐ x : Position ∂volume, maxwellianPhaseAt s d x = (M : H s d 2) :=
    (memLp_const (M : H s d 2)).coeFn_toLp
  have hD : ∀ᵐ x : Position ∂volume, (p x).toDistribution = (A x).toDistribution := by
    filter_upwards [hg, ae_toDistribution_add_maxwellianPhaseAt (g.component none),
      ae_toDistribution_add_maxwellianPhaseAt F] with x hx hpx hAx
    change (p x).toDistribution = _ at hpx
    change (A x).toDistribution = _ at hAx
    rw [hpx, hAx, hx]
  filter_upwards [hnorm, hpos, hF, hD, hMx,
    Lp.coeFn_add F (maxwellianPhaseAt s d),
    ae_velocityRepresentative_add_maxwellianPhase (derivativeWeight m₀ k none)
      (g.component none)] with x hNx hposx hr hDx hMx hAx hp₀
  let z : WeightedBesselPotentialSpace.realSubmodule V s d := ⟨F x, hr⟩
  let u := WeightedBesselPotentialSpace.inclusion ℂ hs₀ (↑(M + z) : H s d 2)
  have hEq : (A x).toDistribution = u.toDistribution := by
    rw [WeightedBesselPotentialSpace.toDistribution_inclusion]
    change ((F + maxwellianPhaseAt s d) x).toDistribution = _
    rw [hAx, Pi.add_apply, hMx]
    exact congrArg WeightedBesselPotentialSpace.toDistribution (add_comm (F x) (M : H s d 2))
  have hRep : (fun v => (velocityRepresentative u v).re) =ᵐ[volume] g.density x := by
    have he := velocityRepresentative_congr (p x) u (hDx.trans hEq)
    filter_upwards [he, hp₀] with v hv hgx
    exact (congrArg Complex.re hv).symm.trans hgx
  have hpert : (fun v => (velocityRepresentative u v).re - stdMaxwellian 3 v) =ᵐ[volume]
      g.perturbation x := by
    filter_upwards [hRep] with v hv
    rw [hv]
    change stdMaxwellian 3 v + g.perturbation x v - stdMaxwellian 3 v = g.perturbation x v
    ring
  have hN (r : ℝ) (p : ℝ≥0∞) :
      N r p (fun v => (velocityRepresentative u v).re - stdMaxwellian 3 v) =
        N r p (g.perturbation x) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae
      (hpert.mono fun v hv => congrArg (bracket v ^ r * ·) hv))
  refine ⟨z, rfl, mem_closure_of_velocityRepresentative hs₀ hs hp hwd z ?_ ?_ ?_ ?_⟩
  · filter_upwards [hRep, hposx] with v hv h
    exact hv ▸ h
  · exact (hN _ _).trans_lt hNx.1
  · exact (hN _ _).trans_lt hNx.2.1
  · exact (hN _ _).trans_lt hNx.2.2

/-- At the common weight of the second derivatives, the background
slices satisfy the admissibility condition of the diagonal estimate. -/
theorem ae_adjointFrozenPhase_mem_coercivity_class {s γ k δ : ℝ} {m₀ : ℝ≥0}
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : 0 ≤ γ)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
    (hg : g.SameTopCoeffs G) (hG : G.IsReal) (hpos : g.HasNonnegativeDensity)
    (M₀ M₁ : Position → ℝ) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let F := adjointFrozenPhase G
    let N (r : ℝ) (p : ℝ≥0∞) (f : V → ℝ) :=
      (eLpNorm (fun v => bracket v ^ r * f v) p volume).toReal
    (∀ᵐ x : Position ∂volume, N (3 + γ + 2 * s) 1 (g.perturbation x) < δ ∧
      N w 2 (g.perturbation x) < M₀ x ∧ N d 2 (g.perturbation x) < M₁ x) →
    ∀ᵐ x : Position ∂volume, ∃ z : WeightedBesselPotentialSpace.realSubmodule V s d,
      (z : H s d 2) = F x ∧
      z ∈ closure (WeightedBesselPotentialSpace.ofRealSchwartzₗ s d '' {f : 𝓢(V, ℝ) |
        (∀ v, 0 ≤ stdMaxwellian 3 v + f v) ∧
        N (3 + γ + 2 * s) 1 f ≤ δ ∧ N w 2 f ≤ M₀ x ∧ N d 2 f ≤ M₁ x}) := by
  intro w d F N hnorm
  have hp : 3 / 2 + (3 + γ + 2 * s) < d := by
    dsimp [d, w]
    linarith [le_max_right (4 + γ) (3 + γ + 2 * s)]
  have hwd : w ≤ d := by dsimp [d]; linarith
  have hdist : ∀ᵐ x : Position ∂volume, (g.component none x).toDistribution =
      (F x).toDistribution := by
    filter_upwards [hg.ae_component_toDistribution_eq none,
      adjointFrozenPhase_toDistribution G] with x hx he
    exact hx.trans he.symm
  exact ae_frozen_phase_mem_coercivity_class hs₀ hs hwd hp g F hdist
    (adjointFrozenPhase_isReal G hG) hpos M₀ M₁ hnorm

/-- The diagonal form uses the same physical frozen density as the weak
equation at every second derivative. -/
theorem ae_second_adjoint_diagonal_eq_weak {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) →
      ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        ∀ (ij : Second),
        let a : SpatialDerivative := some (.inr ij)
        let F := adjointFrozenPhase G + maxwellianPhaseAt s d
        let f (x : Position) := finiteSchwartzField D (fun n => a.symbol n • P n) x
        let z (x : Position) := (f x).postcompCLM Complex.reCLM
        let φ (x : Position) := (weightedSchwartzCLM w (weightedSchwartzCLM w (z x)))
          |>.postcompCLM Complex.ofRealCLM
        (fun x : Position => Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
          (WeightedBesselPotentialSpace.ofSchwartz (f x))) =ᵐ[volume]
          (fun x : Position => weakCollision K (g.density x) (z x) (φ x)) := by
  intro w d e Q hQ g G U hg hG hU D P hP hD ij a F f z φ
  obtain ⟨hFdist, hF⟩ := adjoint_density_distributions hg hG
  let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
  let F₀ (x : Position) := WeightedBesselPotentialSpace.inclusion ℂ hs₀.le (F x)
  have hf := U.ae_real_finiteSchwartzField hU a D hP hD
  have hd : 9 / 2 < d := by dsimp [d, w]; linarith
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
      (le_of_lt (by linarith : 0 < w)) hkin]
  let T := (Q.flip (WeightedBesselPotentialSpace.ofSchwartz (f x))).flip
    (WeightedBesselPotentialSpace.ofSchwartz (f x))
  have he := continuousForm_eq_weakCollision_on_adjoint_tests hK hk hs hγ.le hγ₁ hkin
    hs₀.le hd (z x) (φ x) T hfQ ⟨F x, hre⟩
  exact he.trans (weakCollision_congr_weighted_moments hK hk hs hγ.le hγ₁ hkin
    hR Filter.EventuallyEq.rfl ((Lp.memLp (J (F₀ x))).ae_eq (hJ (F₀ x)))
    (memLp_moment_schwartz (z x)) (φ x))

/-- Spatial integration of the second-derivative diagonal pairing. -/
theorem integral_second_adjoint_diagonal_eq_weak {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∀ (Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ),
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) →
      ∀ (g : WeightedJet 0 m₀ k) (G U : WeightedJet s m₀ (k + γ / 2)),
        g.SameTopCoeffs G → G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        ∀ (ij : Second),
        let a : SpatialDerivative := some (.inr ij)
        let F := adjointFrozenPhase G + maxwellianPhaseAt s d
        let f (x : Position) := finiteSchwartzField D (fun n => a.symbol n • P n) x
        let z (x : Position) := (f x).postcompCLM Complex.reCLM
        let φ (x : Position) := (weightedSchwartzCLM w (weightedSchwartzCLM w (z x)))
          |>.postcompCLM Complex.ofRealCLM
        (∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
          (WeightedBesselPotentialSpace.ofSchwartz (f x))) =
          ∫ x : Position, weakCollision K (g.density x) (z x) (φ x) := by
  intro w d e Q hQ g G U hg hG hU D P hP hD ij
  exact integral_congr_ae (ae_second_adjoint_diagonal_eq_weak hK hfwd hk hs₀ hs hγ hγ₁ hkin hw
    Q hQ g G U hg hG hU D P hP hD ij)

/-- The second-derivative collision moments in the adjoint equation are
controlled by the diagonal pairings and the spatial commutator bound. -/
theorem exists_second_adjoint_collisionMoment_le {K : CollisionKernel 3}
    {s γ k : ℝ} {m₀ C : ℝ≥0} (hK : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hm₀ : 4 * s < (m₀ : ℝ))
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ)) :
    let w := k - 2 * (m₀ : ℝ)
    let d := w + γ / 2
    let e := d + 2 * s
    ∃ Q : H s d 2 →L[ℝ] H s e 2 →L[ℝ] H s d 2 →L[ℝ] ℂ,
      (∀ f g h : S, Q (WeightedBesselPotentialSpace.ofSchwartz f)
        (WeightedBesselPotentialSpace.ofSchwartz g) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K w f g h) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (g h : WeightedJet 0 m₀ k)
        (G U : WeightedJet s m₀ (k + γ / 2)), g.SameTopCoeffs G → h.SameTopCoeffs U →
        G.IsReal → U.IsReal →
        ∀ (D : Finset Λ) (P : Λ → S), HasSchwartzTopCoeffs U P → (∀ n ∉ D, P n = 0) →
        let p := g.component none + maxwellianPhase (derivativeWeight m₀ k none)
        let F := adjointFrozenPhase G + maxwellianPhaseAt s d
        let L (a : SpatialDerivative) :=
          ∑ n ∈ D, collisionMoment K n (adjointComponentTest m₀ k a n (P n))
            (fun x v => (velocityRepresentative (p x) v).re) h.perturbation
        let R (a : SpatialDerivative) :=
          let f (x : Position) := finiteSchwartzField D (fun n => a.symbol n • P n) x
          ∫ x : Position, Q (F x) (WeightedBesselPotentialSpace.ofSchwartz (f x))
            (WeightedBesselPotentialSpace.ofSchwartz (f x))
        ∀ ε > 0, (∑ ij : Second, (L (some (.inr ij))).re) ≤
          (∑ ij : Second, (R (some (.inr ij))).re) +
          (A * ‖g.val‖ + ε) * ‖U.val‖ ^ 2 + A ^ 2 / (4 * ε) * ‖G.val‖ ^ 2 * ‖h.val‖ ^ 2 := by
  intro w d e
  obtain ⟨Q, hQ, A, hA, hb⟩ :=
    exists_sum_adjoint_density_commutator_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hm₀ hw
  refine ⟨Q, hQ, A, hA, fun g h G U hg hh hG hU D P hP hD => ?_⟩
  intro p F L R ε hε
  obtain ⟨hp, hF⟩ := adjoint_density_distributions hg hG
  have hsimp (n : Λ) : SpatialDerivative.symbol none n = 1 := rfl
  have hnone (x : Position) :
      finiteSchwartzField D (fun n => SpatialDerivative.symbol none n • P n) x =
        finiteSchwartzField D P x := by simp only [hsimp, one_smul]
  have hf := (U.ae_real_finiteSchwartzField hU none D hP hD).mono (fun x hx => by
    simpa only [hnone x] using hx)
  have hq : ∀ᵐ x : Position ∂volume,
      (h.component none x).toDistribution = (finiteSchwartzField D P x : 𝓢'(V, ℂ)) := by
    filter_upwards [hh.ae_component_toDistribution_eq none,
      U.ae_component_finiteSchwartzField none D hP hD] with x hx hy
    rw [hx, hy, hnone, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  have hd : 9 / 2 < d := by dsimp [d, w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    simp only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
    dsimp [w] at hw₀
    linarith [m₀.property, le_max_left (4 + γ) (3 + γ + 2 * s)]
  let I (a : SpatialDerivative) :=
    ∫ x : Position, Q (F x)
      (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField D P x))
      (WeightedBesselPotentialSpace.ofSchwartz
        (finiteSchwartzField D (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • P n) x))
  have he (ij : Second) : L (some (.inr ij)) = I (some (.inr ij)) := by
    let a : SpatialDerivative := some (.inr ij)
    have ha : w = derivativeWeight m₀ k a := by
      simp [a, w, derivativeWeight, SpatialDerivative.order, mul_comm]
    exact sum_adjointComponent_collisionMoment_eq hK hfwd hk hs₀ hs hγ hγ₁ hs₀.le
      hr hd hw₀ hkin Q hQ p (h.component none) F a ha D P hF hp hq hf
  have hB := hb g h G U hg hh D P hP hD ε hε
  change ‖∑ ij : Second, (I (some (.inr ij)) - R (some (.inr ij)))‖ ≤ _ at hB
  have hRe := (Complex.re_le_norm _).trans hB
  rw [Complex.re_sum] at hRe
  simp only [Complex.sub_re, Finset.sum_sub_distrib] at hRe
  simp only [he]
  linarith only [hRe]

end KineticTheory.Boltzmann.AMSY

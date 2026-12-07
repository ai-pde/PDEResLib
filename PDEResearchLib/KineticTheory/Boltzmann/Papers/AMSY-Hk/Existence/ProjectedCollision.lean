import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Energy.EnergyPivot
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointSourceModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».UpperBounds.SpatialCollisionExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionMoments
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointProfileNorms
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointCollisionEnergy

/-! # Continuous collision form in the finite spatial projection of (7.4) -/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- The weighted velocity Bessel potential space `WeightedBesselPotentialSpace (Vel 3) ℂ`. -/
local notation "H" => WeightedBesselPotentialSpace (Vel 3) ℂ

/-- Precomposition of the collision pairing with maps into its argument spaces. -/
private def precompose_collision {F G J U V X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : F →L[ℝ] G →L[ℝ] J →L[ℝ] ℂ)
    (A : U →L[ℝ] F) (B : V →L[ℝ] G) (C : X →L[ℝ] J) :
    U →L[ℝ] V →L[ℝ] X →L[ℝ] ℝ :=
  let R₀ := (ContinuousLinearMap.compL ℝ X J ℂ).flip C
  let R₁ := (ContinuousLinearMap.compL ℝ X ℂ ℝ Complex.reCLM).comp R₀
  let R₂ := ((ContinuousLinearMap.compL ℝ V G (J →L[ℝ] ℂ)).flip B).comp (Q.comp A)
  ((ContinuousLinearMap.compL ℝ V (J →L[ℝ] ℂ) (X →L[ℝ] ℝ)) R₁).comp R₂

open scoped PhaseReal

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Projection of a weighted jet onto its top coefficient in the specified velocity space. -/
private def projectedTopCoefficient {s k w : ℝ} {m₀ : ℝ≥0} (hw : w ≤ k) (n : Λ) :
    WeightedJet s m₀ k →L[ℝ] H s w 2 := by
  have hw' : w ≤ derivativeWeight m₀ k none := by
    simpa only [derivativeWeight, SpatialDerivative.order, Nat.cast_zero, mul_zero, sub_zero]
      using hw
  let E : H s (derivativeWeight m₀ k none) 2 →L[ℂ] H s w 2 :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ hw'
  let A : WeightedJet s m₀ k →L[ℂ] H s w 2 :=
    E.comp ((phaseFourierCoeff s (derivativeWeight m₀ k none) n).comp
      (WeightedJet.component (m₀ := m₀) none))
  refine { toFun := A, map_add' := A.map_add, map_smul' := ?_, cont := A.continuous }
  intro c u
  change A ((c : ℂ) • u) = (c : ℂ) • A u
  exact A.map_smul _ _

set_option synthInstance.maxHeartbeats 150000 in
/-- The zeroth jet component viewed at the weaker velocity weight `w`. -/
private def phaseAtWeight {s k w : ℝ} {m₀ : ℝ≥0} (hw : w ≤ k)
    (u : WeightedJet s m₀ k) : PhaseL2 s w :=
  let hw' : w ≤ derivativeWeight m₀ k none := by
    simpa [derivativeWeight, SpatialDerivative.order] using hw
  let E : H s (derivativeWeight m₀ k none) 2 →L[ℂ] H s w 2 :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ hw'
  E.compLpL 2 volume (u.component none)

set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ k`, then for almost every `x : Position` with respect to `volume`, `(phaseAtWeight hw
u x).toDistribution` equals `(u.component none x).toDistribution`. -/
private theorem phaseAtWeight_toDistribution {s k w : ℝ} {m₀ : ℝ≥0}
    (hw : w ≤ k) (u : WeightedJet s m₀ k) :
    ∀ᵐ x : Position ∂volume, (phaseAtWeight hw u x).toDistribution =
      (u.component none x).toDistribution := by
  have hw' : w ≤ derivativeWeight m₀ k none := by simpa [derivativeWeight,
    SpatialDerivative.order] using hw
  let E : H s (derivativeWeight m₀ k none) 2 →L[ℂ] H s w 2 :=
    WeightedBesselPotentialSpace.inclusionWeight ℂ hw'
  have h := E.coeFn_compLpL (u.component none)
  filter_upwards [h] with x hx
  change ((E.compLpL 2 volume (u.component none)) x).toDistribution = _
  rw [hx, WeightedBesselPotentialSpace.toDistribution_inclusionWeight]

set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ k`, then `projectedTopCoefficient hw n u` equals `phaseFourierCoeff s w n
(phaseAtWeight hw u)`. -/
private theorem projectedTopCoefficient_eq_phaseAtWeight {s k w : ℝ} {m₀ : ℝ≥0}
    (hw : w ≤ k) (u : WeightedJet s m₀ k) (n : Λ) :
    projectedTopCoefficient hw n u = phaseFourierCoeff s w n (phaseAtWeight hw u) := by
  unfold phaseAtWeight
  rw [phaseFourierCoeff_compLp]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
/-- If `w ≤ k` and `φ` represents the top spatial Fourier coefficients of `u` by Schwartz
functions, then `projectedTopCoefficient hw n u` equals `WeightedBesselPotentialSpace.ofSchwartz
(φ n)`. -/
private theorem projectedTopCoefficient_ofSchwartz {s k w : ℝ} {m₀ : ℝ≥0} (hw : w ≤ k)
    {u : WeightedJet s m₀ k} {φ : Λ → 𝓢(Vel 3, ℂ)} (hφ : HasSchwartzTopCoeffs u φ) (n : Λ) :
    projectedTopCoefficient hw n u = WeightedBesselPotentialSpace.ofSchwartz (φ n) := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  have hw' : w ≤ derivativeWeight m₀ k none := by simpa [derivativeWeight,
    SpatialDerivative.order] using hw
  unfold projectedTopCoefficient
  change (WeightedBesselPotentialSpace.inclusionWeight ℂ hw'
    (phaseFourierCoeff _ _ n (u.component none))).toDistribution = _
  rw [WeightedBesselPotentialSpace.toDistribution_inclusionWeight, hφ n,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz]

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The space of continuous real trilinear collision forms on the projected jet spaces. -/
abbrev ProjectedCollisionForm (m₀ : ℝ≥0) (k : ℝ) :=
  WeightedJet 0 m₀ k →L[ℝ] WeightedJet 1 m₀ (k + 3 * m₀) →L[ℝ]
    StrongDual ℝ (WeightedJet 1 m₀ (k + 3 * m₀))

set_option synthInstance.maxHeartbeats 150000 in
/-- The projected collision pairing as a continuous trilinear form. -/
private def projectedCollisionPair {k : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative)
    (Q : H 0 (derivativeWeight m₀ k a) 2 →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ) (n j : Λ) :
    ProjectedCollisionForm m₀ k := by
  have hw₀ : derivativeWeight m₀ k a ≤ k := sub_le_self _ (by positivity)
  have hw₁ : derivativeWeight m₀ k a + 3 * m₀ ≤ k + 3 * m₀ :=
    add_le_add_left hw₀ _
  exact precompose_collision Q (projectedTopCoefficient hw₀ (n - j))
    (projectedTopCoefficient hw₁ j) (projectedTopCoefficient hw₁ n)

/-- The weighted sum of component pairings, taking values in the continuous dual of the test
space. -/
private def weighted_pair_sum {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset Λ) (b : Λ → ℝ) (L : Λ → Λ → U →L[ℝ] V →L[ℝ] StrongDual ℝ V) :
    U →L[ℝ] V →L[ℝ] StrongDual ℝ V := by
  letI : ContinuousAdd (V →L[ℝ] StrongDual ℝ V) :=
    (ContinuousLinearMap.topologicalAddGroup (σ := RingHom.id ℝ)
      (E := V) (F := StrongDual ℝ V)).toContinuousAdd
  letI : AddCommMonoid (U →L[ℝ] V →L[ℝ] StrongDual ℝ V) := ContinuousLinearMap.addCommMonoid
  letI : ContinuousSMul ℝ (V →L[ℝ] StrongDual ℝ V) :=
    ContinuousLinearMap.continuousSMul (σ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
  exact ∑ n ∈ A, ∑ j ∈ A, b n • L n j

/-- `weighted_pair_sum A b L g f h` expands as the sum `∑ n ∈ A, ∑ j ∈ A, b n * L n j g f h`. -/
private theorem weighted_pair_sum_apply {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset Λ) (b : Λ → ℝ) (L : Λ → Λ → U →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (g : U) (f h : V) :
    weighted_pair_sum A b L g f h = ∑ n ∈ A, ∑ j ∈ A, b n * L n j g f h := by
  unfold weighted_pair_sum
  simp only [sum_apply, smul_apply, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Finite spatial Fourier sum in the energy component with derivative a.
The spatial derivatives in the tested pairing give the squared multiplier
at the sum frequency. -/
def projectedCollisionComponent {k : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative) (A : Finset Λ)
    (Q : H 0 (derivativeWeight m₀ k a) 2 →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ) :
    ProjectedCollisionForm m₀ k :=
  weighted_pair_sum (U := WeightedJet 0 m₀ k) (V := WeightedJet 1 m₀ (k + 3 * m₀))
    A (fun n => ‖a.symbol n‖ ^ 2) (projectedCollisionPair a Q)

set_option synthInstance.maxHeartbeats 150000 in
/-- The projected collision pairing is a finite Fourier sum of the real velocity collision
pairings of its coefficients. -/
private theorem projectedCollisionPair_apply {k : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative)
    (Q : H 0 (derivativeWeight m₀ k a) 2 →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ)
    (n j : Λ) (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀)) :
    let hw₀ : derivativeWeight m₀ k a ≤ k := sub_le_self _ (by positivity)
    let hw₁ := add_le_add_left hw₀ (3 * (m₀ : ℝ))
    projectedCollisionPair a Q n j g f h =
      (Q (projectedTopCoefficient hw₀ (n - j) g) (projectedTopCoefficient hw₁ j f)
        (projectedTopCoefficient hw₁ n h)).re := rfl

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected collision pairing is a finite Fourier sum of the real velocity collision
pairings of its coefficients. -/
theorem projectedCollisionComponent_apply {k : ℝ} {m₀ : ℝ≥0} (a : SpatialDerivative) (A : Finset Λ)
    (Q : H 0 (derivativeWeight m₀ k a) 2 →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ)
    (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀)) :
    let hw₀ : derivativeWeight m₀ k a ≤ k := sub_le_self _ (by positivity)
    let hw₁ := add_le_add_left hw₀ (3 * (m₀ : ℝ))
    projectedCollisionComponent a A Q g f h = ∑ n ∈ A, ∑ j ∈ A, ‖a.symbol n‖ ^ 2 *
      (Q (projectedTopCoefficient hw₀ (n - j) g) (projectedTopCoefficient hw₁ j f)
        (projectedTopCoefficient hw₁ n h)).re := by
  intro hw₀ hw₁
  unfold projectedCollisionComponent
  have he := weighted_pair_sum_apply A (fun n => ‖a.symbol n‖ ^ 2)
    (projectedCollisionPair a Q) g f h
  refine he.trans ?_
  exact Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun j _ => congrArg (‖a.symbol n‖ ^ 2 * ·)
      (projectedCollisionPair_apply a Q n j g f h)

/-- `(WeightedBesselPotentialSpace.ofSchwartz ((r : ℂ) • φ) : H s w 2)` equals `r •
WeightedBesselPotentialSpace.ofSchwartz φ`. -/
private theorem ofSchwartz_real_smul {s w : ℝ} (r : ℝ) (φ : 𝓢(Vel 3, ℂ)) :
    (WeightedBesselPotentialSpace.ofSchwartz ((r : ℂ) • φ) : H s w 2) =
      r • WeightedBesselPotentialSpace.ofSchwartz φ := by
  apply WeightedBesselPotentialSpace.toDistribution_injective
  change _ = (((r : ℂ) • WeightedBesselPotentialSpace.ofSchwartz φ) : H s w 2).toDistribution
  simp only [WeightedBesselPotentialSpace.toDistribution_smul,
    WeightedBesselPotentialSpace.toDistribution_ofSchwartz, map_smul]

/-- `(L (WeightedBesselPotentialSpace.ofSchwartz ((r : ℂ) • φ))).re` equals `r * (L
(WeightedBesselPotentialSpace.ofSchwartz φ)).re`. -/
private theorem re_schwartz_scaled_arg {s w : ℝ} (L : H s w 2 →L[ℝ] ℂ)
    (r : ℝ) (φ : 𝓢(Vel 3, ℂ)) :
    (L (WeightedBesselPotentialSpace.ofSchwartz ((r : ℂ) • φ))).re =
      r * (L (WeightedBesselPotentialSpace.ofSchwartz φ)).re := by
  rw [ofSchwartz_real_smul, map_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A projected collision component on finite Schwartz data equals the spatial integral of the
velocity pairing of the reconstructed fields. -/
theorem projectedCollisionComponent_eq_integral {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (a : SpatialDerivative) (A : Finset Λ) (hw : 0 ≤ derivativeWeight m₀ k a) :
    let w := derivativeWeight m₀ k a
    let d := w + 3 * (m₀ : ℝ)
    let hw₀ : w ≤ k := sub_le_self _ (by positivity)
    ∀ (Q : H 0 w 2 →L[ℝ] H 1 d 2 →L[ℝ] H 1 d 2 →L[ℝ] ℂ),
      (∀ F f h : 𝓢(Vel 3, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz F)
          (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h) →
      ∀ (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀))
        (φ ψ : Λ → 𝓢(Vel 3, ℂ)), HasSchwartzTopCoeffs f φ → HasSchwartzTopCoeffs h ψ →
        projectedCollisionComponent a A Q g f h =
          (∫ x : Position, Q (phaseAtWeight hw₀ g x)
            (WeightedBesselPotentialSpace.ofSchwartz (finiteSchwartzField A φ x))
            (WeightedBesselPotentialSpace.ofSchwartz
              (finiteSchwartzField A (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • ψ n) x))).re := by
  intro w d hw₀ Q hQ g f h φ ψ hφ hψ
  have hI := integral_adjoint_collision_finite_tests hK hfwd hs₀ hs hγ hw hkin Q hQ
    (phaseAtWeight hw₀ g) A A φ (fun n => ((‖a.symbol n‖ ^ 2 : ℝ) : ℂ) • ψ n)
  refine (projectedCollisionComponent_apply a A Q g f h).trans (?_ : _ = _)
  refine Eq.trans ?_ (congrArg Complex.re hI).symm
  rw [Finset.sum_comm (s := A) (t := A)]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
  have h₁ := projectedTopCoefficient_eq_phaseAtWeight hw₀ g (n - j)
  have hw₁ : w + 3 * (m₀ : ℝ) ≤ k + 3 * (m₀ : ℝ) := add_le_add_left hw₀ _
  have h₂ := projectedTopCoefficient_ofSchwartz hw₁ hφ j
  have h₃ := projectedTopCoefficient_ofSchwartz hw₁ hψ n
  rw [h₁, h₂, h₃]
  exact (re_schwartz_scaled_arg (Q (phaseFourierCoeff 0 w (n - j) (phaseAtWeight hw₀ g))
    (WeightedBesselPotentialSpace.ofSchwartz (φ j))) (‖a.symbol n‖ ^ 2) (ψ n)).symm

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected collision term agrees with the tested equation on the
finite Fourier–Schwartz core, with only the frozen field in weighted L². -/
theorem projectedCollisionComponent_eq_moments {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (a : SpatialDerivative) (A : Finset Λ) (hw : 9 / 2 < derivativeWeight m₀ k a) :
    let w := derivativeWeight m₀ k a
    let d := w + 3 * (m₀ : ℝ)
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (Q : H 0 w 2 →L[ℝ] H 1 d 2 →L[ℝ] H 1 d 2 →L[ℝ] ℂ),
      (∀ F f h : 𝓢(Vel 3, ℂ), Q (WeightedBesselPotentialSpace.ofSchwartz F)
          (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
        weightedCollisionFourierTest K w F f h) →
      ∀ (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀))
        (φ ψ : Λ → 𝓢(Vel 3, ℂ)), g.IsReal → f.IsReal →
        HasSchwartzTopCoeffs f φ → (∀ n ∉ A, φ n = 0) → HasSchwartzTopCoeffs h ψ →
        projectedCollisionComponent a A Q g f h =
          (∑ n ∈ A, collisionMoment K n (adjointComponentTest m₀ k a n (ψ n))
            g.perturbation (I f).perturbation).re := by
  intro w d I Q hQ g f h φ ψ hg hf hφ hφ₀ hψ
  have hw₀ : w ≤ k := sub_le_self _ (by positivity)
  let F := phaseAtWeight hw₀ g
  let u := finiteSchwartzField A φ
  have hFr : ∀ᵐ x : Position ∂volume, (F x).toDistribution.IsReal := by
    filter_upwards [phaseAtWeight_toDistribution hw₀ g, hg none] with x hx hr
    exact hx.symm ▸ hr
  have hq : ∀ᵐ x : Position ∂volume, ((I f).component none x).toDistribution =
      (u x : 𝓢'(Vel 3, ℂ)) := by
    have hsame : (I f).SameTopCoeffs f := fun n =>
      WeightedJet.toDistribution_coeff_inclusion (by norm_num)
        (le_add_of_nonneg_right (by positivity)) f none n
    filter_upwards [hsame.ae_component_toDistribution_eq none,
      f.ae_component_finiteSchwartzField none A hφ hφ₀] with x hx hy
    rw [hx, hy, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
    simp only [u, SpatialDerivative.symbol, one_smul]
  have hur : ∀ᵐ x : Position ∂volume, ∀ v, (u x v).im = 0 := by
    simpa only [u, SpatialDerivative.symbol, one_smul] using
      f.ae_real_finiteSchwartzField hf none A hφ hφ₀
  have hr : 9 / 2 < derivativeWeight m₀ k none := by
    simpa [derivativeWeight, SpatialDerivative.order] using hw.trans_le hw₀
  have hb := sum_adjointComponent_collisionMoment_eq_of_schwartz_second hK hfwd hk
    hs₀ hs hγ hγ₁ (show (0 : ℝ) ≤ 0 from le_rfl) hr hw (by linarith) hkin Q hQ
    (g.component none) ((I f).component none) F a rfl A ψ u hFr
    ((phaseAtWeight_toDistribution hw₀ g).mono fun _ hx => hx.symm) hq hur
  exact (projectedCollisionComponent_eq_integral hK hfwd hs₀ hs hγ hkin a A (by linarith)
    Q hQ g f h φ ψ hφ hψ).trans (congrArg Complex.re hb).symm

/-- The viscous weight from (7.10) pays for the order-zero frozen slot.
The bracket threshold can cover every derivative weight at once. -/
theorem projectedCollision_weight_conditions {s γ k : ℝ} {m₀ : ℝ≥0}
    (hm₁ : 1 < (m₀ : ℝ)) (hm₂ : 4 * s < (m₀ : ℝ)) (hγ : γ ≤ 1)
    (hk : 5 * (m₀ : ℝ) ≤ k) (a : SpatialDerivative) :
    3 / 2 + γ + 2 * s < 3 * (m₀ : ℝ) ∧ 3 * (m₀ : ℝ) ≤ derivativeWeight m₀ k a := by
  constructor
  · rcases le_total s (1 / 4) with h | h <;> linarith
  · exact (show 3 * (m₀ : ℝ) ≤ k - 2 * m₀ by linarith).trans (commonWeight_le m₀ k a)

/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)

/-- The standard Maxwellian at exponent one as a complex Schwartz mode. -/
private def maxwellianSchwartzMode : S :=
  (stdMaxwellianPowerRealSchwartz 3 1 one_pos).postcompCLM Complex.ofRealCLM

set_option synthInstance.maxHeartbeats 150000 in
/-- The Maxwellian as a spatially constant element of the phase Sobolev space. -/
def maxwellianState (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) : WeightedJet s m₀ k :=
  WeightedJet.singleSpatialMode 0 (WeightedBesselPotentialSpace.ofSchwartz maxwellianSchwartzMode)

set_option synthInstance.maxHeartbeats 150000 in
/-- Adding the Maxwellian state preserves reality of the jet. -/
theorem maxwellianState_isReal (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (maxwellianState s m₀ k).IsReal := by
  rw [← WeightedJet.conjugation_eq_self_iff, maxwellianState,
    WeightedJet.conjugation_singleSpatialMode, neg_zero, weightedConjugation_ofSchwartz]
  have h : SchwartzMap.conjCLM maxwellianSchwartzMode = maxwellianSchwartzMode := by
    ext v
    simp [maxwellianSchwartzMode, SchwartzMap.conjCLM_apply, SchwartzMap.postcompCLM_apply]
  rw [h]

set_option synthInstance.maxHeartbeats 150000 in
/-- The map `fun n => if n = 0 then maxwellianSchwartzMode else 0` represents the top spatial
Fourier coefficients of `maxwellianState s m₀ k` by Schwartz functions. -/
theorem hasSchwartzTopCoeffs_maxwellianState (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    HasSchwartzTopCoeffs (maxwellianState s m₀ k)
      (fun n => if n = 0 then maxwellianSchwartzMode else 0) := by
  intro n
  rw [maxwellianState, WeightedJet.phaseFourierCoeff_singleSpatialMode]
  by_cases hn : n = 0
  · subst n
    simp only [if_true, WeightedBesselPotentialSpace.toDistribution_ofSchwartz]
  · simp [hn, Ne.symm hn, WeightedBesselPotentialSpace.toDistribution_zero]

/-- `UnitAddTorus.mFourierModeLp (0 : Λ) u` equals `(memLp_const (μ := (volume : Measure
Position)) (p := 2) u).toLp _`. -/
private theorem mFourierModeLp_zero_const {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (u : U) : UnitAddTorus.mFourierModeLp (0 : Λ) u =
      (memLp_const (μ := (volume : Measure Position)) (p := 2) u).toLp _ := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ u
  rw [UnitAddTorus.mFourierModeLp_apply]
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (UnitAddTorus.mFourierLp 2 (0 : Λ)),
    UnitAddTorus.coeFn_mFourierLp 2 (0 : Λ),
    (memLp_const (μ := (volume : Measure Position)) (p := 2) u).coeFn_toLp] with x h₁ h₂ h₃
  change (L.compLp (UnitAddTorus.mFourierLp 2 (0 : Λ))) x = _
  rw [h₁, h₂, h₃, UnitAddTorus.mFourier_zero]
  exact one_smul ℂ u

set_option maxHeartbeats 520000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- `(maxwellianState s m₀ k).component none` equals `maxwellianPhaseAt s (derivativeWeight m₀ k
none)`. -/
theorem maxwellianState_component_none (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    (maxwellianState s m₀ k).component none = maxwellianPhaseAt s (derivativeWeight m₀ k none) := by
  let μ : H s (derivativeWeight m₀ k none) 2 :=
    WeightedBesselPotentialSpace.ofSchwartz maxwellianSchwartzMode
  have hμ : UnitAddTorus.mFourierModeLp (0 : Λ) μ = maxwellianPhaseAt s _ :=
    mFourierModeLp_zero_const μ
  have hI : WeightedBesselPotentialSpace.inclusionWeight ℂ
      (le_rfl : derivativeWeight m₀ k none ≤ derivativeWeight m₀ k none) μ = μ := by
    apply WeightedBesselPotentialSpace.toDistribution_injective
    exact WeightedBesselPotentialSpace.toDistribution_inclusionWeight _ _
  change UnitAddTorus.mFourierModeLp (0 : Λ) ((1 : ℂ) •
    WeightedBesselPotentialSpace.inclusionWeight ℂ le_rfl μ) = _
  rw [one_smul, hI, hμ]

/-- The sum of the projected component forms as a dual-valued bilinear map. -/
private def sum_projected_components {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpatialDerivative → U →L[ℝ] V →L[ℝ] StrongDual ℝ V) :
    U →L[ℝ] V →L[ℝ] StrongDual ℝ V := by
  letI : ContinuousAdd (V →L[ℝ] StrongDual ℝ V) :=
    (ContinuousLinearMap.topologicalAddGroup (σ := RingHom.id ℝ)
      (E := V) (F := StrongDual ℝ V)).toContinuousAdd
  letI : AddCommMonoid (U →L[ℝ] V →L[ℝ] StrongDual ℝ V) := ContinuousLinearMap.addCommMonoid
  exact P none + ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, P (some (.inr a))

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weighted collision terms corresponding to the zeroth and second
spatial derivatives in the energy. -/
def projectedCollisionSum {k : ℝ} {m₀ : ℝ≥0} (A : Finset Λ)
    (Q : ∀ a : SpatialDerivative, H 0 (derivativeWeight m₀ k a) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
      →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ) :
    ProjectedCollisionForm m₀ k :=
  sum_projected_components (U := WeightedJet 0 m₀ k) (V := WeightedJet 1 m₀ (k + 3 * m₀))
    (fun a => projectedCollisionComponent a A (Q a))

/-- `sum_projected_components P g f h` equals `P none g f h + ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤
ij.2}, P (some (.inr a)) g f h`. -/
private theorem sum_projected_components_apply {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : SpatialDerivative → U →L[ℝ] V →L[ℝ] StrongDual ℝ V) (g : U) (f h : V) :
    sum_projected_components P g f h = P none g f h +
      ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, P (some (.inr a)) g f h := by
  unfold sum_projected_components
  simp only [add_apply, sum_apply]

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The sum of the projected collision components is the real finite-mode collision moment of the
perturbations. -/
theorem projectedCollisionSum_eq_moments {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (A : Finset Λ) (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (Q : ∀ a : SpatialDerivative, H 0 (derivativeWeight m₀ k a) 2
        →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
        →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ),
      (∀ a (F f h : S), Q a (WeightedBesselPotentialSpace.ofSchwartz F)
        (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
          weightedCollisionFourierTest K (derivativeWeight m₀ k a) F f h) →
      ∀ (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀))
        (φ ψ : Λ → S), g.IsReal → f.IsReal →
        HasSchwartzTopCoeffs f φ → (∀ n ∉ A, φ n = 0) → HasSchwartzTopCoeffs h ψ →
        projectedCollisionSum A Q g f h =
          (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
            g.perturbation (I f).perturbation).re := by
  intro I Q hQ g f h φ ψ hg hf hφ hφ₀ hψ
  let C (a : SpatialDerivative) :=
    ∑ n ∈ A, collisionMoment K n (adjointComponentTest m₀ k a n (ψ n))
      g.perturbation (I f).perturbation
  have hC (a : SpatialDerivative) :
      projectedCollisionComponent a A (Q a) g f h = (C a).re :=
    projectedCollisionComponent_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin a A
      (hw.trans_le (commonWeight_le m₀ k a)) (Q a) (hQ a) g f h φ ψ hg hf hφ hφ₀ hψ
  have hS := sum_collisionMoment_weightedAdjointModeTest (m₀ := m₀) (k := k) hK hk hs hγ.le hγ₁ hkin
    (hw.trans_le (commonWeight_le m₀ k none)) (g.component none) ((I f).component none) A ψ
  change (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
      g.perturbation (I f).perturbation) = C none +
    ∑ a : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2}, C (some (.inr a)) at hS
  refine (sum_projected_components_apply (fun a => projectedCollisionComponent a A (Q a))
    g f h).trans ?_
  have he := congrArg Complex.re hS
  rw [Complex.add_re, Complex.re_sum (s := Finset.univ)] at he
  exact (congrArg₂ (· + ·) (hC none)
    (Finset.sum_congr rfl fun a _ => hC (some (.inr a)))).trans he.symm

set_option synthInstance.maxHeartbeats 150000 in
/-- If `s ≤ t` and `k ≤ l`, then `WeightedJet.inclusion hs hk (maxwellianState t m₀ l)` equals
`maxwellianState s m₀ k`. -/
theorem inclusion_maxwellianState {s t k l : ℝ} {m₀ : ℝ≥0} (hs : s ≤ t) (hk : k ≤ l) :
    WeightedJet.inclusion hs hk (maxwellianState t m₀ l) = maxwellianState s m₀ k := by
  apply WeightedJet.component_none_injective s m₀ k
  apply phaseFourierCoeff_injective s (derivativeWeight m₀ k none)
  funext n
  apply WeightedBesselPotentialSpace.toDistribution_injective
  have h := WeightedJet.toDistribution_coeff_inclusion hs hk (maxwellianState t m₀ l) none n
  exact h.trans ((hasSchwartzTopCoeffs_maxwellianState t m₀ l n).trans
    (hasSchwartzTopCoeffs_maxwellianState s m₀ k n).symm)

set_option synthInstance.maxHeartbeats 150000 in
/-- Continuous velocity forms for the derivative weights in the Galerkin equation. -/
structure ProjectedVelocityCollision (K : CollisionKernel 3) (m₀ : ℝ≥0) (k : ℝ) where
  /-- For every `a : SpatialDerivative`, `H 0 (derivativeWeight m₀ k a) 2 →L[ℝ] H 1
  (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ`. -/
  form : ∀ a : SpatialDerivative, H 0 (derivativeWeight m₀ k a) 2
    →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2
    →L[ℝ] H 1 (derivativeWeight m₀ k a + 3 * m₀) 2 →L[ℝ] ℂ
  /-- For every `a (F f h : S)`, `form a (WeightedBesselPotentialSpace.ofSchwartz F)
  (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h)` equals
  `weightedCollisionFourierTest K (derivativeWeight m₀ k a) F f h`. -/
  eq_schwartz : ∀ a (F f h : S), form a (WeightedBesselPotentialSpace.ofSchwartz F)
    (WeightedBesselPotentialSpace.ofSchwartz f) (WeightedBesselPotentialSpace.ofSchwartz h) =
      weightedCollisionFourierTest K (derivativeWeight m₀ k a) F f h

set_option synthInstance.maxHeartbeats 150000 in
/-- Assume `HasAngularTailBound K s B`, `K` is forward supported, `0 < s`, `s < 1`, `0 < γ`, `γ ≤
1`, `∀ r ≥ 0, K.kin r = r ^ γ`, `1 < (m₀ : ℝ)`, `4 * s < (m₀ : ℝ)`, and `5 * (m₀ : ℝ) ≤ k`. Then
`ProjectedVelocityCollision K m₀ k` is nonempty. -/
theorem nonempty_projectedVelocityCollision {K : CollisionKernel 3} {s γ k : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hm₁ : 1 < (m₀ : ℝ)) (hm₂ : 4 * s < (m₀ : ℝ)) (hk : 5 * (m₀ : ℝ) ≤ k) :
    Nonempty (ProjectedVelocityCollision K m₀ k) := by
  have h (a : SpatialDerivative) := projectedCollision_weight_conditions hm₁ hm₂ hγ₁ hk a
  choose Q hQ using fun a => exists_weightedCollisionFourierTest_viscous_extension
    hK hfwd hs₀ hs hγ hkin (h a).1 (h a).2
  exact ⟨⟨Q, hQ⟩⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- Adding the Maxwellian background to a real jet preserves reality. -/
theorem maxwellianState_add_isReal {s k : ℝ} {m₀ : ℝ≥0}
    {g : WeightedJet s m₀ k} (hg : g.IsReal) : (g + maxwellianState s m₀ k).IsReal := by
  rw [← WeightedJet.conjugation_eq_self_iff, map_add, WeightedJet.conjugation_eq_self_iff.2 hg,
    WeightedJet.conjugation_eq_self_iff.2 (maxwellianState_isReal s m₀ k)]

set_option maxHeartbeats 680000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected frozen collision form is the real finite-mode moment with the restored density
in the background slot. -/
theorem projectedFrozenCollision_eq_moments {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (A : Finset Λ) (hw : 9 / 2 < k - 2 * (m₀ : ℝ))
    (Q : ProjectedVelocityCollision K m₀ k) :
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    ∀ (g : WeightedJet 0 m₀ k) (f h : WeightedJet 1 m₀ (k + 3 * m₀)) (φ ψ : Λ → S),
      g.IsReal → f.IsReal →
      HasSchwartzTopCoeffs f φ → (∀ n ∉ A, φ n = 0) → HasSchwartzTopCoeffs h ψ →
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f h =
        (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
          g.density (I f).perturbation).re := by
  intro I g f h φ ψ hg hf hφ hφ₀ hψ
  have hj : (g + maxwellianState 0 m₀ k).component none =
      g.component none + maxwellianPhase (derivativeWeight m₀ k none) := by
    rw [map_add, maxwellianState_component_none]
    rfl
  have he := projectedCollisionSum_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hw
    Q.form Q.eq_schwartz (g + maxwellianState 0 m₀ k) f h φ ψ
    (maxwellianState_add_isReal hg) hf hφ hφ₀ hψ
  refine he.trans (congrArg Complex.re (Finset.sum_congr rfl fun n _ => ?_))
  let T := weightedAdjointModeTest m₀ k n (ψ n)
  have hR := adjointCollisionMoment_eq_of_density hK hk hkin hs hγ.le hγ₁
    (hw.trans_le (commonWeight_le m₀ k none)) g (I f) n T
  have hp : (g + maxwellianState 0 m₀ k).perturbation = adjointDensity g := by
    unfold WeightedJet.perturbation adjointDensity
    rw [hj]
  rw [hp]
  exact hR

set_option maxHeartbeats 680000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The projected Maxwellian source equals the finite sum of its real Fourier-mode collision
moments. -/
theorem projectedMaxwellianSource_eq_moments {K : CollisionKernel 3} {s γ k : ℝ}
    {m₀ B : ℝ≥0} (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (A : Finset Λ) (hA : 0 ∈ A)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (Q : ProjectedVelocityCollision K m₀ k)
    (g : WeightedJet 0 m₀ k) (h : WeightedJet 1 m₀ (k + 3 * m₀)) (ψ : Λ → S)
    (hg : g.IsReal) (hψ : HasSchwartzTopCoeffs h ψ) :
    projectedCollisionSum A Q.form g (maxwellianState 1 m₀ (k + 3 * m₀)) h =
      (∑ n ∈ A, collisionMoment K n (weightedAdjointModeTest m₀ k n (ψ n))
        g.perturbation (fun _ => stdMaxwellian 3)).re := by
  let φ (n : Λ) := if n = 0 then maxwellianSchwartzMode else 0
  have hφ₀ (n : Λ) (hn : n ∉ A) : φ n = 0 := if_neg fun (he : n = 0) => hn (he.symm ▸ hA)
  have he := projectedCollisionSum_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hw
    Q.form Q.eq_schwartz g (maxwellianState 1 m₀ (k + 3 * m₀)) h φ ψ hg
    (maxwellianState_isReal 1 m₀ _) (hasSchwartzTopCoeffs_maxwellianState 1 m₀ _) hφ₀ hψ
  rw [inclusion_maxwellianState] at he
  have hp : (maxwellianState 0 m₀ k).perturbation =
      fun x v =>
        (velocityRepresentative (maxwellianPhase (derivativeWeight m₀ k none) x) v).re := by
    unfold WeightedJet.perturbation
    rw [maxwellianState_component_none]
    rfl
  rw [hp] at he
  exact he.trans (congrArg Complex.re (Finset.sum_congr rfl fun n _ =>
    collisionMoment_eq_Maxwellian_of_phase hK hk hs hγ.le hγ₁ hkin
      (hw.trans_le (commonWeight_le m₀ k none)) (g.component none) n _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The Maxwellian source is a continuous linear map into the dual of the
viscous class. -/
def projectedSource {K : CollisionKernel 3} {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset Λ) (Q : ProjectedVelocityCollision K m₀ k) :
    WeightedJet 0 m₀ k →L[ℝ] StrongDual ℝ (WeightedJet 1 m₀ (k + 3 * m₀)) :=
  (projectedCollisionSum A Q.form).flip (maxwellianState 1 m₀ (k + 3 * m₀))

set_option maxHeartbeats 450000 in
/-- A finite projected collision form gives an L² dual time term from
an essentially bounded frozen field and an L² viscous field. -/
theorem memLp_projected_collision_time {E F J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ν : Measure ℝ} (B : E →L[ℝ] F →L[ℝ] J)
    {g : ℝ → E} {u : ℝ → F} {M : ℝ}
    (hg : AEStronglyMeasurable g ν) (hgM : ∀ᵐ t ∂ν, ‖g t‖ ≤ M)
    (hM : 0 ≤ M) (hu : MemLp u 2 ν) : MemLp (fun t => B (g t) (u t)) 2 ν := by
  have hm : AEStronglyMeasurable (fun t => B (g t) (u t)) ν :=
    ((B.continuous.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
      (hg.prodMk hu.1)
  refine (hu.norm.const_mul (‖B‖ * M)).of_le hm ?_
  filter_upwards [hgM] with t ht
  have hB : ‖B (g t)‖ ≤ ‖B‖ * ‖g t‖ := B.le_opNorm (g t)
  calc
    ‖B (g t) (u t)‖ ≤ ‖B (g t)‖ * ‖u t‖ := (B (g t)).le_opNorm _
    _ ≤ (‖B‖ * M) * ‖u t‖ := by
      exact mul_le_mul_of_nonneg_right (hB.trans
        (mul_le_mul_of_nonneg_left ht (norm_nonneg B))) (norm_nonneg (u t))
    _ = ‖‖B‖ * M * ‖u t‖‖ :=
      (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg B) hM) (norm_nonneg (u t)))).symm

end KineticTheory.Boltzmann.AMSY

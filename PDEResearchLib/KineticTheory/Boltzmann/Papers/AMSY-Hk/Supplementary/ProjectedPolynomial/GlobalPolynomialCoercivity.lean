import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialAdjoint
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.ProjectedDiagonalEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.VelocityDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spaces.RealStructure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianDecay
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.SourceRepresentation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.PhaseMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedEmbedding
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedMacroProjection
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # Forward collision coercivity for the polynomial summand -/

open MeasureTheory Set PDEResLib
open scoped NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `Vel 3`. -/
local notation "S" => 𝓢(Vel 3, ℂ)
/-- The weighted jet space `WeightedJet 1 m (k + 3 * m)`. -/
local notation "Trial[" m "," k "]" => WeightedJet 1 m (k + 3 * m)

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected polynomial collision form on the core satisfies a diagonal bound after adding
the two coercive energy terms. -/
private theorem projected_polynomial_collision_core_le
    {K : CollisionKernel 3} {s γ k α β δ C D : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 9 / 2 < k - 2 * (m₀ : ℝ)) (hm : γ / 2 ≤ 3 * (m₀ : ℝ))
    (A : Finset Modes) (hA₀ : 0 ∈ A) (Q : ProjectedVelocityCollision K m₀ k)
    (hα : 0 ≤ α) (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs.le (add_le_add (le_refl k) hm)
    ∀ (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
      (f : Trial[m₀, k]) (P : Modes → S),
      g.SameTopCoeffs G → g.IsReal → G.IsReal → g.HasNonnegativeDensity → ‖g.val‖ ≤ δ →
      f.IsReal → HasSchwartzTopCoeffs f P → (∀ n ∉ A, P n = 0) →
      (∑ n ∈ A, (collisionMoment K n (weightedAdjointModeTest m₀ k n (P n))
        (I f).perturbation (fun _ => stdMaxwellian 3)).re) ≤
        α / 2 * (E (J f)).energy + α / 256 * (E (J f)).energy + D * (I f).energy →
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
        projectedSource A Q (I f) f + α / 4 * (E (J f)).energy + β * (J f).energy ≤
        (C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D) * (I f).energy := by
  intro E I J g G f P hg hgr hGr hpos hsmall hfr hP hP₀ hSource
  have hF : (I f).SameTopCoeffs (J f) := fun n =>
    (WeightedJet.toDistribution_coeff_inclusion (by norm_num)
      (le_add_of_nonneg_right (by positivity)) f none n).trans
    (WeightedJet.toDistribution_coeff_inclusion hs.le (add_le_add (le_refl k) hm) f none n).symm
  have hU : (J f).IsReal := by
    intro a
    filter_upwards [f.toDistribution_component_inclusion hs.le (add_le_add (le_refl k) hm) a,
      hfr a] with x hx hr
    exact hx.symm ▸ hr
  have hI : (I f).IsReal := by
    intro a
    filter_upwards [f.toDistribution_component_inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (show k ≤ k + 3 * (m₀ : ℝ) by linarith [m₀.property]) a, hfr a] with x hx hr
    exact hx.symm ▸ hr
  have hJP := hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hP
  have hc := polynomial_linearCollision_diagonal_le hs₀.le hα hC g (I f) G (J f) hg hF
    hGr hU hpos hsmall A P hJP hP₀ hSource
  have hfq := projectedFrozenCollision_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hw Q
    g f f P P hgr hfr hP hP₀ hP
  have hfs := projectedMaxwellianSource_eq_moments hK hfwd hk hs₀ hs hγ hγ₁ hkin A hA₀ hw Q
    (I f) f P hI hP
  rw [Complex.re_sum] at hfq hfs
  change projectedSource A Q (I f) f = _ at hfs
  rw [hfq, hfs]
  exact hc

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the finite-mode viscous polynomial equation the restored Maxwellian
term is absorbed by part of the stronger order-zero dissipation. The
remaining error has a coefficient independent of cutoff and viscosity. -/
theorem exists_projected_polynomial_collision_le
    {K : CollisionKernel 3} {s γ k α β δ C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hα : 0 < α)
    (hαeq : α = angularCosineLoss K 2 / 32)
    (hC : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀.le le_rfl
    let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
      (by norm_num) (le_add_of_nonneg_right (by positivity))
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs.le (add_le_add (le_refl k) hm)
    ∃ D ≥ (0 : ℝ), ∀ (A : Finset Modes) (_ : ∀ n ∈ A, -n ∈ A) (_ : 0 ∈ A)
      (Q : ProjectedVelocityCollision K m₀ k)
      (g : WeightedJet 0 m₀ k) (G : WeightedJet s m₀ (k + γ / 2))
      (u : realFiniteFourierSpace 1 m₀ (k + 3 * m₀) A),
      g.SameTopCoeffs G → g.IsReal → G.IsReal → g.HasNonnegativeDensity → ‖g.val‖ ≤ δ →
      let f := u.val.val
      projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
        projectedSource A Q (I f) f + α / 4 * (E (J f)).energy + β * (J f).energy ≤
        (C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D) * (I f).energy := by
  intro E I J
  obtain ⟨D, hD, hSource⟩ := exists_forward_source_modes_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hα hαeq
  refine ⟨D, hD, fun A hA hA₀ Q g G u hg hgr hGr hpos hsmall => ?_⟩
  intro f
  have hw' : 9 / 2 < k - 2 * (m₀ : ℝ) := by
    linarith [le_max_left (4 + γ) (3 + γ + 2 * s)]
  let L := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k)
  let P₀ := projectedSource A Q
  let R := C * (1 + ‖g.val‖ + (1 + ‖G.val‖) ^ 2) + D
  let lhs (f : Trial[m₀, k]) :=
    L f f + P₀ (I f) f + α / 4 * (E (J f)).energy + β * (J f).energy
  let rhs (f : Trial[m₀, k]) := R * (I f).energy
  have hVL : Continuous fun f : Trial[m₀, k] => L f f := L.continuous.clm_apply continuous_id
  have hP₀ : Continuous fun f : Trial[m₀, k] => P₀ (I f) f :=
    (P₀.continuous.comp I.continuous).clm_apply continuous_id
  have hE := WeightedJet.continuous_energy 0 m₀ (k + γ / 2)
  have hJ := WeightedJet.continuous_energy s m₀ (k + γ / 2)
  have hI := WeightedJet.continuous_energy 0 m₀ k
  have hl : Continuous lhs := ((hVL.add hP₀).add
    ((hE.comp (E.continuous.comp J.continuous)).const_mul (α / 4))).add
    ((hJ.comp J.continuous).const_mul β)
  have hh : Continuous rhs := (hI.comp I.continuous).const_mul R
  have hCore : ∀ y : Trial[m₀, k], y.IsReal →
      ∀ P : Modes → S, HasSchwartzTopCoeffs y P → (∀ n ∉ A, P n = 0) → lhs y ≤ rhs y := by
    intro y hy P hP hP₀
    refine projected_polynomial_collision_core_le hK hfwd hk hkin hs₀ hs hγ hγ₁ hw' hm
      A hA₀ Q hα.le hC g G y P hg hgr hGr hpos hsmall hy hP hP₀ ?_
    have hF : (I y).SameTopCoeffs (J y) := fun n =>
      (WeightedJet.toDistribution_coeff_inclusion (by norm_num)
        (le_add_of_nonneg_right (by positivity)) y none n).trans
      (WeightedJet.toDistribution_coeff_inclusion hs.le (add_le_add (le_refl k) hm) y none n).symm
    have hR : (J y).IsReal := by
      intro a
      filter_upwards [y.toDistribution_component_inclusion hs.le (add_le_add (le_refl k) hm) a,
        hy a] with x hx hxr
      exact hx.symm ▸ hxr
    have h := hSource (I y) (J y) (J y) hF hR A P
      (hasSchwartzTopCoeffs_inclusion hs.le (add_le_add (le_refl k) hm) hP)
    simpa only [Complex.re_sum] using h
  exact (closure_minimal (t := {f | lhs f ≤ rhs f}) (fun f hf => by
    rcases hf with ⟨hfr, P, hP, hP₀⟩
    exact hCore f hfr P hP hP₀) (isClosed_le hl hh))
    (mem_closure_real_finiteSchwartz_fields A hA u.val u.property)

end KineticTheory.Boltzmann.AMSY

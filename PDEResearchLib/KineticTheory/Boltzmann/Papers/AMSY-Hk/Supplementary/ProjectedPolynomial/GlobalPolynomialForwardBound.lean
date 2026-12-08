import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialForward
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».LocalExistence.Linear.Tests.RealPhaseInclusions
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
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.ViscousExistence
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

/-! # Uniform pointwise dissipation for the polynomial forward equation -/

open MeasureTheory Set PDEResLib
open scoped NNReal InnerProductSpace RealInnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff
open scoped PhaseReal ProjectedSpace

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

/-- The scalar energy comparison absorbs the two indicated dissipative contributions into the
forward polynomial estimate. -/
private theorem polynomial_forward_scalar {α β C M D δ rate κ g G e d j c χ v rhs : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hv : 0 ≤ v) (hrate : rate ≤ 1) (hg : g ≤ δ)
    (hQ : c + α / 4 * d + β * j ≤ (C * (1 + g + (1 + G) ^ 2) + D) * e)
    (hCut : (1 + C * (3 + δ) + D) * e ≤ α / 8 * d + M * χ)
    (hRHS : rhs = c - (2 * κ) * v - M * χ) :
    polynomialForwardComparison rate e rhs (α / 8 * d + β * j) (2 * C * G ^ 2) 0 := by
  have hB : C * (1 + g + (1 + G) ^ 2) + D ≤ C * (3 + δ) + D + 2 * C * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 + g + (1 + G) ^ 2 ≤ 3 + δ + 2 * G ^ 2 by
      nlinarith [sq_nonneg (G - 1)]) hC
    linarith only [h]
  have hBe := mul_le_mul_of_nonneg_right hB he
  have hrateE := mul_le_mul_of_nonneg_right hrate he
  have hν := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hκ) hv
  rw [polynomialForwardComparison_def, hRHS]
  linear_combination hQ + hBe + hrateE + hCut + hν

/-- `c + a - v + (b - a) - d` equals `c + b - v - d`. -/
private theorem combine_projected_diagonal (c a b v d : ℝ) :
    c + a - v + (b - a) - d = c + b - v - d := by ring

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected polynomial evolution right-hand side on the diagonal with zero source splits
into collision, viscosity, and cutoff terms. -/
private theorem projectedPolynomialRHS_zero_source_diagonal {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k κ lam M : ℝ} (A : Finset Modes)
    (hr : 1 ≤ 2 * (3 * (m₀ : ℝ))) (Q : ProjectedVelocityCollision K m₀ k)
    (cut : Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A])
    (g : WeightedJet 0 m₀ k) (u : Trial[m₀, k, A]) :
    let f := u.val.val
    projectedPolynomialRHS A hr κ lam M Q cut g u 0 u =
      (projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
        projectedSource A Q (projectedPolynomialInput m₀ k A u) f) -
      (2 * κ) * projectedViscosity (m₀ := m₀) (k := k) A lam f f - M * cut u u := by
  intro f
  let c := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f
  let P := projectedSource A Q
  let v := (2 * κ) * projectedViscosity (m₀ := m₀) (k := k) A lam f f
  let d := M * cut u u
  let x := projectedPolynomialInput m₀ k A u
  let a := P g f
  let b := P x f
  have h : projectedPolynomialRHS A hr κ lam M Q cut g u 0 u =
      projectedTransport (m₀ := m₀) (k := k) A hr f f + c + a - v + P (x - g) f - d +
        (0 : StrongDual ℝ Trial[m₀, k, A]) u :=
    projectedPolynomialRHS_apply_diagonal (κ := κ) (lam := lam) (M := M) A hr Q cut g u 0
  have hTr : projectedTransport (m₀ := m₀) (k := k) A hr f f = 0 := projectedTransport_diag A hr f
  have hS : P (x - g) f = b - a :=
    congrArg (fun z : WeightedJet 1 m₀ (k + 3 * m₀) →L[ℝ] ℝ => z f) (P.map_sub x g)
  have hZ : (0 : StrongDual ℝ Trial[m₀, k, A]) u = 0 := zero_apply u
  have h₁ := congrArg (fun q : ℝ => q + c + a - v + P (x - g) f - d +
    (0 : StrongDual ℝ Trial[m₀, k, A]) u) hTr
  have h₂ := congrArg₂ (fun y z : ℝ => 0 + c + a - v + y - d + z) hS hZ
  have h₃ : 0 + c + a - v + (b - a) - d + 0 = c + b - v - d :=
    (add_zero _).trans ((congrArg (fun z => z + a - v + (b - a) - d) (zero_add c)).trans
      (combine_projected_diagonal c a b v d))
  exact h.trans (h₁.trans (h₂.trans h₃))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On projected polynomial trial vectors the velocity damping absorbs the cutoff energy up to a
small dissipative contribution. -/
private theorem projected_cutoff_absorption_at_trial
    {s γ k C c M : ℝ} {m₀ : ℝ≥0} (hs₀ : 0 ≤ s) (hs : s ≤ 1)
    (hγ : 0 < γ) (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (R : ℕ) (hk : 0 ≤ k - 2 * m₀)
    (hCut : ∀ z : WeightedJet 0 m₀ (k + γ / 2),
      let x := WeightedJet.inclusion (s := 0) (t := 0) le_rfl
        (show k ≤ k + γ / 2 by linarith) z
      let y := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk x)
      C * x.energy ≤ c * z.energy + M * (⟪x.component none, y.component none⟫_ℂ +
        ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
          ⟪x.component (some (.inr ij)), y.component (some (.inr ij))⟫_ℂ).re)
    (A : Finset Modes) (u : Trial[m₀, k, A]) :
    let E := WeightedJet.inclusion (m₀ := m₀) (k := k + γ / 2) hs₀ le_rfl
    let J := WeightedJet.inclusion (m₀ := m₀) (s := s) (t := 1) (k := k + γ / 2)
      (l := k + 3 * m₀) hs (add_le_add (le_refl k) hm)
    C * (projectedPolynomialInput m₀ k A u).energy ≤
      c * (E (J u.val.val)).energy + M * projectedVelocityDamping A R hk u u := by
  intro E J
  let V := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 0) le_rfl
    (show k ≤ k + γ / 2 by linarith)
  have h := hCut (E (J u.val.val))
  have h₁ : V (E (J u.val.val)) = projectedPolynomialInput m₀ k A u := by
    have hE := WeightedJet.inclusion_comp_apply hs₀ hs le_rfl
      (add_le_add (le_refl k) hm) u.val.val
    have hV := WeightedJet.inclusion_comp_apply (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
      (show k ≤ k + γ / 2 by linarith) (add_le_add (le_refl k) hm) u.val.val
    exact (congrArg V hE).trans hV
  let X := E (J u.val.val)
  let S (z : WeightedJet 0 m₀ k) : ℝ :=
    let y := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk z)
    (⟪z.component none, y.component none⟫_ℂ +
      ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
        ⟪z.component (some (.inr ij)), y.component (some (.inr ij))⟫_ℂ).re
  let L (z : WeightedJet 0 m₀ k) : Prop := C * z.energy ≤ c * X.energy + M * S z
  have he : L (V X) = L (projectedPolynomialInput m₀ k A u) := congrArg L h₁
  have hBound : L (projectedPolynomialInput m₀ k A u) := he.mp h
  have hCutEq : projectedVelocityDamping A R hk u u = S (projectedPolynomialInput m₀ k A u) :=
    projectedVelocityDamping_diagonal A R hk u
  have hR : c * X.energy + M * projectedVelocityDamping A R hk u u =
      c * X.energy + M * S (projectedPolynomialInput m₀ k A u) :=
    congrArg (fun z => c * X.energy + M * z) hCutEq
  exact hBound.trans_eq hR.symm

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The continuous collision diagonal and the weighted cutoff absorption
give the pointwise estimate uniformly in the projection, viscosity and rate. -/
theorem projectedPolynomialForwardBound_of_collisionEnergy
    {K : CollisionKernel 3} {s γ k α β δ C : ℝ} {B m₀ : ℝ≥0}
    (hK : HasAngularTailBound K s B) (hfwd : IsForwardSupported K)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hw : 3 / 2 + max (4 + γ) (3 + γ + 2 * s) < k - 2 * (m₀ : ℝ))
    (hweight : (24 : ℝ) ≤ k - 2 * m₀ - (3 + γ) / 2)
    (hm : γ / 2 ≤ 3 * (m₀ : ℝ)) (hk₀ : 0 ≤ k - 2 * m₀)
    (hα : 0 < α) (hαeq : α = angularCosineLoss K 2 / 32) (hC : 0 ≤ C)
    (hEnergy : CollisionEnergyDissipationBound K hs₀.le γ k δ α β C m₀) :
    ProjectedPolynomialForwardBound K s γ k α β δ C m₀ hm hk₀ hs₀.le hs.le := by
  trace "forward bound stage 1"
  obtain ⟨D, _, hQ⟩ := exists_projected_polynomial_collision_le
    hK hfwd hk hkin hs₀ hs hγ hγ₁ hw hweight hm hα hαeq hEnergy
  trace "forward bound stage 2"
  have hα' : 0 < α / 8 := by positivity
  trace "forward bound stage 3"
  obtain ⟨R, M, hM, hCut⟩ := exists_weightedSpatialCutoff_absorption
    (C := 1 + C * (3 + δ) + D) hγ hα' hk₀
  trace "forward bound stage 4"
  refine ⟨R, M, hM, ?_⟩
  trace "forward bound stage 5"
  intro A hA hA₀ hr κ lam rate hκ hrate Q g G u hSame hReal hReal' hPos hδ f hVisc
  trace "forward bound stage 6"
  have h₁ := hQ A hA hA₀ Q g G u hSame hReal hReal' hPos hδ
  trace "forward bound stage 7"
  have h₂ := projected_cutoff_absorption_at_trial hs₀.le hs.le hγ hm R hk₀ hCut A u
  trace "forward bound stage 8"
  let cut : Trial[m₀, k, A] →L[ℝ] StrongDual ℝ Trial[m₀, k, A] :=
    projectedVelocityDamping A R hk₀
  let c := projectedCollisionSum A Q.form (g + maxwellianState 0 m₀ k) f f +
    projectedSource A Q (projectedPolynomialInput m₀ k A u) f
  let v := projectedViscosity (m₀ := m₀) (k := k) A lam f f
  have h₃ : projectedPolynomialRHS A hr κ lam M Q cut g u 0 u =
      c - (2 * κ) * v - M * cut u u :=
    @projectedPolynomialRHS_zero_source_diagonal K m₀ k κ lam M A hr Q cut g u
  trace "forward bound stage 9"
  have h := polynomial_forward_scalar hC
    (adjoint_energy_nonneg (projectedPolynomialInput m₀ k A u))
    hκ hVisc hrate hδ h₁ h₂ h₃
  trace "forward bound stage 10"
  exact h

end KineticTheory.Boltzmann.AMSY

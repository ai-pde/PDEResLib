import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.AdjointTestSpace
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedCutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedPairing
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedSobolev
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Energy.CollisionProfiles
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointCollisionForm
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.AdjointTestModes
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.FormOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollision
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.SpatialCollisionJetExtension

/-! # The real linear test space for the viscous transposition argument -/

open MeasureTheory Set Filter PDEResLib
open scoped NNReal ENNReal SchwartzMap InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The inner product space structure over `ℝ` on `WeightedJet.realSubmodule s m₀ k`. -/
local instance (s : ℝ) (m₀ : ℝ≥0) (k : ℝ) :
    InnerProductSpace ℝ (WeightedJet.realSubmodule s m₀ k) :=
  WeightedJet.realSubmoduleInnerProductSpace s m₀ k

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Λ" => (Fin 3 → ℤ)
/-- Complex Schwartz functions on `V`. -/
local notation "S" => 𝓢(V, ℂ)

/-- The real weighted jet space `WeightedJet.realSubmodule 1 m (w + 3 * m)`. -/
local notation "RJet(" m ", " w ")" => WeightedJet.realSubmodule 1 m (w + 3 * m)

/-- If `∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), p t`, then for almost every `t` with respect to
`volume.restrict (Icc (0 : ℝ) T)`, `p t`. -/
private theorem ae_Icc_of_ae_Ioo {T : ℝ} {p : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), p t) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), p t := by
  rwa [← restrict_Ioo_eq_restrict_Icc]

/-- The real test image with the two estimates required for transposition. -/
def AdjointTestSpace.HasEnergyBound {T : ℝ} {μ : Measure ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (κ : ℝ)
    (a : AdjointSeparatedTest T → ℝ → H → ℝ) (E₀ E₁ : AdjointTestSpace T → ℝ) : Prop :=
  ∃ (L : AdjointTestSpace T →ₗ[ℝ] Lp H 2 μ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    AdjointTestSpace.Represents L a ∧
    ∀ F : AdjointTestSpace T, E₀ F ≤ C₀ * ‖L F‖ ^ 2 ∧ κ * E₁ F ≤ C₁ * ‖L F‖ ^ 2

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The linear Riesz image of the finite real smooth tests controls both
the initial energy and the viscous norm over the whole time interval. -/
theorem exists_adjoint_testSpace_energy_bound {K : CollisionKernel 3}
    {s γ k T κ lam δ A₀ : ℝ} {B m₀ : ℝ≥0} (hK : HasAngularTailBound K s B)
    (hk : Measurable K.kin) (hs : s < 1) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hw : 9 / 2 < derivativeWeight m₀ k none)
    (hcoll : AdjointCollisionEnergyBound K s γ k δ A₀ m₀) (hA₀ : 0 ≤ A₀)
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hLam : ∀ a : SpatialDerivative, 1 + (derivativeWeight m₀ k a + 3 * m₀) ^ 2 ≤ lam)
    (g : ℝ → WeightedJet 0 m₀ k) (G : ℝ → WeightedJet s m₀ (k + γ / 2))
    (hgp : MemLp g 2 (volume.restrict (Ioo 0 T))) (hGp : MemLp G 2 (volume.restrict (Ioo 0 T)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ) :
    @AdjointTestSpace.HasEnergyBound T (volume.restrict (Ioo 0 T)) RJet(m₀, k)
      (RJet(m₀, k)).normedAddCommGroup
      (WeightedJet.realSubmoduleInnerProductSpace 1 m₀ (k + 3 * m₀)) κ
      (adjointGeneratorResidual (K := K) (T := T) κ lam g)
      (fun F => (F.realized 0 m₀ k 0).energy)
      (fun F => ∫ τ in 0..T, (F.realized 1 m₀ (k + 3 * m₀) τ).energy) := by
  have hImage := exists_adjoint_testSpace_image (κ := κ) (lam := lam)
    hK hk hs hγ hγ₁ hkin hw hgp
  unfold AdjointTestSpace.HasImage at hImage
  rcases hImage with ⟨L, hL⟩
  have hg' : ∀ᵐ t ∂volume.restrict (Icc 0 T), (g t).SameTopCoeffs (G t) ∧
      (G t).IsReal ∧ (g t).HasNonnegativeDensity ∧ ‖(g t).val‖ ≤ δ := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  obtain ⟨C, hC, hnorm⟩ :=
    exists_norm_sq_le_energy (s := 1) (k := k + 3 * m₀) (m₀ := m₀)
  let a (t : ℝ) := (2 * A₀) * (1 + ‖(g t).val‖ + (1 + ‖(G t).val‖) ^ 2)
  let M := ((2 * Real.exp (∫ τ in 0..T, a τ)) ^ 2 / (8 * κ)) * C
  have hM : 0 ≤ M := by unfold M; exact mul_nonneg (by positivity) (by linarith)
  refine ⟨L, M, M, hM, hM, hL, fun F => ?_⟩
  have h := ae_Icc_of_ae_Ioo ((hL F).mono fun t ht => ht (F.realizedViscous m₀ k t))
  have hb := F.energy_le_residual hK hk hs hγ hγ₁ hkin hw hcoll hA₀ hT hκ
    (by linarith : 0 ≤ C) hLam g G hgp hGp hg' (fun f => (hnorm f).2) (L F)
    (Lp.memLp (L F)) h
  exact hb

end KineticTheory.Boltzmann.AMSY

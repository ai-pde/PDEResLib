import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialForward
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.ProjectedPolynomial.GlobalPolynomialDerivative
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

/-! # Enlarging the common cutoff for the polynomial and Gaussian equations -/

open MeasureTheory PDEResLib
open scoped NNReal InnerProductSpace PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open scoped PhaseReal ProjectedSpace

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity space in dimension three. -/
local notation "W" => WeightedVelocitySpace 3
/-- The real trial space supported on the chosen finite Fourier set `realFiniteFourierSpace 1 m (k
+ 3 * m) A`. -/
local notation "Trial[" m "," k "," A "]" => realFiniteFourierSpace 1 m (k + 3 * m) A

/-- The norm of `(((R : ℝ) + 1)⁻¹ : ℝ) • v` equals `‖v‖ / ((R : ℝ) + 1)`. -/
private theorem norm_cutoff_argument (R : ℕ) (v : V) :
    ‖(((R : ℝ) + 1)⁻¹ : ℝ) • v‖ = ‖v‖ / ((R : ℝ) + 1) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

/-- A cutoff whose inner radius contains the old support dominates the old cutoff. -/
theorem cutoff_le_of_support_contained {R S : ℕ}
    (hRS : 2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1) (v : V) :
    Landau.cutoff R v ≤ Landau.cutoff S v := by
  by_cases h : ‖v‖ ≤ (S : ℝ) + 1
  · have hS : Landau.cutoff S v = 1 := by
      apply (Landau.cutoffBump 3).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_cutoff_argument]
      change ‖v‖ / ((S : ℝ) + 1) ≤ 1
      exact (div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using h)
    rw [hS]
    exact Landau.cutoff_le_one R v
  · have hR : Landau.cutoff R v = 0 := by
      apply (Landau.cutoffBump 3).zero_of_le_dist
      rw [dist_zero_right, norm_cutoff_argument]
      apply (le_div_iff₀ (by positivity)).2
      exact hRS.trans (le_of_lt (lt_of_not_ge h))
    rw [hR]
    exact Landau.cutoff_nonneg S v

/-- `fun v => Landau.cutoff R v * ‖f v‖ ^ 2` is integrable. -/
private theorem integrable_cutoff_norm_sq (R : ℕ) (f : Lp ℂ 2 (volume : Measure V)) :
    Integrable (fun v => Landau.cutoff R v * ‖f v‖ ^ 2) := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine hf.mono' (((Landau.contDiff_cutoff R).continuous.aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable f).norm.pow 2)) (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Landau.cutoff_nonneg _ _) (sq_nonneg _))]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (Landau.cutoff_le_one R v) (sq_nonneg ‖f v‖)

/-- If `2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1`, then `(⟪u, weightedVelocityCutoff R w u⟫_ℂ).re` is
bounded above by `(⟪u, weightedVelocityCutoff S w u⟫_ℂ).re`. -/
private theorem re_inner_weightedVelocityCutoff_le {R S : ℕ}
    (hRS : 2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1) (w : ℝ) (u : W w) :
    (⟪u, weightedVelocityCutoff R w u⟫_ℂ).re ≤ (⟪u, weightedVelocityCutoff S w u⟫_ℂ).re := by
  rw [re_inner_weightedVelocityCutoff, re_inner_weightedVelocityCutoff]
  let f := weightedL2Equiv 3 w u
  exact integral_mono (integrable_cutoff_norm_sq R f) (integrable_cutoff_norm_sq S f)
    (fun v => mul_le_mul_of_nonneg_right (cutoff_le_of_support_contained hRS v) (sq_nonneg _))

/-- If `2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1`, then `(⟪u, (weightedVelocityCutoff R w).compLpL 2 volume
u⟫_ℂ).re` is bounded above by `(⟪u, (weightedVelocityCutoff S w).compLpL 2 volume u⟫_ℂ).re`. -/
private theorem re_inner_phaseVelocityCutoff_le {R S : ℕ}
    (hRS : 2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1) (w : ℝ) (u : PhaseL2 0 w) :
    (⟪u, (weightedVelocityCutoff R w).compLpL 2 volume u⟫_ℂ).re ≤
      (⟪u, (weightedVelocityCutoff S w).compLpL 2 volume u⟫_ℂ).re := by
  let A := weightedVelocityCutoff R w
  let B := weightedVelocityCutoff S w
  let a := A.compLpL 2 volume u
  let b := B.compLpL 2 volume u
  have ha : Integrable (fun x => ⟪u x, a x⟫_ℂ) := L2.integrable_inner u a
  have hb : Integrable (fun x => ⟪u x, b x⟫_ℂ) := L2.integrable_inner u b
  change Complex.reCLM ⟪u, a⟫_ℂ ≤ Complex.reCLM ⟪u, b⟫_ℂ
  rw [L2.inner_def, L2.inner_def, ← Complex.reCLM.integral_comp_comm ha,
    ← Complex.reCLM.integral_comp_comm hb]
  refine integral_mono_ae (Complex.reCLM.integrable_comp ha)
    (Complex.reCLM.integrable_comp hb) ?_
  filter_upwards [A.coeFn_compLpL u, B.coeFn_compLpL u] with x hx hy
  change a x = A (u x) at hx
  change b x = B (u x) at hy
  change (⟪u x, a x⟫_ℂ).re ≤ (⟪u x, b x⟫_ℂ).re
  rw [hx, hy]
  exact re_inner_weightedVelocityCutoff_le hRS w (u x)

set_option maxHeartbeats 875000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Replacing the cutoff by one covering the old support increases the real
diagonal in the projected energy, so the forward damping is preserved. -/
theorem projectedVelocityDamping_diagonal_le_of_support {m₀ : ℝ≥0} {k : ℝ}
    (A : Finset (Fin 3 → ℤ)) {R S : ℕ} (hRS : 2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1)
    (hk : 0 ≤ k - 2 * m₀) (u : Trial[m₀, k, A]) :
    projectedVelocityDamping A R hk u u ≤ projectedVelocityDamping A S hk u u := by
  let I := WeightedJet.inclusion (m₀ := m₀) (s := 0) (t := 1) (k := k) (l := k + 3 * m₀)
    (by norm_num) (le_add_of_nonneg_right (by positivity))
  let z := I u.val.val
  let cut (A : ℕ) := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff A hk z)
  have h (a : SpatialDerivative) :
      (⟪z.component a, (cut R).component a⟫_ℂ).re ≤
        (⟪z.component a, (cut S).component a⟫_ℂ).re := by
    have hR := gaussianSpatialEmbedding_cutoff_component R hk z a
    have hS := gaussianSpatialEmbedding_cutoff_component S hk z a
    rw [show (cut R).component a = _ from hR, show (cut S).component a = _ from hS]
    exact re_inner_phaseVelocityCutoff_le hRS (derivativeWeight m₀ k a) (z.component a)
  let p (r : ℕ) : ℝ := (⟪z.component none, (cut r).component none⟫_ℂ +
    ∑ ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2},
      ⟪z.component (some (.inr ij)), (cut r).component (some (.inr ij))⟫_ℂ).re
  have he (r : ℕ) : projectedVelocityDamping A r hk u u = p r :=
    projectedVelocityDamping_diagonal A r hk u
  have hle : p R ≤ p S := by
    simp only [p, Complex.add_re, Complex.re_sum]
    exact add_le_add (h none) (Finset.sum_le_sum fun ij _ => h (some (.inr ij)))
  exact (he R).le.trans (hle.trans_eq (he S).symm)

set_option maxHeartbeats 775000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The forward polynomial diagonal improves under an enlargement of
the cutoff, allowing the choice in (E1) to meet the Gaussian damping threshold. -/
theorem projectedPolynomialRHS_diagonal_le_of_support {K : CollisionKernel 3}
    {m₀ : ℝ≥0} {k κ lam M : ℝ} (A : Finset (Fin 3 → ℤ)) {R S : ℕ}
    (hRS : 2 * ((R : ℝ) + 1) ≤ (S : ℝ) + 1) (hM : 0 ≤ M)
    (hk : 0 ≤ k - 2 * m₀) (hr : 1 ≤ 2 * (3 * (m₀ : ℝ)))
    (Q : ProjectedVelocityCollision K m₀ k)
    (g : WeightedJet 0 m₀ k) (u : Trial[m₀, k, A]) (source : StrongDual ℝ Trial[m₀, k, A]) :
    projectedPolynomialRHS A hr κ lam M Q (projectedVelocityDamping A S hk) g u source u ≤
      projectedPolynomialRHS A hr κ lam M Q (projectedVelocityDamping A R hk) g u source u := by
  have h := projectedVelocityDamping_diagonal_le_of_support A hRS hk u
  have hR := projectedPolynomialRHS_apply_expansion (κ := κ) (lam := lam) (M := M)
    A hr Q (projectedVelocityDamping A R hk) g u u source
  have hS := projectedPolynomialRHS_apply_expansion (κ := κ) (lam := lam) (M := M)
    A hr Q (projectedVelocityDamping A S hk) g u u source
  have hScaled := mul_le_mul_of_nonneg_left h hM
  have hmono (a b x y : ℝ) (hxy : x ≤ y) : a - y + b ≤ a - x + b := by linarith
  exact hS.le.trans ((hmono _ _ _ _ hScaled).trans_eq hR.symm)

end KineticTheory.Boltzmann.AMSY

import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalGaussianDampedMild
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Real
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Test
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Coercivity.WeightedMoment
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.UpperBounds.CommutatorExtension

/-! # Damped mild equation for the Gaussian summand in the spatial space -/

open MeasureTheory Set PDEResLib
open scoped Interval NNReal PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)
/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace

/-- If `A (L y) = C z`, then `A (a • L (x - y))` equals `A (a • L x) - a • C z`. -/
private theorem map_cutoff_sub {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Y →L[ℂ] Z) (L : X →L[ℂ] Y) (C : Z →L[ℂ] Z)
    (a : ℂ) (x y : X) (z : Z) (h : A (L y) = C z) :
    A (a • L (x - y)) = A (a • L x) - a • C z := by
  rw [L.map_sub, smul_sub, A.map_sub, A.map_smul a (L y), h]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian Volterra summand also solves the damped spatial mild
equation driven by the original polynomial solution. -/
theorem eqOn_spatial_volterra_mild_damped {m₀ : ℝ≥0} {k T M : ℝ}
    (S U : Modes → C0Semigroup ℂ G)
    (hS : ∀ n, (S n).IsBound 1 0) (hU : ∀ n, (U n).IsBound 1 0)
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (hT : 0 < T)
    (hGen : ∀ n, (U n).generator =
      C0Semigroup.addBounded (S n).generator (-((M : ℂ) • cutoffL2 R)))
    (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂) (hu : ContinuousOn u (Icc 0 T)) :
    let L := gaussianSpatialCutoff R hk
    let E := gaussianSpatialEmbedding m₀ k
    let F (t : ℝ) := (M : ℂ) • L (f t)
    let H (t : ℝ) := (M : ℂ) • L (f t - E (u t))
    IntegrableOn F (Ioo 0 T) →
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    EqOn u ((gaussianSpatialSemigroup U hU).mild 0 F) (Icc 0 T) := by
  intro L E F H hF hEq t ht
  let B : G →L[ℂ] G := (M : ℂ) • cutoffL2 R
  have hi := integrable_cutoffDuhamel (gaussianSpatialSemigroup U hU)
    (gaussianSpatialSemigroup_isBound U hU) ht.1 (hF.mono_set (Ioo_subset_Ioo_right ht.2))
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply torusModeCoeff_injective
  funext n
  let P := GaussianSpatialSpace.component a
  let A := (torusModeCoeff G n).comp P
  have hcut (w : G₂) : A (L (E w)) = cutoffL2 R (A w) := by
    change torusModeCoeff G n ((L (E w)).component a) = cutoffL2 R (A w)
    have hb := gaussianSpatialCutoff_gaussianSpatialEmbedding_component R hk w a
    exact (congrArg (torusModeCoeff G n) hb).trans
      (torusModeCoeff_compLpL (cutoffL2 R) n (w.component a))
  have hH (r : ℝ) : A (H r) = A (F r) - B (A (u r)) :=
    map_cutoff_sub A L (cutoffL2 R) (M : ℂ) (f r) (E (u r)) (A (u r)) (hcut (u r))
  have he (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      A (u τ) = (S n).mild 0 (fun r => A (H r)) τ :=
    (congrArg A (hEq τ hτ).2).trans
      (gaussianSpatialComponentMode_duhamel S hS a n H hτ.1 (hEq τ hτ).1)
  have hI : ∀ τ ∈ Icc 0 T,
      IntervalIntegrable (fun r => S n (τ - r) (A (F r) - B (A (u r)))) volume 0 τ := by
    intro τ hτ
    have hT' : IntegrableOn (fun r => A (F r) - B (A (u r))) (Ioo 0 T) :=
      (A.integrable_comp hF).sub (B.integrable_comp (A.integrable_comp
        (hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self)))
    exact integrable_cutoffDuhamel (S n) (hS n) hτ.1
      (hT'.mono_set (Ioo_subset_Ioo_right hτ.2))
  have hu' : ContinuousOn (fun r => A (u r)) (Icc 0 T) :=
    A.continuous.comp_continuousOn hu
  have hv (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      A (u τ) = ∫ r in (0 : ℝ)..τ, S n (τ - r) (A (F r) - B (A (u r))) := by
    rw [he τ hτ]
    simp only [C0Semigroup.mild, map_zero, zero_add, hH]
  have hmode := eqOn_volterra_mild_damped (S n) (U n) (hS n) (hU n) B (hGen n)
    hT (A.integrable_comp hF) hu' (fun τ hτ => ⟨hI τ hτ, hv τ hτ⟩) ht
  change A (u t) = A ((gaussianSpatialSemigroup U hU).mild 0 F t)
  refine hmode.trans ?_
  symm
  simp only [C0Semigroup.mild, map_zero, zero_add]
  dsimp only [A, P, ContinuousLinearMap.comp_apply]
  simpa only [C0Semigroup.mild, map_zero, zero_add] using
    gaussianSpatialComponentMode_duhamel U hU a n F ht.1 hi

end KineticTheory.Boltzmann.AMSY

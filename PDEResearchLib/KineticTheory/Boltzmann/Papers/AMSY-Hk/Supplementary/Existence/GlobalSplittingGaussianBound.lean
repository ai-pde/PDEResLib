import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.Construction
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Existence.GlobalGaussianDampedSpatial
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».GlobalExistence.Gaussian.DecayEstimate

/-! # Uniform bounds for the Volterra splitting on a finite horizon -/

open Filter MeasureTheory Set PDEResLib
open scoped NNReal Interval PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- The Gaussian velocity space in dimension three. -/
local notation "G" => GaussianVelocitySpace 3
/-- The spatial Gaussian Hilbert space. -/
local notation "G₂" => GaussianSpatialSpace
/-- Integer spatial Fourier frequencies on the three-torus. -/
local notation "Modes" => (Fin 3 → ℤ)

/-- If `t ≤ T` and `∀ᵐ r ∂volume.restrict (Ioo 0 T), p r`, then for almost every `r` with respect
to `volume.restrict (Ioc 0 t)`, `p r`. -/
private theorem ae_Ioc_of_ae_Ioo {T t : ℝ} {p : ℝ → Prop} (ht : t ≤ T)
    (h : ∀ᵐ r ∂volume.restrict (Ioo 0 T), p r) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), p r := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact h.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl))

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The damped version of (S2) bounds the Gaussian summand independently of the time horizon.
This comparison controls the background in (E1) before the polynomial equation is solved. -/
theorem norm_gaussianSpatialVolterra_le {m₀ : ℝ≥0} {k T M rate ρ : ℝ}
    (S U : Modes → C0Semigroup ℂ G)
    (hS : ∀ n, (S n).IsBound 1 0) (hU : ∀ n, (U n).IsBound 1 0)
    (hDecay : ∀ n, (U n).IsBound 1 (-rate)) (hrate : 0 < rate)
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (hT : 0 < T)
    (hGen : ∀ n, (U n).generator =
      C0Semigroup.addBounded (S n).generator (-((M : ℂ) • cutoffL2 R)))
    (f : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂)
    (hf : IntegrableOn f (Ioo 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hρ : 0 ≤ ρ) (hBound : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f t‖ ≤ ρ) :
    let L := (M : ℂ) • gaussianSpatialCutoff R hk
    let E := gaussianSpatialEmbedding m₀ k
    let H (t : ℝ) := L (f t - E (u t))
    (∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => gaussianSpatialSemigroup S hS (t - r) (H r)) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, gaussianSpatialSemigroup S hS (t - r) (H r)) →
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ (2 * ‖L‖ / rate) * ρ := by
  intro L E H hEq t ht
  let A := gaussianSpatialSemigroup U hU
  have hF : IntegrableOn (fun t => L (f t)) (Ioo 0 T) := L.integrable_comp hf
  have he := eqOn_spatial_volterra_mild_damped S U hS hU R hk hT hGen f u hu hF hEq ht
  have hi := integrable_cutoffDuhamel A (gaussianSpatialSemigroup_isBound U hU) ht.1
    (hF.mono_set (Ioo_subset_Ioo_right ht.2))
  have hb := norm_duhamel_le_of_decay A L ht.1 hrate
    (gaussianSpatialSemigroup_isBound_of_modes U hU hDecay) f
    (ae_Ioc_of_ae_Ioo ht.2 hBound) hi
  have hscalar (v : ℝ) : 2 * v * max 0 ρ / rate = 2 * v / rate * ρ := by
    rw [max_eq_right hρ]
    ring
  exact (congrArg norm he).le.trans (hb.trans_eq (hscalar ‖L‖))

/-- `Real.exp r * x` is bounded above by `y` if and only if `x` is bounded above by `Real.exp (-r)
* y`. -/
private theorem exp_mul_le_iff_le_exp_neg (x y r : ℝ) :
    Real.exp r * x ≤ y ↔ x ≤ Real.exp (-r) * y := by
  have h := (le_div_iff₀ (Real.exp_pos r) (a := x) (b := y)).symm
  simpa only [mul_comm x, div_eq_inv_mul, Real.exp_neg] using h

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Step C4 in the almost-everywhere form used by the finite-horizon closure.
The hydrodynamic moments of the full solution remove the Gaussian macroscopic term. -/
theorem ae_norm_gaussianSpatialEmbedding_le_of_splitting
    {m₀ : ℝ≥0} {k lam rate T : ℝ}
    (hk : (3 : ℝ) / 2 + 2 < derivativeWeight m₀ k none) (hlam : lam < rate)
    (S : C0Semigroup ℂ G₂)
    (hMicro : ∀ r ≥ 0, ‖((1 : G₂ →L[ℂ] G₂) - gaussianSpatialMacroProj).comp (S r)‖ ≤
      2 * Real.exp (-rate * r))
    (L : WeightedJet 0 m₀ k →L[ℂ] G₂) (p : ℝ → WeightedJet 0 m₀ k) (u : ℝ → G₂)
    (hZero : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (p t + gaussianSpatialEmbedding m₀ k (u t)).HasZeroHydroMoments)
    (hDuh : ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun r => S (t - r) (L (p r))) volume 0 t ∧
      u t = ∫ r in (0 : ℝ)..t, S (t - r) (L (p r))) :
    let B := ‖gaussianSpatialEmbedding m₀ k‖ * (2 * ‖L‖ / (rate - lam) + ‖weightedMacroPart hk‖)
    ∀ A ≥ 0, (∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖p t‖ ≤ Real.exp (-lam * t) * A) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ‖gaussianSpatialEmbedding m₀ k (u t)‖ ≤ B * (Real.exp (-lam * t) * A) := by
  intro B A hA hP
  let E := gaussianSpatialEmbedding m₀ k
  let D := 2 * ‖L‖ / (rate - lam) + ‖weightedMacroPart hk‖
  have hExp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Real.exp (lam * t) * ‖p t‖ ≤ A :=
    hP.mono fun t ht => (exp_mul_le_iff_le_exp_neg _ _ _).2 (by
      simpa only [neg_mul] using ht)
  filter_upwards [hExp, hZero, ae_restrict_mem measurableSet_Ioo] with t ht hz htT
  have hd := hDuh t (Ioo_subset_Icc_self htT)
  have hBt : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Real.exp (lam * r) * ‖p r‖ ≤ A :=
    ae_Ioc_of_ae_Ioo htT.2.le hExp
  have h : Real.exp (lam * t) * ‖u t‖ ≤ D * max 0 A :=
    exp_mul_norm_gaussianPart_le hk S htT.1.le hlam L hMicro p (u t) hz hBt ht hd.1 hd.2
  have hp : ‖u t‖ ≤ Real.exp (-(lam * t)) * (D * A) := by
    rw [max_eq_right hA] at h
    exact (exp_mul_le_iff_le_exp_neg _ _ _).1 h
  have hmul (v d e : ℝ) : v * (e * (d * A)) = v * d * (e * A) := by ring
  have hNeg : -(lam * t) = -lam * t := (neg_mul lam t).symm
  rw [hNeg] at hp
  change ‖E (u t)‖ ≤ (‖E‖ * D) * (Real.exp (-lam * t) * A)
  exact (E.le_opNorm (u t)).trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg E)).trans_eq
    (hmul ‖E‖ D (Real.exp (-lam * t))))

end KineticTheory.Boltzmann.AMSY

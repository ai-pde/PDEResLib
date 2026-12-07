import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalGaussianCutoff
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Existence.GlobalEnergyClosure
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spaces.RealStructure

/-! # The bounded velocity damping term in the polynomial equation -/

open MeasureTheory PDEResLib
open scoped InnerProductSpace NNReal SchwartzMap PDEResLib.TorusSobolev

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The weighted velocity space in dimension three. -/
local notation "W" => WeightedVelocitySpace 3

/-- Velocity localization as a bounded multiplier in each order-zero weighted
component. This is the damping multiplier of (S1). -/
def weightedVelocityCutoff (R : ℕ) (w : ℝ) : W w →L[ℂ] W w :=
  (weightedL2Equiv 3 w).symm.toLinearIsometry.toContinuousLinearMap ∘L
    cutoffL2 R ∘L (weightedL2Equiv 3 w).toLinearIsometry.toContinuousLinearMap

/-- `weightedL2Equiv 3 w (weightedVelocityCutoff R w u)` equals `cutoffL2 R (weightedL2Equiv 3 w
u)`. -/
@[simp] theorem weightedL2Equiv_weightedVelocityCutoff (R : ℕ) (w : ℝ) (u : W w) :
    weightedL2Equiv 3 w (weightedVelocityCutoff R w u) = cutoffL2 R (weightedL2Equiv 3 w u) := by
  simp [weightedVelocityCutoff]

/-- The cutoff used as damping is nonnegative in the weighted energy. -/
theorem re_inner_weightedVelocityCutoff (R : ℕ) (w : ℝ) (u : W w) :
    (⟪u, weightedVelocityCutoff R w u⟫_ℂ).re =
      ∫ v : V, Landau.cutoff R v * ‖weightedL2Equiv 3 w u v‖ ^ 2 := by
  rw [← (weightedL2Equiv 3 w).inner_map_map, weightedL2Equiv_weightedVelocityCutoff, L2.inner_def]
  let f := weightedL2Equiv 3 w u
  have hi : Integrable (fun v : V => ⟪f v, cutoffL2 R f v⟫_ℂ) volume :=
    L2.integrable_inner f (cutoffL2 R f)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [coeFn_cutoffL2 R f] with v hv
  change (⟪f v, cutoffL2 R f v⟫_ℂ).re = _
  rw [hv, RCLike.inner_apply]
  have hm : (Landau.cutoff R v : ℂ) * f v * star (f v) =
      (Landau.cutoff R v : ℂ) * (f v * star (f v)) := mul_assoc _ _ _
  change ((Landau.cutoff R v : ℂ) * f v * star (f v)).re = _
  rw [hm]
  change ((Landau.cutoff R v : ℂ) * (f v * (starRingEnd ℂ) (f v))).re = _
  rw [Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- `(⟪u, weightedVelocityCutoff R w u⟫_ℂ).re` is nonnegative. -/
theorem re_inner_weightedVelocityCutoff_nonneg (R : ℕ) (w : ℝ) (u : W w) :
    0 ≤ (⟪u, weightedVelocityCutoff R w u⟫_ℂ).re := by
  rw [re_inner_weightedVelocityCutoff]
  exact integral_nonneg fun _ => mul_nonneg (Landau.cutoff_nonneg _ _) (sq_nonneg _)

/-- `velocityRepresentative (weightedVelocityCutoff R w u)` agrees with the map `fun v =>
(Landau.cutoff R v : ℂ) * velocityRepresentative u v` almost everywhere with respect to `volume`.
-/
private theorem ae_velocityRepresentative_weightedVelocityCutoff (R : ℕ) (w : ℝ) (u : W w) :
    velocityRepresentative (weightedVelocityCutoff R w u) =ᵐ[volume]
      fun v => (Landau.cutoff R v : ℂ) * velocityRepresentative u v := by
  have he : BesselPotentialSpace.besselLp (weightedVelocityCutoff R w u).toBessel =
      cutoffL2 R (weightedL2Equiv 3 w u) :=
    weightedL2Equiv_weightedVelocityCutoff R w u
  filter_upwards [coeFn_cutoffL2 R (weightedL2Equiv 3 w u)] with v hv
  simp only [velocityRepresentative, he, hv]
  change bracketWeight (-w) v * ((Landau.cutoff R v : ℂ) * weightedL2Equiv 3 w u v) =
    (Landau.cutoff R v : ℂ) * (bracketWeight (-w) v * weightedL2Equiv 3 w u v)
  exact mul_left_comm _ _ _

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The injection of the localized Gaussian source back to the polynomial
space gives exactly the velocity damping multiplier in each spatial component. -/
theorem gaussianSpatialEmbedding_cutoff_component {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) (f : WeightedJet 0 m₀ k) (a : SpatialDerivative) :
    (gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)).component a =
      (weightedVelocityCutoff R (derivativeWeight m₀ k a)).compLpL 2 volume (f.component a) := by
  let w := derivativeWeight m₀ k a
  let L := weightedVelocityCutoff R w
  apply Lp.ext
  filter_upwards [ae_gaussianSpatialEmbedding_cutoff R hk f a,
    L.coeFn_compLpL (f.component a)] with x hx hL
  rw [hL]
  apply WeightedBesselPotentialSpace.toDistribution_injective
  ext φ
  rw [toDistribution_apply_eq_integral_velocityRepresentative,
    toDistribution_apply_eq_integral_velocityRepresentative]
  exact integral_congr_ae ((hx.trans (ae_velocityRepresentative_weightedVelocityCutoff R w
    (f.component a x)).symm).mono fun _ h => congrArg (φ _ * ·) h)

/-- For almost every `v : V` with respect to `volume`, the squared norm of `weightedL2Equiv 3 w u
v` equals `bracket v ^ (2 * w) * ‖velocityRepresentative u v‖ ^ 2`. -/
private theorem ae_norm_weightedL2Equiv_sq {w : ℝ} (u : W w) :
    ∀ᵐ v : V ∂volume,
      ‖weightedL2Equiv 3 w u v‖ ^ 2 = bracket v ^ (2 * w) * ‖velocityRepresentative u v‖ ^ 2 := by
  refine ae_of_all _ fun v => ?_
  change ‖weightedL2Equiv 3 w u v‖ ^ 2 =
    bracket v ^ (2 * w) * ‖bracketWeight (-w) v * weightedL2Equiv 3 w u v‖ ^ 2
  have hw : (bracket v ^ (-w)) ^ (2 : ℕ) = bracket v ^ (-w * 2) := by
    rw [← Real.rpow_natCast (bracket v ^ (-w)) 2, ← Real.rpow_mul (bracket_pos v).le]
    norm_cast
  rw [norm_mul, mul_pow, bracketWeight_eq, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _), hw]
  rw [← mul_assoc (bracket v ^ (2 * w)), ← Real.rpow_add (bracket_pos v)]
  rw [show 2 * w + -w * 2 = 0 by ring, Real.rpow_zero, one_mul]

set_option maxHeartbeats 900000 in
/-- The hard-potential damping and compact cutoff together absorb the
order-zero growth term in each polynomial velocity component. -/
theorem exists_weightedVelocityCutoff_absorption {γ c C : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) :
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ {w : ℝ} (u : W (w + γ / 2)),
      let z := WeightedBesselPotentialSpace.inclusionWeight ℂ
        (show w ≤ w + γ / 2 by linarith) u
      C * ‖z‖ ^ 2 ≤
        c * ‖u‖ ^ 2 + M * (⟪z, weightedVelocityCutoff R w z⟫_ℂ).re := by
  obtain ⟨R, M, hM, hB⟩ := exists_velocity_cutoff_absorption (C := C) hγ hc
  refine ⟨R, M, hM, fun {w} u => ?_⟩
  let z := WeightedBesselPotentialSpace.inclusionWeight ℂ
    (show w ≤ w + γ / 2 by linarith) u
  let f := weightedL2Equiv 3 w z
  let g := weightedL2Equiv 3 (w + γ / 2) u
  have hr := velocityRepresentative_congr z u
    (WeightedBesselPotentialSpace.toDistribution_inclusionWeight _ _)
  have hweight : ∀ᵐ v : V ∂volume, bracket v ^ γ * ‖f v‖ ^ 2 = ‖g v‖ ^ 2 := by
    filter_upwards [hr, ae_norm_weightedL2Equiv_sq z, ae_norm_weightedL2Equiv_sq u]
      with v hv hf hg
    change bracket v ^ γ * ‖weightedL2Equiv 3 w z v‖ ^ 2 =
      ‖weightedL2Equiv 3 (w + γ / 2) u v‖ ^ 2
    rw [hf, hg, hv, ← mul_assoc, ← Real.rpow_add (bracket_pos v)]
    congr 2
    ring
  have hf : Integrable (fun v => ‖f v‖ ^ 2) := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hg : Integrable (fun v => ‖g v‖ ^ 2) := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hCut : Integrable (fun v => Landau.cutoff R v * ‖f v‖ ^ 2) := by
    refine hf.mono'
      (((Landau.contDiff_cutoff R).continuous.aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Landau.cutoff_nonneg _ _) (sq_nonneg _))]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Landau.cutoff_le_one _ _) (sq_nonneg ‖f v‖)
  have h := integral_mono_ae (hf.const_mul C) ((hg.const_mul c).add (hCut.const_mul M))
    (hweight.mono fun v hv => by
      change C * ‖f v‖ ^ 2 ≤ c * ‖g v‖ ^ 2 + M * (Landau.cutoff R v * ‖f v‖ ^ 2)
      rw [← hv]
      exact (mul_le_mul_of_nonneg_right (hB v) (sq_nonneg ‖f v‖)).trans_eq (by ring))
  change (∫ v, C * ‖f v‖ ^ 2) ≤
    ∫ v, c * ‖g v‖ ^ 2 + M * (Landau.cutoff R v * ‖f v‖ ^ 2) at h
  rw [integral_add (hg.const_mul c) (hCut.const_mul M), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  have hf' : (∫ v, ‖f v‖ ^ 2) = ‖z‖ ^ 2 := by
    rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp f),
      ← Lp.norm_def, (weightedL2Equiv 3 w).norm_map]
  have hg' : (∫ v, ‖g v‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp g),
      ← Lp.norm_def, (weightedL2Equiv 3 (w + γ / 2)).norm_map]
  change C * ‖z‖ ^ 2 ≤ c * ‖u‖ ^ 2 + M * (⟪z, weightedVelocityCutoff R w z⟫_ℂ).re
  rw [re_inner_weightedVelocityCutoff]
  exact hf' ▸ hg' ▸ h

/-- The squared norm of the embedded path can be absorbed into its original norm and a localized
quadratic form. -/
private theorem lp_cutoff_absorption
    {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ν : Measure X} (J : E →L[ℂ] F) (K : F →L[ℂ] F) {C c M : ℝ}
    (h : ∀ u, C * ‖J u‖ ^ 2 ≤ c * ‖u‖ ^ 2 + M * (⟪J u, K (J u)⟫_ℂ).re)
    (u : Lp E 2 ν) :
    let z := J.compLpL 2 ν u
    C * ‖z‖ ^ 2 ≤ c * ‖u‖ ^ 2 + M * (⟪z, K.compLpL 2 ν z⟫_ℂ).re := by
  intro z
  let y := K.compLpL 2 ν z
  have hu : Integrable (fun x => ‖u x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hz : Integrable (fun x => ‖z x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  have hy : Integrable (fun x => ⟪z x, y x⟫_ℂ) ν := L2.integrable_inner z y
  have hyR : Integrable (fun x => (⟪z x, y x⟫_ℂ).re) ν := Complex.reCLM.integrable_comp hy
  have he : (∫ x, C * ‖z x‖ ^ 2 ∂ν) ≤ ∫ x, c * ‖u x‖ ^ 2 + M * (⟪z x, y x⟫_ℂ).re ∂ν := by
    refine integral_mono_ae (hz.const_mul C) ((hu.const_mul c).add (hyR.const_mul M)) ?_
    filter_upwards [J.coeFn_compLpL u, K.coeFn_compLpL z] with x hx hk
    change z x = J (u x) at hx
    change y x = K (z x) at hk
    rw [hk, hx]
    exact h (u x)
  rw [integral_add (hu.const_mul c) (hyR.const_mul M), integral_const_mul,
    integral_const_mul, integral_const_mul] at he
  rw [L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp z),
    L2Convergence.integral_norm_sq_eq_sq_toReal_eLpNorm_two (Lp.memLp u), ← Lp.norm_def,
    ← Lp.norm_def] at he
  have hI : (∫ x, (⟪z x, y x⟫_ℂ).re ∂ν) = (⟪z, y⟫_ℂ).re := by
    change (∫ x, Complex.reCLM ⟪z x, y x⟫_ℂ ∂ν) = Complex.reCLM ⟪z, y⟫_ℂ
    rw [Complex.reCLM.integral_comp_comm hy, L2.inner_def]
  rw [hI] at he
  exact he

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The velocity cutoff absorption used in (E1) also holds after
integrating in space, with the same cutoff for every derivative weight. -/
theorem exists_phaseVelocityCutoff_absorption {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ R : ℕ, ∃ M > (0 : ℝ), ∀ {w : ℝ} (u : PhaseL2 0 (w + γ / 2)),
      let J := WeightedBesselPotentialSpace.inclusionWeight ℂ
        (show w ≤ w + γ / 2 by linarith)
      let z := J.compLpL 2 volume u
      C * ‖z‖ ^ 2 ≤ c * ‖u‖ ^ 2 +
        M * (⟪z, (weightedVelocityCutoff R w).compLpL 2 volume z⟫_ℂ).re := by
  obtain ⟨R, M, hM, hB⟩ := exists_weightedVelocityCutoff_absorption (C := C) hγ hc
  refine ⟨R, M, hM, fun {w} u => ?_⟩
  intro J z
  exact lp_cutoff_absorption J (weightedVelocityCutoff R w) (fun u => hB u) u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The velocity damping multiplier sends real weighted distributions to
real weighted distributions. -/
theorem gaussianEmbeddedCutoff_isReal {m₀ : ℝ≥0} {k : ℝ}
    (R : ℕ) (hk : 0 ≤ k - 2 * m₀) {f : WeightedJet 0 m₀ k} (hf : f.IsReal) :
    (gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)).IsReal := by
  intro a
  let u := gaussianSpatialEmbedding m₀ k (gaussianSpatialCutoff R hk f)
  filter_upwards [hf a, ae_gaussianSpatialEmbedding_cutoff R hk f a] with x hx hu
  apply temperedConjugation_eq_self_iff.1
  ext φ
  simp only [temperedConjugation_apply, toDistribution_apply_eq_integral_velocityRepresentative]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [hu, ae_velocityRepresentative_im_eq_zero (f.component a x) hx]
    with v hv hR
  simp only [hv, SchwartzMap.conjCLM_apply, map_mul, Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) ((starRingEnd ℂ) (φ v)) = φ v from star_star _,
    show (starRingEnd ℂ) (velocityRepresentative (f.component a x) v) =
      velocityRepresentative (f.component a x) v from Complex.conj_eq_iff_im.mpr hR]

end KineticTheory.Boltzmann.AMSY

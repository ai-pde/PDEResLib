import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.MeasurableVelocity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.WeightedGraphField

/-! # Weighted Sobolev tests from the phase collision graph -/

open Filter MeasureTheory PDEResLib Set
open scoped ContDiff ENNReal SchwartzMap Topology

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA NonCutoff

local notation "V" => Vel 3
local notation "D" => VelocityDissipationSpace
local notation "W" => PlainCollisionGraph
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V

theorem weightedSobolevToL2_real_injective {a w : ℝ} (ha : 0 ≤ a) :
    Function.Injective (fun U : Hᵣ a w => weightedSobolevToL2 ha U.1) := by
  intro U Z hz
  apply Subtype.ext
  apply (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a w 2).injective
  exact BesselPotentialSpace.toL2_injective ha hz

/-- Applying the phase weight to a velocity graph section gives a linear test
with the spatial decay needed to integrate the collision pairing. -/
theorem exists_weightedVelocityGraphTest {K : CollisionKernel 3} {s γ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ) (α ℓ : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ),
      (∀ x d, ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖d‖) ∧
      ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2 - ℓ) *
          (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ)) := by
  obtain ⟨A, hA, h⟩ := exists_weightedSobolev_test_of_collisionEnergy hK α ℓ hα
  choose R hR hN using fun (x : V) (d : D K) =>
    h x d.measurable_toL2 d.finite_dissipation
  let L := weightedSobolevToL2 (ℓ := γ / 2 - ℓ) hK.s_pos.le
  let R' (x : V) : D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ) :=
    { toFun := R x
      map_add' := fun d e => by
        apply weightedSobolevToL2_real_injective hK.s_pos.le
        change L (R x (d + e)).1 = L ((R x d).1 + (R x e).1)
        rw [map_add]
        apply Lp.ext
        filter_upwards [hR x (d + e), hR x d, hR x e, Lp.coeFn_add (L (R x d).1)
          (L (R x e).1), Lp.coeFn_add d.toL2 e.toL2] with v hde hd he hsum huv
        rw [hde, hsum, Pi.add_apply, hd, he, ← Complex.ofReal_add, Complex.ofReal_inj]
        change _ * (_ * (d.toL2 + e.toL2) v) = _
        rw [huv, Pi.add_apply, mul_add, mul_add]
      map_smul' := fun r d => by
        apply weightedSobolevToL2_real_injective hK.s_pos.le
        change L (R x (r • d)).1 = L ((r : ℂ) • (R x d).1)
        rw [map_smul]
        apply Lp.ext
        filter_upwards [hR x (r • d), hR x d, Lp.coeFn_smul (r : ℂ) (L (R x d).1),
          Lp.coeFn_smul r d.toL2] with v hrd hd hmul huv
        rw [hrd, hmul, Pi.smul_apply, hd, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
        change _ * (_ * (r • d.toL2) v) = _
        rw [huv, Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨√A.toReal, Real.sqrt_nonneg _, R', fun x d => ?_, hR⟩
  have he : nonIsotropicEnergy K (d.toL2 : V → ℝ) = ‖d.1.snd‖ₑ ^ 2 := by
    rw [← d.collisionRoot_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hd : ‖d.1.snd‖ₑ ≤ ‖d‖ₑ := WithLp.enorm_snd_le _ _
  have hn : ‖R x d‖ₑ ^ 2 ≤ A * ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * ‖d‖ₑ ^ 2 :=
    (hN x d).trans (by
    rw [he]
    exact mul_le_mul_right (pow_le_pow_left' hd 2) _)
  have hle := ENNReal.toReal_mono (by finiteness) hn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (bracket_rpow_nonneg _ _), toReal_enorm] at hle
  apply le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (bracket_rpow_nonneg _ _)) (norm_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hle

/-- The section isometry keeps the phase representative in its velocity L² coordinate. -/
theorem ae_plainGraphSections_toL2 {K : CollisionKernel 3} (h : W K) :
    ∀ᵐ x ∂(volume : Measure V),
      (((plainGraphSections K h) x).toL2 : V → ℝ) =ᵐ[volume]
        fun v => (plainFieldL2 K h : Phase → ℝ) (x, v) := by
  have h₂ : MemLp h.toEnergy.representative 2 volume := by
    rw [← plainFieldL2_representative]
    exact Lp.memLp _
  have hD : sliceDissipation K h.toEnergy.representative ≠ ⊤ := by
    rw [sliceDissipation_plainRepresentative]
    finiteness
  filter_upwards [plainGraphSections_ae h, ae_velocitySlice_toL2_ae_eq h₂
    (memLp_sliceCollisionVector_of_sliceDissipation (measurable_plainRepresentative h) hD)]
    with x hx he
  rw [hx]
  exact he.trans (EventuallyEq.of_eq
    (congrArg (fun f v => f (x, v)) (plainFieldL2_representative h).symm))

/-- The weighted velocity tests of any phase graph element are measurable in position. -/
theorem aestronglyMeasurable_weightedGraphTest {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hs : 0 ≤ s) {weight : Phase → ℝ} (hweight : Measurable weight)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, (weightedSobolevToL2 hs (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (weight (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (h : W K) :
    AEStronglyMeasurable (fun x => R x ((plainGraphSections K h) x)) volume := by
  let f (z : V × V) := weight z * (plainFieldL2 K h : Phase → ℝ) z
  have hf : Measurable f := hweight.mul
    (Lp.stronglyMeasurable (plainFieldL2 K h)).measurable
  obtain ⟨U, hm, hU⟩ := exists_aestronglyMeasurable_weightedVelocityField hf hs
    (w := γ / 2 - ℓ) (μ := volume)
  refine hm.congr ?_
  filter_upwards [ae_plainGraphSections_toL2 h] with x hx
  apply hU x
  exact (hR x _).trans (hx.mono fun v hv => by simp [f, hv])

private theorem hasCompactSupport_coreVelocity (φ : smoothCollisionCore) (x : V) :
    HasCompactSupport (fun v : V => φ.1 (x, v)) := by
  let J (v : V) : Phase := (x, v)
  exact φ.2.2.comp_isClosedEmbedding
    ⟨isEmbedding_prodMkRight x, by
      rw [show Set.range J = {x} ×ˢ Set.univ by simp [J, Set.singleton_prod]]
      exact isClosed_singleton.prod isClosed_univ⟩

/-- A slice of the weighted compact phase core is a compact velocity Schwartz test. -/
def weightedCoreVelocityTest {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight)
    (φ : smoothCollisionCore) (x : V) : 𝓢(V, ℝ) :=
  let J (v : V) : Phase := (x, v)
  (hasCompactSupport_coreVelocity φ x).mul_left.toSchwartzMap
    (((hweight).comp (by fun_prop : ContDiff ℝ ∞ J)).mul
      (φ.2.1.comp (by fun_prop : ContDiff ℝ ∞ J)))

theorem weightedCoreVelocityTest_apply {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight)
    (φ : smoothCollisionCore) (x v : V) :
    weightedCoreVelocityTest hweight φ x v = weight (x, v) * φ.1 (x, v) := rfl

theorem hasCompactSupport_weightedCoreVelocityTest {weight : Phase → ℝ}
    (hweight : ContDiff ℝ ∞ weight)
    (φ : smoothCollisionCore) (x : V) :
    HasCompactSupport (weightedCoreVelocityTest hweight φ x : V → ℝ) :=
  (hasCompactSupport_coreVelocity φ x).mul_left

/-- On the compact phase core, the graph test agrees with the original weighted Schwartz slice. -/
theorem ae_weightedVelocityGraphTest_smoothGraphLinear {K : CollisionKernel 3} {s γ ℓ : ℝ}
    (hK : IsPowerLawNonCutoff K s γ)
    {weight : Phase → ℝ} (hweight : ContDiff ℝ ∞ weight) (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, (weightedSobolevToL2 hK.s_pos.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (weight (x, v) * d.toL2 v) : ℝ) : ℂ)))
    (φ : smoothCollisionCore) :
    ∀ᵐ x ∂(volume : Measure V),
      R x ((plainGraphSections K (hK.smoothGraphLinear 0 0 0 φ)) x) =
        WeightedBesselPotentialSpace.ofRealSchwartzₗ s (γ / 2 - ℓ)
          (weightedCoreVelocityTest hweight φ x) := by
  let h := hK.smoothGraphLinear 0 0 0 φ
  have hp : (plainFieldL2 K h : Phase → ℝ) =ᵐ[volume] φ.1 := by
    rw [plainFieldL2_representative]
    exact (hK.smoothGraphLinear_spec 0 0 0 φ).1
  filter_upwards [ae_plainGraphSections_toL2 h, Measure.ae_ae_of_ae_prod hp] with x hx hφ
  apply weightedSobolevToL2_real_injective hK.s_pos.le
  apply Lp.ext
  filter_upwards [hR x ((plainGraphSections K h) x), hx.trans hφ,
    weightedSobolevToL2_ofSchwartz_ae (ℓ := γ / 2 - ℓ) hK.s_pos.le
      (weightedCoreVelocityTest hweight φ x)] with v hrv hv hu
  rw [hrv, hv]
  exact (hu.trans (by rw [weightedCoreVelocityTest_apply])).symm

end KineticTheory.Boltzmann.AMUXY.ARMA

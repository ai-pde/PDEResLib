import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.VelocityLocalization
import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.KineticBlocks.SchwartzRelativePower
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.RadialSymmetryFourierInverse

/-!
# Velocity reconstruction by finite localized sums

The angular cutoff may be removed from a finite velocity decomposition
before taking the limit over physical blocks.
-/

open MeasureTheory Filter
open scoped NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ} [NeZero d]

set_option maxHeartbeats 600000 in
/-- Remove the angular cutoff first in (2.1), then remove the two
velocity truncations. The weighted moment is the one for the full
non-cutoff weak form. -/
theorem tendsto_velocityInteractionPartialSum_angular_first
    (χ : Besov.Cutoff (Vel d))
    (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {K : CollisionKernel d} (hK : HasFiniteMomentumTransfer K)
    (hk : Measurable K.kin) (hfwd : NonCutoff.IsForwardSupported K)
    {g H : Vel d → ℝ} (hg : AEStronglyMeasurable g) (hH : AEStronglyMeasurable H)
    (T : 𝓢(Vel d, ℂ))
    (hgh : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 * K.kin ‖p.1 - p.2‖)
      (volume.prod volume))
    (hI : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (K.kin ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2))))) :
    ∃ S : ℕ → ℂ,
      (∀ n, Tendsto (fun ε => velocityInteractionPartialSum χ (K.angularTruncation ε) g H T n)
        (𝓝[>] 0) (𝓝 (S n))) ∧ Tendsto S atTop (𝓝 (weakCollision K g H T)) := by
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e : Vel d := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  let A (n : ℕ) (r : ℝ) := χ.low n (r • e)
  let B (n : ℕ) := χ.low n
  have hA (n : ℕ) : Measurable (A n) :=
    (χ.contDiff_low n).continuous.measurable.comp (measurable_id.smul_const _)
  have hB (n : ℕ) : Measurable (B n) := (χ.contDiff_low n).continuous.measurable
  have hrad (n : ℕ) (z : Vel d) : A n ‖z‖ = B n z := by
    change χ.low n (‖z‖ • e) = χ.low n z
    unfold Besov.Cutoff.low
    apply RadialFourier.apply_eq_of_norm_eq _ hχ
    simp [norm_smul, he]
  obtain ⟨M, hM, hb⟩ := χ.exists_norm_low_le
  refine ⟨fun n => signedWeakCollision K (A n * K.kin) (B n * g) H T, ?_, ?_⟩
  · intro n
    have hI' : Integrable (fun p : Vel d × Vel d => (B n * g) p.2 * H p.1 *
        ((A n * K.kin) ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
          remainderWeight K.angularKernel (p.1 - p.2)))) := by
      let P (p : Vel d × Vel d) := (B n p.2 * A n ‖p.1 - p.2‖)
      have hm : Measurable P := ((hB n).comp measurable_snd).mul
        ((hA n).comp (measurable_fst.sub measurable_snd).norm)
      refine (hI.mul_bdd hm.aestronglyMeasurable (c := M ^ 2) (ae_of_all _ fun p => ?_)).congr ?_
      · change ‖B n p.2 * A n ‖p.1 - p.2‖‖ ≤ M ^ 2
        rw [norm_mul, pow_two]
        exact mul_le_mul (hb n _) (hb n _) (norm_nonneg _) hM
      · filter_upwards with p
        simp only [P, Pi.mul_apply]
        ring
    have ht := tendsto_signedWeakCollision_angularTruncation_with_schwartz_test hK
      ((hA n).mul hk) ((hB n).aemeasurable.mul hg.aemeasurable) hH.aemeasurable T hI'
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let K' := K.angularTruncation ε
    let μ : Measure ((Vel d × Vel d) × Metric.sphere (0 : Vel d) 1) :=
      (volume.prod volume).prod (sphereMeasure d)
    have hF : Integrable (cutoffCollisionDensity K' g H (T : Vel d → ℂ)) μ :=
      integrable_cutoffCollisionDensity (K.isGradCutoff_angularTruncation hK hε)
        (K.measurable_angularTruncation_ang hK.measurable_ang ε)
        (hk.comp measurable_norm).aestronglyMeasurable hg hH hgh
        T.continuous.stronglyMeasurable (SchwartzMap.norm_le_seminorm ℝ T)
    let D (x : (Vel d × Vel d) × Metric.sphere (0 : Vel d) 1) :=
      (χ.low n (x.1.1 - x.1.2) * χ.low n x.1.2) • cutoffCollisionDensity K' g H (T : Vel d → ℂ) x
    let c (x : (Vel d × Vel d) × Metric.sphere (0 : Vel d) 1) : ℝ :=
      χ.low n (x.1.1 - x.1.2) * χ.low n x.1.2
    have hm : Measurable c :=
      ((hB n).comp (measurable_fst.fst.sub measurable_fst.snd)).mul
        ((hB n).comp measurable_fst.snd)
    have hbc (x : (Vel d × Vel d) × Metric.sphere (0 : Vel d) 1) : ‖c x‖ ≤ M ^ 2 := by
      dsimp only [c]
      rw [norm_mul, pow_two]
      exact mul_le_mul (hb n _) (hb n _) (norm_nonneg _) hM
    have hD : Integrable D μ :=
      hF.bdd_smul (φ := c) (M ^ 2) hm.aestronglyMeasurable (ae_of_all _ hbc)
    have hfin := integral_low_mul_eq_sum_velocityLocalizedCollisionDensity χ K'
      (hfwd.angularTruncation ε) g H (T : Vel d → ℂ) hF n
    change Cutoff.signedWeakCollision K' (A n * K.kin) (B n * g) H T =
      velocityInteractionPartialSum χ K' g H T n
    unfold velocityInteractionPartialSum
    rw [Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ
      (velocityInteraction a.1 a.2)), Finset.product_eq_sprod, Finset.sum_product]
    refine Eq.trans ?_ hfin
    rw [← integral_integral_integral_eq_integral_prod hD, Cutoff.signedWeakCollision]
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    have hkin : K'.kin ‖v - vs‖ = K.kin ‖v - vs‖ := rfl
    simp only [Pi.mul_apply, D, cutoffCollisionDensity, hrad, B, smul_smul]
    rw [K'.B_eq_kin_mul_angularKernel_B, hkin]
    congr 1
    ring
  · rw [weakCollision_eq_signedWeakCollision]
    apply tendsto_signedWeakCollision_mul_of_tendsto_one hK hk hg.aemeasurable hH.aemeasurable T
      hI hA hB (fun n r => hb n (r • e)) hb
    · intro r
      exact tendsto_const_nhds.congr' <| (χ.eventually_low_eq_one (r • e)).mono fun _ h => h.symm
    · intro v
      exact tendsto_const_nhds.congr' <| (χ.eventually_low_eq_one v).mono fun _ h => h.symm

/-- Schwartz inputs supply the relative-velocity moments for a power kinetic factor. -/
theorem NonCutoff.HasAngularTailBound.integrable_schwartz_remainderWeight_rpow
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (hkin : ∀ r ≥ 0, Φ r = r ^ γ) (g H : 𝓢(Vel d, ℝ)) :
    Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2)))) (volume.prod volume) := by
  have hr (p : Vel d × Vel d) : Φ ‖p.1 - p.2‖ = ‖p.1 - p.2‖ ^ γ :=
    hkin _ (norm_nonneg _)
  have hi {a : ℝ} (ha : -(d : ℝ) < a) :=
    PDEResLib.integrable_schwartz_mul_schwartz_relative_rpow g H
      (by simpa only [finrank_euclideanSpace_fin] using ha)
  have hm : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (Φ ‖p.1 - p.2‖ * (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
    refine ((hi (a := γ + 1) (by linarith)).add (hi (a := γ + 2 * s) (by linarith))).congr ?_
    have hdiag : ∀ᵐ p : Vel d × Vel d ∂(volume.prod volume), p.1 - p.2 ≠ 0 := by
      have he := measurePreserving_prod_sub_swap (volume : Measure (Vel d)) volume
      exact (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae
        (Measure.ae_ne (volume : Measure (Vel d)) 0)
    filter_upwards [hdiag] with p hne
    simp only [hr, Pi.add_apply, Real.rpow_add (norm_pos_iff.mpr hne), Real.rpow_one]
    ring
  exact h.integrable_signed_remainderWeight_of_moment hd hs hΦ
    g.continuous.measurable.aemeasurable H.continuous.measurable.aemeasurable hm

/-- The velocity reconstruction for a power kinetic factor on the
Schwartz core. Local integrability of the original power suffices. -/
theorem NonCutoff.HasAngularTailBound.tendsto_velocityInteractionPartialSum_rpow
    (χ : Besov.Cutoff (Vel d))
    (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hfwd : NonCutoff.IsForwardSupported K)
    (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    ∃ S : ℕ → ℂ,
      (∀ n, Tendsto (fun ε => velocityInteractionPartialSum χ (K.angularTruncation ε) g H T n)
        (𝓝[>] 0) (𝓝 (S n))) ∧ Tendsto S atTop (𝓝 (weakCollision K g H T)) := by
  have hr (p : Vel d × Vel d) : K.kin ‖p.1 - p.2‖ = ‖p.1 - p.2‖ ^ γ :=
    hkin _ (norm_nonneg _)
  have hi {a : ℝ} (ha : -(d : ℝ) < a) :=
    PDEResLib.integrable_schwartz_mul_schwartz_relative_rpow g H
      (by simpa only [finrank_euclideanSpace_fin] using ha)
  have hg : AEStronglyMeasurable (g : Vel d → ℝ) volume :=
    g.continuous.stronglyMeasurable.aestronglyMeasurable
  have hH : AEStronglyMeasurable (H : Vel d → ℝ) volume :=
    H.continuous.stronglyMeasurable.aestronglyMeasurable
  exact tendsto_velocityInteractionPartialSum_angular_first χ hχ
    (h.hasFiniteMomentumTransfer hd hs) hk hfwd hg hH T (by simpa only [hr] using hi hγ)
    (h.integrable_schwartz_remainderWeight_rpow hd hs₀ hs hγ hk hkin g H)

/-- The relative-velocity partition converges on Schwartz inputs without
localizing either of the two incoming inputs in velocity. -/
theorem NonCutoff.HasAngularTailBound.tendsto_sum_signedWeakCollision_kineticBlocks
    (χ : Besov.Cutoff (Vel d))
    (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hSpec : ∀ k (z : Vel d), φ k ‖z‖ = ‖z‖ ^ γ * χ.block k z)
    (g H : 𝓢(Vel d, ℝ)) (T : 𝓢(Vel d, ℂ)) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), signedWeakCollision K (φ k) g H T)
      atTop (𝓝 (weakCollision K g H T)) := by
  let Φ (r : ℝ) := |r| ^ γ
  have hΦ : Measurable Φ := continuous_abs.measurable.pow_const _
  have hp (r : ℝ) (hr : 0 ≤ r) : Φ r = r ^ γ := by simp only [Φ, abs_of_nonneg hr]
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e : Vel d := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  let A (n : ℕ) (r : ℝ) := χ.low n (r • e)
  have hrad (n : ℕ) (z : Vel d) : A n ‖z‖ = χ.low n z := by
    change χ.low n (‖z‖ • e) = χ.low n z
    unfold Besov.Cutoff.low
    apply RadialFourier.apply_eq_of_norm_eq _ hχ
    simp [norm_smul, he]
  have hA (n : ℕ) : Measurable (A n) :=
    (χ.contDiff_low n).continuous.measurable.comp (measurable_id.smul_const e)
  obtain ⟨M, hM, hχM⟩ := χ.exists_norm_low_le
  let B : ℕ → Vel d → ℝ := fun _ _ => 1
  have hI := h.integrable_schwartz_remainderWeight_rpow hd hs₀ hs hγ hΦ hp g H
  have hT := tendsto_signedWeakCollision_mul_of_tendsto_one
    (h.hasFiniteMomentumTransfer hd hs) hΦ g.continuous.measurable.aemeasurable
    H.continuous.measurable.aemeasurable T hI (A := A) (B := B) hA
    (fun _ => measurable_const) (M := max M 1)
    (fun n r => (hχM n (r • e)).trans (le_max_left _ _))
    (fun n x => by simpa only [B, norm_one] using le_max_right M (1 : ℝ))
    (fun r => tendsto_const_nhds.congr' <|
      (χ.eventually_low_eq_one (r • e)).mono fun _ hn => hn.symm)
    (fun _ => tendsto_const_nhds)
  have hlim : signedWeakCollision K Φ g H T = weakCollision K g H T := by
    rw [weakCollision_eq_signedWeakCollision]
    unfold signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
    dsimp only
    rw [hp _ (norm_nonneg _), hkin _ (norm_nonneg _)]
  rw [← hlim]
  refine hT.congr' (Eventually.of_forall fun n => ?_)
  have hi (k : ℕ) : Integrable (fun p : Vel d × Vel d => g p.2 * H p.1 *
      (φ k ‖p.1 - p.2‖ * ((1 + ‖p.1 - p.2‖⁻¹) *
        remainderWeight K.angularKernel (p.1 - p.2)))) := by
    refine (χ.integrable_block_smul (measurable_fst.sub measurable_snd) hI k).congr ?_
    refine ae_of_all _ fun p => ?_
    simp only [hSpec, hp _ (norm_nonneg _), Pi.sub_apply, smul_eq_mul]
    ring
  dsimp only
  rw [← signedWeakCollision_finsetSum_schwartz (h.hasFiniteMomentumTransfer hd hs)
    (Finset.range (n + 1)) φ (fun k _ => hφ k) g.continuous.measurable.aemeasurable
    H.continuous.measurable.aemeasurable T (fun k _ => hi k)]
  unfold signedWeakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
  simp only [B, Pi.mul_apply, hrad, hp _ (norm_nonneg _), Finset.sum_apply,
    hSpec, ← Finset.mul_sum, χ.sum_range_block, one_mul]
  rw [mul_comm (χ.low n (v - vs))]

end KineticTheory.Boltzmann

import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.SchwartzVelocityDecomposition
import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Calculations.DyadicWindows

/-!
# The signed collision sum over velocity blocks
-/

open MeasureTheory Filter Besov.Cutoff
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The common velocity multiplier in (2.1), as a Schwartz function. -/
def collisionVelocitySymbol (χ : Besov.Cutoff (Vel d)) (k j : ℕ) : 𝓢(Vel d, ℂ) :=
  if j + 5 ≤ k then χ.lowSchwartz (k + 2) - χ.lowSchwartz (k - 4)
  else if k + 5 ≤ j then χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4)
  else χ.lowSchwartz (k + 6)

/-- `collisionVelocitySymbol χ k j v` equals `(collisionVelocityCutoff χ k j v : ℂ)`. -/
@[simp] theorem collisionVelocitySymbol_apply (χ : Besov.Cutoff (Vel d)) (k j : ℕ)
    (v : Vel d) : collisionVelocitySymbol χ k j v = (collisionVelocityCutoff χ k j v : ℂ) := by
  unfold collisionVelocitySymbol collisionVelocityCutoff
  split_ifs <;> simp

/-- Multiplication by a Schwartz symbol on the velocity side. -/
def mulVelocitySchwartz (m u : 𝓢(Vel d, ℂ)) : 𝓢(Vel d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (m : Vel d → ℂ) u

/-- `mulVelocitySchwartz m u v` equals `m v * u v`. -/
@[simp] theorem mulVelocitySchwartz_apply (m u : 𝓢(Vel d, ℂ)) (v : Vel d) :
    mulVelocitySchwartz m u v = m v * u v :=
  SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth u v

/-- The finite rectangular sum in (2.1) written directly in the signed weak form. -/
def signedVelocityPartialSum (χ : Besov.Cutoff (Vel d)) (K : CollisionKernel d)
    (φ : ℕ → ℝ → ℝ) (g h f : 𝓢(Vel d, ℂ)) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    let G := mulVelocitySchwartz (χ.blockSchwartz j) g
    let H := mulVelocitySchwartz (collisionVelocitySymbol χ k j) h
    let T := mulVelocitySchwartz (collisionVelocitySymbol χ k j) f
    signedWeakCollision K (φ k) (fun v => (G v).re) (fun v => (H v).re) T

set_option maxHeartbeats 750000 in
/-- The localized signed forms from (2.14)–(2.15) converge to the full weak
form when summed in the rectangular velocity decomposition. -/
theorem NonCutoff.HasAngularTailBound.tendsto_signedVelocityPartialSum_rpow [NeZero d]
    (χ : Besov.Cutoff (Vel d))
    (hχ : ∀ (A : Vel d ≃ₗᵢ[ℝ] Vel d) v, χ (A v) = χ v)
    {K : CollisionKernel d} {s γ : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hγ : -(d : ℝ) < γ) (hk : Measurable K.kin)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (hfwd : NonCutoff.IsForwardSupported K)
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hφspec : ∀ (k : ℕ) (z : Vel d), φ k ‖z‖ = ‖z‖ ^ γ * χ.block k z)
    (g H T : 𝓢(Vel d, ℂ)) :
    Tendsto (signedVelocityPartialSum χ K φ g H T) atTop
      (𝓝 (weakCollision K (fun v => (g v).re) (fun v => (H v).re) T)) := by
  let re (u : 𝓢(Vel d, ℂ)) := SchwartzMap.postcompCLM Complex.reCLM u
  have hr (u : 𝓢(Vel d, ℂ)) (v : Vel d) : re u v = (u v).re := rfl
  obtain ⟨S, hS, hSt⟩ := h.tendsto_velocityInteractionPartialSum_rpow χ hχ hd hs₀ hs hγ
    hk hkin hfwd (re g) (re H) T
  have hK := h.hasFiniteMomentumTransfer hd hs
  have hkr (z : Vel d) : K.kin ‖z‖ = ‖z‖ ^ γ := hkin _ (norm_nonneg _)
  have hi {a : ℝ} (ha : -(d : ℝ) < a) (U V : 𝓢(Vel d, ℂ)) :=
    PDEResLib.integrable_schwartz_mul_schwartz_relative_rpow (re U) (re V)
      (by simpa only [finrank_euclideanSpace_fin] using ha)
  have hI : Integrable (fun p : Vel d × Vel d =>
      re g p.2 * re H p.1 * K.kin ‖p.1 - p.2‖) (volume.prod volume) := by
    simpa only [hkr] using hi hγ g H
  have heq (N : ℕ) : S N = signedVelocityPartialSum χ K φ g H T N := by
    apply tendsto_nhds_unique (hS N)
    let F (k j : ℕ) := fun ε => Cutoff.signedWeakCollision (K.angularTruncation ε) (φ k)
      (fun v => (mulVelocitySchwartz (χ.blockSchwartz j) g v).re)
      (fun v => (mulVelocitySchwartz (collisionVelocitySymbol χ k j) H v).re)
      (mulVelocitySchwartz (collisionVelocitySymbol χ k j) T)
    have hlim (k j : ℕ) : Tendsto (F k j) (𝓝[>] 0)
        (𝓝 (signedWeakCollision K (φ k)
          (fun v => (mulVelocitySchwartz (χ.blockSchwartz j) g v).re)
          (fun v => (mulVelocitySchwartz (collisionVelocitySymbol χ k j) H v).re)
          (mulVelocitySchwartz (collisionVelocitySymbol χ k j) T))) := by
      let U := mulVelocitySchwartz (χ.blockSchwartz j) g
      let V := mulVelocitySchwartz (collisionVelocitySymbol χ k j) H
      have hu := (re U).continuous.measurable
      have hv := (re V).continuous.measurable
      have hm : Integrable (fun p : Vel d × Vel d =>
          re U p.2 * re V p.1 * (φ k ‖p.1 - p.2‖ *
            (‖p.1 - p.2‖ + ‖p.1 - p.2‖ ^ (2 * s)))) := by
        have hdiag : ∀ᵐ p : Vel d × Vel d ∂(volume.prod volume), p.1 - p.2 ≠ 0 := by
          have he := measurePreserving_prod_sub_swap (volume : Measure (Vel d)) volume
          exact (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae
            (Measure.ae_ne (volume : Measure (Vel d)) 0)
        have hb := ((hi (a := γ + 1) (by linarith) U V).add
          (hi (a := γ + 2 * s) (by linarith) U V))
        refine (χ.integrable_block_smul (measurable_fst.sub measurable_snd) hb k).congr ?_
        filter_upwards [hdiag] with p hne
        simp only [hφspec, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
          Real.rpow_add (norm_pos_iff.mpr hne), Real.rpow_one]
        ring
      exact tendsto_signedWeakCollision_angularTruncation_with_schwartz_test hK (hφ k)
        hu.aemeasurable hv.aemeasurable _
        (h.integrable_signed_remainderWeight_of_moment hd hs (hφ k)
          hu.aemeasurable hv.aemeasurable hm)
    have hn := tendsto_finsetSum (s := Finset.range (N + 1)) fun k _ =>
      tendsto_finsetSum (s := Finset.range (N + 1)) fun j _ => hlim k j
    refine hn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let K' := K.angularTruncation ε
    have hD : Integrable (cutoffCollisionDensity K' (re g) (re H) (T : Vel d → ℂ))
        ((volume.prod volume).prod (sphereMeasure d)) :=
      integrable_cutoffCollisionDensity (K.isGradCutoff_angularTruncation hK hε)
        (K.measurable_angularTruncation_ang hK.measurable_ang ε)
        (hk.comp measurable_norm).aestronglyMeasurable
        (re g).continuous.stronglyMeasurable.aestronglyMeasurable
        (re H).continuous.stronglyMeasurable.aestronglyMeasurable hI
        T.continuous.stronglyMeasurable (SchwartzMap.norm_le_seminorm ℝ T)
    unfold velocityInteractionPartialSum
    rw [Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ
      (velocityInteraction a.1 a.2)), Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let e : Vel d := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    let ψ (r : ℝ) := χ.block k (r • e)
    have hψ (z : Vel d) : χ.block k z = ψ ‖z‖ := by
      have hlow (n : ℕ) : χ.low n z = χ.low n (‖z‖ • e) := by
        unfold Besov.Cutoff.low
        apply RadialFourier.apply_eq_of_norm_eq _ hχ
        simp [norm_smul, he]
      cases k
      · exact hlow 0
      · exact congrArg₂ (· - ·) (hlow _) (hlow _)
    rw [integral_velocityLocalizedCollisionDensity_eq_signedWeakCollision χ K'
      (hfwd.angularTruncation ε) _ _ _ k j ψ hψ hD]
    unfold F Cutoff.signedWeakCollision
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    have hkin' : K'.kin ‖v - vs‖ = ‖v - vs‖ ^ γ := hkr _
    simp only [hr, mulVelocitySchwartz_apply, collisionVelocitySymbol_apply,
      Besov.Cutoff.blockSchwartz_apply, Complex.re_ofReal_mul, Complex.real_smul]
    rw [hkin', ← hψ, hφspec, mul_comm (χ.block k (v - vs))]
  exact hSt.congr' (Eventually.of_forall fun N => heq N)

end KineticTheory.Boltzmann

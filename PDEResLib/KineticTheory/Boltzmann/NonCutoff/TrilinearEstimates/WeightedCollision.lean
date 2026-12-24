import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.HighKineticAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.LowKineticAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.MaxwellKineticAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Decompositions.VelocityAssembly
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Assembly.VelocityRates
import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.Calculations.DyadicL1

/-!
# Weighted trilinear estimates on the Schwartz core

This is the velocity summation of
L.-B. He, *Sharp bounds for Boltzmann and Landau collision operators*, Ann. Sci. ÉNS 2018, §2.3.
-/

open MeasureTheory Filter Besov.Cutoff PDEResLib
open scoped ENNReal NNReal SchwartzMap Topology

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The extended $H^m$ norm of a Schwartz velocity test. -/
private abbrev sobolevNorm (m : ℝ) (u : 𝓢(Vel 3, ℂ)) : ℝ≥0∞ :=
  ‖(BesselPotentialSpace.ofSchwartz u : PDEResLib.BesselPotentialSpace (Vel 3) ℂ m 2)‖ₑ

/-- The extended weighted Sobolev norm of a Schwartz velocity test. -/
private abbrev weightedSobolevNorm (m w : ℝ) (u : 𝓢(Vel 3, ℂ)) : ℝ≥0∞ :=
  ‖(WeightedBesselPotentialSpace.ofSchwartz u :
    WeightedBesselPotentialSpace (Vel 3) ℂ m w 2)‖ₑ

/-- The velocity $L^p$ seminorm of the real part of `g` after multiplication by the weight of
order `w`. -/
private abbrev weightedInputNorm (p : ℝ≥0∞) (w : ℝ) (g : 𝓢(Vel 3, ℂ)) : ℝ≥0∞ :=
  eLpNorm (fun v => bracket v ^ w * (g v).re) p volume

/-- If `∀ v, (m v).im = 0` and `∀ v, (g v).im = 0`, then `(mulVelocitySchwartz m g v).im`
vanishes. -/
private theorem im_mulVelocitySchwartz_eq_zero {m g : 𝓢(Vel 3, ℂ)}
    (hm : ∀ v, (m v).im = 0) (hg : ∀ v, (g v).im = 0) (v : Vel 3) :
    (mulVelocitySchwartz m g v).im = 0 := by
  rw [mulVelocitySchwartz_apply, Complex.mul_im, hm, hg, mul_zero, zero_mul, add_zero]

/-- If `∀ v, (g v).im = 0`, then the $L^{p}$ seminorm of `mulVelocitySchwartz (χ.blockSchwartz j)
g` for `volume` equals the $L^{p}$ seminorm of `fun v => χ.block j v * (g v).re` for `volume`. -/
private theorem eLpNorm_mulVelocitySchwartz_block_eq (χ : Besov.Cutoff (Vel 3))
    (g : 𝓢(Vel 3, ℂ)) (hg : ∀ v, (g v).im = 0) (p : ℝ≥0∞) (j : ℕ) :
    eLpNorm (mulVelocitySchwartz (χ.blockSchwartz j) g) p volume =
      eLpNorm (fun v => χ.block j v * (g v).re) p volume := by
  have hχ : Continuous (χ.block j) := (χ.contDiff_block j).continuous
  refine eLpNorm_congr_norm_ae (mulVelocitySchwartz (χ.blockSchwartz j) g).continuous.aestronglyMeasurable
    (hχ.mul (Complex.continuous_re.comp g.continuous)).aestronglyMeasurable ?_
  filter_upwards with v
  have he : ((g v).re : ℂ) = g v := Complex.ext rfl (hg v).symm
  rw [mulVelocitySchwartz_apply, Besov.Cutoff.blockSchwartz_apply, ← he, ← Complex.ofReal_mul,
    Complex.norm_real, Complex.ofReal_re]

/-- The localized low- and high-frequency estimates imply the global collision bound with separate
velocity weights on the two Sobolev test factors. -/
private theorem exists_weighted_bound_of_localized_estimates_of_weights
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    (β w₁ w₂ δ u : ℝ) (hδ : 0 < δ) (hw : β ≤ w₁ + w₂) (hu₀ : 0 ≤ u)
    (hu₁ : β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w₁ + w₂))
    (hu₂ : β + max (-w₁) 0 + max (-w₂) 0 ≤ u)
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hφspec : ∀ (k : ℕ) (z : Vel 3), φ k ‖z‖ = ‖z‖ ^ γ * χ.block k z)
    (q : ℝ≥0∞) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hblock : ∀ (k : ℕ) (g h f : 𝓢(Vel 3, ℂ)),
      (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K (φ k) (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        A * (weight β k * eLpNorm g 1 volume + if k = 0 then q * eLpNorm g 2 volume else 0) *
          (sobolevNorm a h * sobolevNorm b f)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (weightedInputNorm 1 u g + q * weightedInputNorm 2 (max (-(w₁ + w₂)) 0) g) *
          (weightedSobolevNorm a w₁ h * weightedSobolevNorm b w₂ f) := by
  let v := max (-(w₁ + w₂)) 0
  obtain ⟨B, hB, hb⟩ := exists_sum_velocity_matrix_le_of_weights β w₁ w₂ δ u hδ hw hu₀ hu₁ hu₂
  obtain ⟨D₁, hD₁, hd₁⟩ := exists_tsum_weight_mul_eLpNorm_block_smul_one_le χ u
  obtain ⟨D₂, hD₂, hd₂⟩ := exists_tsum_weight_mul_eLpNorm_block_smul_sq_le
    (F := ℝ) χ (v)
  obtain ⟨H₁, hH₁, hh₁⟩ := exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_annulus_sq_le
    (F := ℂ) χ a w₁
  obtain ⟨H₂, hH₂, hh₂⟩ := exists_tsum_weight_mul_enorm_ofSchwartz_smulLeftCLM_annulus_sq_le
    (F := ℂ) χ b w₂
  obtain ⟨L₁, hL₁, hl₁⟩ := exists_enorm_ofSchwartz_smulLeftCLM_lowSchwartz_le (F := ℂ) χ a w₁
  obtain ⟨L₂, hL₂, hl₂⟩ := exists_enorm_ofSchwartz_smulLeftCLM_lowSchwartz_le (F := ℂ) χ b w₂
  let D := D₁ + D₂ ^ (1 / 2 : ℝ)
  let P := (H₁ * H₂) ^ (1 / 2 : ℝ) + L₁ * L₂
  have hroot {x : ℝ≥0∞} (hx : x ≠ ⊤) : x ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hD₁, hroot hD₂⟩
  have hP : P ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hroot (ENNReal.mul_ne_top hH₁ hH₂), ENNReal.mul_ne_top hL₁ hL₂⟩
  refine ⟨A * B * D * P, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hA hB) hD) hP, fun g h' f hg hh hf => ?_⟩
  let x (j : ℕ) := eLpNorm (fun v => χ.block j v * (g v).re) 1 volume
  let y (j : ℕ) := q * eLpNorm (fun v => χ.block j v * (g v).re) 2 volume
  let m (j : ℕ) := χ.lowSchwartz (j + 2) - χ.lowSchwartz (j - 4)
  let H (j : ℕ) := sobolevNorm a (mulVelocitySchwartz (m j) h')
  let F (j : ℕ) := sobolevNorm b (mulVelocitySchwartz (m j) f)
  let U := weightedSobolevNorm a w₁ h'
  let V := weightedSobolevNorm b w₂ f
  let L := L₁ * L₂ * (U * V)
  have hx : (∑' j, weight u j * x j) ≤ D₁ * weightedInputNorm 1 u g :=
    hd₁ _ (Complex.continuous_re.measurable.comp g.continuous.measurable)
  have hy0 :
      (∑' j, (weight (v) j *
        eLpNorm (fun v => χ.block j v * (g v).re) 2 volume) ^ 2) ^ (1 / 2 : ℝ) ≤
        D₂ ^ (1 / 2 : ℝ) * weightedInputNorm 2 (v) g := by
    have hy := hd₂ (fun v => (g v).re)
      ((Complex.continuous_re.comp g.continuous).stronglyMeasurable.aestronglyMeasurable)
    simp only [smul_eq_mul] at hy
    refine (ENNReal.rpow_le_rpow hy (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have hy :
      (∑' j, (weight (v) j * y j) ^ 2) ^ (1 / 2 : ℝ) ≤
        D₂ ^ (1 / 2 : ℝ) * (q * weightedInputNorm 2 (v) g) := by
    simp only [y]
    simp_rw [← mul_left_comm q, mul_pow, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    simpa only [mul_pow, mul_left_comm q (D₂ ^ (1 / 2 : ℝ))] using mul_le_mul_right hy0 q
  have hp : (∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) ≤
      (H₁ * H₂) ^ (1 / 2 : ℝ) * (U * V) := by
    refine ENNReal.le_rpow_half_mul_of_sq_le ((ENNReal.tsum_mul_sq_le _ _).trans
      ((mul_le_mul' (hh₁ h') (hh₂ f)).trans_eq ?_))
    rw [mul_pow]
    ac_rfl
  have hinput :
      (∑' j, weight u j * x j) +
        (∑' j, (weight (v) j * y j) ^ 2) ^ (1 / 2 : ℝ) ≤
      D * (weightedInputNorm 1 u g + q * weightedInputNorm 2 (v) g) := by
    refine (add_le_add hx hy).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_self _)
  have htest : (∑' j, (weight w₁ j * H j) * (weight w₂ j * F j)) + L ≤ P * (U * V) := by
    simpa only [P, L, add_mul] using add_le_add hp (le_refl L)
  have hrealBlock (j : ℕ) (v : Vel 3) : ((χ.blockSchwartz j) v).im = 0 := by simp
  have hrealCut (k j : ℕ) (v : Vel 3) : (collisionVelocitySymbol χ k j v).im = 0 := by simp
  have hl (k : ℕ) :
      sobolevNorm a (mulVelocitySchwartz (χ.lowSchwartz (k + 6)) h') *
        sobolevNorm b (mulVelocitySchwartz (χ.lowSchwartz (k + 6)) f) ≤
      L * (weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6)) :=
    (mul_le_mul' (hl₁ (k + 6) h') (hl₂ (k + 6) f)).trans_eq (by
      dsimp only [L, U, V, weightedSobolevNorm]
      ac_rfl)
  have ht := h.tendsto_signedVelocityPartialSum_rpow χ hχ (by decide) hs₀ hs hγ
    hk hkin hfwd φ hφ hφspec g h' f
  apply le_of_tendsto ht.enorm
  filter_upwards with N
  unfold signedVelocityPartialSum
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => enorm_sum_le _ _).trans ?_)
  have hlocal (k j : ℕ) :
      ‖signedWeakCollision K (φ k)
        (fun v => (mulVelocitySchwartz (χ.blockSchwartz j) g v).re)
        (fun v => (mulVelocitySchwartz (collisionVelocitySymbol χ k j) h' v).re)
        (mulVelocitySchwartz (collisionVelocitySymbol χ k j) f)‖ₑ ≤
      A * ((weight β k * x j + if k = 0 then y j else 0) *
        (if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j
          else L * (weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6)))) := by
    have hn := hblock k _ _ _ (im_mulVelocitySchwartz_eq_zero (hrealBlock j) hg)
      (im_mulVelocitySchwartz_eq_zero (hrealCut k j) hh)
      (im_mulVelocitySchwartz_eq_zero (hrealCut k j) hf)
    simp only [eLpNorm_mulVelocitySchwartz_block_eq χ g hg] at hn
    refine hn.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right _ A
    apply mul_le_mul_right _
    have hc (k j : ℕ) :
        (sobolevNorm a (mulVelocitySchwartz (collisionVelocitySymbol χ k j) h') *
          sobolevNorm b (mulVelocitySchwartz (collisionVelocitySymbol χ k j) f)) ≤
        (if j + 5 ≤ k then H k * F k else if k + 5 ≤ j then H j * F j
          else L * (weight (max (-w₁) 0) (k + 6) * weight (max (-w₂) 0) (k + 6))) := by
      unfold collisionVelocitySymbol
      split_ifs
      · exact le_rfl
      · exact le_rfl
      · exact hl k
    exact hc k j
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hlocal k j).trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_right (hb N x y H F L) A).trans ?_
  rw [mul_assoc B]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul' hinput htest) B) A).trans_eq ?_
  dsimp only [U, V]
  ac_rfl

/-- The localized collision estimates give a global trilinear estimate in the weighted Sobolev and
input norms. -/
private theorem exists_weighted_bound_of_localized_estimates
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 ≤ s) (hs : s < 1) (hγ : -3 < γ)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    (β w₁ w₂ δ u : ℝ) (hδ : 0 < δ) (hw : w₁ + w₂ = β) (hu₀ : 0 ≤ u)
    (hu₁ : (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u)
    (hu₂ : β + max (-w₁) 0 + max (-w₂) 0 ≤ u)
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hφspec : ∀ (k : ℕ) (z : Vel 3), φ k ‖z‖ = ‖z‖ ^ γ * χ.block k z)
    (q : ℝ≥0∞) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hblock : ∀ (k : ℕ) (g h f : 𝓢(Vel 3, ℂ)),
      (∀ v, (g v).im = 0) → (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K (φ k) (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        A * (weight β k * eLpNorm g 1 volume + if k = 0 then q * eLpNorm g 2 volume else 0) *
          (sobolevNorm a h * sobolevNorm b f)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (weightedInputNorm 1 u g + q * weightedInputNorm 2 (max (-β) 0) g) *
          (weightedSobolevNorm a w₁ h * weightedSobolevNorm b w₂ f) := by
  simpa only [hw] using exists_weighted_bound_of_localized_estimates_of_weights h hfwd hs₀ hs hγ
    hk hkin χ hχ β w₁ w₂ δ u hδ hw.ge hu₀ (by rw [hw]; linarith) hu₂ φ hφ hφspec q A hA hblock

/-- Combines the low and high kinetic blocks with independent weights on the
two Sobolev factors. The second Lebesgue norm occurs only for the low block. -/
theorem HasAngularTailBound.exists_weighted_bound_of_kinetic_estimates_of_weights
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hγ : -3 < γ)
    (hβ : -(3 / 2 : ℝ) < γ + 2 * s) (hab : a + b = 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (w₁ w₂ δ u : ℝ) (hδ : 0 < δ) (hw : γ + 2 * s ≤ w₁ + w₂)
    (hu₀ : 0 ≤ u)
    (hu₁ : let β := γ + 2 * s
      β + (if 0 < β then 0 else if β = 0 then δ else -β) ≤ u + (w₁ + w₂))
    (hu₂ : γ + 2 * s + max (-w₁) 0 + max (-w₂) 0 ≤ u)
    (q : ℝ≥0∞) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (φ₀ : ℝ → ℝ) (hφ₀ : Measurable φ₀) (hφ₀spec : ∀ z : Vel 3,
      φ₀ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z)
    (hlow : ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ₀ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        D * (eLpNorm g 1 volume + q * eLpNorm g 2 volume) *
          (‖(BesselPotentialSpace.ofSchwartz h : PDEResLib.BesselPotentialSpace (Vel 3) ℂ a 2)‖ₑ *
            ‖(BesselPotentialSpace.ofSchwartz f : PDEResLib.BesselPotentialSpace (Vel 3) ℂ b 2)‖ₑ)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * (g v).re) 1 volume +
          q * eLpNorm (fun v => bracket v ^ max (-(w₁ + w₂)) 0 * (g v).re) 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz h :
            WeightedBesselPotentialSpace (Vel 3) ℂ a w₁ 2)‖ₑ *
            ‖(WeightedBesselPotentialSpace.ofSchwartz f :
              WeightedBesselPotentialSpace (Vel 3) ℂ b w₂ 2)‖ₑ) := by
  obtain ⟨E, hE, hhigh⟩ :=
    h.exists_enorm_signedWeakCollision_high_kineticPower_le_of_integrable_power
      hfwd hs₀ hs hγ hβ hab χ hχ hρ
  choose φ hφ hφspec hest using hhigh
  let ψ : ℕ → ℝ → ℝ := fun k => k.rec φ₀ (fun j _ => φ j)
  let L := ENNReal.ofReal ((2 : ℝ) ^ (|γ + 2 * s| * 1))
  have hL : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm (k : ℕ) : Measurable (ψ k) := by
    cases k with
    | zero => exact hφ₀
    | succ k => exact hφ k
  have hp (k : ℕ) (z : Vel 3) : ψ k ‖z‖ = ‖z‖ ^ γ * χ.block k z := by
    cases k with
    | zero => exact hφ₀spec z
    | succ k => exact hφspec k z
  apply exists_weighted_bound_of_localized_estimates_of_weights h hfwd hs₀.le hs hγ
    hk hkin χ hχ (γ + 2 * s) w₁ w₂ δ u hδ hw hu₀ hu₁ hu₂ ψ hm hp q (D + E * L)
    (ENNReal.add_ne_top.mpr ⟨hD, ENNReal.mul_ne_top hE hL⟩)
  intro k g h f hg hh hf
  cases k with
  | zero =>
    simp only [weight, Nat.cast_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact (hlow g h f hg hh hf).trans (mul_le_mul_left (mul_le_mul_left le_self_add _) _)
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, add_zero]
    have hw : weight (γ + 2 * s) k ≤ L * weight (γ + 2 * s) (k + 1) :=
      by simpa only [Nat.cast_one, L] using
        weight_le_of_mem_Icc (s := γ + 2 * s) (i := k) (j := k + 1) (r := 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have he : E * (weight (γ + 2 * s) k * eLpNorm g 1 volume) ≤
        (D + E * L) * (weight (γ + 2 * s) (k + 1) * eLpNorm g 1 volume) := by
      calc
        _ ≤ E * ((L * weight (γ + 2 * s) (k + 1)) * eLpNorm g 1 volume) :=
          mul_le_mul_right (mul_le_mul_left hw _) _
        _ = (E * L) * (weight (γ + 2 * s) (k + 1) * eLpNorm g 1 volume) := by
          simp only [mul_assoc]
        _ ≤ _ := mul_le_mul_left le_add_self _
    exact (hest k g h f hg hh hf).trans (mul_le_mul_left he _)

/-- The kinetic estimates yield the global weighted collision bound with combined velocity
exponent $γ+2s$. -/
private theorem exists_weighted_bound_of_kinetic_estimates
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s) (hab : a + b = 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    (w₁ w₂ δ u : ℝ) (hδ : 0 < δ) (hw : w₁ + w₂ = γ + 2 * s)
    (hu₀ : 0 ≤ u)
    (hu₁ : (if 0 < γ + 2 * s then 0 else if γ + 2 * s = 0 then δ else -(γ + 2 * s)) ≤ u)
    (hu₂ : γ + 2 * s + max (-w₁) 0 + max (-w₂) 0 ≤ u)
    (q : ℝ≥0∞) (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (φ₀ : ℝ → ℝ) (hφ₀ : Measurable φ₀) (hφ₀spec : ∀ z : Vel 3,
      φ₀ ‖z‖ = ‖z‖ ^ γ * χ.block 0 z)
    (hlow : ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖signedWeakCollision K φ₀ (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        D * (eLpNorm g 1 volume + q * eLpNorm g 2 volume) *
          (sobolevNorm a h * sobolevNorm b f)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (weightedInputNorm 1 u g + q * weightedInputNorm 2 (max (-(γ + 2 * s)) 0) g) *
          (weightedSobolevNorm a w₁ h * weightedSobolevNorm b w₂ f) := by
  simpa only [hw] using h.exists_weighted_bound_of_kinetic_estimates_of_weights hfwd hs₀ hs
    (by linarith) (by linarith) hab hk hkin χ hχ hρ w₁ w₂ δ u hδ hw.ge hu₀
    (by dsimp only; rw [hw]; linarith) hu₂ q D hD φ₀ hφ₀ hφ₀spec hlow

/-- He (1.24)–(1.26) on real Schwartz inputs. The coefficient of the
weighted L² term is determined by the sign of `γ + 2 * s` through its weight.
The only angular size assumption is the integrated tail bound. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_weighted_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    {w₁ w₂ δ : ℝ} (hδ : 0 < δ) (hw : w₁ + w₂ = γ + 2 * s) :
    let β := γ + 2 * s
    let u := max (β + max (-w₁) 0 + max (-w₂) 0)
      (if 0 < β then 0 else if β = 0 then δ else -β)
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * (g v).re) 1 volume +
          eLpNorm (fun v => bracket v ^ max (-β) 0 * (g v).re) 2 volume) *
          (weightedSobolevNorm a w₁ h * weightedSobolevNorm b w₂ f) := by
  dsimp only
  obtain ⟨D, hD, φ₀, hφ, hspec, hlow⟩ :=
    h.exists_enorm_signedWeakCollision_low_kineticPower_le hfwd hs₀ hs hβ ha hb hab χ hχ hρ
  let β := γ + 2 * s
  let u₀ := if 0 < β then 0 else if β = 0 then δ else -β
  let u := max (β + max (-w₁) 0 + max (-w₂) 0) u₀
  have hu₀ : 0 ≤ u₀ := by dsimp only [u₀]; split_ifs <;> linarith
  obtain ⟨B, hB, hb⟩ := exists_weighted_bound_of_kinetic_estimates h hfwd hs₀ hs hβ hab
    hk hkin χ hχ hρ w₁ w₂ δ u hδ hw (hu₀.trans (le_max_right _ _)) (le_max_right _ _)
    (le_max_left _ _) 1 D hD φ₀ hφ hspec (by simpa only [one_mul] using hlow)
  exact ⟨B, hB, by simpa only [one_mul] using hb⟩

/-- He (1.27) on real Schwartz inputs for Maxwell molecules. The first
input requires a weighted L¹ norm, and the two Sobolev orders can be real. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_maxwell_weighted_le
    {K : CollisionKernel 3} {s a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hab : a + b = 2 * s)
    (hk : Measurable K.kin) (hkin : ∀ r ≥ 0, K.kin r = 1)
    (χ : Besov.Cutoff (Vel 3))
    (hχ : ∀ (A : Vel 3 ≃ₗᵢ[ℝ] Vel 3) v, χ (A v) = χ v)
    {ρ : ℝ → ℝ} (hρ : AnnularCutoff.IsProfile ρ)
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 2 * s) :
    let u := 2 * s + max (-w₁) 0 + max (-w₂) 0
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * eLpNorm (fun v => bracket v ^ u * (g v).re) 1 volume *
          (weightedSobolevNorm a w₁ h * weightedSobolevNorm b w₂ f) := by
  dsimp only
  obtain ⟨D, hD, φ₀, hφ, hspec, hlow⟩ :=
    h.exists_enorm_signedWeakCollision_low_maxwell_le hfwd hs₀ hs hab χ hχ hρ
  let u := 2 * s + max (-w₁) 0 + max (-w₂) 0
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hs' : 0 < 0 + 2 * s := by linarith
  obtain ⟨B, hB, hb⟩ := exists_weighted_bound_of_kinetic_estimates (γ := 0) h hfwd
    hs₀ hs (by linarith) hab hk (by simpa only [Real.rpow_zero] using hkin)
    χ hχ hρ w₁ w₂ 1 u one_pos (by simpa only [zero_add] using hw) hu
    (by simpa only [if_pos hs'] using hu) (by simp only [zero_add, u, le_refl]) 0 D hD φ₀ hφ
    (by simpa only [Real.rpow_zero, one_mul] using hspec)
    (by simpa only [zero_mul, add_zero] using hlow)
  exact ⟨B, hB, by simpa only [zero_mul, add_zero] using hb⟩

end KineticTheory.Boltzmann.NonCutoff

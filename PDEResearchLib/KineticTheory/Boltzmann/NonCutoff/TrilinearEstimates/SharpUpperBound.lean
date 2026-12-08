import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.WeightedCollision
import PDEResearchLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundLaplacianSchwartz

/-!
# Sharp trilinear upper bounds for the non-cutoff Boltzmann operator

He (2018), Theorem 1.1, on the real Schwartz core. The angular kernel
is controlled by its integrated tail and has forward support.
-/

open MeasureTheory PDEResLib
open scoped ENNReal NNReal SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- If `∀ r ≥ 0, K.kin r = r ^ γ`, then `weakCollision K g h f` equals `weakCollision (⟨fun r =>
|r| ^ γ, K.ang, fun _ => Real.rpow_nonneg (abs_nonneg _) _, K.ang_nonneg⟩ : CollisionKernel 3) g h
f`. -/
private theorem weakCollision_eq_power_kernel {K : CollisionKernel 3} {γ : ℝ}
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (g h : Vel 3 → ℝ) (f : Vel 3 → ℂ) :
    weakCollision K g h f =
      weakCollision (⟨fun r => |r| ^ γ, K.ang, fun _ => Real.rpow_nonneg (abs_nonneg _) _,
        K.ang_nonneg⟩ : CollisionKernel 3) g h f := by
  let K' : CollisionKernel 3 :=
    ⟨fun r => |r| ^ γ, K.ang, fun _ => Real.rpow_nonneg (abs_nonneg _) _, K.ang_nonneg⟩
  change weakCollision K g h f = weakCollision K' g h f
  rw [weakCollision_eq_signedWeakCollision K,
    weakCollision_eq_signedWeakCollision_of_ang_eq (K := K) (K' := K') rfl]
  change signedWeakCollision K K.kin g h f =
    signedWeakCollision K (fun r => |r| ^ γ) g h f
  unfold signedWeakCollision
  refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun vs => ?_))
  dsimp only
  rw [hkin _ (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]

/-- Weighted trilinear upper bound on the real Schwartz core, He (1.24)–(1.26).
The first-input exponents encode the three cases of `γ + 2 * s`.
The integrated angular tail suffices, and the proof also allows `γ > 2`. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_power_weighted_le
    {K : CollisionKernel 3} {s γ a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hβ : -1 < γ + 2 * s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 2 * s)
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    {w₁ w₂ δ : ℝ} (hδ : 0 < δ) (hw : w₁ + w₂ = γ + 2 * s) :
    let β := γ + 2 * s
    let u := max (β + max (-w₁) 0 + max (-w₂) 0)
      (if 0 < β then 0 else if β = 0 then δ else -β)
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * (eLpNorm (fun v => bracket v ^ u * (g v).re) 1 volume +
          eLpNorm (fun v => bracket v ^ max (-β) 0 * (g v).re) 2 volume) *
          (‖(WeightedBesselPotentialSpace.ofSchwartz h :
            WeightedBesselPotentialSpace (Vel 3) ℂ a w₁ 2)‖ₑ *
            ‖(WeightedBesselPotentialSpace.ofSchwartz f :
              WeightedBesselPotentialSpace (Vel 3) ℂ b w₂ 2)‖ₑ) := by
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨χ, hχ⟩ := Besov.Cutoff.exists_radial (V := Vel 3) hρ
  let K' : CollisionKernel 3 :=
    ⟨fun r => |r| ^ γ, K.ang, fun _ => Real.rpow_nonneg (abs_nonneg _) _, K.ang_nonneg⟩
  have h' : HasAngularTailBound K' s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hfwd' : IsForwardSupported K' := hfwd
  obtain ⟨B, hB, hbound⟩ := h'.exists_enorm_weakCollision_weighted_le
    hfwd' hs₀ hs hβ ha hb hab (continuous_abs.measurable.pow_const _)
    (fun r hr => by simp only [K', abs_of_nonneg hr]) χ hχ hρ hδ hw
  exact ⟨B, hB, fun g h f hg hh hf => by
    rw [weakCollision_eq_power_kernel hkin]
    exact hbound g h f hg hh hf⟩

/-- Weighted Maxwell-molecule upper bound on the real Schwartz core, He (1.27).
The first input only needs its weighted L¹ norm. The other Sobolev orders
are arbitrary real numbers with sum `2s`. -/
theorem HasAngularTailBound.exists_enorm_weakCollision_maxwell_le
    {K : CollisionKernel 3} {s a b : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hfwd : IsForwardSupported K)
    (hs₀ : 0 < s) (hs : s < 1) (hab : a + b = 2 * s)
    (hkin : ∀ r ≥ 0, K.kin r = 1)
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 2 * s) :
    let u := 2 * s + max (-w₁) 0 + max (-w₂) 0
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g h f : 𝓢(Vel 3, ℂ), (∀ v, (g v).im = 0) →
      (∀ v, (h v).im = 0) → (∀ v, (f v).im = 0) →
      ‖weakCollision K (fun v => (g v).re) (fun v => (h v).re) f‖ₑ ≤
        B * eLpNorm (fun v => bracket v ^ u * (g v).re) 1 volume *
          (‖(WeightedBesselPotentialSpace.ofSchwartz h :
            WeightedBesselPotentialSpace (Vel 3) ℂ a w₁ 2)‖ₑ *
            ‖(WeightedBesselPotentialSpace.ofSchwartz f :
              WeightedBesselPotentialSpace (Vel 3) ℂ b w₂ 2)‖ₑ) := by
  obtain ⟨ρ, hρ⟩ := CZLaplacianSchwartz.exists_isProfile
  obtain ⟨χ, hχ⟩ := Besov.Cutoff.exists_radial (V := Vel 3) hρ
  let K' : CollisionKernel 3 :=
    ⟨fun r => |r| ^ (0 : ℝ), K.ang, fun _ => Real.rpow_nonneg (abs_nonneg _) _, K.ang_nonneg⟩
  have h' : HasAngularTailBound K' s C := ⟨h.measurable_ang, h.lintegral_Ioc_le⟩
  have hfwd' : IsForwardSupported K' := hfwd
  obtain ⟨B, hB, hbound⟩ := h'.exists_enorm_weakCollision_maxwell_weighted_le
    hfwd' hs₀ hs hab (continuous_abs.measurable.pow_const _)
    (fun r _ => Real.rpow_zero |r|) χ hχ hρ hw
  have hp : ∀ r ≥ 0, K.kin r = r ^ (0 : ℝ) := by simpa only [Real.rpow_zero] using hkin
  exact ⟨B, hB, fun g h f hg hh hf => by
    rw [weakCollision_eq_power_kernel hp]
    exact hbound g h f hg hh hf⟩

end KineticTheory.Boltzmann.NonCutoff

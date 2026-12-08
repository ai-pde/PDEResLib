import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.GraphTest
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMUXY-ARMA-2011».Uniqueness.UniquenessWeights

/-! # The velocity estimate for B3 with a damped first input -/

open Filter MeasureTheory PDEResLib
open scoped ENNReal

noncomputable section
namespace KineticTheory.Boltzmann.AMUXY.ARMA
open JFA

local notation "V" => Vel 3
local notation "L²" => Lp ℝ 2 (volume : Measure V)
local notation "Hᵣ" => WeightedBesselPotentialSpace.realSubmodule V
local notation "D" => VelocityDissipationSpace

private theorem enorm_weightedTest_le {a w ℓ α : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hα : 0 ≤ α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : V) {g : V → ℝ} (U : Hᵣ a w) (Z : Hᵣ a (w - ℓ)),
      (weightedSobolevToL2 ha.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ w * g v : ℝ) : ℂ)) →
      (weightedSobolevToL2 ha.le Z.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (w - ℓ) * (phaseVelocityWeight α ℓ (x, v) * g v) : ℝ) : ℂ)) →
      ‖Z‖ₑ ^ 2 ≤ C * ENNReal.ofReal (bracket x ^ (-α)) ^ 2 * ‖U‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_weightedSobolev_mul_phaseVelocityWeight ha ha₁ α hα
  refine ⟨C, hC, fun x g U Z hU hZ => ?_⟩
  have hW : w - ℓ + ℓ = w := sub_add_cancel _ _
  have hY : ∃ Y : Hᵣ a (w - ℓ + ℓ),
      (weightedSobolevToL2 ha.le Y.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (w - ℓ + ℓ) * g v : ℝ) : ℂ)) ∧ ‖Y‖ₑ = ‖U‖ₑ := by
    rw [hW]
    exact ⟨U, hU, rfl⟩
  obtain ⟨Y, hYu, hYn⟩ := hY
  obtain ⟨T, hT, hN⟩ := h (w - ℓ) ℓ x Y hYu
  have he : T = Z := by
    apply Subtype.ext
    apply (WeightedBesselPotentialSpace.toBesselₗᵢ V ℂ a (w - ℓ) 2).injective
    apply BesselPotentialSpace.toL2_injective ha.le
    exact Lp.ext (hT.trans hZ.symm)
  rwa [he, hYn] at hN

private theorem spatialDecay_mul_Lp_norm_le {K : CollisionKernel 3} {α ℓ : ℝ}
    (hα : 0 ≤ α) (x : V) (d : D K) (f z : L²)
    (hd : (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * f v))
    (hz : (z : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ (α - ℓ) * d.toL2 v)) :
    bracket x ^ (-α) * ‖f‖ ≤ ‖z‖ := by
  have he := spatialDecay_mul_eLpNorm_le_weightedDifference α ℓ hα x (f : V → ℝ)
  have hz' : eLpNorm (fun v => bracket v ^ (α - ℓ) *
      (phaseVelocityWeight α ℓ (x, v) * f v)) 2 volume = ‖z‖ₑ :=
    (eLpNorm_congr_ae (((EventuallyEq.rfl : (fun v => bracket v ^ (α - ℓ)) =ᵐ[volume]
      fun v => bracket v ^ (α - ℓ)).mul hd).symm.trans hz.symm)).trans (Lp.enorm_def _).symm
  rw [hz', ← Lp.enorm_def] at he
  have hp := ENNReal.toReal_mono (show ‖z‖ₑ ≠ ⊤ by finiteness) he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bracket_rpow_nonneg _ _), toReal_enorm,
    toReal_enorm] at hp

/-- The weighted test is controlled by the spatially decaying coercive Sobolev norm. -/
theorem exists_norm_weightedGraphTest_le_of_sobolev
    {K : CollisionKernel 3} {s γ α ℓ : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hα : 0 ≤ α)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, (weightedSobolevToL2 hs.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : V) (d : D K) (U : Hᵣ s (γ / 2)),
      (weightedSobolevToL2 hs.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2) * d.toL2 v : ℝ) : ℂ)) →
      ‖R x d‖ ≤ C * bracket x ^ (-α) * ‖U‖ := by
  obtain ⟨C, hC, h⟩ := enorm_weightedTest_le (w := γ / 2) (ℓ := ℓ) hs hs₁ hα
  refine ⟨√C.toReal, Real.sqrt_nonneg _, fun x d U hU => ?_⟩
  have hN := h x U (R x d) hU (hR x d)
  have hN' := ENNReal.toReal_mono (by finiteness) hN
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
  ENNReal.toReal_ofReal (bracket_rpow_nonneg _ _), toReal_enorm] at hN'
  apply le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (bracket_rpow_nonneg _ _)) (norm_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hN'

/-- With order s on the second input, the B3 bound uses only the shifted L² norm
of the first input after weighting and the coercive Sobolev norm of the test. -/
theorem exists_norm_crossCollision_le_of_weightedGraphTest
    {K : CollisionKernel 3} {s γ α ℓ w : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hα : 0 ≤ α)
    (R : V → D K →ₗ[ℝ] Hᵣ s (γ / 2 - ℓ))
    (hR : ∀ x d, (weightedSobolevToL2 hs.le (R x d).1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (γ / 2 - ℓ) *
        (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : V) (d : D K) (f : L²) (g : Hᵣ s w) (U : Hᵣ s (γ / 2)),
      (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * f v) →
      (weightedSobolevToL2 hs.le U.1 : V → ℂ) =ᵐ[volume]
        (fun v => ((bracket v ^ (γ / 2) * d.toL2 v : ℝ) : ℂ)) →
      ∀ {z : L²}, (z : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ (α - ℓ) * d.toL2 v) →
      ∀ (Γ : L² →L[ℝ] Hᵣ s w →L[ℝ] Hᵣ s (γ / 2 - ℓ) →L[ℝ] ℝ) {A : ℝ}, 0 ≤ A →
        (∀ f g h, ‖Γ f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖) →
        ‖Γ f g (R x d)‖ ≤ A * C * ‖z‖ * ‖g‖ * ‖U‖ := by
  obtain ⟨C, hC, hTest⟩ := exists_norm_weightedGraphTest_le_of_sobolev hs hs₁ hα R hR
  refine ⟨C, hC, fun x d f g U hd hU z hz Γ A hA hΓ => ?_⟩
  have hW := hTest x d U hU
  have hp := spatialDecay_mul_Lp_norm_le hα x d f z hd hz
  calc
    _ ≤ A * ‖f‖ * ‖g‖ * ‖R x d‖ := hΓ _ _ _
    _ ≤ A * ‖f‖ * ‖g‖ * (C * bracket x ^ (-α) * ‖U‖) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = A * C * ‖g‖ * ‖U‖ * (bracket x ^ (-α) * ‖f‖) := by ring
    _ ≤ A * C * ‖g‖ * ‖U‖ * ‖z‖ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

private theorem norm_weightedTest_order_zero_le {K : CollisionKernel 3} {α ℓ : ℝ}
    (hα : 0 ≤ α) (x : V) (d : D K) (Z : Hᵣ 0 (-ℓ))
    (hZ : (weightedSobolevToL2 le_rfl Z.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (-ℓ) * (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ))) :
    ‖Z‖ ≤ bracket x ^ (-α) * ‖d.toL2‖ := by
  let L := weightedSobolevToL2 (ℓ := -ℓ) le_rfl
  have hn : ‖Z‖ = ‖L Z.1‖ := by
    rw [show ‖Z‖ = ‖Z.1.toBessel‖ from rfl, BesselPotentialSpace.norm_def]
    congr 1
  rw [hn]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hZ] with v hv
  change L Z.1 v = _ at hv
  rw [hv, Complex.norm_real, norm_mul, norm_mul,
    Real.norm_of_nonneg (phaseVelocityWeight_pos α ℓ (x, v)).le,
    Real.norm_of_nonneg (bracket_rpow_nonneg v _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (phaseVelocityWeight_le α ℓ hα (x, v))
    (bracket_rpow_nonneg _ _)).trans_eq ?_
  rw [mul_comm (bracket x ^ (-α)), ← mul_assoc, ← Real.rpow_add (bracket_pos v),
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- With order 2s on the second input, B3 needs only the ordinary L² norm of
the weighted test, as in the nonnegative branch of Proposition 4.10. -/
theorem norm_crossCollision_le_of_order_zero_test
    {K : CollisionKernel 3} {s α ℓ w : ℝ} (hα : 0 ≤ α) (x : V)
    (d : D K) (f : L²) (g : Hᵣ (2 * s) w) (Z : Hᵣ 0 (-ℓ))
    (hd : (d.toL2 : V → ℝ) =ᵐ[volume] (fun v => phaseVelocityWeight α ℓ (x, v) * f v))
    (hZ : (weightedSobolevToL2 le_rfl Z.1 : V → ℂ) =ᵐ[volume]
      (fun v => ((bracket v ^ (-ℓ) * (phaseVelocityWeight α ℓ (x, v) * d.toL2 v) : ℝ) : ℂ)))
    {z : L²} (hz : (z : V → ℝ) =ᵐ[volume] (fun v => bracket v ^ (α - ℓ) * d.toL2 v))
    (Γ : L² →L[ℝ] Hᵣ (2 * s) w →L[ℝ] Hᵣ 0 (-ℓ) →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hΓ : ∀ f g h, ‖Γ f g h‖ ≤ A * ‖f‖ * ‖g‖ * ‖h‖) :
    ‖Γ f g Z‖ ≤ A * ‖z‖ * ‖g‖ * ‖d.toL2‖ := by
  have hW := norm_weightedTest_order_zero_le hα x d Z hZ
  have hp := spatialDecay_mul_Lp_norm_le hα x d f z hd hz
  calc
    _ ≤ A * ‖f‖ * ‖g‖ * ‖Z‖ := hΓ _ _ _
    _ ≤ A * ‖f‖ * ‖g‖ * (bracket x ^ (-α) * ‖d.toL2‖) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = A * ‖g‖ * ‖d.toL2‖ * (bracket x ^ (-α) * ‖f‖) := by ring
    _ ≤ A * ‖g‖ * ‖d.toL2‖ * ‖z‖ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end KineticTheory.Boltzmann.AMUXY.ARMA

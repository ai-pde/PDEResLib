import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.ScaledMomentumTransfer

/-!
# Angular first-order bound for small displacements

Azimuthal symmetry turns the vector first-order term into a scalar
second angular moment. This gives He (2.13) under the angular tail bound.
-/

open MeasureTheory Metric Set Real PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The normalized cutoff first moment has the inverse-relative-speed bound
in He (2.13), uniformly as the angular cutoff is removed. Measurability and
bounded support of the displacement profile suffice. -/
theorem HasAngularTailBound.norm_scaled_integral_displacement_cutoff_postVelStar_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) {z : Vel d} (hz : z ≠ 0)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M R : ℝ} (hR : 0 < R)
    (hbound : ∀ a, |ψ a| ≤ M) (hzero : ∀ a, R < a → ψ a = 0) :
    ‖(r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s)) • ∫ σ : sphere (0 : Vel d) 1,
        ((K.angularTruncation ε).ang (⟪z, (σ : Vel d)⟫ / ‖z‖) *
          ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ ∂sphereMeasure d‖ ≤
      M * C * angularMomentConst d s * R ^ (2 - 2 * s) * ‖z‖⁻¹ := by
  let S := sphere (0 : Vel d) 1
  let b := (K.angularTruncation ε).ang
  let t (σ : S) := ⟪z, (σ : Vel d)⟫ / ‖z‖
  let u (σ : S) := postVelStar z 0 σ
  have hu : Continuous u := by unfold u postVelStar; fun_prop
  have hb : Measurable (fun σ => b (t σ)) :=
    (K.measurable_angularTruncation_ang h.measurable_ang ε).comp (by unfold t; fun_prop)
  have hψu : Measurable (fun σ => ψ (r * ‖u σ‖)) :=
    hψ.comp (measurable_const.mul hu.norm.measurable)
  have hb₀ (σ : S) : 0 ≤ b (t σ) := (K.angularTruncation ε).ang_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbound 0)
  have hunit : ‖(‖z‖ : ℝ)⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hmass := h.lintegral_sphere_angularTruncation_le hd hunit hε
  simp only [real_inner_smul_left, ← div_eq_inv_mul] at hmass
  have hint : Integrable (fun σ => (b (t σ) * ψ (r * ‖u σ‖)) • u σ) (sphereMeasure d) := by
    refine ⟨((hb.mul hψu).smul hu.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hp (σ : S) :
        ENNReal.ofReal ‖(b (t σ) * ψ (r * ‖u σ‖)) • u σ‖ ≤
          ENNReal.ofReal (M * ‖z‖) * ENNReal.ofReal (b (t σ)) := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (hb₀ σ), Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (mul_nonneg hM (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hnorm : ‖u σ‖ ≤ ‖z‖ := norm_postVelStar_zero_le z (norm_eq_of_mem_sphere σ)
      calc
        b (t σ) * |ψ (r * ‖u σ‖)| * ‖u σ‖ ≤ b (t σ) * M * ‖z‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hbound _) (hb₀ σ)) hnorm
            (norm_nonneg _) (mul_nonneg (hb₀ σ) hM)
        _ = _ := by ring
    refine (lintegral_mono hp).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right hmass _).trans_lt (by finiteness)
  rw [smul_integral_smul_postVelStar_zero_eq_scaledMomentumTransfer
    (K.angularTruncation ε) s ψ r z hint]
  exact norm_scaledMomentumTransfer_le (h.angularTruncation ε) hd hs hbound hzero hR hr z

end KineticTheory.Boltzmann.NonCutoff

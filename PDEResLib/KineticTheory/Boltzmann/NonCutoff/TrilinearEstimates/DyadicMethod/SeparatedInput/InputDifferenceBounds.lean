import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.SegmentIntegralBounds

/-!
# Physical estimates for the separated input difference

For the large-displacement part, bound the two input evaluations separately.
For the small-displacement part, cancellation leaves the Hessian along the
segment. The bounds below are uniform in the partner velocity.
-/

open MeasureTheory Metric Set AffineMap
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The displacement constant `2^d C c_{d,s}` of He, Lemma 2.1, Step 1, where `c_{d,s}` is
`angularMomentConst d s`. The near and far parts of the input difference carry it with the
factors `2^{1-s} r^{2-2s}` and `2 · 2^s r^{-2s}`. -/
def displacementConst (d : ℕ) (s : ℝ) (C : ℝ≥0) : ℝ≥0∞ :=
  2 ^ d * (C * ENNReal.ofReal (angularMomentConst d s))

/-- `displacementConst d s C` is finite. -/
theorem displacementConst_ne_top (d : ℕ) (s : ℝ) (C : ℝ≥0) : displacementConst d s C ≠ ⊤ := by
  unfold displacementConst
  finiteness

/-- Factor `displacementConst` out of the constant of a displacement moment bound. -/
theorem pow_mul_ofReal_mul_angularMomentConst_mul {d : ℕ} {s : ℝ} (hs : s < 1) (C : ℝ≥0)
    (a b : ℝ) :
    (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal (a * angularMomentConst d s * b)) =
      displacementConst d s C * ENNReal.ofReal (a * b) := by
  rw [displacementConst, show a * angularMomentConst d s * b = angularMomentConst d s * (a * b) by
    ring, ENNReal.ofReal_mul (angularMomentConst_nonneg hs)]
  ac_rfl

/-- Large-displacement bound in He, Lemma 2.1, Step 1.2, for a kinetic
profile with bounded weighted supremum. Integrating against the partner
input costs its `L¹` norm. -/
theorem HasAngularTailBound.lintegral_large_inputDifference_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {Φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ u > 0, |Φ u| ≤ M * u ^ (-2 * s))
    {g f : Vel d → ℂ} (hg : Continuous g) (hf : Continuous f) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if r < ‖postVel v vs σ - v‖ then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * |Φ ‖v - vs‖|)
        else 0) * (‖g v - g (postVel v vs σ)‖ₑ * ‖f (postVel v vs σ)‖ₑ)
      ∂sphereMeasure d ≤
      ENNReal.ofReal M * (2 * displacementConst d s C * ENNReal.ofReal (2 ^ s * r ^ (-2 * s))) *
        (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
  let S := sphere (0 : Vel d) 1
  let A := (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal (2 ^ s * angularMomentConst d s * r ^ (-2 * s)))
  let W (v : Vel d) (σ : S) :=
    if r < ‖postVel v vs σ - v‖ then
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) * ‖v - vs‖ ^ (-2 * s))
      else 0
  have hW : Measurable (Function.uncurry W) := by
    apply Measurable.ite
    · apply measurableSet_lt measurable_const
      unfold postVel
      fun_prop
    · refine Measurable.ennreal_ofReal ((h.measurable_ang.comp ?_).mul ?_)
      · fun_prop
      · exact (measurable_fst.sub_const vs).norm.pow_const _
    · exact measurable_const
  have hA {k : ℝ} (hk : k ∈ Icc 0 1) {F : Vel d → ℝ≥0∞} (hF : Continuous F) :
      ∫⁻ v, ∫⁻ σ, W v σ * F (lineMap v (postVel v vs σ) k) ∂sphereMeasure d ≤
        A * ∫⁻ w, F w :=
    h.lintegral_lintegral_large_displacement_comp_postVel_le hforward hd hs₀ hs vs hr hF hk
  have hg' : Continuous (fun v => ‖g v‖ₑ) := by fun_prop
  have hf' : Continuous (fun v => ‖f v‖ₑ) := by fun_prop
  have hpair (k : ℝ) (hk : k ∈ Icc 0 1) :
      ∫⁻ v, ∫⁻ σ, W v σ *
          (‖g (lineMap v (postVel v vs σ) k)‖ₑ * ‖f (postVel v vs σ)‖ₑ) ∂sphereMeasure d ≤
        A * (eLpNorm g 2 volume * eLpNorm f 2 volume) := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simpa only [AffineMap.lineMap_apply_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
      using lintegral_lintegral_comp_lineMap_postVel_mul_le vs W hW hA
        hg' hf' hk (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  let U (k : ℝ) (v : Vel d) (σ : S) :=
    W v σ * (‖g (lineMap v (postVel v vs σ) k)‖ₑ * ‖f (postVel v vs σ)‖ₑ)
  have hU (k : ℝ) : Measurable (Function.uncurry (U k)) := by
    apply hW.mul
    refine (hg'.measurable.comp ?_).mul (hf'.measurable.comp ?_)
    · simp only [lineMap_apply_module']
      unfold postVel
      fun_prop
    · unfold postVel
      fun_prop
  calc
    _ ≤ ∫⁻ v, ∫⁻ σ, ENNReal.ofReal M * (U 0 v σ + U 1 v σ) ∂sphereMeasure d := by
      apply lintegral_mono
      intro v
      apply lintegral_mono
      intro σ
      dsimp only
      simp only [U, W, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      split_ifs with hlarge
      · have hv : 0 < ‖v - vs‖ := by
          apply norm_pos_iff.mpr
          intro hv
          apply (not_lt_of_ge hr.le)
          have he : v = vs := sub_eq_zero.mp hv
          simpa [he, postVel, ← two_smul ℝ] using hlarge
        have hK := K.ang_nonneg (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
        have hbound := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΦ _ hv) hK)
        rw [mul_left_comm _ M, ENNReal.ofReal_mul hM] at hbound
        rw [← mul_add, ← add_mul]
        exact (mul_le_mul' hbound (mul_le_mul_left enorm_sub_le _)).trans_eq (by ac_rfl)
      · simp
    _ = ENNReal.ofReal M *
        ((∫⁻ v, ∫⁻ σ, U 0 v σ ∂sphereMeasure d) +
          (∫⁻ v, ∫⁻ σ, U 1 v σ ∂sphereMeasure d)) := by
      have hsum (v : Vel d) : (∫⁻ σ, U 0 v σ + U 1 v σ ∂sphereMeasure d) =
          (∫⁻ σ, U 0 v σ ∂sphereMeasure d) + ∫⁻ σ, U 1 v σ ∂sphereMeasure d :=
        lintegral_add_left ((hU 0).comp (measurable_const.prodMk measurable_id)) _
      simp_rw [lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top, hsum]
      congr 1
      exact lintegral_add_left (μ := (volume : Measure (Vel d)))
        ((hU 0).lintegral_prod_right' (ν := sphereMeasure d)) _
    _ ≤ _ := by
      have h0 := hpair 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      have h1 := hpair 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      rw [mul_assoc 2, ← pow_mul_ofReal_mul_angularMomentConst_mul hs, mul_assoc,
        mul_assoc 2, two_mul]
      exact mul_le_mul_right (add_le_add h0 h1) _

/-- Small-displacement pairing in He, Lemma 2.1, Step 1.1, for a
kinetic profile with bounded weighted supremum. The bound is uniform in
the point of the segment where the Hessian is evaluated. -/
theorem HasAngularTailBound.lintegral_small_inputDifference_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {Φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ u > 0, |Φ u| ≤ M * u ^ (-2 * s))
    {G : Vel d → ℝ} {f : Vel d → ℂ} (hG : Continuous G) (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (‖postVel v vs σ - v‖ ^ 2 * |Φ ‖v - vs‖|)) else 0) *
      (‖G (lineMap v (postVel v vs σ) t)‖ₑ * ‖f (postVel v vs σ)‖ₑ) ∂sphereMeasure d ≤
      ENNReal.ofReal M *
        (displacementConst d s C * ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s))) *
        (eLpNorm G 2 volume * eLpNorm f 2 volume) := by
  let S := sphere (0 : Vel d) 1
  let ν := sphereMeasure d
  let A := (2 : ℝ≥0∞) ^ d *
    (C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * r ^ (2 - 2 * s)))
  let W (v : Vel d) (σ : S) :=
    if ‖postVel v vs σ - v‖ ≤ r then
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (‖postVel v vs σ - v‖ ^ 2 * ‖v - vs‖ ^ (-2 * s))) else 0
  have hW : Measurable (Function.uncurry W) := by
    have hvp : Continuous (fun p : Vel d × S => postVel p.1 vs p.2) := by
      unfold postVel
      fun_prop
    apply Measurable.ite
      (measurableSet_le ((hvp.sub continuous_fst).norm.measurable) measurable_const)
    · exact ((h.measurable_ang.comp (by fun_prop)).mul
        ((hvp.sub continuous_fst).norm.measurable.pow_const _
          |>.mul ((measurable_fst.sub_const vs).norm.pow_const _))).ennreal_ofReal
    · exact measurable_const
  have hA {k : ℝ} (hk : k ∈ Icc 0 1) {F : Vel d → ℝ≥0∞} (hF : Continuous F) :
      ∫⁻ v, ∫⁻ σ, W v σ * F (lineMap v (postVel v vs σ) k) ∂ν ≤ A * ∫⁻ w, F w :=
    h.lintegral_lintegral_small_displacement_comp_postVel_le hforward hd hs vs hr hF hk
  let J (v : Vel d) (σ : S) :=
    ‖G (lineMap v (postVel v vs σ) t)‖ₑ * ‖f (postVel v vs σ)‖ₑ
  have hpoint : ∫⁻ v, ∫⁻ σ, W v σ * J v σ ∂ν ≤
      A * (eLpNorm G 2 volume * eLpNorm f 2 volume) := by
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simpa only [J, AffineMap.lineMap_apply_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
      using lintegral_lintegral_comp_lineMap_postVel_mul_le vs W hW hA
        hG.enorm hf.enorm ht (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  let P (v : Vel d) (σ : S) :=
    if ‖postVel v vs σ - v‖ ≤ r then
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
        (‖postVel v vs σ - v‖ ^ 2 * |Φ ‖v - vs‖|)) else 0
  have hPW (v : Vel d) (σ : S) : P v σ ≤ ENNReal.ofReal M * W v σ := by
    simp only [P, W]
    split_ifs
    · rcases eq_or_lt_of_le (norm_nonneg (v - vs)) with hv | hv
      · have he : v = vs := sub_eq_zero.mp (norm_eq_zero.mp hv.symm)
        have hpost : postVel v vs σ = v := by simp [he, postVel, ← two_smul ℝ]
        simp [hpost]
      · have hK := K.ang_nonneg (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)
        rw [← ENNReal.ofReal_mul hM]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hΦ _ hv) (sq_nonneg _)) hK).trans_eq (by ring)
    · simp
  rw [← pow_mul_ofReal_mul_angularMomentConst_mul hs, mul_assoc]
  change (∫⁻ v, ∫⁻ σ, P v σ * J v σ ∂ν) ≤
    ENNReal.ofReal M * (A * (eLpNorm G 2 volume * eLpNorm f 2 volume))
  calc
    _ ≤ ∫⁻ v, ∫⁻ σ, ENNReal.ofReal M * (W v σ * J v σ) ∂ν :=
      lintegral_mono fun v => lintegral_mono fun σ => by
        change P v σ * J v σ ≤ ENNReal.ofReal M * (W v σ * J v σ)
        exact (mul_le_mul_left (hPW v σ) (J v σ)).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by
      simp_rw [lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hpoint _

/-- Integration of the small-displacement majorant along the unit segment. -/
theorem HasAngularTailBound.lintegral_small_inputDifference_segment_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hforward : IsForwardSupported K)
    (hd : 2 ≤ d) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ u > 0, |Φ u| ≤ M * u ^ (-2 * s))
    {G : Vel d → ℝ} {f : Vel d → ℂ} (hG : Continuous G) (hf : Continuous f) :
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1, (∫⁻ t in Icc (0 : ℝ) 1,
      (if ‖postVel v vs σ - v‖ ≤ r then
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) *
          (‖postVel v vs σ - v‖ ^ 2 * |Φ ‖v - vs‖|)) else 0) *
      (‖G (lineMap (postVel v vs σ) v t)‖ₑ * ‖f (postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      ENNReal.ofReal M *
        (displacementConst d s C * ENNReal.ofReal (2 ^ (1 - s) * r ^ (2 - 2 * s))) *
        (eLpNorm G 2 volume * eLpNorm f 2 volume) := by
  refine lintegral_lintegral_segmentParameter_le _ ?_ ?_
  · let S := sphere (0 : Vel d) 1
    let P (p : ℝ × Vel d × S) := postVel p.2.1 vs p.2.2
    have hP : Continuous P := by unfold P postVel; fun_prop
    have hV : Continuous (fun p : ℝ × Vel d × S => p.2.1) := by fun_prop
    have hD := (hP.sub hV).norm.measurable
    have hline : Continuous (fun p : ℝ × Vel d × S => lineMap (P p) p.2.1 p.1) := by
      simp only [lineMap_apply_module']
      fun_prop
    apply Measurable.mul
    · apply Measurable.ite (measurableSet_le hD measurable_const)
      · have hΦabs : Measurable (fun p : ℝ × Vel d × S => |Φ ‖p.2.1 - vs‖|) :=
          continuous_abs.measurable.comp
            (hΦm.comp (hV.sub (continuous_const (y := vs))).norm.measurable)
        exact ((h.measurable_ang.comp (by fun_prop)).mul
          ((hD.pow_const _).mul hΦabs)).ennreal_ofReal
      · exact measurable_const
    · exact (hG.comp hline).enorm.measurable.mul (hf.comp hP).enorm.measurable
  · intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    simpa only [lineMap_apply_one_sub] using
      h.lintegral_small_inputDifference_le hforward hd hs vs hr hM hΦ hG hf ht'

end KineticTheory.Boltzmann.NonCutoff

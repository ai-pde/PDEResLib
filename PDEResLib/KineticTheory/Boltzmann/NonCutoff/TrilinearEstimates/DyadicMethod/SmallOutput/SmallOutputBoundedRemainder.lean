import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SmallOutput.SmallOutputRemainder

/-!
# The separated test remainder for a bounded kinetic weight
-/

open MeasureTheory Metric Set AffineMap
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- At fixed partner velocity, the near and far test remainders in
He, Lemma 2.2, are controlled by the weighted supremum of the kinetic profile.
The same angular minimum weight controls all terms. -/
theorem HasAngularTailBound.lintegral_lintegral_cutoffTestRemainder_le_of_weighted_bound
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) (vs : Vel d) {r : ℝ} (hr : 0 < r)
    {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ u > 0, |φ u| ≤ M * u ^ (-2 * s))
    {H T : Vel d → ℝ} (hH : Continuous H) (hT : ContDiff ℝ 2 T) :
    let D := (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal
      ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s))
    ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
        (‖φ ‖v - vs‖‖ₑ * ‖H v‖ₑ * ‖cutoffTestRemainder T r v (postVel v vs σ)‖ₑ)
        ∂sphereMeasure d ≤
      ENNReal.ofReal M * D * eLpNorm H 2 volume *
        (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume +
          2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm T 2 volume) := by
  intro D
  let S := sphere (0 : Vel d) 1
  let τ := sphereMeasure d
  let w (x : Vel d × S) := postVel x.1 vs x.2
  let b (x : Vel d × S) := K.ang (⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖)
  let δ (x : Vel d × S) := min (‖w x - x.1‖ ^ 2) (r ^ 2)
  let W (x : Vel d × S) :=
    ENNReal.ofReal (b x * δ x) * ENNReal.ofReal (‖x.1 - vs‖ ^ (-2 * s))
  let J (v : Vel d) := ‖fderiv ℝ (fderiv ℝ T) v‖ₑ
  let P (t : ℝ) (x : Vel d × S) := lineMap x.1 (w x) t
  let R := ENNReal.ofReal ((r ^ 2)⁻¹)
  have hw : Continuous w := by unfold w postVel; fun_prop
  have hδ : Measurable δ :=
    (((hw.measurable.sub measurable_fst).norm.pow_const (2 : ℕ)).min measurable_const)
  have hW : Measurable W :=
    ((h.measurable_ang.comp (by fun_prop : Measurable (fun x : Vel d × S =>
      ⟪x.1 - vs, (x.2 : Vel d)⟫ / ‖x.1 - vs‖))).mul hδ).ennreal_ofReal.mul
        ((measurable_fst.sub_const vs).norm.pow_const _).ennreal_ofReal
  letI : SeminormedAddCommGroup (Vel d →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  letI : SeminormedAddCommGroup (Vel d →L[ℝ] Vel d →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let DD : Vel d → (Vel d →L[ℝ] (Vel d →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ T)
  have hD : Continuous DD :=
    (hT.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hJ : Continuous J := continuous_enorm.comp hD
  have hP : Continuous (fun x : ℝ × Vel d × S => P x.1 x.2) := by
    simp only [P, lineMap_apply_module']
    fun_prop
  let A := D * ENNReal.ofReal (r ^ (2 - 2 * s))
  have hpair {G : Vel d → ℝ≥0∞} (hG : Continuous G) {k : ℝ} (hk : k ∈ Icc 0 1) :
      ∫⁻ v, ∫⁻ σ : S, W (v, σ) * (‖H v‖ₑ * G (P k (v, σ))) ∂τ ≤
        A * (eLpNorm H 2 volume * eLpNorm G 2 volume) := by
    have hA {t : ℝ} (ht : t ∈ Icc 0 1) {F : Vel d → ℝ≥0∞} (hF : Continuous F) :
        ∫⁻ v, ∫⁻ σ : S, W (v, σ) * F (P t (v, σ)) ∂τ ≤ A * ∫⁻ y, F y := by
      have hb := h.lintegral_lintegral_relative_min_comp_postVel_le hf hd hs₀ hs vs hr hF ht
      rw [show A = (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal
          ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s * r ^ (2 - 2 * s))) by
        have hc := angularMomentConst_nonneg (d := d) hs
        dsimp only [A, D]
        rw [ENNReal.ofReal_mul (show 0 ≤
          ((2 : ℝ) ^ (1 - s) + 2 ^ s) * angularMomentConst d s by positivity)]
        ac_rfl]
      simp only [W, b, δ, P, mul_assoc] at hb ⊢
      exact hb
    have hp₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hp : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hH.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hG.aestronglyMeasurable]
    simpa only [lineMap_apply_zero, ENNReal.toReal_ofNat, enorm_eq_self] using
      lintegral_lintegral_comp_lineMap_postVel_mul_le vs (fun v σ => W (v, σ)) hW
        hA hH.enorm hG (k := 0) (by simp) hk
  let N (x : Vel d × S) := ∫⁻ t in Icc (0 : ℝ) 1, W x * (‖H x.1‖ₑ * J (P t x))
  let F (k : ℝ) (x : Vel d × S) := W x * (‖H x.1‖ₑ * ‖T (P k x)‖ₑ)
  have hF (k : ℝ) : Measurable (F k) := by
    have hp : Measurable (P k) := by
      simp only [P, lineMap_apply_module']
      have hk : Measurable (fun _ : Vel d × S => k) := measurable_const
      exact (hk.smul (hw.measurable.sub measurable_fst)).add measurable_fst
    have hh : Measurable (fun x : Vel d × S => ‖H x.1‖ₑ) :=
      hH.enorm.measurable.comp measurable_fst
    exact hW.mul (hh.mul (hT.continuous.enorm.measurable.comp hp))
  have hnear : (∫⁻ v, ∫⁻ σ : S, N (v, σ) ∂τ) ≤
      A * (eLpNorm H 2 volume * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume) := by
    apply lintegral_lintegral_segmentParameter_le
    · exact (hW.comp measurable_snd).mul
        ((hH.enorm.measurable.comp measurable_snd.fst).mul
          (hJ.measurable.comp hP.measurable))
    · intro t ht
      have he : eLpNorm J 2 volume = eLpNorm DD 2 volume :=
        eLpNorm_eNorm DD hD.aestronglyMeasurable
      simpa only [he] using hpair hJ ht
  have hfar {k : ℝ} (hk : k ∈ Icc 0 1) :
      (∫⁻ v, ∫⁻ σ : S, F k (v, σ) ∂τ) ≤
        A * (eLpNorm H 2 volume * eLpNorm T 2 volume) := by
    simpa only [F, eLpNorm_eNorm _ hT.continuous.aestronglyMeasurable] using
      hpair hT.continuous.enorm hk
  have hpoint (x : Vel d × S) :
      ENNReal.ofReal (b x) *
        (‖φ ‖x.1 - vs‖‖ₑ * ‖H x.1‖ₑ * ‖cutoffTestRemainder T r x.1 (w x)‖ₑ) ≤
        ENNReal.ofReal M * (N x + R * (F 0 x + F 1 x)) := by
    by_cases hz : x.1 = vs
    · have he : w x = x.1 := by simp [w, hz, postVel, ← two_smul ℝ]
      simp only [he, cutoffTestRemainder, sub_self, norm_zero, map_zero, ite_self,
        enorm_zero, mul_zero, zero_le]
    have hφ' : ‖φ ‖x.1 - vs‖‖ₑ ≤
        ENNReal.ofReal M * ENNReal.ofReal (‖x.1 - vs‖ ^ (-2 * s)) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (hφ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
    refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hφ' _) _) _).trans ?_
    by_cases hcut : ‖w x - x.1‖ ≤ r
    · have ht := enorm_sub_sub_fderiv_le_lintegral_fderiv_fderiv hT x.1 (w x - x.1)
      rw [show x.1 + (w x - x.1) = w x by abel] at ht
      have he (t : ℝ) : x.1 + t • (w x - x.1) = P t x := by
        simp only [P, lineMap_apply_module']
        exact add_comm _ _
      simp_rw [he] at ht
      simp only [cutoffTestRemainder, if_pos hcut]
      refine le_trans (mul_le_mul_right (mul_le_mul_right ht _) _) ?_
      refine le_trans ?_ (mul_le_mul_right le_self_add _)
      have hY : Measurable (fun t : ℝ => J (P t x)) :=
        hJ.measurable.comp lineMap_continuous.measurable
      have hNform : N x = W x * ‖H x.1‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, J (P t x) := by
        dsimp only [N]
        simp_rw [← mul_assoc]
        rw [lintegral_const_mul _ hY]
      rw [hNform]
      dsimp only [W, δ]
      rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hcut _),
        ENNReal.ofReal_mul (show 0 ≤ b x from K.ang_nonneg _)]
      dsimp only [J]
      exact le_of_eq (by ac_rfl)
    · simp only [cutoffTestRemainder, if_neg hcut, sub_zero]
      refine le_trans (mul_le_mul_right (mul_le_mul_right enorm_sub_le _) _) ?_
      refine le_trans ?_ (mul_le_mul_right le_add_self _)
      have he : R * ENNReal.ofReal (b x * r ^ 2) = ENNReal.ofReal (b x) := by
        dsimp only [R]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      simp only [F, W, δ, min_eq_right (pow_le_pow_left₀ hr.le (lt_of_not_ge hcut).le _),
        P, lineMap_apply_zero, lineMap_apply_one, ← mul_add]
      rw [← he]
      exact le_of_eq (by ac_rfl)
  calc
    _ ≤ ∫⁻ v, ∫⁻ σ : S, ENNReal.ofReal M * (N (v, σ) + R * (F 0 (v, σ) + F 1 (v, σ))) ∂τ :=
      lintegral_mono fun v => lintegral_mono fun σ => hpoint (v, σ)
    _ = ENNReal.ofReal M * ((∫⁻ v, ∫⁻ σ : S, N (v, σ) ∂τ) +
        R * ((∫⁻ v, ∫⁻ σ : S, F 0 (v, σ) ∂τ) + ∫⁻ v, ∫⁻ σ : S, F 1 (v, σ) ∂τ)) := by
      have hSumF : Measurable (fun x : Vel d × S => R * (F 0 x + F 1 x)) :=
        measurable_const.mul ((hF 0).add (hF 1))
      have hsum (v : Vel d) :
          (∫⁻ σ : S, N (v, σ) + R * (F 0 (v, σ) + F 1 (v, σ)) ∂τ) =
            R * ((∫⁻ σ : S, F 0 (v, σ) ∂τ) + ∫⁻ σ : S, F 1 (v, σ) ∂τ) +
              (∫⁻ σ : S, N (v, σ) ∂τ) := by
        have hmv : Measurable (fun σ : S => R * (F 0 (v, σ) + F 1 (v, σ))) :=
          hSumF.comp (measurable_const.prodMk measurable_id)
        have hFv : Measurable (fun σ : S => F 0 (v, σ)) :=
          (hF 0).comp (measurable_const.prodMk measurable_id)
        simp_rw [add_comm (N (v, _))]
        rw [lintegral_add_left hmv, lintegral_const_mul' R _ ENNReal.ofReal_ne_top,
          lintegral_add_left hFv]
      let G (v : Vel d) :=
        R * ((∫⁻ σ : S, F 0 (v, σ) ∂τ) + ∫⁻ σ : S, F 1 (v, σ) ∂τ) +
          ∫⁻ σ : S, N (v, σ) ∂τ
      have he (v : Vel d) :
          (∫⁻ σ : S, ENNReal.ofReal M * (N (v, σ) + R * (F 0 (v, σ) + F 1 (v, σ))) ∂τ) =
            ENNReal.ofReal M * G v := by
        rw [lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top, hsum]
      simp_rw [he]
      rw [lintegral_const_mul' (ENNReal.ofReal M) G ENNReal.ofReal_ne_top]
      dsimp only [G]
      have hmv : Measurable (fun v : Vel d => R *
          ((∫⁻ σ : S, F 0 (v, σ) ∂τ) + ∫⁻ σ : S, F 1 (v, σ) ∂τ)) :=
        measurable_const.mul (((hF 0).lintegral_prod_right' (ν := τ)).add
          ((hF 1).lintegral_prod_right' (ν := τ)))
      have hF0 : Measurable (fun v : Vel d => ∫⁻ σ : S, F 0 (v, σ) ∂τ) :=
        (hF 0).lintegral_prod_right' (ν := τ)
      rw [lintegral_add_left hmv, lintegral_const_mul' R _ ENNReal.ofReal_ne_top,
        lintegral_add_left hF0, add_comm (R * _)]
    _ ≤ _ := by
      refine (mul_le_mul_right (add_le_add hnear
        (mul_le_mul_right (add_le_add (hfar (k := 0) (by simp)) (hfar (k := 1) (by simp))) _)) _
        ).trans_eq ?_
      have hscale : R * ENNReal.ofReal (r ^ (2 - 2 * s)) = ENNReal.ofReal (r ^ (-2 * s)) := by
        dsimp only [R]
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
          ← Real.rpow_add hr]
        congr 2
        ring
      rw [← two_mul, ← hscale]
      dsimp only [A]
      simp only [mul_add]
      congr 1 <;> ac_rfl

/-- Integration over the partner velocity costs its (L^1) norm. -/
theorem HasAngularTailBound.lintegral_physical_cutoffTestRemainder_le_of_weighted_bound
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r : ℝ} (hr : 0 < r)
    {φ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ u > 0, |φ u| ≤ M * u ^ (-2 * s))
    {g H T : Vel d → ℝ} (hg : Measurable g) (hH : Continuous H) (hT : ContDiff ℝ 2 T) :
    let D := (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal
      ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s))
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
        (‖φ ‖v - vs‖‖ₑ * ‖H v‖ₑ * (‖g vs‖ₑ *
          ‖cutoffTestRemainder T r v (postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      ENNReal.ofReal M * D * (eLpNorm g 1 volume * eLpNorm H 2 volume) *
        (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume +
          2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm T 2 volume) := by
  intro D
  let B := ENNReal.ofReal M * D * eLpNorm H 2 volume *
    (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume +
      2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm T 2 volume)
  refine le_trans (lintegral_mono (g := fun vs => ‖g vs‖ₑ * B) fun vs => ?_) ?_
  · have he (v : Vel d) (σ : sphere (0 : Vel d) 1) :
        ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
          (‖φ ‖v - vs‖‖ₑ * ‖H v‖ₑ * (‖g vs‖ₑ *
            ‖cutoffTestRemainder T r v (postVel v vs σ)‖ₑ)) =
        ‖g vs‖ₑ * (ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
          (‖φ ‖v - vs‖‖ₑ * ‖H v‖ₑ * ‖cutoffTestRemainder T r v (postVel v vs σ)‖ₑ)) := by
      ac_rfl
    simp_rw [he, lintegral_const_mul' ‖g vs‖ₑ _ (enorm_ne_top : ‖g vs‖ₑ ≠ ⊤)]
    exact mul_le_mul_right
      (h.lintegral_lintegral_cutoffTestRemainder_le_of_weighted_bound
        hf hd hs₀ hs vs hr hM hφ hH hT) _
  · rw [lintegral_mul_const'' _ hg.enorm.aemeasurable, ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    let u := eLpNorm g 1 volume
    let v := eLpNorm H 2 volume
    let W := ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume +
      2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm T 2 volume
    change u * (ENNReal.ofReal M * D * v * W) ≤ ENNReal.ofReal M * D * (u * v) * W
    exact le_of_eq (by ac_rfl)

end KineticTheory.Boltzmann.NonCutoff

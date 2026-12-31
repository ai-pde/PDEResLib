import PDEResLib.KineticTheory.Boltzmann.NonCutoff.TrilinearEstimates.DyadicMethod.SeparatedInput.SingularInputDifference

/-!
# The near and far remainder in the separated test estimate
-/

open MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

/-- The test difference with its linear term removed at small displacement. -/
def cutoffTestRemainder {d : ℕ} (T : Vel d → ℝ) (r : ℝ) (v w : Vel d) : ℝ :=
  T w - T v - if ‖w - v‖ ≤ r then fderiv ℝ T v (w - v) else 0

/-- The near Hessian and far endpoint terms from He, Lemma 2.2(3).
Both use the same weighted kinetic norm and the unshifted second input. -/
theorem HasAngularTailBound.lintegral_physical_cutoffTestRemainder_le
    {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hf : IsForwardSupported K)
    (hd : 2 ≤ d) (hs₀ : 0 ≤ s) (hs : s < 1) {r : ℝ} (hr : 0 < r)
    {Φ g H T : Vel d → ℝ}
    (hΦ : Measurable Φ) (hg : Measurable g) (hH : Measurable H) (hT : ContDiff ℝ 2 T) :
    let A := fun z ↦ ENNReal.ofReal (‖z‖ ^ (2 * s)) * ‖Φ z‖ₑ
    let D₁ := C * ENNReal.ofReal (angularMomentConst d s)
    let D₂ := (2 : ℝ≥0∞) ^ d * (C * ENNReal.ofReal
      ((2 ^ (1 - s) + 2 ^ s) * angularMomentConst d s))
    ∫⁻ vs : Vel d, ∫⁻ v, ∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖)) *
        (‖Φ (v - vs)‖ₑ * ‖H v‖ₑ * (‖g vs‖ₑ *
          ‖cutoffTestRemainder T r v (postVel v vs σ)‖ₑ)) ∂sphereMeasure d ≤
      (D₁ ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ)) *
        (eLpNorm A 2 volume * eLpNorm H 2 volume * eLpNorm g 2 volume) *
        (ENNReal.ofReal (r ^ (2 - 2 * s)) * eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume +
          2 * ENNReal.ofReal (r ^ (-2 * s)) * eLpNorm T 2 volume) := by
  intro A D₁ D₂
  let S := sphere (0 : Vel d) 1
  let X := Vel d × Vel d × S
  let w (x : X) := postVel x.2.1 x.1 x.2.2
  let z (x : X) := x.2.1 - x.1
  let J (x : X) := ENNReal.ofReal (K.ang (⟪z x, (x.2.2 : Vel d)⟫ / ‖z x‖))
  let P (x : X) := ‖Φ (z x)‖ₑ * ‖H x.2.1‖ₑ * ‖g x.1‖ₑ
  let Δ (x : X) := T (w x) - T x.2.1
  let E : Set X := {x | ‖w x - x.2.1‖ ≤ r}
  let R (x : X) := Δ x - fderiv ℝ T x.2.1 (w x - x.2.1)
  let F (x : X) := (if x ∈ E then J x else 0) * (P x * ‖R x‖ₑ)
  let G (x : X) := (if r < ‖w x - x.2.1‖ then J x else 0) * (P x * ‖Δ x‖ₑ)
  have hw : Continuous w := by unfold w postVel; fun_prop
  have hE : MeasurableSet E :=
    measurableSet_le ((hw.sub continuous_snd.fst).norm.measurable) measurable_const
  have hP : Measurable P :=
    (((hΦ.comp (measurable_snd.fst.sub measurable_fst)).eNorm.mul
      (hH.comp measurable_snd.fst).eNorm).mul (hg.comp measurable_fst).eNorm)
  have hJ : Measurable J := (h.measurable_ang.comp (by unfold z; fun_prop)).ennreal_ofReal
  have hΔ : Continuous Δ := (hT.continuous.comp hw).sub (hT.continuous.comp continuous_snd.fst)
  have hR : Continuous R :=
    hΔ.sub (((hT.continuous_fderiv (by norm_num)).comp continuous_snd.fst).clm_apply
      (hw.sub continuous_snd.fst))
  have hFm : Measurable F :=
    (hJ.indicator hE).mul (hP.mul hR.eNorm.measurable)
  have hsplit (x : X) :
      J x * (‖Φ (z x)‖ₑ * ‖H x.2.1‖ₑ *
        (‖g x.1‖ₑ * ‖cutoffTestRemainder T r x.2.1 (w x)‖ₑ)) = F x + G x := by
    by_cases hx : ‖w x - x.2.1‖ ≤ r
    · have hm : x ∈ E := hx
      simp only [F, G, P, R, Δ, cutoffTestRemainder, ite_eq_left hm, ite_eq_left hx,
        ite_eq_right (not_lt_of_ge hx), zero_mul, add_zero]
      ac_rfl
    · have hm : x ∉ E := hx
      simp only [F, G, P, Δ, cutoffTestRemainder, ite_eq_right hm, ite_eq_right hx,
        ite_eq_left (lt_of_not_ge hx), zero_mul, zero_add, sub_zero]
      ac_rfl
  have hFn (vs v : Vel d) :
      Measurable (fun σ : S ↦ F (vs, v, σ)) :=
    hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hFv (vs : Vel d) : Measurable (fun v : Vel d ↦ ∫⁻ σ : S, F (vs,v,σ) ∂sphereMeasure d) :=
    (hFm.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
  have hFs : Measurable (fun vs : Vel d ↦
      ∫⁻ v : Vel d, ∫⁻ σ : S, F (vs,v,σ) ∂sphereMeasure d) :=
    ((hFm.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
        (ν := sphereMeasure d)).lintegral_prod_right'
  have hnear := h.lintegral_small_physical_testRemainder_le hf hd hs₀ hs hr
    hΦ hg hT (Complex.continuous_ofReal.measurable.comp hH)
  have hfar := h.lintegral_large_physical_difference_mul_comp_lineMap_le hf hd hs₀ hs hr
    hΦ hg hT.continuous (Complex.continuous_ofReal.measurable.comp hH) 0
  have hn : eLpNorm (Complex.ofReal ∘ H) 2 volume = eLpNorm H 2 volume :=
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hH.aestronglyMeasurable)
      hH.aestronglyMeasurable (ae_of_all _ fun v ↦ Complex.norm_real (H v))
  simp only [hn, AffineMap.lineMap_apply_zero] at hnear hfar
  have hsum : (∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S,
      F (vs,v,σ) + G (vs,v,σ) ∂sphereMeasure d) =
      (∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S, F (vs,v,σ) ∂sphereMeasure d) +
      ∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S, G (vs,v,σ) ∂sphereMeasure d := by
    simp_rw [lintegral_add_left (hFn _ _), lintegral_add_left (hFv _), lintegral_add_left hFs]
  calc
    _ = ∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S,
        F (vs,v,σ) + G (vs,v,σ) ∂sphereMeasure d :=
      lintegral_congr fun vs ↦ lintegral_congr fun v ↦ lintegral_congr fun σ ↦
        hsplit (vs,v,σ)
    _ ≤ _ := by
      rw [hsum]
      have hnear' : (∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S, F (vs,v,σ) ∂sphereMeasure d) ≤
          (D₁ ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ)) * ENNReal.ofReal (r ^ (2 - 2 * s)) *
            (eLpNorm A 2 volume * eLpNorm H 2 volume * eLpNorm g 2 volume *
              eLpNorm (fderiv ℝ (fderiv ℝ T)) 2 volume) := by
        refine le_trans ?_ hnear
        refine lintegral_mono fun vs ↦ lintegral_mono fun v ↦ lintegral_mono fun σ ↦ ?_
        simp only [F, E, Set.mem_ofPred_eq, J, z, P, R, Δ, w, ← ofReal_norm,
          Function.comp_apply, Complex.norm_real, mul_assoc, le_refl]
      have hfar' : (∫⁻ vs : Vel d, ∫⁻ v : Vel d, ∫⁻ σ : S, G (vs,v,σ) ∂sphereMeasure d) ≤
          2 * (D₁ ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ)) * ENNReal.ofReal (r ^ (-2 * s)) *
            (eLpNorm A 2 volume * eLpNorm H 2 volume * eLpNorm g 2 volume *
              eLpNorm T 2 volume) := by
        refine le_trans ?_ hfar
        refine lintegral_mono fun vs ↦ lintegral_mono fun v ↦ lintegral_mono fun σ ↦ ?_
        simp only [G, J, z, P, Δ, w, ← ofReal_norm, Function.comp_apply, Complex.norm_real]
        rw [norm_sub_rev (T v) (T (postVel v vs σ))]
        simp only [mul_assoc, le_refl]
      refine (add_le_add hnear' hfar').trans_eq ?_
      rw [mul_add]
      congr 1 <;> ac_rfl

end KineticTheory.Boltzmann.NonCutoff

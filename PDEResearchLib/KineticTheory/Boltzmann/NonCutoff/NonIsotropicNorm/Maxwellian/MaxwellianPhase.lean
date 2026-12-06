import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Kernel

/-!
# Fourier phase estimate for Maxwell molecule collision energies

The angular phase error in AMUXY JFA (2012), Lemma 2.17.
-/

open MeasureTheory Metric PDEResLib ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- The squared Fourier phase error is bounded by the angular minimum
moment at the inverse velocity scale, as in AMUXY JFA (2012), Lemma 2.17. -/
theorem HasAngularTailBound.lintegral_translationDiffSymbol_postVelStar_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) (v ξ : Vel d) :
    (∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
        ‖translationDiffSymbol (-v) (postVelStar ξ 0 σ)‖ ^ 2) ∂sphereMeasure d) ≤
      C * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s *
        ‖v‖ ^ (2 * s) * ‖ξ‖ ^ (2 * s)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [translationDiffSymbol]
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let A : ℝ := 4 + (2 * Real.pi) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₄ : 4 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have hmin (z : Vel d) :
      ‖translationDiffSymbol (-v) z‖ ^ 2 ≤ A * ‖v‖ ^ 2 * min (‖z‖ ^ 2) (‖v‖⁻¹ ^ 2) := by
    rw [mul_min_of_nonneg _ _ (mul_nonneg hA (sq_nonneg _))]
    refine le_min ?_ ?_
    · have he := norm_translationDiffSymbol_le_mul (-v) z
      rw [norm_neg] at he
      calc
        _ ≤ (2 * Real.pi * (‖v‖ * ‖z‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) he _
        _ = (2 * Real.pi) ^ 2 * (‖v‖ ^ 2 * ‖z‖ ^ 2) := by ring
        _ ≤ _ := by rw [mul_assoc]; gcongr; dsimp [A]; linarith
    · have he := pow_le_pow_left₀ (norm_nonneg _)
          (norm_translationDiffSymbol_le_two (-v) z) 2
      have hcancel : A * ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2) = A := by field_simp
      rw [hcancel]
      exact he.trans (by norm_num; exact hA₄)
  have hscale :
      ‖v‖ ^ 2 * (‖v‖⁻¹ : ℝ) ^ (2 - 2 * s) = ‖v‖ ^ (2 * s) := by
    rw [Real.inv_rpow hv₀.le, Real.rpow_sub hv₀, Real.rpow_two]
    field_simp
  calc
    _ ≤ ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (A * ‖v‖ ^ 2) *
        ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
          min (‖postVelStar ξ 0 σ‖ ^ 2) (‖v‖⁻¹ ^ 2)) ∂sphereMeasure d := by
      apply lintegral_mono
      intro σ
      dsimp only
      rw [← ENNReal.ofReal_mul (mul_nonneg hA (sq_nonneg _)), mul_left_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmin _) (K.ang_nonneg _))
    _ ≤ ENNReal.ofReal (A * ‖v‖ ^ 2) * (C *
        ENNReal.ofReal (angularMomentConst d s * (‖v‖⁻¹ : ℝ) ^ (2 - 2 * s) *
          ‖ξ‖ ^ (2 * s))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (h.lintegral_sphere_min_postVelStar_le hd hs ξ (inv_pos.mpr hv₀)) _
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg hA (sq_nonneg _))]
      congr 2
      dsimp only [A]
      calc
        _ = (4 + (2 * Real.pi) ^ 2) * angularMomentConst d s *
          (‖v‖ ^ 2 * (‖v‖⁻¹ : ℝ) ^ (2 - 2 * s)) * ‖ξ‖ ^ (2 * s) := by ring
        _ = _ := by rw [hscale]

/-- The squared translation phase is bounded and can multiply any integrable background. -/
theorem integrable_mul_translationDiffSymbol_sq {M : Vel d → ℝ}
    (hM : Integrable M) (z : Vel d) :
    Integrable (fun w => M w * ‖translationDiffSymbol (-w) z‖ ^ 2) := by
  let e (w : Vel d) : ℝ := ‖(𝐞 (-⟪w, z⟫) : ℂ) - 1‖ ^ 2
  have hE (w : Vel d) : e w = ‖translationDiffSymbol (-w) z‖ ^ 2 := by
    simp [translationDiffSymbol, e, inner_neg_left]
  simp_rw [← hE]
  apply hM.mul_bdd (c := 4) (by unfold e; fun_prop)
  refine ae_of_all _ fun w => ?_
  change ‖e w‖ ≤ 4
  rw [Real.norm_of_nonneg (show 0 ≤ e w from sq_nonneg _), hE]
  calc
    _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_translationDiffSymbol_le_two (-w) z) 2
    _ = 4 := by norm_num

/-- For a probability density, the Fourier quadratic form in Lemma 2.17
is bounded by the difference square and the squared translation phase. -/
theorem fourier_collisionDifference_sq_le {M : Vel d → ℝ}
    (hM : Integrable M) (hM₀ : ∀ w, 0 ≤ M w) (hmass : ∫ w, M w = 1)
    (z : Vel d) (u v : ℂ) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (𝓕 (fun w => (M w : ℂ)) z * v * conj u).re ≤
      2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2 *
        ∫ w, M w * ‖translationDiffSymbol (-w) z‖ ^ 2 := by
  let c (w : Vel d) : ℂ := 𝐞 (-⟪w, z⟫)
  let q (w : Vel d) : ℝ := ‖v - conj (c w) * u‖ ^ 2
  let e (w : Vel d) : ℝ := ‖c w - 1‖ ^ 2
  have hc : Continuous c := by unfold c; fun_prop
  have hc₁ (w : Vel d) : ‖c w‖ = 1 := Circle.norm_coe _
  have hE (w : Vel d) : e w = ‖translationDiffSymbol (-w) z‖ ^ 2 := by
    simp [translationDiffSymbol, e, c, inner_neg_left]
  have he : Integrable (fun w => M w * e w) := by
    simp_rw [hE]
    exact integrable_mul_translationDiffSymbol_sq hM z
  have hce : Integrable (fun w => (M w : ℂ) * c w) :=
    hM.ofReal.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun w => (hc₁ w).le)
  have hF : (∫ w, (M w : ℂ) * c w) = 𝓕 (fun w => (M w : ℂ)) z := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [c, Circle.smul_def, smul_eq_mul, mul_comm]
  let L : ℝ := ‖u‖ ^ 2 + ‖v‖ ^ 2
  let T (w : Vel d) : ℂ := (M w : ℂ) * c w * v * conj u
  have hT : Integrable T := (hce.mul_const v).mul_const (conj u)
  have hpoly (w : Vel d) : M w * q w = M w * L - 2 * (T w).re := by
    have hunit := Complex.sq_norm (c w)
    rw [hc₁, one_pow, Complex.normSq_apply] at hunit
    simp only [q, L, T, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination M w * (u.re ^ 2 + u.im ^ 2) * hunit.symm
  have hTre : Integrable (fun w => (T w).re) := hT.re
  have hq : Integrable (fun w => M w * q w) :=
    ((hM.mul_const L).sub (hTre.const_mul 2)).congr (ae_of_all _ fun w => (hpoly w).symm)
  have hsplit (w : Vel d) : q w ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2 * e w := by
    have hnorm : ‖(1 - conj (c w)) * u‖ = ‖c w - 1‖ * ‖u‖ := by
      rw [norm_mul, show (1 : ℂ) = conj (1 : ℂ) by simp, ← map_sub, Complex.norm_conj,
        norm_sub_rev]
      simp
    have hd := norm_add_le (v - u) ((1 - conj (c w)) * u)
    rw [show v - u + (1 - conj (c w)) * u = v - conj (c w) * u by ring,
      hnorm, norm_sub_rev v u] at hd
    have hk := pow_le_pow_left₀ (norm_nonneg _) hd 2
    dsimp only [q, e]
    nlinarith [sq_nonneg (‖u - v‖ - ‖c w - 1‖ * ‖u‖)]
  have hR : Integrable (fun w => M w * (2 * ‖u - v‖ ^ 2) + 2 * ‖u‖ ^ 2 * (M w * e w)) :=
    (hM.mul_const _).add (he.const_mul _)
  calc
    _ = ∫ w, M w * q w := by
      simp_rw [hpoly]
      rw [integral_sub (hM.mul_const L) (hTre.const_mul 2), integral_mul_const,
        integral_const_mul, hmass, one_mul]
      have hre : (∫ w, Complex.re (T w)) = Complex.re (∫ w, T w) := integral_re hT
      rw [hre]
      have hTint : (∫ w, T w) = 𝓕 (fun w => (M w : ℂ)) z * v * conj u := by
        unfold T
        rw [integral_mul_const, integral_mul_const, hF]
      rw [hTint]
    _ ≤ ∫ w, M w * (2 * ‖u - v‖ ^ 2) + 2 * ‖u‖ ^ 2 * (M w * e w) := by
      apply integral_mono hq hR
      intro w
      have hw := mul_le_mul_of_nonneg_left (hsplit w) (hM₀ w)
      convert hw using 1
      ring
    _ = _ := by
      rw [integral_add (hM.mul_const _) (he.const_mul _), integral_mul_const,
        hmass, one_mul, integral_const_mul]
      simp_rw [hE]

/-- The background-averaged phase error is bounded by its velocity
moment times the frequency weight. -/
theorem HasAngularTailBound.lintegral_lintegral_translationDiffSymbol_postVelStar_sq_le
    {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C)
    (hd : 2 ≤ d) (hs₀ : 0 < s) (hs : s < 1) {M : Vel d → ℝ} (hM : Measurable M)
    (ξ : Vel d) :
    (∫⁻ σ : sphere (0 : Vel d) 1,
      ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖)) *
        (∫⁻ w, ENNReal.ofReal (M w) *
          ENNReal.ofReal (‖translationDiffSymbol (-w) (postVelStar ξ 0 σ)‖ ^ 2))
        ∂sphereMeasure d) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s) *
        ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        (∫⁻ w, ENNReal.ofReal (M w) * ENNReal.ofReal (‖w‖ ^ (2 * s))) := by
  let S := sphere (0 : Vel d) 1
  let A (σ : S) := ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖))
  let P (σ : S) (w : Vel d) :=
    ENNReal.ofReal (‖translationDiffSymbol (-w) (postVelStar ξ 0 σ)‖ ^ 2)
  let M₀ (w : Vel d) := ENNReal.ofReal (M w)
  let D := (C : ℝ≥0∞) * ENNReal.ofReal ((4 + (2 * Real.pi) ^ 2) * angularMomentConst d s)
  have hA : Measurable A := (h.measurable_ang.comp (by fun_prop)).ennreal_ofReal
  have harg : Measurable (fun p : S × Vel d => (-p.2, postVelStar ξ 0 p.1)) := by
    fun_prop
  have hP₂ : Measurable (Function.uncurry P) :=
    ((measurable_translationDiffSymbol.comp harg).norm.pow_const 2).ennreal_ofReal
  have hP (σ : S) : Measurable (P σ) := hP₂.of_uncurry_left
  have hM₀ : Measurable M₀ := hM.ennreal_ofReal
  change (∫⁻ σ : S, A σ * (∫⁻ w, M₀ w * P σ w) ∂sphereMeasure d) ≤ _
  have hinto (σ : S) : A σ * (∫⁻ w, M₀ w * P σ w) =
      ∫⁻ w, A σ * (M₀ w * P σ w) := (lintegral_const_mul _ (hM₀.mul (hP σ))).symm
  simp_rw [hinto]
  have hjoint : Measurable (Function.uncurry fun σ w => A σ * (M₀ w * P σ w)) :=
    (hA.comp measurable_fst).mul ((hM₀.comp measurable_snd).mul hP₂)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  calc
    _ = ∫⁻ w, M₀ w * (∫⁻ σ : S, A σ * P σ w ∂sphereMeasure d) := by
      apply lintegral_congr
      intro w
      simp_rw [mul_left_comm (A _) (M₀ w)]
      have hw : Measurable (fun σ : S => P σ w) := hP₂.of_uncurry_right
      exact lintegral_const_mul _ (hA.mul hw)
    _ ≤ ∫⁻ w, M₀ w * (D * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ENNReal.ofReal (‖w‖ ^ (2 * s))) := by
      apply lintegral_mono
      intro w
      apply mul_le_mul_right
      have he := h.lintegral_translationDiffSymbol_postVelStar_sq_le hd hs₀ hs w ξ
      have hmul (σ : S) : A σ * P σ w =
          ENNReal.ofReal (K.ang (⟪ξ, (σ : Vel d)⟫ / ‖ξ‖) *
            ‖translationDiffSymbol (-w) (postVelStar ξ 0 σ)‖ ^ 2) :=
        (ENNReal.ofReal_mul (K.ang_nonneg _)).symm
      simp_rw [hmul]
      refine he.trans_eq ?_
      have hc : 0 ≤ (4 + (2 * Real.pi) ^ 2) * angularMomentConst d s :=
        mul_nonneg (by positivity) (angularMomentConst_nonneg hs)
      rw [ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _)),
        ENNReal.ofReal_mul hc]
      dsimp only [D]
      simp only [mul_assoc]
      rw [mul_comm (ENNReal.ofReal (‖w‖ ^ (2 * s))) (ENNReal.ofReal (‖ξ‖ ^ (2 * s)))]
    _ = _ := by
      change _ = (D * ENNReal.ofReal (‖ξ‖ ^ (2 * s))) * _
      have he (w : Vel d) :
          M₀ w * (D * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * ENNReal.ofReal (‖w‖ ^ (2 * s))) =
            (D * ENNReal.ofReal (‖ξ‖ ^ (2 * s))) *
              (M₀ w * ENNReal.ofReal (‖w‖ ^ (2 * s))) := by ac_rfl
      simp_rw [he]
      have hm : Measurable (fun w : Vel d => ENNReal.ofReal (‖w‖ ^ (2 * s))) := by
        fun_prop
      exact lintegral_const_mul _ (hM₀.mul hm)

end KineticTheory.Boltzmann.NonCutoff

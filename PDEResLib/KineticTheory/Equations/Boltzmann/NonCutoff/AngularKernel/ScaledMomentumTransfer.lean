import PDEResLib.KineticTheory.Equations.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-!
# The scaled momentum transfer (He's `U`-vector)

In the estimate of the term `E^{1,1}` of He (*Sharp bounds for Boltzmann and Landau collision
operators*, Ann. Sci. ÉNS 2018, p. 27) the first-order term of the Taylor expansion at `v` is
localized to the deviations `|v′ − v| ≲ 2^{−m}` by a radial cutoff `ψ(2^m |v − v′|)`. By azimuthal
symmetry ((2.13), `integral_mul_smul_postVelStar_zero_eq`) its `σ`-integral is a multiple of
`z = v − v⋆`, and He sets

  `U_m(z) = 2^{(2−2s)m} |z|^{−2s} z ∫ b(⟪ẑ, σ⟫) (1 − ⟪ẑ, σ⟫)/2 ψ(2^m |z| √((1 − ⟪ẑ, σ⟫)/2)) dσ`.

Here `|z| √((1 − ⟪ẑ, σ⟫)/2) = |z⁻| = |v − v′|` (He writes the argument as
`2^{m−1}|z| √(1 − ⟪ẑ, σ⟫) √2`, the same number). We allow any real scale `r > 0` in place of
`2^m` (`scaledMomentumTransfer K s ψ r z`, He's `U_m = scaledMomentumTransfer K s ψ (2^m)`).

## Main statements

* `smul_integral_smul_postVelStar_zero_eq_scaledMomentumTransfer`: He (2.13) in the form He uses,
  `r^{2−2s}|z|^{−2s} ∫ b(⟪ẑ, σ⟫) ψ(r|v − v′|) (v − v′) dσ = U_r(z)` when the left side converges
  absolutely;
* `norm_scaledMomentumTransfer_le`: **`|U_r(z)| ≤ M C c R^{2−2s} |z|^{−1}`** uniformly in the scale
  `r > 0` and in `z`, for `|ψ| ≤ M`, `ψ = 0` on `(R, ∞)`, under the tail bound
  `HasAngularTailBound K s C`, `s < 1`, `c = angularMomentConst d s`.

## Hypotheses compared with He 2018

He assumes the two-sided bound (A2), `0 < s < 1`, `d = 3` and `ψ` smooth. The bound uses only the
tail bound with `s < 1` (no lower bound, no forward support, no `s > 0`), any `d ≥ 2`, and a
bounded `ψ` vanishing beyond `R` (no measurability, no smoothness). The constant depends only on
`d, s, C, M, R`; since the angular truncations keep the tail constant
(`HasAngularTailBound.angularTruncation`), the bound is uniform over them. The left side of
(2.13) converges absolutely only for `s < 1/2` (or for truncated kernels); `U_r` itself is
defined by an absolutely convergent integral for all `s < 1`.
-/

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ}

/-- **He's `U`-vector** at scale `r` (He 2018, p. 27, `r = 2^m`):
`U_r(z) = r^{2−2s} |z|^{−2s} (∫ b(⟪ẑ, σ⟫) (1 − ⟪ẑ, σ⟫)/2 ψ(r|z⁻|) dσ) z`, `|z⁻| = |v − v′|`. -/
def scaledMomentumTransfer (K : CollisionKernel d) (s : ℝ) (ψ : ℝ → ℝ) (r : ℝ) (z : Vel d) :
    Vel d :=
  (r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s) * ∫ σ : sphere (0 : Vel d) 1,
    K.ang (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * ψ (r * ‖postVelStar z 0 σ‖)
      ∂sphereMeasure d) • z

/-- **He 2018, (2.13)**, in the form used for `E^{1,1}`: with `v − v′ = z⁻`,
`r^{2−2s}|z|^{−2s} ∫ b(⟪ẑ, σ⟫) ψ(r|v − v′|) (v − v′) dσ = U_r(z)`, whenever the left side
converges absolutely. -/
theorem smul_integral_smul_postVelStar_zero_eq_scaledMomentumTransfer (K : CollisionKernel d)
    (s : ℝ) (ψ : ℝ → ℝ) (r : ℝ) (z : Vel d) (hint : Integrable (fun σ : sphere (0 : Vel d) 1 =>
      (K.ang (⟪z, σ⟫ / ‖z‖) * ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ)
      (sphereMeasure d)) :
    (r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s)) • ∫ σ : sphere (0 : Vel d) 1,
        (K.ang (⟪z, σ⟫ / ‖z‖) * ψ (r * ‖postVelStar z 0 σ‖)) • postVelStar z 0 σ
          ∂sphereMeasure d =
      scaledMomentumTransfer K s ψ r z := by
  rw [integral_mul_smul_postVelStar_zero_eq z K.ang (fun x => ψ (r * x)) hint, smul_smul]
  rfl

variable {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}

/-- The integral in `U_r(z)` is bounded by the small-deviation moment:
`|∫ b (1 − ⟪ẑ, σ⟫)/2 ψ(r|z⁻|) dσ| ≤ M |z|^{−2} C c (R/r)^{2−2s} |z|^{2s}`. -/
private theorem norm_integral_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d) (hs : s < 1)
    {ψ : ℝ → ℝ} {M R : ℝ} (hψ : ∀ x, |ψ x| ≤ M) (hsupp : ∀ x, R < x → ψ x = 0) (hR : 0 < R)
    {r : ℝ} (hr : 0 < r) {z : Vel d} (hz : z ≠ 0) :
    ‖∫ σ : sphere (0 : Vel d) 1, K.ang (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2) *
        ψ (r * ‖postVelStar z 0 σ‖) ∂sphereMeasure d‖ ≤
      M / ‖z‖ ^ 2 * (C * (angularMomentConst d s * (R / r) ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  have hc := angularMomentConst_nonneg (d := d) hs
  have hRr : 0 < R / r := div_pos hR hr
  have hpt : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal ‖K.ang (⟪z, σ⟫ / ‖z‖) *
      ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * ψ (r * ‖postVelStar z 0 σ‖)‖ ≤
        ENNReal.ofReal (M / ‖z‖ ^ 2) * (if ‖postVelStar z 0 σ‖ ≤ R / r then
          ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * ‖postVelStar z 0 σ‖ ^ 2) else 0) := by
    intro σ
    have hσ := norm_eq_of_mem_sphere σ
    have hb := K.ang_nonneg (⟪z, σ⟫ / ‖z‖)
    have h1 := one_sub_inner_div_norm_nonneg z hσ
    split_ifs with hle
    · rw [← ENNReal.ofReal_mul (div_nonneg hM (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_postVelStar_zero_sq_eq z hσ, Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (mul_nonneg hb (by linarith))]
      calc K.ang (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * |ψ (r * ‖postVelStar z 0 σ‖)|
          ≤ K.ang (⟪z, σ⟫ / ‖z‖) * ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * M :=
            mul_le_mul_of_nonneg_left (hψ _) (mul_nonneg hb (by linarith))
        _ = _ := by field_simp
    · rw [hsupp _ ((div_lt_iff₀' hr).1 (not_le.1 hle)), mul_zero, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hmom := h.lintegral_sphere_le_mul_sq_le hd hs z hRr
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal
    (by positivity) ?_)
  calc ∫⁻ σ, ENNReal.ofReal ‖K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * ((1 - ⟪z, (σ : Vel d)⟫ / ‖z‖) / 2) *
        ψ (r * ‖postVelStar z 0 σ‖)‖ ∂sphereMeasure d
      ≤ ∫⁻ σ, ENNReal.ofReal (M / ‖z‖ ^ 2) * (if ‖postVelStar z 0 σ‖ ≤ R / r then
          ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * ‖postVelStar z 0 σ‖ ^ 2) else 0)
          ∂sphereMeasure d := lintegral_mono hpt
    _ = ENNReal.ofReal (M / ‖z‖ ^ 2) * ∫⁻ σ, (if ‖postVelStar z 0 σ‖ ≤ R / r then
          ENNReal.ofReal (K.ang (⟪z, (σ : Vel d)⟫ / ‖z‖) * ‖postVelStar z 0 σ‖ ^ 2) else 0)
          ∂sphereMeasure d := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M / ‖z‖ ^ 2) *
          (C * ENNReal.ofReal (angularMomentConst d s * (R / r) ^ (2 - 2 * s) * ‖z‖ ^ (2 * s))) :=
        mul_le_mul_right hmom _
    _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **He 2018, (2.13): `|U_r(z)| ≲ |z|^{−1}`** uniformly in the scale `r > 0` and in `z`: for
`|ψ| ≤ M` with `ψ = 0` on `(R, ∞)`, under the tail bound with `s < 1`,
`|U_r(z)| ≤ M C c R^{2−2s} |z|^{−1}`, `c = angularMomentConst d s`. -/
theorem norm_scaledMomentumTransfer_le (h : HasAngularTailBound K s C) (hd : 2 ≤ d)
    (hs : s < 1) {ψ : ℝ → ℝ} {M R : ℝ} (hψ : ∀ x, |ψ x| ≤ M) (hsupp : ∀ x, R < x → ψ x = 0)
    (hR : 0 < R) {r : ℝ} (hr : 0 < r) (z : Vel d) :
    ‖scaledMomentumTransfer K s ψ r z‖ ≤
      M * C * angularMomentConst d s * R ^ (2 - 2 * s) * ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [scaledMomentumTransfer]
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  have hc := angularMomentConst_nonneg (d := d) hs
  have hRr : 0 < R / r := div_pos hR hr
  have hI := norm_integral_le h hd hs hψ hsupp hR hr hz
  rw [scaledMomentumTransfer, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg
    (rpow_nonneg hr.le _), Real.norm_of_nonneg (rpow_nonneg hz'.le _)]
  calc r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s) * ‖∫ σ : sphere (0 : Vel d) 1, K.ang (⟪z, σ⟫ / ‖z‖) *
        ((1 - ⟪z, σ⟫ / ‖z‖) / 2) * ψ (r * ‖postVelStar z 0 σ‖) ∂sphereMeasure d‖ * ‖z‖
      ≤ r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s) * (M / ‖z‖ ^ 2 *
          (C * (angularMomentConst d s * (R / r) ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)))) * ‖z‖ := by
        gcongr
    _ = _ := by
        have h1 : r ^ (2 - 2 * s) * (R / r) ^ (2 - 2 * s) = R ^ (2 - 2 * s) := by
          rw [← mul_rpow hr.le hRr.le, mul_div_cancel₀ R hr.ne']
        have h2 : ‖z‖ ^ (-2 * s) * ‖z‖ ^ (2 * s) = 1 := by
          rw [← rpow_add hz', show -2 * s + 2 * s = 0 by ring, rpow_zero]
        rw [show r ^ (2 - 2 * s) * ‖z‖ ^ (-2 * s) * (M / ‖z‖ ^ 2 *
            (C * (angularMomentConst d s * (R / r) ^ (2 - 2 * s) * ‖z‖ ^ (2 * s)))) * ‖z‖ =
            (r ^ (2 - 2 * s) * (R / r) ^ (2 - 2 * s)) * (‖z‖ ^ (-2 * s) * ‖z‖ ^ (2 * s)) *
              (M * C * angularMomentConst d s) * (‖z‖ / ‖z‖ ^ 2) by ring, h1, h2]
        field_simp

end KineticTheory.Boltzmann.NonCutoff

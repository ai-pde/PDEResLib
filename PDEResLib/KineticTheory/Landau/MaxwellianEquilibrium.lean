import PDEResLib.KineticTheory.Landau.FluxIdentity

/-!
# Maxwellians are equilibria of the Landau operator

For a global Maxwellian `M = maxwellian ρ u θ` (`θ > 0`) the Landau flux vanishes identically:
by the flux identity (`flux_eq_integral`),

  `A[M]∇M' − M' b[M] = ∫ Φ(v − w)(M(w)∇M'(v) − M'(v)∇M(w)) dw`,

and `∇M(x) = −θ⁻¹ M(x)(x − u)`, so for two Maxwellians `M, M'` with the same `u, θ` the
integrand is `−θ⁻¹ M(w) M'(v) Φ(v − w)(v − w) = 0` (`kernel_apply_self`). Hence
`Q(M, M') = 0`; in particular `Q(M, M) = 0`.

We assume `γ > −1` (the implosion paper, arXiv 2602.05981, uses `γ ∈ (√3, 2]`), as required by
the integration by parts in `KineticTheory.Landau.FluxIdentity`.

## Main statements

* `integrable_one_add_norm_rpow_mul_exp`: `(1 + |w|)^k e^{−c|w−u|²}` is integrable (`c > 0`,
  `k ≥ 0`);
* `maxwellian_hasGradientAt`, `maxwellian_gradient_eq`: `∇M(v) = −θ⁻¹ M(v)(v − u)`;
* `integrable_weight_mul_maxwellian`, `integrable_weight_mul_norm_gradient_maxwellian`:
  `(1 + |w|)^k M` and `(1 + |w|)^k |∇M|` are integrable;
* `flux_maxwellian_eq_zero`: `A[M](v)∇M'(v) − M'(v) b[M](v) = 0`;
* `collision_maxwellian`: `Q(M_{ρ,u,θ}, M_{ρ',u,θ}) = 0`;
* `collision_maxwellian_self`: `Q(M, M) = 0`.
-/

open MeasureTheory Real Filter

open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-- Polynomially weighted Gaussians are integrable: for `c > 0`, `k ≥ 0`,
`w ↦ (1 + |w|)^k e^{−c|w − u|²}` is integrable on `ℝᵈ`. -/
theorem integrable_one_add_norm_rpow_mul_exp {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (u : Vel d) :
    Integrable (fun w : Vel d => (1 + ‖w‖) ^ k * exp (-c * ‖w - u‖ ^ 2)) := by
  have hG : Integrable (fun x : Vel d => exp (-(c / 2) * ‖x‖ ^ 2)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel d) (by positivity)]
    exact (rpow_pos_of_pos (by positivity) _).ne'
  have hG' := (hG.comp_sub_right u).const_mul ((1 + ‖u‖) ^ k * exp (k ^ 2 / (2 * c)))
  refine Integrable.mono' hG'
    (((continuous_const.add continuous_norm).rpow_const fun _ => Or.inr hk).mul
      (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  set t := ‖w - u‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
  have hw : 1 + ‖w‖ ≤ (1 + ‖u‖) * (1 + t) := by
    nlinarith [norm_sub_norm_le w u]
  have h1 : (1 + ‖w‖) ^ k ≤ (1 + ‖u‖) ^ k * exp (t * k) := by
    calc (1 + ‖w‖) ^ k ≤ ((1 + ‖u‖) * (1 + t)) ^ k := by gcongr
      _ = (1 + ‖u‖) ^ k * (1 + t) ^ k := mul_rpow (by positivity) (by positivity)
      _ ≤ (1 + ‖u‖) ^ k * exp t ^ k := by
          gcongr; linarith [add_one_le_exp t]
      _ = (1 + ‖u‖) ^ k * exp (t * k) := by rw [exp_mul]
  have h2 : t * k - c * t ^ 2 ≤ k ^ 2 / (2 * c) + -(c / 2) * t ^ 2 := by
    have : k ^ 2 / (2 * c) + -(c / 2) * t ^ 2 - (t * k - c * t ^ 2) =
        (c * t - k) ^ 2 / (2 * c) := by field_simp; ring
    nlinarith [div_nonneg (sq_nonneg (c * t - k)) (by positivity : (0 : ℝ) ≤ 2 * c)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + ‖w‖) ^ k * exp (-c * t ^ 2)
      ≤ (1 + ‖u‖) ^ k * exp (t * k) * exp (-c * t ^ 2) := by gcongr
    _ = (1 + ‖u‖) ^ k * exp (t * k - c * t ^ 2) := by
        rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ (1 + ‖u‖) ^ k * exp (k ^ 2 / (2 * c) + -(c / 2) * t ^ 2) := by gcongr
    _ = (1 + ‖u‖) ^ k * exp (k ^ 2 / (2 * c)) * exp (-(c / 2) * ‖w - u‖ ^ 2) := by
        rw [exp_add, ht]; ring

variable {ρ θ : ℝ} {u : Vel d}

/-- The gradient of a Maxwellian: `∇M(v) = −θ⁻¹ M(v) (v − u)`. -/
theorem maxwellian_hasGradientAt (hθ : θ ≠ 0) (v : Vel d) :
    HasGradientAt (maxwellian ρ u θ) ((-θ⁻¹ * maxwellian ρ u θ v) • (v - u)) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((((hasFDerivAt_id v).sub_const u).norm_sq.const_mul (-(2 * θ)⁻¹)).exp).const_mul
    (ρ * (2 * π * θ) ^ (-(d : ℝ) / 2))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  swap
  · simp only [maxwellian, id]; congr 2; ring
  ext1 x
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_eq_mul, maxwellian, id, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- If `θ ≠ 0`, then the gradient of `maxwellian ρ u θ` at `v` equals `(-θ⁻¹ * maxwellian ρ u θ v)
• (v - u)`. -/
theorem maxwellian_gradient_eq (hθ : θ ≠ 0) (v : Vel d) :
    gradient (maxwellian ρ u θ) v = (-θ⁻¹ * maxwellian ρ u θ v) • (v - u) :=
  (maxwellian_hasGradientAt hθ v).gradient

/-- If `θ ≠ 0`, then `maxwellian ρ u θ (d := d)` is differentiable. -/
theorem maxwellian_differentiable (hθ : θ ≠ 0) : Differentiable ℝ (maxwellian ρ u θ (d := d)) :=
  fun v => (maxwellian_hasGradientAt hθ v).hasFDerivAt.differentiableAt

/-- If `0 < θ` and `0 ≤ k`, then `(fun w : Vel d => (1 + ‖w‖) ^ k * maxwellian ρ u θ w)` is
integrable. -/
theorem integrable_weight_mul_maxwellian (hθ : 0 < θ) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun w : Vel d => (1 + ‖w‖) ^ k * maxwellian ρ u θ w) := by
  have := (integrable_one_add_norm_rpow_mul_exp (c := (2 * θ)⁻¹) (by positivity) hk u).const_mul
    (ρ * (2 * π * θ) ^ (-(d : ℝ) / 2))
  refine this.congr (Eventually.of_forall fun w => ?_)
  simp only [maxwellian]
  rw [show -‖w - u‖ ^ 2 / (2 * θ) = -(2 * θ)⁻¹ * ‖w - u‖ ^ 2 by ring]
  ring

/-- If `0 < θ` and `0 ≤ k`, then `(fun w : Vel d => (1 + ‖w‖) ^ k * ‖gradient (maxwellian ρ u θ)
w‖)` is integrable. -/
theorem integrable_weight_mul_norm_gradient_maxwellian (hθ : 0 < θ) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun w : Vel d => (1 + ‖w‖) ^ k * ‖gradient (maxwellian ρ u θ) w‖) := by
  have hM := integrable_weight_mul_maxwellian (ρ := ρ) (u := u) hθ (by linarith : 0 ≤ k + 1)
  have hcont : Continuous (maxwellian ρ u θ (d := d)) :=
    (maxwellian_differentiable hθ.ne').continuous
  have hfun : (fun w : Vel d => (1 + ‖w‖) ^ k * ‖gradient (maxwellian ρ u θ) w‖) =
      fun w => (1 + ‖w‖) ^ k * ‖(-θ⁻¹ * maxwellian ρ u θ w) • (w - u)‖ := by
    funext w; rw [maxwellian_gradient_eq hθ.ne']
  rw [hfun]
  refine Integrable.mono' ((hM.norm.const_mul (θ⁻¹ * (1 + ‖u‖))))
    (((continuous_const.add continuous_norm).rpow_const fun _ => Or.inr hk).mul
      (((continuous_const.mul hcont).smul (continuous_id.sub continuous_const)).norm)
      ).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hW : 0 ≤ (1 + ‖w‖) ^ k := by positivity
  have hW1 : (1 + ‖w‖) ^ (k + 1) = (1 + ‖w‖) ^ k * (1 + ‖w‖) :=
    rpow_add_one (by positivity) k
  have hwu : ‖w - u‖ ≤ (1 + ‖u‖) * (1 + ‖w‖) := by
    nlinarith [norm_sub_le w u, norm_nonneg u, norm_nonneg w]
  simp only [norm_mul, norm_smul, Real.norm_eq_abs, abs_neg, abs_abs, abs_of_nonneg hW,
    abs_of_pos (inv_pos.2 hθ), abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖), hW1]
  have h0 : 0 ≤ (1 + ‖w‖) ^ k * θ⁻¹ * |maxwellian ρ u θ w| := by positivity
  linear_combination mul_le_mul_of_nonneg_left hwu h0

/-- **The Landau flux of Maxwellians vanishes.** For `γ > −1`, `θ > 0` and Maxwellians
`M = M_{ρ,u,θ}`, `M' = M_{ρ',u,θ}` with the same mean velocity and temperature,
`A[M](v)∇M'(v) − M'(v) b[M](v) = 0` for every `v`. -/
theorem flux_maxwellian_eq_zero {γ : ℝ} (hγ : -1 < γ) (hθ : 0 < θ) (ρ ρ' : ℝ) (u v : Vel d) :
    diffMatrix γ (maxwellian ρ u θ) v (gradient (maxwellian ρ' u θ) v)
      - maxwellian ρ' u θ v • drift γ (maxwellian ρ u θ) v = 0 := by
  rw [flux_eq_integral hγ (maxwellian_differentiable hθ.ne')
    (integrable_weight_mul_maxwellian hθ (by linarith))
    (integrable_weight_mul_norm_gradient_maxwellian hθ (by linarith))]
  have hzero : ∀ w, maxwellian ρ u θ w • kernel γ (v - w) (gradient (maxwellian ρ' u θ) v)
      - maxwellian ρ' u θ v • kernel γ (v - w) (gradient (maxwellian ρ u θ) w) = 0 := by
    intro w
    have hk : kernel γ (v - w) (v - u) = kernel γ (v - w) (w - u) := by
      rw [show v - u = (v - w) + (w - u) by abel, ← kernelLin_apply, map_add, kernelLin_apply,
        kernel_apply_self, zero_add, kernelLin_apply]
    rw [maxwellian_gradient_eq hθ.ne', maxwellian_gradient_eq hθ.ne', kernel_smul_right,
      kernel_smul_right, hk, smul_smul, smul_smul, sub_eq_zero]
    exact congrArg (fun a : ℝ => a • kernel γ (v - w) (w - u)) (by ring)
  simp only [hzero, integral_zero]

/-- **Maxwellians are Landau equilibria**: for `γ > −1` and `θ > 0`,
`Q(M_{ρ,u,θ}, M_{ρ',u,θ}) = 0`. -/
theorem collision_maxwellian {γ : ℝ} (hγ : -1 < γ) (hθ : 0 < θ) (ρ ρ' : ℝ) (u : Vel d) :
    collision γ (maxwellian ρ u θ) (maxwellian ρ' u θ) = 0 := by
  funext v
  have hF : (fun x => diffMatrix γ (maxwellian ρ u θ) x (gradient (maxwellian ρ' u θ) x)
      - maxwellian ρ' u θ x • drift γ (maxwellian ρ u θ) x) = fun _ => 0 :=
    funext fun x => flux_maxwellian_eq_zero hγ hθ ρ ρ' u x
  simp only [collision, hF, divergence, fderiv_const_apply, ContinuousLinearMap.toLinearMap_zero,
    map_zero, Pi.zero_apply]

/-- `Q(M, M) = 0` for every Maxwellian `M = M_{ρ,u,θ}` with `θ > 0`, when `γ > −1`. -/
theorem collision_maxwellian_self {γ : ℝ} (hγ : -1 < γ) (hθ : 0 < θ) (ρ : ℝ) (u : Vel d) :
    collision γ (maxwellian ρ u θ) (maxwellian ρ u θ) = 0 :=
  collision_maxwellian hγ hθ ρ ρ u

end KineticTheory.Landau

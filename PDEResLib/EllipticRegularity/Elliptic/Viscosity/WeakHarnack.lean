import PDEResLib.EllipticRegularity.Elliptic.Viscosity.PointEstimate
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum

/-!
# The weak Harnack inequality for supersolutions

* `exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit` — for `u ≥ 0` in `S̄(λ, Λ, f)` in `B_1`:
  `(⨍_{B_{1/4}} u^ε)^{1/ε} ≤ C (u(x) + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/4}` (Caffarelli–Cabré,
  Thm 4.8(2)). It follows from the normalized `L^ε` estimate `lintegral_rpow_le_of_isPucciSuper`
  applied to `u / τ` for all `τ > 0` with `u(x) ≤ τ` and `‖f‖ ≤ ε₁ τ`.
* `exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball` — the same in any ball: for `u ≥ 0` in
  `S̄(λ, Λ, f)` in `B_R(z)`,
  `(⨍_{B_{R/4}(z)} u^ε)^{1/ε} ≤ C (u(x) + R ‖f‖_{L^d(B_R(z))})` for `x ∈ B_{R/4}(z)`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Theorem 4.8.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `a ≤ ofReal (K (s + η))` for all `η > 0` gives `a ≤ ofReal (K s)` (`K > 0`, `s ≥ 0`). -/
theorem le_ofReal_mul_of_forall_pos {a : ENNReal} {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (h : ∀ η : ℝ, 0 < η → a ≤ ENNReal.ofReal (K * (s + η))) : a ≤ ENNReal.ofReal (K * s) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  refine (h (η / K) (by positivity)).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ hK.ne', ENNReal.ofReal_add (by positivity) η.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

/-- **Weak Harnack inequality** in `B_1`. -/
theorem exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u f : E → ℝ,
      IsPucciSuper lam Lam f (ball 0 1) u → ContinuousOn f (ball 0 1) →
      (∀ x ∈ ball (0 : E) 1, 0 ≤ u x) → ∀ x ∈ ball (0 : E) (1 / 4),
        (⨍⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (u x) + eLpNorm f d (volume.restrict (ball (0 : E) 1))) := by
  obtain ⟨ε, C, ε₁, hε, hC, hε₁, hcore⟩ := lintegral_rpow_le_of_isPucciSuper hd hl hlL
  refine ⟨ε, C ^ (1 / ε) * (1 + 1 / ε₁), hε, by positivity, fun u f hu hfc hu0 x hx ↦ ?_⟩
  have hB : ball (0 : E) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hvol0 : volume (ball (0 : E) (1 / 4)) ≠ 0 := (measure_ball_pos _ _ (by norm_num)).ne'
  -- the normalized estimate for `u / τ`
  refine le_ofReal_mul_add_of_forall_pos (by positivity) hε₁ fun τ hτ hux hF ↦ ?_
  have hv := hu.affine hl hlL (inv_nonneg.2 hτ.le) 0
  simp only [add_zero] at hv
  have key := hcore _ _ hv (continuousOn_const.mul hfc)
    (fun y hy ↦ mul_nonneg (inv_nonneg.2 hτ.le) (hu0 y hy)) x hx
    ((inv_mul_le_one₀ hτ).2 ((ENNReal.ofReal_le_ofReal_iff hτ.le).1 hux)) (eLpNorm_inv_mul_le hτ hF)
  rw [setLIntegral_inv_mul_rpow_le_iff measurableSet_ball (fun y hy ↦ hu0 y (hB hy)) hτ,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.div_le_iff hvol0 measure_ball_lt_top.ne, ← setLAverage_eq] at key
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hC.le, one_div, Real.rpow_rpow_inv hτ.le hε.ne', mul_comm]

/-- **Weak Harnack inequality** in a ball `B_R(z)`. -/
theorem exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (u f : E → ℝ) (z : E) (R : ℝ), 0 < R →
      IsPucciSuper lam Lam f (ball z R) u → ContinuousOn f (ball z R) →
      (∀ x ∈ ball z R, 0 ≤ u x) → ∀ x ∈ ball z (R / 4),
        (⨍⁻ y in ball z (R / 4), ENNReal.ofReal (u y ^ ε) ∂volume) ^ (1 / ε) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (u x) +
              ENNReal.ofReal R * eLpNorm f d (volume.restrict (ball z R))) := by
  obtain ⟨ε, C, hε, hC, hwh⟩ := exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit hd hl hlL
  refine ⟨ε, C, hε, hC, fun u f z R hR hu hfc hu0 x hx ↦ ?_⟩
  rw [div_eq_mul_one_div] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := exists_mem_ball_affine_eq hR hx
  have hmaps := mapsTo_affine_ball z hR
  have key := hwh _ _ (hu.rescale hR) (continuousOn_const.mul (hfc.comp (by fun_prop) hmaps))
    (fun y hy ↦ hu0 _ (hmaps hy)) y hy
  rwa [eLpNorm_sq_mul_comp_affine_ball hd z hR (hfc.aestronglyMeasurable measurableSet_ball),
    ← preimage_affine_ball_zero z hR, setLAverage_comp_affine volume z hR _
      fun y ↦ ENNReal.ofReal (u y ^ ε)] at key

end EllipticRegularity

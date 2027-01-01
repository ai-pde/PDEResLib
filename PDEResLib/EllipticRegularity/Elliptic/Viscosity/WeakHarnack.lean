import PDEResLib.EllipticRegularity.Elliptic.Viscosity.PointEstimate

/-!
# The weak Harnack inequality for supersolutions

* `exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_unit` — for `u ≥ 0` in `S̄(λ, Λ, f)` in `B_1`:
  `(⨍_{B_{1/4}} u^ε)^{1/ε} ≤ C (u(x) + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/4}` (Caffarelli–Cabré,
  Thm 4.8(2)). It follows from the normalized `L^ε` estimate `lintegral_rpow_le_of_isPucciSuper`
  applied to `u / τ` with `τ = u(x) + ‖f‖/ε₁ + η`, letting `η → 0`.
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
  obtain ⟨K, hK⟩ : ∃ K, K = C ^ (1 / ε) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨ε, K * (1 + 1 / ε₁), hε, mul_pos hK0 (by positivity), fun u f hu hfc hu0 x hx ↦ ?_⟩
  have hB : ball (0 : E) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hux := hu0 x (hB hx)
  set F := eLpNorm f d (volume.restrict (ball (0 : E) 1))
  rcases eq_top_or_lt_top F with hF | hF
  · rw [hF, add_top, ENNReal.mul_top (by
        simp only [one_div, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity)]
    exact le_top
  have hvol0 : volume (ball (0 : E) (1 / 4)) ≠ 0 := (measure_ball_pos _ _ (by norm_num)).ne'
  have hvoltop : volume (ball (0 : E) (1 / 4)) ≠ ⊤ := measure_ball_lt_top.ne
  -- the bound with `τ = u(x) + ‖f‖/ε₁ + η`
  have hτ : ∀ τ : ℝ, 0 < τ → u x ≤ τ → F ≤ ENNReal.ofReal (ε₁ * τ) →
      (⨍⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ∂volume) ^ (1 / ε) ≤
        ENNReal.ofReal (K * τ) := by
    intro τ hτ0 huxτ hFτ
    have hv := hu.affine hl hlL (inv_nonneg.2 hτ0.le) 0
    have key := hcore _ _ hv
      (continuousOn_const.mul hfc) (fun y hy ↦ by have := hu0 y hy; positivity) x hx
      (by rw [add_zero, inv_mul_le_one₀ hτ0]; exact huxτ)
      (by
        rw [show (fun y ↦ τ⁻¹ * f y) = τ⁻¹ • f from rfl, eLpNorm_const_smul,
          Real.eNorm_of_nonneg (by positivity)]
        calc ENNReal.ofReal τ⁻¹ * F ≤ ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (ε₁ * τ) := by gcongr
          _ = ENNReal.ofReal ε₁ := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp)
    have hint : ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ≤
        ENNReal.ofReal (τ ^ ε * C) * volume (ball (0 : E) (1 / 4)) := by
      calc ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε)
          = ∫⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (τ ^ ε) *
              ENNReal.ofReal ((τ⁻¹ * u y + 0) ^ ε) := by
            refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity), add_zero,
              Real.mul_rpow (by positivity) (hu0 y (hB hy)), ← mul_assoc, Real.inv_rpow hτ0.le,
              mul_inv_cancel₀ (by positivity), one_mul]
        _ = ENNReal.ofReal (τ ^ ε) * ∫⁻ y in ball (0 : E) (1 / 4),
              ENNReal.ofReal ((τ⁻¹ * u y + 0) ^ ε) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (τ ^ ε) * (ENNReal.ofReal C * volume (ball (0 : E) (1 / 4))) := by
            gcongr
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have havg : ⨍⁻ y in ball (0 : E) (1 / 4), ENNReal.ofReal (u y ^ ε) ∂volume ≤
        ENNReal.ofReal (τ ^ ε * C) := by
      rw [setLAverage_eq]
      exact ENNReal.div_le_of_le_mul hint
    calc _ ≤ ENNReal.ofReal (τ ^ ε * C) ^ (1 / ε) := ENNReal.rpow_le_rpow havg (by positivity)
      _ = ENNReal.ofReal (K * τ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC.le, one_div, Real.rpow_rpow_inv hτ0.le hε.ne', mul_comm,
          hK, one_div]
  -- let `η → 0`
  have hFr : F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF.ne).symm
  have hmain := le_ofReal_mul_of_forall_pos hK0 (by positivity : 0 ≤ u x + F.toReal / ε₁)
    fun η hη ↦ hτ _ (by positivity)
      (by linarith [div_nonneg (ENNReal.toReal_nonneg (a := F)) hε₁.le]) (by
      refine (le_of_eq hFr).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : ε₁ * (F.toReal / ε₁) = F.toReal := by field_simp
      rw [mul_add, mul_add, h1]
      nlinarith [mul_nonneg hε₁.le hux, mul_pos hε₁ hη])
  refine hmain.trans ?_
  conv_rhs => rw [hFr, ← ENNReal.ofReal_add hux ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0.le
  have : F.toReal / ε₁ ≤ 1 / ε₁ * (u x + F.toReal) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [add_mul, one_mul]
  linarith [ENNReal.toReal_nonneg (a := F)]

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
  have hpre : ∀ ρ, (fun y ↦ z + R • y) ⁻¹' ball z (R * ρ) = ball 0 ρ := fun ρ ↦ by
    simpa only [smul_zero, add_zero] using preimage_affine_ball z 0 hR ρ
  have h1 : (fun y ↦ z + R • y) ⁻¹' ball z R = ball 0 1 := by simpa using hpre 1
  have hv := hu.comp_affine z hR
  rw [h1] at hv
  have hxz : z + R • (R⁻¹ • (x - z)) = x := by simp [smul_smul, hR.ne']
  have key := hwh _ _ hv
    (continuousOn_const.mul (hfc.comp (by fun_prop : Continuous fun y ↦ z + R • y).continuousOn
      fun y hy ↦ by rw [← h1] at hy; exact hy))
    (fun y hy ↦ hu0 _ (by rw [← h1] at hy; exact hy)) (R⁻¹ • (x - z)) (by
      rw [← hpre, Set.mem_preimage, hxz, mul_one_div]; exact hx)
  rw [hxz, ← hpre (1 / 4),
    setLAverage_comp_affine volume z hR (ball z (R * (1 / 4))) fun y ↦ ENNReal.ofReal (u y ^ ε),
    ← h1, show (fun y ↦ R ^ 2 * f (z + R • y)) = R ^ 2 • fun y ↦ f (z + R • y) from rfl,
    eLpNorm_const_smul, eLpNorm_comp_affine hd z hR _
      (hfc.aestronglyMeasurable measurableSet_ball), Real.eNorm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_one_div] at key
  convert key using 4
  field_simp

end EllipticRegularity

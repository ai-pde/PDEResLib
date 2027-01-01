import PDEResLib.EllipticRegularity.Elliptic.Viscosity.LocalMax

/-!
# The Harnack inequality for the Pucci classes

* `exists_apply_le_mul_apply_add_of_isPucci_step` — for `u ≥ 0` in `S̲ ∩ S̄(λ, Λ, f)` in
  `B_{4ρ}(z)`:
  `u(x) ≤ C (u(y) + ρ ‖f‖_{L^d(B_{4ρ}(z))})` for `x ∈ B_{ρ/2}(z)`, `y ∈ B_ρ(z)`. The local maximum
  principle in `B_ρ(z)` (with the weak Harnack exponent `ε`) bounds `u(x)` by
  `(⨍_{B_ρ(z)} u^ε)^{1/ε}`, which weak Harnack in `B_{4ρ}(z)` bounds by `u(y)`;
* `le_pow_mul_of_chain` — iterating `aᵢ ≤ C (aᵢ₊₁ + F)` along a chain;
* `exists_apply_le_mul_apply_add_of_isPucci_unit` — the Harnack inequality in `B_{1/2}`
  (Caffarelli–Cabré, Thm 4.3), by
  chaining `exists_apply_le_mul_apply_add_of_isPucci_step` with `ρ = 1/8` along `16` equally spaced
  points of the segment
  `[x, y]`;
* `exists_apply_le_mul_apply_add_of_isPucci_ball` — the same in a ball `B_R(z)`.

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- One step of the Harnack chain. -/
theorem exists_apply_le_mul_apply_add_of_isPucci_step (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (u f : E → ℝ) (z : E) (ρ : ℝ), 0 < ρ →
      IsPucciSub lam Lam f (ball z (4 * ρ)) u → IsPucciSuper lam Lam f (ball z (4 * ρ)) u →
      ContinuousOn f (ball z (4 * ρ)) → (∀ x ∈ ball z (4 * ρ), 0 ≤ u x) →
      ∀ x ∈ ball z (ρ / 2), ∀ y ∈ ball z ρ,
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (u y) +
            ENNReal.ofReal ρ * eLpNorm f d (volume.restrict (ball z (4 * ρ)))) := by
  obtain ⟨ε, C₂, hε, hC₂, hwh⟩ := exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball hd hl hlL
  obtain ⟨C₁, hC₁, hlm⟩ := localMax_isPucciSub_ball hd hl hlL hε
  refine ⟨max 1 (C₁ * (4 * C₂ + 1)), le_max_left _ _,
    fun u f z ρ hρ hsub hsup hfc hu0 x hx y hy ↦ ?_⟩
  have hB : ball z ρ ⊆ ball z (4 * ρ) := ball_subset_ball (by linarith)
  have h4 : 4 * ρ / 4 = ρ := by ring
  have h1 := hlm u f z ρ hρ (hsub.mono hB) (hfc.mono hB) x hx
  have h2 := hwh u f z (4 * ρ) (by positivity) hsup hfc hu0 y (by rwa [h4])
  rw [h4] at h2
  have havg : ⨍⁻ y in ball z ρ, ENNReal.ofReal (max (u y) 0 ^ ε) ∂volume =
      ⨍⁻ y in ball z ρ, ENNReal.ofReal (u y ^ ε) ∂volume := by
    rw [setLAverage_eq, setLAverage_eq, setLIntegral_congr_fun measurableSet_ball
      fun y hy ↦ by rw [max_eq_left (hu0 y (hB hy))]]
  set F := eLpNorm f d (volume.restrict (ball z (4 * ρ)))
  have hfmono : eLpNorm f d (volume.restrict (ball z ρ)) ≤ F :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hB)
  set X := ENNReal.ofReal ρ * F
  calc ENNReal.ofReal (u x)
      ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * (ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * ρ) * F) + X) := by
        refine h1.trans ?_
        rw [havg]
        gcongr
        exact mul_le_mul_of_nonneg_left hfmono zero_le
    _ = ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * C₂ + 1) * X) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one]
        ring
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (4 * C₂ + 1) * ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * C₂ + 1) * X) := by
        gcongr
        linarith
    _ = ENNReal.ofReal (C₁ * (4 * C₂ + 1)) * (ENNReal.ofReal (u y) + X) := by
        rw [ENNReal.ofReal_mul hC₁.le]
        ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Iterating `aᵢ ≤ C (aᵢ₊₁ + F)` (`C ≥ 1`, `F ≥ 0`) for `i < n` gives `a₀ ≤ Cⁿ (aₙ + n F)`. -/
theorem le_pow_mul_of_chain {a : ℕ → ℝ} {C F : ℝ} {n : ℕ} (hC : 1 ≤ C) (hF : 0 ≤ F)
    (h : ∀ i < n, a i ≤ C * (a (i + 1) + F)) : a 0 ≤ C ^ n * (a n + n * F) := by
  have key : ∀ m ≤ n, a 0 ≤ C ^ m * (a m + m * F) := by
    intro m
    induction m with
    | zero => intro; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m (by omega)
      have hCm : C ^ m ≤ C ^ (m + 1) := pow_le_pow_right₀ hC (by omega)
      have hCm0 : 0 ≤ C ^ m := by positivity
      calc a 0 ≤ C ^ m * (a m + m * F) := h1
        _ ≤ C ^ m * (C * (a (m + 1) + F) + m * F) := by gcongr
        _ = C ^ (m + 1) * (a (m + 1) + F) + C ^ m * (m * F) := by ring
        _ ≤ C ^ (m + 1) * (a (m + 1) + F) + C ^ (m + 1) * (m * F) := by gcongr
        _ = C ^ (m + 1) * (a (m + 1) + ((m + 1 : ℕ) : ℝ) * F) := by push_cast; ring
  exact key n le_rfl

/-- **Harnack inequality** in `B_1`. -/
theorem exists_apply_le_mul_apply_add_of_isPucci_unit (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ C : ℝ, 0 < C ∧ ∀ u f : E → ℝ,
      IsPucciSub lam Lam f (ball 0 1) u → IsPucciSuper lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → (∀ x ∈ ball (0 : E) 1, 0 ≤ u x) →
      ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (u y) + eLpNorm f d (volume.restrict (ball (0 : E) 1))) := by
  obtain ⟨C, hC, hstep⟩ := exists_apply_le_mul_apply_add_of_isPucci_step hd hl hlL
  refine ⟨16 * C ^ 16, by positivity, fun u f hsub hsup hfc hu0 x hx y hy ↦ ?_⟩
  set F := eLpNorm f d (volume.restrict (ball (0 : E) 1))
  rcases eq_top_or_lt_top F with hF | hF
  · rw [hF, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hFr : F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF.ne).symm
  -- the chain `pᵢ = x + (i/16)(y − x)`
  set p : ℕ → E := fun i ↦ x + ((i : ℝ) / 16) • (y - x) with hp
  have hpB : ∀ i ≤ 16, p i ∈ ball (0 : E) (1 / 2) := by
    intro i hi
    have ht0 : (0 : ℝ) ≤ (i : ℝ) / 16 := by positivity
    have ht1 : (i : ℝ) / 16 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast hi
    have := (convex_ball (0 : E) (1 / 2)) hx hy (by linarith : 0 ≤ 1 - (i : ℝ) / 16) ht0
      (by ring)
    convert this using 1
    simp only [hp, smul_sub, sub_smul, one_smul]
    abel
  have hxy : ‖y - x‖ < 1 := by
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (mem_ball_zero_iff.1 hy) (mem_ball_zero_iff.1 hx)
      _ = 1 := by norm_num
  have hlink : ∀ i < 16, u (p i) ≤ C * (u (p (i + 1)) + F.toReal) := by
    intro i hi
    have hpi := hpB i hi.le
    have hsub' : ball (p i) (4 * (1 / 8)) ⊆ ball (0 : E) 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add z (p i), mem_ball_zero_iff.1 hpi]
    have key := hstep u f (p i) (1 / 8) (by norm_num) (hsub.mono hsub') (hsup.mono hsub')
      (hfc.mono hsub') (fun z hz ↦ hu0 z (hsub' hz)) (p i) (mem_ball_self (by norm_num))
      (p (i + 1)) (by
        rw [mem_ball, dist_eq_norm, hp]
        simp only
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        push_cast
        rw [show ((i : ℝ) + 1) / 16 - (i : ℝ) / 16 = 1 / 16 by ring, abs_of_pos (by norm_num)]
        linarith)
    have hfB : ENNReal.ofReal (1 / 8) * eLpNorm f d (volume.restrict (ball (p i) (4 * (1 / 8)))) ≤
        ENNReal.ofReal F.toReal := by
      rw [← hFr]
      calc _ ≤ 1 * F := by
            gcongr
            · rw [ENNReal.ofReal_le_one]; norm_num
            · exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub')
        _ = F := one_mul _
    have hu1 : 0 ≤ u (p (i + 1)) := hu0 _ (ball_subset_ball (by norm_num) (hpB (i + 1) hi))
    have key' : ENNReal.ofReal (u (p i)) ≤ ENNReal.ofReal (C * (u (p (i + 1)) + F.toReal)) := by
      refine key.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hu1 ENNReal.toReal_nonneg]
      gcongr
    have hpos : 0 ≤ C * (u (p (i + 1)) + F.toReal) :=
      mul_nonneg (by linarith) (add_nonneg hu1 ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_ofReal_iff hpos).1 key'
  have hchain := le_pow_mul_of_chain hC ENNReal.toReal_nonneg hlink
  have hp0 : p 0 = x := by simp [hp]
  have hp16 : p 16 = y := by simp [hp]
  rw [hp0, hp16] at hchain
  have huy := hu0 y (ball_subset_ball (by norm_num) hy)
  rw [hFr, ← ENNReal.ofReal_add huy ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hchain.trans ?_)
  push_cast
  have : 0 ≤ C ^ 16 := by positivity
  nlinarith [ENNReal.toReal_nonneg (a := F)]

/-- **Harnack inequality** in a ball `B_R(z)`. -/
theorem exists_apply_le_mul_apply_add_of_isPucci_ball (hd : 0 < d) (hl : 0 < lam)
    (hlL : lam ≤ Lam) : ∃ C : ℝ, 0 < C ∧ ∀ (u f : E → ℝ) (z : E) (R : ℝ), 0 < R →
      IsPucciSub lam Lam f (ball z R) u → IsPucciSuper lam Lam f (ball z R) u →
      ContinuousOn f (ball z R) → (∀ x ∈ ball z R, 0 ≤ u x) →
      ∀ x ∈ ball z (R / 2), ∀ y ∈ ball z (R / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (u y) + ENNReal.ofReal R * eLpNorm f d (volume.restrict (ball z R))) := by
  obtain ⟨C, hC, hH⟩ := exists_apply_le_mul_apply_add_of_isPucci_unit hd hl hlL
  refine ⟨C, hC, fun u f z R hR hsub hsup hfc hu0 x hx y hy ↦ ?_⟩
  have hpre : ∀ ρ, (fun y ↦ z + R • y) ⁻¹' ball z (R * ρ) = ball 0 ρ := fun ρ ↦ by
    simpa only [smul_zero, add_zero] using preimage_affine_ball z 0 hR ρ
  have h1 : (fun y ↦ z + R • y) ⁻¹' ball z R = ball 0 1 := by simpa using hpre 1
  have hsub' := hsub.comp_affine z hR
  have hsup' := hsup.comp_affine z hR
  rw [h1] at hsub' hsup'
  have hback : ∀ w, z + R • (R⁻¹ • (w - z)) = w := fun w ↦ by simp [smul_smul, hR.ne']
  have hmem : ∀ w ∈ ball z (R / 2), R⁻¹ • (w - z) ∈ ball (0 : E) (1 / 2) := fun w hw ↦ by
    rw [← hpre, Set.mem_preimage, hback, mul_one_div]; exact hw
  have key := hH _ _ hsub' hsup'
    (continuousOn_const.mul (hfc.comp (by fun_prop : Continuous fun y ↦ z + R • y).continuousOn
      fun y hy ↦ by rw [← h1] at hy; exact hy))
    (fun y hy ↦ hu0 _ (by rw [← h1] at hy; exact hy)) _ (hmem x hx) _ (hmem y hy)
  rw [hback, hback, ← h1,
    show (fun y ↦ R ^ 2 * f (z + R • y)) = R ^ 2 • fun y ↦ f (z + R • y) from rfl,
    eLpNorm_const_smul, eLpNorm_comp_affine hd z hR _
      (hfc.aestronglyMeasurable measurableSet_ball), Real.eNorm_of_nonneg (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at key
  convert key using 4
  field_simp

end EllipticRegularity

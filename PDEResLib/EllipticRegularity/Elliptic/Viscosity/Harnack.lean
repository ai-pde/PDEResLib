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
  have havg : ⨍⁻ y in ball z ρ, ENNReal.ofReal (max (u y) 0 ^ ε) ∂volume =
      ⨍⁻ y in ball z ρ, ENNReal.ofReal (u y ^ ε) ∂volume := by
    rw [setLAverage_eq, setLAverage_eq, setLIntegral_congr_fun measurableSet_ball
      fun y hy ↦ by rw [max_eq_left (hu0 y (hB hy))]]
  rw [h4, ← havg] at h2
  set F := eLpNorm f d (volume.restrict (ball z (4 * ρ)))
  have hF : eLpNorm f d (volume.restrict (ball z ρ)) ≤ F :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hB)
  calc ENNReal.ofReal (u x)
      ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * (ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * ρ) * F) + ENNReal.ofReal ρ * F) := h1.trans (by gcongr)
    _ = ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * C₂ + 1) * (ENNReal.ofReal ρ * F)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one]
        ring
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (4 * C₂ + 1) * ENNReal.ofReal (u y) +
          ENNReal.ofReal (4 * C₂ + 1) * (ENNReal.ofReal ρ * F)) := by
        gcongr
        linarith
    _ = ENNReal.ofReal (C₁ * (4 * C₂ + 1)) * (ENNReal.ofReal (u y) + ENNReal.ofReal ρ * F) := by
        rw [ENNReal.ofReal_mul hC₁.le]
        ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Iterating `aᵢ ≤ C (aᵢ₊₁ + F)` (`C ≥ 1`, `F ≥ 0`) for `i < n` gives `a₀ ≤ Cⁿ (aₙ + n F)`. -/
theorem le_pow_mul_of_chain {a : ℕ → ℝ} {C F : ℝ} {n : ℕ} (hC : 1 ≤ C) (hF : 0 ≤ F)
    (h : ∀ i < n, a i ≤ C * (a (i + 1) + F)) : a 0 ≤ C ^ n * (a n + n * F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ C ^ n := one_le_pow₀ hC
    calc a 0 ≤ C ^ n * (a n + n * F) := ih fun i hi ↦ h i (by omega)
      _ ≤ C ^ n * (C * (a (n + 1) + F) + C * (n * F)) := by
          gcongr ?_ * (?_ + ?_)
          · exact h n (by omega)
          · exact le_mul_of_one_le_left (by positivity) hC
      _ = _ := by push_cast; ring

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
  rcases eq_or_ne F ⊤ with hF | hF
  · rw [hF, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hF0 : 0 ≤ F.toReal := ENNReal.toReal_nonneg
  have hhalf : ball (0 : E) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  -- the chain `pᵢ = x + (i/16)(y − x)`
  set p : ℕ → E := fun i ↦ AffineMap.lineMap x y ((i : ℝ) / 16) with hp
  have hpB : ∀ i ≤ 16, p i ∈ ball (0 : E) (1 / 2) := fun i hi ↦
    (convex_ball _ _).lineMap_mem hx hy ⟨by positivity, by
      rw [div_le_one (by norm_num)]
      exact_mod_cast hi⟩
  have hdist : ∀ i, dist (p (i + 1)) (p i) < 1 / 8 := fun i ↦ by
    rw [hp, dist_lineMap_lineMap, Real.dist_eq, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
      abs_of_pos (by norm_num)]
    linarith [dist_triangle_right x y 0, mem_ball.1 hx, mem_ball.1 hy]
  have hlink : ∀ i < 16, u (p i) ≤ C * (u (p (i + 1)) + F.toReal) := fun i hi ↦ by
    have hsub' : ball (p i) (4 * (1 / 8)) ⊆ ball (0 : E) 1 :=
      ball_subset_ball' (by linarith [mem_ball.1 (hpB i hi.le)])
    have hu1 := hu0 _ (hhalf (hpB (i + 1) hi))
    have key := hstep u f (p i) (1 / 8) (by norm_num) (hsub.mono hsub') (hsup.mono hsub')
      (hfc.mono hsub') (fun z hz ↦ hu0 z (hsub' hz)) (p i) (mem_ball_self (by norm_num))
      (p (i + 1)) (hdist i)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add hu1 hF0, ENNReal.ofReal_toReal hF]
    refine key.trans ?_
    gcongr
    exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by norm_num))).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub'))
  have hchain := le_pow_mul_of_chain hC hF0 hlink
  simp only [hp, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, Nat.cast_ofNat,
    div_self (by norm_num : (16 : ℝ) ≠ 0), AffineMap.lineMap_apply_one] at hchain
  have huy := hu0 y (hhalf hy)
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_add huy hF0,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hchain.trans ?_)
  have : 0 ≤ C ^ 16 := by positivity
  nlinarith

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
  rw [div_eq_mul_one_div] at hx hy
  obtain ⟨x', hx', rfl⟩ := exists_mem_ball_affine_eq hR hx
  obtain ⟨y', hy', rfl⟩ := exists_mem_ball_affine_eq hR hy
  have hmaps := mapsTo_affine_ball z hR
  rw [← eLpNorm_sq_mul_comp_affine_ball hd z hR (hfc.aestronglyMeasurable measurableSet_ball)]
  exact hH _ _ (hsub.rescale hR) (hsup.rescale hR)
    (continuousOn_const.mul (hfc.comp (by fun_prop) hmaps)) (fun w hw ↦ hu0 _ (hmaps hw))
    x' hx' y' hy'

end EllipticRegularity

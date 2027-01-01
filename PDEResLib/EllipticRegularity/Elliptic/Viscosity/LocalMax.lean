import PDEResLib.EllipticRegularity.Elliptic.Viscosity.WeakHarnack

/-!
# The local maximum principle for subsolutions

* `localMax_isPucciSub_core` — normalized form: for `u ∈ S̲(λ, Λ, f)` in `B_1` with
  `⨍_{B_1} (u⁺)^p ≤ 1` and `‖f‖_{L^d(B_1)} ≤ δ`, `u ≤ T` in `B_{1/2}` (`T, δ` depend on
  `d, λ, Λ, p`);
* `localMax_isPucciSub_unit` — the local maximum principle (Caffarelli–Cabré, Thm 4.8(1)):
  `u(x) ≤ C ((⨍_{B_1} (u⁺)^p)^{1/p} + ‖f‖_{L^d(B_1)})` for `x ∈ B_{1/2}`, any `p > 0`;
* `localMax_isPucciSub_ball` — the same in a ball `B_R(z)`, with `R ‖f‖_{L^d(B_R(z))}`.

**Proof of the core** (Caffarelli–Cabré's argument, with the weak Harnack inequality as input). Let
`γ = d/p`, let `x₀` be a maximum point of `u (3/4 − |x|)^γ` in `B̄_{3/4}` and `ν = u(x₀)`. Then
`u ≤ κν` on `B_ρ(x₀)` with `ρ = (1 − s)(3/4 − |x₀|)` and `κ = s^{−γ}` close to `1`. Weak Harnack for
`κν − u ≥ 0` shows that `u > ν/2` on half of `B_{ρ/4}(x₀)`, which bounds `ν (3/4 − |x₀|)^γ` by the
integral of `(u⁺)^p`. This step is `exists_forall_le_of_setLAverage_sub_rpow_le`
(`Foundations/Mechanisms/LocalMaximum.lean`).

## References

* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995, Chapter 4.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {lam Lam : ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Chebyshev** on a measurable set `A` for a function continuous on `A`:
`c^q |{y ∈ A : c ≤ g y}| ≤ ∫_A g^q` (`c, q ≥ 0`, `g ≥ 0` where used). -/
theorem ofReal_rpow_mul_volume_le {A S : Set E} (hA : MeasurableSet A) {g : E → ℝ}
    (hg : ContinuousOn g A) {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hS : S ⊆ A)
    (hSg : ∀ y ∈ S, c ≤ g y) :
    ENNReal.ofReal (c ^ q) * volume S ≤ ∫⁻ y in A, ENNReal.ofReal (g y ^ q) := by
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀
    (((hg.aemeasurable hA).pow_const q).ennreal_ofReal) (ENNReal.ofReal (c ^ q)))
  rw [Measure.restrict_apply' hA]
  gcongr
  intro y hy
  exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hc (hSg y hy) hq), hS hy⟩

/-- The algebra closing the local maximum principle: if `t = ν (2R)^γ` with `γ p = d` and
`(ν/2)^p (θR/4)^d ≤ 2`, then `t^p ≤ 2^{1+p} (8/θ)^d`. -/
theorem rpow_le_of_mul_rpow_le {t ν R θ p γ : ℝ} (hν : 0 ≤ ν) (hR : 0 < R) (hθ : 0 < θ)
    (hγp : γ * p = d) (ht : t = ν * (2 * R) ^ γ)
    (h : (ν / 2) ^ p * (θ * R / 4) ^ d ≤ 2) : t ^ p ≤ 2 ^ (1 + p) * (8 / θ) ^ d := by
  have halg : (ν / 2) ^ p * (θ * R / 4) ^ d = t ^ p * (θ / 8) ^ d / 2 ^ p := by
    rw [show θ * R / 4 = θ / 8 * (2 * R) by ring, mul_pow, ht, Real.mul_rpow hν (by positivity),
      ← Real.rpow_mul (by positivity), hγp,
      Real.rpow_natCast, Real.div_rpow hν (by norm_num)]
    ring
  have h8 : (θ / 8) ^ d * (8 / θ) ^ d = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm θ 8, div_self (by positivity), one_pow]
  have h1 : t ^ p * (θ / 8) ^ d ≤ 2 * 2 ^ p := by
    rw [halg, div_le_iff₀ (by positivity)] at h
    exact h
  calc t ^ p = t ^ p * (θ / 8) ^ d * (8 / θ) ^ d := by rw [mul_assoc, h8, mul_one]
    _ ≤ 2 * 2 ^ p * (8 / θ) ^ d := by gcongr
    _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_one]

/-- **Local maximum principle**, normalized form. -/
theorem localMax_isPucciSub_core (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ u f : E → ℝ, IsPucciSub lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) →
      ∫⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ≤ volume (ball (0 : E) 1) →
      eLpNorm f d (volume.restrict (ball (0 : E) 1)) ≤ ENNReal.ofReal δ →
      ∀ x ∈ ball (0 : E) (1 / 2), u x ≤ T := by
  obtain ⟨ε, Cw, hε, hCw, hwh⟩ := exists_setLAverage_rpow_le_mul_add_of_isPucciSuper_ball hd hl hlL
  obtain ⟨s, η, hs, hs1, hη, hT⟩ := exists_forall_le_of_setLAverage_sub_rpow_le
    (μ := (volume : Measure E)) hε hCw hp (Nat.cast_pos.2 hd : (0 : ℝ) < d)
  have hβ := volume_real_ball_pos d
  have hs1' : 0 < 1 - s := sub_pos.2 hs1
  obtain ⟨T, hT0, hT⟩ := hT (((1 - s) / 4) ^ d * volume.real (ball (0 : E) 1))
    (volume.real (ball (0 : E) 1)) (1 / 4) (by positivity) hβ (by norm_num)
  refine ⟨T, η, hT0, hη, fun u f hu hfc hI hf x hx ↦ ?_⟩
  have hK1 : closedBall (0 : E) (3 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  refine hT (closedBall 0 (3 / 4)) u (fun y ↦ 3 / 4 - ‖y‖) (isCompact_closedBall _ _)
    measurableSet_closedBall (hu.1.mono hK1) (by fun_prop)
    (fun y hy ↦ sub_nonneg.2 (mem_closedBall_zero_iff.1 hy))
    (fun y _ ↦ by linarith [norm_nonneg y])
    ((lintegral_mono_set hK1).trans (hI.trans_eq (ofReal_measureReal measure_ball_lt_top.ne).symm))
    (fun x₀ hx₀ m hδ hm ↦ ?_) x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx))
    (by linarith [mem_ball_zero_iff.1 hx])
  -- the weak Harnack inequality for `m - u` in `B_ρ(x₀)`
  set ρ : ℝ := (1 - s) * (3 / 4 - ‖x₀‖) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hδρ : ∀ y ∈ ball x₀ ρ, s * (3 / 4 - ‖x₀‖) ≤ 3 / 4 - ‖y‖ := fun y hy ↦ by
    linarith [norm_le_norm_sub_add y x₀, mem_ball_iff_norm.1 hy]
  have hBK : ball x₀ ρ ⊆ closedBall 0 (3 / 4) := fun y hy ↦ mem_closedBall_zero_iff.2 (by
    have : 0 < s * (3 / 4 - ‖x₀‖) := by positivity
    linarith [hδρ y hy])
  have hB1 := hBK.trans hK1
  have hρ1 : ρ ≤ 1 := by nlinarith [norm_nonneg x₀]
  have h1 := hwh _ _ x₀ ρ hρ0 ((hu.mono hB1).const_sub hl hlL m) (hfc.mono hB1).neg
    (fun y hy ↦ sub_nonneg.2 (hm y (hBK hy) (hδρ y hy))) x₀ (mem_ball_self (by positivity))
  have hm0 : 0 ≤ m - u x₀ := sub_nonneg.2 (hm x₀ hx₀ (mul_le_of_le_one_left hδ.le hs1.le))
  have hA : ball x₀ (ρ / 4) ⊆ ball x₀ ρ := ball_subset_ball (by linarith)
  refine ⟨ball x₀ (ρ / 4), hA.trans hBK, measure_ball_lt_top.ne, ?_,
    le_ofReal_rpow_of_rpow_one_div_le hε (by positivity) (h1.trans ?_)⟩
  · rw [volume_ball_eq x₀ (by positivity : 0 < ρ / 4), Real.rpow_natCast, mul_right_comm, ← mul_pow,
      div_mul_eq_mul_div]
  · rw [ENNReal.ofReal_mul hCw.le, ENNReal.ofReal_add hm0 hη.le]
    gcongr
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hρ1)).trans ?_
    exact (eLpNorm_neg f d _).trans_le
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hB1)).trans hf)

/-- **Local maximum principle** in `B_1`, for any exponent `p > 0`. -/
theorem localMax_isPucciSub_unit (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : E → ℝ, IsPucciSub lam Lam f (ball 0 1) u →
      ContinuousOn f (ball 0 1) → ∀ x ∈ ball (0 : E) (1 / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball (0 : E) 1, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            eLpNorm f d (volume.restrict (ball (0 : E) 1))) := by
  obtain ⟨T, δ, hT, hδ, hcore⟩ := localMax_isPucciSub_core hd hl hlL hp
  refine ⟨T * (1 + 1 / δ), by positivity, fun u f hu hfc x hx ↦ ?_⟩
  have hvol0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  -- the normalized estimate for `u / τ`
  refine le_ofReal_mul_add_of_forall_pos hT hδ fun τ hτ hA hF ↦ ENNReal.ofReal_le_ofReal ?_
  have hv := hu.affine hl hlL (inv_nonneg.2 hτ.le) 0
  simp only [add_zero] at hv
  have hA' := le_ofReal_rpow_of_rpow_one_div_le hp hτ.le hA
  rw [setLAverage_eq, ENNReal.div_le_iff hvol0 measure_ball_lt_top.ne,
    ← setLIntegral_inv_mul_rpow_le_iff measurableSet_ball (fun _ _ ↦ le_max_right _ _) hτ] at hA'
  simp only [mul_max_of_nonneg _ _ (inv_nonneg.2 hτ.le), mul_zero] at hA'
  have key := hcore _ _ hv (continuousOn_const.mul hfc) hA' (eLpNorm_inv_mul_le hτ hF) x hx
  rwa [inv_mul_le_iff₀ hτ, mul_comm] at key

/-- **Local maximum principle** in a ball `B_R(z)`. -/
theorem localMax_isPucciSub_ball (hd : 0 < d) (hl : 0 < lam) (hlL : lam ≤ Lam) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : E → ℝ) (z : E) (R : ℝ), 0 < R → IsPucciSub lam Lam f (ball z R) u →
      ContinuousOn f (ball z R) → ∀ x ∈ ball z (R / 2),
        ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
          ((⨍⁻ y in ball z R, ENNReal.ofReal (max (u y) 0 ^ p) ∂volume) ^ (1 / p) +
            ENNReal.ofReal R * eLpNorm f d (volume.restrict (ball z R))) := by
  obtain ⟨C, hC, hlm⟩ := localMax_isPucciSub_unit hd hl hlL hp
  refine ⟨C, hC, fun u f z R hR hu hfc x hx ↦ ?_⟩
  rw [div_eq_mul_one_div] at hx
  obtain ⟨y, hy, rfl⟩ := exists_mem_ball_affine_eq hR hx
  have key := hlm _ _ (hu.rescale hR)
    (continuousOn_const.mul (hfc.comp (by fun_prop) (mapsTo_affine_ball z hR))) y hy
  rwa [eLpNorm_sq_mul_comp_affine_ball hd z hR (hfc.aestronglyMeasurable measurableSet_ball),
    ← preimage_affine_ball_zero z hR, mul_one, setLAverage_comp_affine volume z hR _
      fun y ↦ ENNReal.ofReal (max (u y) 0 ^ p)] at key

end EllipticRegularity

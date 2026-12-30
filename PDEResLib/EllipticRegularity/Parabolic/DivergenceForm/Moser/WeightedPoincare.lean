import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Layercake
import PDEResLib.EllipticRegularity.Elliptic.Energy.Euclidean.SmallBalls
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Poincare.Mean.Constants

/-!
# A weighted Poincaré inequality

For a weight `W` whose superlevel sets are convex, the inequality
`∫ W f² ≤ C r² ∫ W |Df|²` holds on a ball of radius `r` for functions `f` that vanish on a fixed
fraction of the ball, where `W = 1`. In Moser's method `W` is the square of a cutoff function.

## Main results

* `exists_convex_poincare`: Poincaré's inequality with the mean over a subset.
* `exists_weighted_poincare`: the inequality with a weight.
* `exists_radial_cutoff`: a smooth cutoff function with convex superlevel sets.

## Implementation notes

The weight is the integral of the indicators of its superlevel sets, and the inequality without a
weight holds on each superlevel set.

## References

* J. Moser, *A Harnack inequality for parabolic differential equations*, Communications on Pure and
  Applied Mathematics 17 (1964), 101–134, Lemma 3.
-/

open MeasureTheory TopologicalSpace Set Metric Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace EllipticRegularity.Parabolic

open PDEResLib

variable {d : ℕ+}

/-- **Poincaré's inequality with the mean over a subset**: if `O ⊆ B_r(x₀)` is convex and `Z ⊆ O`
with `|Z| ≥ μ₀ |B_r|`, then `∫_O |f − ⨍_Z f|² ≤ C r² ∫_O |Df|²` with `C = C(d, μ₀)`. -/
theorem exists_convex_poincare (d : ℕ+) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ (O : Opens (EuclideanSpace ℝ (Fin d))) (Z : Set (EuclideanSpace ℝ (Fin d))),
      Convex ℝ (O : Set (EuclideanSpace ℝ (Fin d))) → (O : Set _) ⊆ ball x₀ r → Z ⊆ O →
      ENNReal.ofReal μ₀ * volume (ball x₀ r) ≤ volume Z →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      HasWeakFDeriv volume O f Df → MemLp f 2 (volume.restrict O) →
      MemLp Df 2 (volume.restrict O) →
      ∫⁻ x in O, ‖f x - ⨍ y in Z, f y‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C * r ^ 2) * ∫⁻ x in O, ‖Df x‖ₑ ^ (2 : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hτ := volume_real_ball_pos d
  set τ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set C₁ : ℝ := 2 * ((d : ℕ) * (√Real.pi ^ (d : ℕ) / Real.Gamma ((d : ℕ) / 2 + 1)) + 2) / (d : ℕ)
    with hC₁
  have hC₁0 : 0 < C₁ := by
    have : 0 < Real.Gamma ((d : ℕ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set e : ℝ := 1 - 1 / (d : ℕ) with he
  have he0 : 0 ≤ e := by
    rw [he, sub_nonneg, div_le_one hd]
    exact_mod_cast d.pos
  set K : ℝ := C₁ * 2 ^ (d : ℕ) * (μ₀ * τ) ^ (-e) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K ^ 2, by positivity, fun x₀ r hr O Z hconv hsub hZO hZ f Df hf hf2 hDf2 ↦ ?_⟩
  have hu : MemWkp volume O 2 1 f := memWkp_one_iff.2 ⟨hf2, _, hf, hDf2⟩
  have hVZ : ENNReal.ofReal (μ₀ * τ * r ^ (d : ℕ)) ≤ volume Z := by
    refine le_trans (le_of_eq ?_) hZ
    rw [volume_ball_eq x₀ hr, ← ENNReal.ofReal_mul hμ₀.le]
    congr 1
    ring
  have hX : 0 < μ₀ * τ * r ^ (d : ℕ) := by positivity
  have hZ0 : volume Z ≠ 0 := ((ENNReal.ofReal_pos.2 hX).trans_le hVZ).ne'
  have h1 := MemWkp.eLpNorm_sub_setAverage_le_euclideanSpace d.pos hconv (D := 2 * r)
    (fun x hx y hy ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y x₀, mem_ball.1 (hsub hx), mem_ball.1 (hsub hy)]) hZO hZ0
      one_le_two hu
  rw [eLpNorm_congr_ae hf.weakFDeriv_ae_eq] at h1
  have h3 : volume Z ^ (-e) ≤ ENNReal.ofReal ((μ₀ * τ) ^ (-e) * (r ^ (d : ℕ)) ^ (-e)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← ENNReal.ofReal_rpow_of_pos hX]
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hVZ he0)
  have h4 : (2 * r) ^ (d : ℕ) * (r ^ (d : ℕ)) ^ (-e) = 2 ^ (d : ℕ) * r := by
    rw [mul_pow, mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    conv_rhs => rw [← Real.rpow_one r]
    congr 1
    rw [he]
    field_simp
    ring
  have hfin : IsFiniteMeasure (volume.restrict (O : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have h5 : eLpNorm (fun x ↦ f x - ⨍ y in Z, f y) 2 (volume.restrict O) ≤
      ENNReal.ofReal (K * r) * eLpNorm Df 2 (volume.restrict O) := by
    refine h1.trans (mul_le_mul' ?_ le_rfl)
    refine (mul_le_mul' le_rfl h3).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hK]
    linear_combination (C₁ * (μ₀ * τ) ^ (-e)) * h4
  have h6 {G : Type _} [NormedAddCommGroup G] {g : EuclideanSpace ℝ (Fin d) → G}
      (hg : MemLp g 2 (volume.restrict O)) :
      eLpNorm g 2 (volume.restrict O) ^ (2 : ℝ) = ∫⁻ x in O, ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
  have h7 := ENNReal.rpow_le_rpow h5 zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    h6 (g := fun x ↦ f x - ⨍ y in Z, f y) (hf2.sub (memLp_const _)), h6 hDf2, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (by positivity), mul_pow] at h7
  exact h7

/-- **The weighted Poincaré inequality**: let `0 ≤ W ≤ 1` be a continuous weight that vanishes off
`B_r(x₀)` and has convex superlevel sets. If `f` vanishes on a set `Z` where `W = 1`, with
`|Z| ≥ μ₀ |B_r|`, then `∫ W f² ≤ C r² ∫ W |Df|²` with `C = C(d, μ₀)`. -/
theorem exists_weighted_poincare (d : ℕ+) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ (W : EuclideanSpace ℝ (Fin d) → ℝ) (Z : Set (EuclideanSpace ℝ (Fin d))),
      Continuous W → (∀ x, W x ∈ Icc (0 : ℝ) 1) → (∀ l, 0 < l → Convex ℝ {x | l < W x}) →
      (∀ x ∉ ball x₀ r, W x = 0) → (∀ x ∈ Z, W x = 1) →
      ENNReal.ofReal μ₀ * volume (ball x₀ r) ≤ volume Z →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      HasWeakFDeriv volume ⟨ball x₀ r, isOpen_ball⟩ f Df → MemLp f 2 (volume.restrict (ball x₀ r)) →
      MemLp Df 2 (volume.restrict (ball x₀ r)) → (∀ᵐ x ∂volume.restrict Z, f x = 0) →
      ∫⁻ x in ball x₀ r, ENNReal.ofReal (W x) * ‖f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C * r ^ 2) *
          ∫⁻ x in ball x₀ r, ENNReal.ofReal (W x) * ‖Df x‖ₑ ^ (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_convex_poincare d hμ₀
  refine ⟨C, hC, fun x₀ r hr W Z hW hW1 hWc hW0 hZ1 hZ f Df hf hf2 hDf2 hfZ ↦ ?_⟩
  have key {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
      (hg : AEMeasurable g (volume.restrict (ball x₀ r))) :
      ∫⁻ x in ball x₀ r, ENNReal.ofReal (W x) * g x =
        ∫⁻ l in Ioi (0 : ℝ), ∫⁻ x in {x | l < W x}, g x := by
    have h1 := lintegral_eq_lintegral_meas_lt ((volume.restrict (ball x₀ r)).withDensity g)
      (.of_forall fun x ↦ (hW1 x).1) hW.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hg hW.measurable.ennreal_ofReal.aemeasurable] at h1
    refine (lintegral_congr fun x ↦ mul_comm _ _).trans (h1.trans ?_)
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl ↦ ?_
    have hm : MeasurableSet {x | l < W x} := (isOpen_lt continuous_const hW).measurableSet
    rw [withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_left.2]
    intro x hx
    by_contra hxr
    rw [mem_ofPred_eq, hW0 x hxr] at hx
    exact lt_asymm hx hl
  rw [key (hf2.aestronglyMeasurable.eNorm.pow_const _),
    key (hDf2.aestronglyMeasurable.eNorm.pow_const _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun l hl ↦ ?_
  have hO : IsOpen {x | l < W x} := isOpen_lt continuous_const hW
  rcases le_or_gt 1 l with h1 | h1
  · have : {x | l < W x} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (lt_of_lt_of_le hx ((hW1 x).2.trans h1)).false
    simp [this]
  have hsub : {x | l < W x} ⊆ ball x₀ r := fun x hx ↦ by
    by_contra hxr
    rw [mem_ofPred_eq, hW0 x hxr] at hx
    exact lt_asymm hx hl
  have h2 : ⨍ y in Z, f y = 0 := by
    rw [average_eq, integral_congr_ae hfZ, integral_zero, smul_zero]
  have h3 := h x₀ r hr ⟨_, hO⟩ Z (hWc l hl) hsub (fun x hx ↦ by
    change l < W x
    rwa [hZ1 x hx]) hZ f Df (hf.mono (Ω' := ⟨_, hO⟩) hsub)
    (hf2.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hDf2.mono_measure (Measure.restrict_mono hsub le_rfl))
  simp only [h2, sub_zero] at h3
  exact h3

/-- **A radial cutoff function**: `ζ = 1` on `B_{r/2}(x₀)`, `ζ = 0` off `B_{3r/4}(x₀)`,
`|Dζ| ≤ C/r`, and the superlevel sets of `ζ²` are convex. -/
theorem exists_radial_cutoff (d : ℕ+) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∃ ζ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
        tsupport ζ ⊆ ball x₀ r ∧ (∀ x ∈ ball x₀ (r / 2), ζ x = 1) ∧ (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, ‖fderiv ℝ ζ x‖ ≤ C / r) ∧ ∀ l, 0 < l → Convex ℝ {x | l < ζ x ^ 2} := by
  set Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.smoothTransition ((9 - 16 * ‖y‖ ^ 2) / 5)
    with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 5)
  have hΨ0 (y : EuclideanSpace ℝ (Fin d)) (hy : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d))
      (3 / 4)) : Ψ y = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hΨc : HasCompactSupport Ψ := HasCompactSupport.intro (isCompact_closedBall 0 (3 / 4)) hΨ0
  obtain ⟨M, hM⟩ := (hΨc.fderiv ℝ).exists_bound_of_continuous (hΨs.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M + 1, by positivity, fun x₀ r hr ↦ ?_⟩
  set ζ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Ψ (r⁻¹ • (x - x₀)) with hζ
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖r⁻¹ • (x - x₀)‖ = dist x x₀ / r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm, div_eq_inv_mul]
  have hζs : ContDiff ℝ ∞ ζ := hΨs.comp (by fun_prop)
  have hζ0 (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ closedBall x₀ (3 / 4 * r)) : ζ x = 0 := by
    refine hΨ0 _ fun h ↦ hx ?_
    rwa [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hr] at h
  refine ⟨ζ, hζs, HasCompactSupport.intro (isCompact_closedBall _ _) hζ0, ?_, fun x hx ↦ ?_,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x ↦ ?_,
    fun l hl ↦ ?_⟩
  · refine (closure_minimal (fun x hx ↦ ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show 3 / 4 * r < r by linarith))
    by_contra h
    exact hx (hζ0 x h)
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 : dist x x₀ / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith [mem_ball.1 hx]
    have h2 : 0 ≤ dist x x₀ / r := by positivity
    rw [hnorm]
    nlinarith
  · have h1 : HasFDerivAt ζ ((fderiv ℝ Ψ (r⁻¹ • (x - x₀))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      ((hΨs.differentiable (by simp)) _).hasFDerivAt.comp x
        (((hasFDerivAt_id x).sub_const x₀).const_smul r⁻¹)
    rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hM _).trans (by linarith)) (by positivity)
  · intro x hx y hy s t hs ht hst
    have hmono {p q : EuclideanSpace ℝ (Fin d)} (h : dist p x₀ ≤ dist q x₀) :
        ζ q ^ 2 ≤ ζ p ^ 2 := by
      refine pow_le_pow_left₀ (Real.smoothTransition.nonneg _) ?_ 2
      refine Real.smoothTransition.monotone ?_
      rw [hnorm, hnorm]
      gcongr
    have hd : dist (s • x + t • y) x₀ ≤ max (dist x x₀) (dist y x₀) := by
      have := (convexOn_dist x₀ (convex_univ : Convex ℝ (univ : Set _))).2 (mem_univ x) (mem_univ y)
        hs ht hst
      refine this.trans ?_
      simp only [smul_eq_mul]
      calc s * dist x x₀ + t * dist y x₀ ≤ s * max (dist x x₀) (dist y x₀) +
            t * max (dist x x₀) (dist y x₀) := by
            gcongr
            exacts [le_max_left _ _, le_max_right _ _]
        _ = _ := by rw [← add_mul, hst, one_mul]
    rcases le_total (dist x x₀) (dist y x₀) with h | h
    · rw [max_eq_right h] at hd
      exact lt_of_lt_of_le hy (hmono hd)
    · rw [max_eq_left h] at hd
      exact lt_of_lt_of_le hx (hmono hd)

end EllipticRegularity.Parabolic

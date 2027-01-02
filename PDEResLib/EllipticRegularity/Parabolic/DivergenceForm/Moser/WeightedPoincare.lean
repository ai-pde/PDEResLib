import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Layercake
import PDEResLib.EllipticRegularity.Elliptic.Euclidean.SmallBalls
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

/-- Poincaré's inequality with the mean over a subset, for the norms:
`‖f − ⨍_Z f‖_{L²(O)} ≤ K r ‖Df‖_{L²(O)}` with `K = K(d, μ₀)`. -/
private theorem exists_eLpNorm_sub_average_le (d : ℕ+) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
      ∀ (O : Opens (EuclideanSpace ℝ (Fin d))) (Z : Set (EuclideanSpace ℝ (Fin d))),
      Convex ℝ (O : Set (EuclideanSpace ℝ (Fin d))) → (O : Set _) ⊆ ball x₀ r → Z ⊆ O →
      ENNReal.ofReal μ₀ * volume (ball x₀ r) ≤ volume Z →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
        (Df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      HasWeakFDeriv volume O f Df → MemLp f 2 (volume.restrict O) →
      MemLp Df 2 (volume.restrict O) →
      eLpNorm (fun x ↦ f x - ⨍ y in Z, f y) 2 (volume.restrict O) ≤
        ENNReal.ofReal (K * r) * eLpNorm Df 2 (volume.restrict O) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hτ := volume_real_ball_pos d
  set τ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set C₁ : ℝ := 2 * ((d : ℕ) * (√Real.pi ^ (d : ℕ) / Real.Gamma ((d : ℕ) / 2 + 1)) + 2) / (d : ℕ)
    with hC₁
  set e : ℝ := 1 - 1 / (d : ℕ) with he
  have he0 : 0 ≤ e := by
    rw [he, sub_nonneg, div_le_one hd]
    exact_mod_cast d.pos
  refine ⟨C₁ * 2 ^ (d : ℕ) * (μ₀ * τ) ^ (-e), by positivity,
    fun x₀ r hr O Z hconv hsub hZO hZ f Df hf hf2 hDf2 ↦ ?_⟩
  have hu : MemWkp volume O 2 1 f := memWkp_one_iff.2 ⟨hf2, _, hf, hDf2⟩
  have hVZ : ENNReal.ofReal (μ₀ * τ * r ^ (d : ℕ)) ≤ volume Z := by
    rwa [mul_right_comm, mul_assoc, ENNReal.ofReal_mul hμ₀.le, ← volume_ball_eq x₀ hr]
  have hX : 0 < μ₀ * τ * r ^ (d : ℕ) := by positivity
  have hZ0 : volume Z ≠ 0 := ((ENNReal.ofReal_pos.2 hX).trans_le hVZ).ne'
  have h1 := MemWkp.eLpNorm_sub_setAverage_le_euclideanSpace d.pos hconv (D := 2 * r)
    (fun x hx y hy ↦ by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y x₀, mem_ball.1 (hsub hx), mem_ball.1 (hsub hy)]) hZO hZ0
      one_le_two hu
  rw [eLpNorm_congr_ae hf.weakFDeriv_ae_eq] at h1
  have h3 : volume Z ^ (-e) ≤ ENNReal.ofReal ((μ₀ * τ) ^ (-e) * (r ^ (d : ℕ)) ^ (-e)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← ENNReal.ofReal_rpow_of_pos hX,
      ENNReal.rpow_neg, ENNReal.rpow_neg]
    gcongr
  have h4 : (r ^ (d : ℕ)) ^ (-e) * r ^ (d : ℕ) = r := by
    rw [← Real.rpow_add_one (by positivity), he,
      show -(1 - 1 / ((d : ℕ) : ℝ)) + 1 = ((d : ℕ) : ℝ)⁻¹ by ring,
      Real.pow_rpow_inv_natCast hr.le d.ne_zero]
  refine h1.trans (mul_le_mul' ((mul_le_mul' le_rfl h3).trans_eq ?_) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
  congr 1
  linear_combination (C₁ * 2 ^ (d : ℕ) * (μ₀ * τ) ^ (-e)) * h4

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
  obtain ⟨K, hK, h⟩ := exists_eLpNorm_sub_average_le d hμ₀
  refine ⟨K ^ 2, by positivity, fun x₀ r hr O Z hconv hsub hZO hZ f Df hf hf2 hDf2 ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (O : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  simp only [ENNReal.rpow_two]
  have hm : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in Z, f y) (volume.restrict O) :=
    hf2.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [← eLpNorm_two_sq hm, ← eLpNorm_two_sq hDf2.aestronglyMeasurable, ← mul_pow,
    ENNReal.ofReal_pow (by positivity), ← mul_pow]
  exact pow_le_pow_left (h x₀ r hr O Z hconv hsub hZO hZ f Df hf hf2 hDf2) 2

/-- **The layer cake formula with a weight**: if `0 ≤ W` is continuous and vanishes off the ball,
then `∫_B W g = ∫_0^∞ ∫_{W > l} g dl`. -/
private theorem setLIntegral_ofReal_mul_eq {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    (hsub : ∀ l, 0 < l → {x | l < W x} ⊆ ball x₀ r) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (ball x₀ r))) :
    ∫⁻ x in ball x₀ r, ENNReal.ofReal (W x) * g x =
      ∫⁻ l in Ioi (0 : ℝ), ∫⁻ x in {x | l < W x}, g x := by
  have h1 := lintegral_eq_lintegral_meas_lt ((volume.restrict (ball x₀ r)).withDensity g)
    (.of_forall hW0) hW.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg hW.measurable.ennreal_ofReal.aemeasurable] at h1
  refine (lintegral_congr fun x ↦ mul_comm _ _).trans (h1.trans ?_)
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl ↦ ?_
  have hm : MeasurableSet {x | l < W x} := (isOpen_lt continuous_const hW).measurableSet
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_left.2 (hsub l hl)]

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
  have hsub (l : ℝ) (hl : 0 < l) : {x | l < W x} ⊆ ball x₀ r := fun x hx ↦ by
    by_contra hxr
    rw [mem_ofPred_eq, hW0 x hxr] at hx
    exact lt_asymm hx hl
  have h2 : ⨍ y in Z, f y = 0 := by
    rw [average_eq, integral_congr_ae hfZ, integral_zero, smul_zero]
  rw [setLIntegral_ofReal_mul_eq hW (fun x ↦ (hW1 x).1) hsub
      (hf2.aestronglyMeasurable.eNorm.pow_const _),
    setLIntegral_ofReal_mul_eq hW (fun x ↦ (hW1 x).1) hsub
      (hDf2.aestronglyMeasurable.eNorm.pow_const _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun l hl ↦ ?_
  rcases le_or_gt 1 l with h1 | h1
  · have : {x | l < W x} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (lt_of_lt_of_le hx ((hW1 x).2.trans h1)).false
    simp [this]
  have hle : volume.restrict {x | l < W x} ≤ volume.restrict (ball x₀ r) :=
    Measure.restrict_mono (hsub l hl) le_rfl
  have hO : IsOpen {x | l < W x} := isOpen_lt continuous_const hW
  have h3 := h x₀ r hr ⟨_, hO⟩ Z (hWc l hl) (hsub l hl) (fun x hx ↦ h1.trans_eq (hZ1 x hx).symm)
    hZ f Df (hf.mono (Ω' := ⟨_, hO⟩) (hsub l hl)) (hf2.mono_measure hle) (hDf2.mono_measure hle)
  simp only [h2, sub_zero] at h3
  exact h3

/-- Halving the radius of a ball: `|B_R| = 2^d |B_{R/2}|`. -/
theorem volume_ball_eq_two_pow_mul (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume (ball x R) = ENNReal.ofReal (2 ^ (d : ℕ)) * volume (ball x (R / 2)) := by
  conv_lhs => rw [show R = 2 * (R / 2) by ring, Measure.addHaar_ball_mul volume x zero_le_two,
    finrank_euclideanSpace_fin, ← Measure.addHaar_ball_center volume x]

/-- The superlevel sets of a function that decreases with the distance to a point are convex. -/
theorem convex_setOf_lt_of_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
    {f : E → ℝ} (hf : ∀ p q, dist p x₀ ≤ dist q x₀ → f q ≤ f p) (l : ℝ) :
    Convex ℝ {x | l < f x} := by
  intro x hx y hy s t hs ht hst
  have hd : dist (s • x + t • y) x₀ ≤ max (dist x x₀) (dist y x₀) :=
    convex_closedBall x₀ _ (mem_closedBall.2 (le_max_left _ _))
      (mem_closedBall.2 (le_max_right _ _)) hs ht hst
  exact (le_max_iff.1 hd).elim (fun h ↦ lt_of_lt_of_le hx (hf _ _ h))
    fun h ↦ lt_of_lt_of_le hy (hf _ _ h)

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
  · exact (closure_minimal (Function.support_subset_iff'.2 hζ0) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  · refine Real.smoothTransition.one_of_one_le ?_
    have h1 : dist x x₀ / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith [mem_ball.1 hx]
    have h2 : 0 ≤ dist x x₀ / r := by positivity
    rw [hnorm]
    nlinarith
  · rw [hζ, fderiv_comp_sub (f := fun y ↦ Ψ (r⁻¹ • y)), fderiv_comp_smul, norm_smul,
      norm_inv, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hM _).trans (by linarith)) (by positivity)
  · refine convex_setOf_lt_of_dist_le (x₀ := x₀) (fun p q h ↦
      pow_le_pow_left₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.monotone ?_) 2) l
    rw [hnorm, hnorm]
    gcongr

end EllipticRegularity.Parabolic

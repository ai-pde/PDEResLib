import PDEResLib.EllipticRegularity.Nonlocal.EvansKrylov.ConcaveOperator

/-!
# Kernels which are twice differentiable away from the origin

For kernels with `|D k(y)| ≤ H |y|^{−d−σ−1}` and `|D² k(y)| ≤ H |y|^{−d−σ−2}` the integrals of the
second differences of a bounded function `z` which vanishes near a point are Lipschitz continuous
and semiconcave near this point: the derivatives fall on the kernel. The bounds depend on `z` only
through its supremum. The bounds of the derivatives need no factor `2 − σ`, since they are used only
away from the origin, where the integrals of `|y|^{−d−σ}` are bounded uniformly for `σ` up to `2`.

## Main results

* `IsSmoothJumpKernel`: the class of kernels.
* `IsSmoothJumpKernel.exists_farPotential_bounds`: the bounds for the integrals.

## References

* L. Caffarelli, L. Silvestre, *The Evans–Krylov theorem for nonlocal fully nonlinear equations*,
  Ann. of Math. 174 (2011), §1 (the class `L₂` of kernels).
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {σ lam Lam H A : ℝ} {k z : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Smooth kernels of order `σ`**: comparable to `(2 − σ) |y|^{−d−σ}`, and twice continuously
differentiable away from the origin with `|D k(y)| ≤ H |y|^{−d−σ−1}` and
`|D² k(y)| ≤ H |y|^{−d−σ−2}`. -/
structure IsSmoothJumpKernel (σ lam Lam H : ℝ) (k : EuclideanSpace ℝ (Fin d) → ℝ) : Prop extends
    IsJumpKernel σ lam Lam k where
  /-- Differentiability away from the origin. -/
  contDiffOn : ContDiffOn ℝ 2 k {0}ᶜ
  /-- The bound of the first differential. -/
  norm_fderiv_le : ∀ y, y ≠ 0 → ‖fderiv ℝ k y‖ ≤ H * ‖y‖ ^ (-((d : ℝ) + σ + 1))
  /-- The bound of the second differential. -/
  norm_fderiv_fderiv_le : ∀ y, y ≠ 0 →
    ‖fderiv ℝ (fderiv ℝ k) y‖ ≤ H * ‖y‖ ^ (-((d : ℝ) + σ + 2))

/-- Powers of the norm at points near `w₀` are controlled by the kernel at `w₀`. -/
private theorem rpow_norm_le (hσ0 : 0 < σ) (hσ : σ ≤ 2) {j : ℝ} (hj : 0 ≤ j) (hj2 : j ≤ 2)
    {w₀ w : E} (hw₀ : 1 / 8 ≤ ‖w₀‖) (hw : w ∈ ball w₀ (1 / 16)) :
    w ≠ 0 ∧ ‖w‖ ^ (-((d : ℝ) + σ + j)) ≤ 2 ^ ((d : ℝ) + 10) * nlKernel d σ w₀ := by
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hw
  have h0 : 0 < ‖w₀‖ := by linarith
  have h1 : ‖w₀‖ / 2 ≤ ‖w‖ := by linarith [norm_sub_norm_le w₀ w]
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have h2 : ‖w₀‖ ^ (-j) ≤ 2 ^ (3 * j) := by
    calc ‖w₀‖ ^ (-j) ≤ (1 / 8) ^ (-j) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hw₀ (by linarith)
      _ = 2 ^ (3 * j) := by
          rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
            Real.rpow_mul (by norm_num)]
          norm_num
  have h3 := nlKernel_nonneg (d := d) σ w₀
  calc _ ≤ (‖w₀‖ / 2) ^ (-((d : ℝ) + σ + j)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1
          (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    _ = 2 ^ ((d : ℝ) + σ + j) * (nlKernel d σ w₀ * ‖w₀‖ ^ (-j)) := by
        rw [Real.div_rpow h0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, nlKernel, ← Real.rpow_add h0, mul_comm]
        congr 2
        ring
    _ ≤ 2 ^ ((d : ℝ) + σ + j) * (nlKernel d σ w₀ * 2 ^ (3 * j)) := by gcongr
    _ = 2 ^ ((d : ℝ) + σ + j + 3 * j) * nlKernel d σ w₀ := by
        rw [Real.rpow_add (by norm_num) _ (3 * j)]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ h3
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Differences of smooth kernels** near a point `w₀` with `|w₀| ≥ 1/8`: first differences, and
second differences. -/
theorem IsSmoothJumpKernel.abs_differences_le (hk : IsSmoothJumpKernel σ lam Lam H k) (hσ0 : 0 < σ)
    (hσ : σ ≤ 2) (hH : 0 ≤ H) {w₀ : E} (hw₀ : 1 / 8 ≤ ‖w₀‖) :
    (∀ w ∈ ball w₀ (1 / 16), ∀ w' ∈ ball w₀ (1 / 16),
      |k w - k w'| ≤ H * 2 ^ ((d : ℝ) + 10) * nlKernel d σ w₀ * ‖w - w'‖) ∧
    ∀ w ∈ ball w₀ (1 / 16), ∀ h, w + h ∈ ball w₀ (1 / 16) → w - h ∈ ball w₀ (1 / 16) →
      |secondDiff k w h| ≤ H * 2 ^ ((d : ℝ) + 10) * nlKernel d σ w₀ * ‖h‖ ^ 2 := by
  set M : ℝ := H * 2 ^ ((d : ℝ) + 10) * nlKernel d σ w₀
  have hk2 (w : E) (hw : w ∈ ball w₀ (1 / 16)) : ContDiffAt ℝ 2 k w :=
    hk.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds
      (rpow_norm_le hσ0 hσ zero_le_one one_le_two hw₀ hw).1)
  have hdk (w : E) (hw : w ∈ ball w₀ (1 / 16)) : DifferentiableAt ℝ k w :=
    (hk2 w hw).differentiableAt (by norm_num)
  have hdk2 (w : E) (hw : w ∈ ball w₀ (1 / 16)) : DifferentiableAt ℝ (fderiv ℝ k) w :=
    ((hk2 w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb1 (w : E) (hw : w ∈ ball w₀ (1 / 16)) : ‖fderiv ℝ k w‖ ≤ M := by
    obtain ⟨h0, h1⟩ := rpow_norm_le hσ0 hσ zero_le_one one_le_two hw₀ hw
    exact (hk.norm_fderiv_le w h0).trans
      ((mul_le_mul_of_nonneg_left h1 hH).trans_eq (mul_assoc _ _ _).symm)
  have hb2 (w : E) (hw : w ∈ ball w₀ (1 / 16)) : ‖fderiv ℝ (fderiv ℝ k) w‖ ≤ M := by
    obtain ⟨h0, h1⟩ := rpow_norm_le hσ0 hσ zero_le_two le_rfl hw₀ hw
    exact (hk.norm_fderiv_fderiv_le w h0).trans
      ((mul_le_mul_of_nonneg_left h1 hH).trans_eq (mul_assoc _ _ _).symm)
  have hconv := convex_ball w₀ (1 / 16)
  refine ⟨fun w hw w' hw' ↦ hconv.norm_image_sub_le_of_norm_fderiv_le hdk hb1 hw' hw,
    fun w hw h hwh hwh' ↦ abs_secondDiff_le_of_norm_fderiv_sub_le hconv hdk (fun z hz z' hz' ↦
      hconv.norm_image_sub_le_of_norm_fderiv_le hdk2 hb2 hz' hz) hw hwh hwh'⟩

/-- **The integrals of the second differences of `z` with the variable on the kernel**, at points
near which `z` vanishes. -/
theorem IsJumpKernel.integral_secondDiff_eq (hk : IsJumpKernel σ lam Lam k) (hd : 0 < d)
    (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hz : AEStronglyMeasurable z volume)
    (hzA : ∀ y, |z y| ≤ A) {x₀ p : E} (hz0 : ∀ y ∈ ball x₀ (1 / 8), z y = 0)
    (hp : p ∈ ball x₀ (1 / 16)) :
    (Integrable fun y ↦ z y * (k (y - p) + k (p - y))) ∧
      ∫ y, secondDiff z p y * k y = ∫ y, z y * (k (y - p) + k (p - y)) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hzA 0)
  rw [mem_ball, dist_eq_norm] at hp
  have hzero (w : E) (hw : ‖w‖ < 1 / 16) : z (p + w) = 0 := hz0 _ (by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (p - x₀) w])
  have hKi := (integrableOn_nlKernel_of_subset_compl_ball (d := d) hd hσ0
    (by norm_num : (0 : ℝ) < 1 / 16) subset_rfl).integrable_indicator measurableSet_ball.compl
  have hbd (s : E → E) (hs : ∀ y, ‖s y‖ = ‖y‖)
      (hm : AEStronglyMeasurable (fun y ↦ z (p + s y)) volume) :
      Integrable fun y ↦ z (p + s y) * k y := by
    refine (hKi.const_mul (A * ((2 - σ) * Lam))).mono' (hm.mul hk.measurable.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy : ‖y‖ < 1 / 16
    · rw [hzero (s y) (by rwa [hs]), abs_zero, zero_mul,
        indicator_of_notMem (by simpa using hy), mul_zero]
    · rw [indicator_of_mem (by simpa using hy), mul_assoc]
      exact mul_le_mul (hzA _) (hk.abs_le hσ hl y) (abs_nonneg _) hA
  have h1 : Integrable fun y ↦ z (p + y) * k y := hbd id (fun _ ↦ rfl)
    (hz.comp_measurePreserving (measurePreserving_add_left volume p))
  have h2 : Integrable fun y ↦ z (p - y) * k y := by
    simpa only [← sub_eq_add_neg] using hbd (fun y ↦ -y) (fun y ↦ norm_neg y)
      (by simpa only [← sub_eq_add_neg, Function.comp_def] using
        hz.comp_measurePreserving (Measure.measurePreserving_sub_left volume p))
  have h3 : Integrable fun y ↦ z y * k (y - p) := by simpa using h1.comp_sub_right p
  have h4 : Integrable fun y ↦ z y * k (p - y) := by simpa using h2.comp_sub_left p
  have hzp : z p = 0 := by simpa using hzero 0 (by norm_num)
  have e3 := integral_sub_right_eq_self (fun y ↦ z (p + y) * k y) (μ := volume) p
  have e4 := integral_sub_left_eq_self (fun y ↦ z (p - y) * k y) volume p
  simp only [add_sub_cancel, sub_sub_cancel] at e3 e4
  simp only [secondDiff, hzp, mul_zero, sub_zero, add_mul, mul_add]
  exact ⟨h3.add h4, by rw [integral_add h1 h2, integral_add h3 h4, e3, e4]⟩

/-- The mass of the kernel over `|y − x₀| ≥ 1/8`, uniformly for orders in `[σ₀, 2]`. -/
private theorem integral_indicator_nlKernel_le (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσσ₀ : σ₀ ≤ σ)
    (hσ : σ ≤ 2) (x₀ : E) :
    (Integrable fun y ↦ (ball (0 : E) (1 / 8))ᶜ.indicator (nlKernel d σ) (y - x₀)) ∧
      ∫ y, (ball (0 : E) (1 / 8))ᶜ.indicator (nlKernel d σ) (y - x₀) ≤
        d * volume.real (ball (0 : E) 1) * 64 / σ₀ := by
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  refine ⟨((integrableOn_nlKernel_of_subset_compl_ball (d := d) hd hσ0 (by norm_num)
    subset_rfl).integrable_indicator measurableSet_ball.compl).comp_sub_right x₀, ?_⟩
  rw [integral_sub_right_eq_self (fun y ↦ (ball (0 : E) (1 / 8))ᶜ.indicator (nlKernel d σ) y),
    integral_indicator measurableSet_ball.compl, integral_compl_ball_kernel hd hσ0 (by norm_num)]
  have h1 : (1 / 8 : ℝ) ^ (-σ) ≤ 64 :=
    (one_div_rpow_neg_le (by norm_num) hσ).trans_eq (by norm_num)
  gcongr

/-- The second differences of the potential of a function which vanishes near `x₀`, with all
differences on the kernel. -/
private theorem IsJumpKernel.secondDiff_integral_eq (hk : IsJumpKernel σ lam Lam k) (hd : 0 < d)
    (hσ0 : 0 < σ) (hσ : σ ≤ 2) (hl : 0 ≤ lam) (hz : AEStronglyMeasurable z volume)
    (hzA : ∀ y, |z y| ≤ A) {x₀ p h : E} (hz0 : ∀ y ∈ ball x₀ (1 / 8), z y = 0)
    (hp : p ∈ ball x₀ (1 / 16)) (hph : p + h ∈ ball x₀ (1 / 16)) (hph' : p - h ∈ ball x₀ (1 / 16)) :
    secondDiff (fun p ↦ ∫ y, secondDiff z p y * k y) p h =
      ∫ y, z y * (secondDiff k (y - p) h + secondDiff k (p - y) h) := by
  obtain ⟨i0, e0⟩ := hk.integral_secondDiff_eq hd hσ0 hσ hl hz hzA hz0 hp
  obtain ⟨i1, e1⟩ := hk.integral_secondDiff_eq hd hσ0 hσ hl hz hzA hz0 hph
  obtain ⟨i2, e2⟩ := hk.integral_secondDiff_eq hd hσ0 hσ hl hz hzA hz0 hph'
  rw [secondDiff, e0, e1, e2, ← integral_const_mul, ← integral_add i1 i2]
  refine (integral_sub (i1.add i2) (i0.const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun y ↦ ?_))
  have e3 : y - (p - h) = y - p + h := by abel
  simp only [Pi.add_apply, secondDiff, sub_add_eq_sub_sub y p h, e3, add_sub_right_comm p h y,
    sub_right_comm p h y]
  ring

/-- **The potential of the far part**: for smooth kernels the integrals of the second differences of
a bounded function `z` which vanishes in `B_{1/8}(x₀)` are Lipschitz continuous and semiconcave in
`B_{1/16}(x₀)`, with a constant which depends on `z` only through `sup |z|`, and which is uniform
for `σ ∈ [σ₀, 2]`. -/
theorem IsSmoothJumpKernel.exists_farPotential_bounds (hd : 0 < d) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hl : 0 ≤ lam) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 → ∀ (k z : E → ℝ) (x₀ : E) (A : ℝ),
      IsSmoothJumpKernel σ lam Lam H k → AEStronglyMeasurable z volume → (∀ y, |z y| ≤ A) →
      (∀ y ∈ ball x₀ (1 / 8), z y = 0) →
      (∀ p ∈ ball x₀ (1 / 16), ∀ p' ∈ ball x₀ (1 / 16),
        |(∫ y, secondDiff z p y * k y) - ∫ y, secondDiff z p' y * k y| ≤ C * A * ‖p - p'‖) ∧
      ∀ p ∈ ball x₀ (1 / 16), ∀ h, p + h ∈ ball x₀ (1 / 16) → p - h ∈ ball x₀ (1 / 16) →
        |secondDiff (fun p ↦ ∫ y, secondDiff z p y * k y) p h| ≤ C * A * ‖h‖ ^ 2 := by
  set c : ℝ := H * 2 ^ ((d : ℝ) + 10)
  set m : ℝ := d * volume.real (ball (0 : E) 1) * 64 / σ₀
  have hc : 0 ≤ c := by positivity
  have hm : 0 ≤ m := by positivity
  refine ⟨2 * c * m + 1, by positivity, fun σ hσσ₀ hσ k z x₀ A hk hz hzA hz0 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσσ₀
  have hA : 0 ≤ A := (abs_nonneg _).trans (hzA 0)
  obtain ⟨hKi, hKm⟩ := integral_indicator_nlKernel_le (d := d) hd hσ₀ hσσ₀ hσ x₀
  -- the bound of integrals against differences of the kernel
  have key (D : E → ℝ) (t : ℝ) (ht : 0 ≤ t)
      (hD : ∀ y : E, 1 / 8 ≤ ‖y - x₀‖ → |D y| ≤ 2 * (c * nlKernel d σ (y - x₀) * t)) :
      |∫ y, z y * D y| ≤ (2 * c * m + 1) * A * t := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hKi.const_mul (A * (2 * c * t)))
      (.of_forall fun y ↦ ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hy : ‖y - x₀‖ < 1 / 8
      · rw [hz0 y (by rwa [mem_ball, dist_eq_norm]), abs_zero, zero_mul,
          indicator_of_notMem (by simpa using hy), mul_zero]
      · rw [indicator_of_mem (by simpa using hy)]
        exact (mul_le_mul (hzA y) (hD y (not_lt.1 hy)) (abs_nonneg _) hA).trans_eq (by ring)
    · rw [integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hKm (by positivity : 0 ≤ A * (2 * c * t))
      have h2 : 0 ≤ A * t := by positivity
      linarith
  have hsym (y : E) : nlKernel d σ (x₀ - y) = nlKernel d σ (y - x₀) := by
    rw [← nlKernel_neg, neg_sub]
  have hm1 (y p : E) (hp : p ∈ ball x₀ (1 / 16)) : y - p ∈ ball (y - x₀) (1 / 16) := by
    rwa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  have hm2 (y p : E) (hp : p ∈ ball x₀ (1 / 16)) : p - y ∈ ball (x₀ - y) (1 / 16) := by
    rwa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
  refine ⟨fun p hp p' hp' ↦ ?_, fun p hp h hph hph' ↦ ?_⟩
  · obtain ⟨i1, e1⟩ := hk.toIsJumpKernel.integral_secondDiff_eq hd hσ0 hσ hl hz hzA hz0 hp
    obtain ⟨i2, e2⟩ := hk.toIsJumpKernel.integral_secondDiff_eq hd hσ0 hσ hl hz hzA hz0 hp'
    rw [e1, e2, ← integral_sub i1 i2]
    simp only [← mul_sub]
    refine key _ _ (norm_nonneg _) fun y hy ↦ ?_
    have g1 := (hk.abs_differences_le hσ0 hσ hH hy).1 _ (hm1 y p hp) _ (hm1 y p' hp')
    have g2 := (hk.abs_differences_le hσ0 hσ hH (by rwa [norm_sub_rev])).1 _ (hm2 y p hp) _
      (hm2 y p' hp')
    rw [sub_sub_sub_cancel_left, norm_sub_rev] at g1
    rw [sub_sub_sub_cancel_right, hsym] at g2
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hk.toIsJumpKernel.secondDiff_integral_eq hd hσ0 hσ hl hz hzA hz0 hp hph hph']
    refine key _ _ (by positivity) fun y hy ↦ ?_
    have g1 := (hk.abs_differences_le hσ0 hσ hH hy).2 _ (hm1 y p hp) h
      (by simpa [sub_sub_eq_add_sub, sub_add_eq_add_sub] using hm1 y _ hph')
      (by simpa [sub_sub] using hm1 y _ hph)
    have g2 := (hk.abs_differences_le hσ0 hσ hH (by rwa [norm_sub_rev])).2 _ (hm2 y p hp) h
      (by simpa [sub_add_eq_add_sub] using hm2 y _ hph)
      (by simpa [sub_right_comm] using hm2 y _ hph')
    rw [hsym] at g2
    exact (abs_add_le _ _).trans (by linarith)

end EllipticRegularity

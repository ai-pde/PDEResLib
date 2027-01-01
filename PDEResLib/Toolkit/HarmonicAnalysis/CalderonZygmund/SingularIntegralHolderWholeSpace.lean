import PDEResLib.Toolkit.FunctionalAnalysis.Distributions.TaylorSubtractedExtensionGlobal
import PDEResLib.Toolkit.HarmonicAnalysis.CalderonZygmund.CalderonZygmundHormanderCondition
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.ConvolutionL2Fourier
import PDEResLib.Toolkit.HarmonicAnalysis.Riesz.RieszKernelWeakGradient

/-!
# Hölder estimate for singular integrals on the whole space

Let `K : ℝⁿ → ℂ` be an integrable, differentiable kernel with the Calderón–Zygmund size and
gradient bounds `‖K(x)‖ ≤ A ‖x‖^{−n}`, `‖∇K(x)‖ ≤ A ‖x‖^{−n−1}` (`x ≠ 0`) and **vanishing integral
over every closed ball centred at the origin** (e.g. vanishing spherical means at every radius).
Then for every bounded measurable `f` with `‖f(x) − f(y)‖ ≤ M ‖x − y‖^α`, `0 < α < 1`, the
convolution `K ∗ f (x) = ∫ K(x − z) f(z) dz` satisfies

  `‖K ∗ f (x) − K ∗ f (y)‖ ≤ holderConst n α · A · M · ‖x − y‖^α`

with `holderConst n α` depending only on `n` and `α` (`norm_conv_sub_conv_le`).

## Proof

With `h = x − y`, `d = ‖h‖` and `g(w) = f(x − w) − f(x)`,
`K ∗ f (x) − K ∗ f (y) = ∫ (K(w) − K(w − h)) g(w) dw` (translation invariance; the constant
`f(x)` contributes `f(x)(∫K − ∫K) = 0`). The integral is split at the closed ball
`S = {‖w‖ ≤ 2d}`:
* near term for `x`: `‖K(w) g(w)‖ ≤ A M ‖w‖^{α−n}`, integrated over `B(0, 3d)`;
* near term for `y`: `K(w − h) g(w) = K(w − h)(f(x − w) − f(y)) + (f(y) − f(x)) K(w − h)`; the
  first piece is bounded like the previous one over `B(h, 4d)`, and
  `∫_S K(w − h) dw = ∫_{B̄(−h,2d)} K = −∫_{B̄(0,3d) ∖ B̄(−h,2d)} K` by the cancellation hypothesis,
  bounded by `A d^{−n} · vol(B̄(0,3d)) = A 3^n vol(B₁)`;
* far term: the mean value bound `‖K(w) − K(w − h)‖ ≤ 2^{n+1} A d ‖w‖^{−n−1}` for `‖w‖ > 2d`
  (`CZKernel.norm_sub_le_of_fderiv_bound`) and `∫_{‖w‖>2d} ‖w‖^{α−n−1} = σ (2d)^{α−1}/(1−α)`.

## Main declarations

* `setIntegral_rpow_norm_ball`: `∫_{B(0,R)} ‖y‖^{α−d} = σ R^α/α` (`α > 0`).
* `setIntegral_closedBall_eq_zero_of_sphere`: vanishing spherical means at every radius give
  vanishing integrals over all closed balls centred at `0` (polar coordinates + Fubini).
* `norm_setIntegral_near_le`, `norm_setIntegral_closedBall_shift_le`, `norm_setIntegral_far_le`:
  the three pieces of the estimate.
* `norm_conv_sub_conv_le`: the Hölder estimate; `norm_conv_sub_conv_le_of_sphere`: the same with
  the spherical-means hypothesis.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable section

namespace SingularIntegralHolder

/-! ### Polar-coordinate lemmas -/

section Polar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Translation of a set integral: `∫_{(·−h)⁻¹ s} g(w − h) dw = ∫_s g`. -/
theorem setIntegral_preimage_sub_right (g : V → ℂ) (h : V) {s : Set V} (hs : MeasurableSet s) :
    ∫ w in (fun w ↦ w - h) ⁻¹' s, g (w - h) = ∫ v in s, g v := by
  rw [← integral_indicator hs,
    ← integral_indicator (measurableSet_preimage (measurable_sub_const h) hs)]
  have : ((fun w ↦ w - h) ⁻¹' s).indicator (fun w ↦ g (w - h)) =
      fun w ↦ s.indicator g (w - h) := by
    funext w
    exact Set.indicator_comp_right (fun w ↦ w - h) (g := g) (s := s)
  rw [this]
  exact integral_sub_right_eq_self (s.indicator g) h

/-- Translation of a ball integral: `∫_{B(h,r)} g(w − h) dw = ∫_{B(0,r)} g`. -/
theorem setIntegral_ball_sub_right (g : V → ℂ) (h : V) (r : ℝ) :
    ∫ w in ball h r, g (w - h) = ∫ v in ball 0 r, g v := by
  have hpre : (fun w ↦ w - h) ⁻¹' ball (0 : V) r = ball h r := by
    ext w; simp [mem_ball, dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right volume h).setIntegral_preimage_emb
    (measurableEmbedding_subRight h) g _

/-- Real-valued version of `setIntegral_ball_sub_right`. -/
theorem setIntegral_ball_sub_right_real (g : V → ℝ) (h : V) (r : ℝ) :
    ∫ w in ball h r, g (w - h) = ∫ v in ball 0 r, g v := by
  have hpre : (fun w ↦ w - h) ⁻¹' ball (0 : V) r = ball h r := by
    ext w; simp [mem_ball, dist_eq_norm]
  rw [← hpre]
  exact (measurePreserving_sub_right volume h).setIntegral_preimage_emb
    (measurableEmbedding_subRight h) g _

variable [Nontrivial V]

/-- `∫_{B(0,R)} ‖y‖^{α−d} = σ R^α/α` for `α > 0`, `R ≥ 0`. -/
theorem setIntegral_rpow_norm_ball {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in ball (0 : V) R, ‖y‖ ^ (α - Module.finrank ℝ V) =
      (volume : Measure V).toSphere.real univ * (R ^ α / α) := by
  have hd : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  rw [← integral_indicator measurableSet_ball]
  have h1 : (ball (0 : V) R).indicator (fun y : V ↦ ‖y‖ ^ (α - Module.finrank ℝ V)) =
      fun y : V ↦ (Iio R).indicator (fun r : ℝ ↦ r ^ (α - Module.finrank ℝ V)) ‖y‖ := by
    funext y
    by_cases hy : ‖y‖ < R
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hy), indicator_of_mem (mem_Iio.2 hy)]
    · rw [indicator_of_notMem (fun h ↦ hy (mem_ball_zero_iff.1 h)),
        indicator_of_notMem (fun h ↦ hy (mem_Iio.1 h))]
  rw [h1, integral_fun_norm_addHaar (volume : Measure V)
    (fun r : ℝ ↦ (Iio R).indicator (fun r : ℝ ↦ r ^ (α - Module.finrank ℝ V)) r),
    Measure.toSphere_real_apply_univ, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ V - 1) •
      (Iio R).indicator (fun r : ℝ ↦ r ^ (α - Module.finrank ℝ V)) y =
      ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun r : ℝ ↦ r ^ (α - 1)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy' : 0 < y := hy
    by_cases hmem : y ∈ Iio R
    · simp only [indicator_of_mem hmem, smul_eq_mul]
      rw [← Real.rpow_natCast y (Module.finrank ℝ V - 1), ← Real.rpow_add hy', Nat.cast_sub hd,
        Nat.cast_one]
      congr 1; ring
    · simp [indicator_of_notMem hmem]
  rw [h2, setIntegral_indicator measurableSet_Iio]
  have hI : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl
  rw [hI, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

/-- `‖y‖^{α−d}` is integrable on `B(c, R)` as a function of `‖y − c‖` (`α > 0`). -/
theorem integrableOn_rpow_norm_sub_ball {α : ℝ} (hα : 0 < α) (c : V) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : V ↦ ‖y - c‖ ^ (α - Module.finrank ℝ V)) (ball c R) := by
  have := RieszKernelWeakGradient.integrableOn_norm_sub_rpow_neg_ball
    (V := V) (a := (Module.finrank ℝ V : ℝ) - α) (by linarith) c hR
  refine this.congr_fun (fun y _ ↦ ?_) measurableSet_ball
  simp only [neg_sub]

/-- **Vanishing spherical means ⇒ vanishing ball integrals.** If `∫_{S^{d−1}} K(rθ) dσ(θ) = 0`
for every `r > 0` and `K` is integrable, then `∫_{B̄(0,R)} K = 0` for every `R`. -/
theorem setIntegral_closedBall_eq_zero_of_sphere {K : V → ℂ} (hK : Integrable K)
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : V) 1, K (r • (θ : V)) ∂((volume : Measure V).toSphere) = 0)
    (R : ℝ) : ∫ z in closedBall (0 : V) R, K z = 0 := by
  rw [← integral_indicator measurableSet_closedBall,
    PDEResLib.integral_eq_integral_Ioi_integral_toSphere volume
      (hK.indicator measurableSet_closedBall)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_
  have h : ∀ u : sphere (0 : V) 1, (closedBall (0 : V) R).indicator K (r • (u : V)) =
      if r ≤ R then K (r • (u : V)) else 0 := fun u ↦ by
    simp [indicator, norm_smul, abs_of_pos hr]
  simp_rw [h]
  split_ifs <;> simp [hS r hr]

end Polar

/-! ### The three pieces of the estimate on `ℝⁿ` -/

section Estimate

open Heat HomogeneousKernelAnnulus UnitSphereArea

variable {n : ℕ}

/-- **Near-field bound.** If `‖K(z)‖ ≤ A ‖z‖^{−n}` and `‖φ(w)‖ ≤ M ‖w − c‖^α`, then
`‖∫_s K(w − c) φ(w) dw‖ ≤ A M σ_n R^α/α` for every `s ⊆ B(c, R)`. -/
theorem norm_setIntegral_near_le (hn : 1 ≤ n) {K : E n → ℂ} {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n) {α : ℝ} (hα : 0 < α)
    {M : ℝ} (hM0 : 0 ≤ M) {c : E n} {φ : E n → ℂ} (hφ : ∀ w, ‖φ w‖ ≤ M * ‖w - c‖ ^ α)
    {s : Set (E n)} {R : ℝ} (hR : 0 < R) (hs : s ⊆ ball c R) :
    ‖∫ w in s, K (w - c) * φ w‖ ≤ A * M * (unitSphereArea n * (R ^ α / α)) := by
  have := PDEResLib.TaylorSubtractedExtension.nontrivial_euclideanSpace hn
  have hfr : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hpt : ∀ w, ‖K (w - c) * φ w‖ ≤ A * M * ‖w - c‖ ^ (α - n) := by
    intro w
    by_cases hw : w - c = 0
    · have h0 : ‖φ w‖ ≤ 0 := by
        have := hφ w
        rwa [hw, norm_zero, Real.zero_rpow hα.ne', mul_zero] at this
      rw [norm_mul, norm_le_zero_iff.1 h0, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA0 hM0) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hw' : 0 < ‖w - c‖ := norm_pos_iff.2 hw
      rw [norm_mul, Real.rpow_sub hw', Real.rpow_natCast]
      calc ‖K (w - c)‖ * ‖φ w‖ ≤ (A / ‖w - c‖ ^ n) * (M * ‖w - c‖ ^ α) :=
            mul_le_mul (hK1 _ hw) (hφ w) (norm_nonneg _) (by positivity)
        _ = A * M * (‖w - c‖ ^ α / ‖w - c‖ ^ n) := by ring
  have hball : IntegrableOn (fun w : E n ↦ A * M * ‖w - c‖ ^ (α - n)) (ball c R) := by
    have := (integrableOn_rpow_norm_sub_ball hα c hR).const_mul (A * M)
    rwa [hfr] at this
  have hbint : IntegrableOn (fun w : E n ↦ A * M * ‖w - c‖ ^ (α - n)) s := hball.mono_set hs
  calc ‖∫ w in s, K (w - c) * φ w‖ ≤ ∫ w in s, A * M * ‖w - c‖ ^ (α - n) :=
        norm_integral_le_of_norm_le hbint (Eventually.of_forall hpt)
    _ ≤ ∫ w in ball c R, A * M * ‖w - c‖ ^ (α - n) :=
        setIntegral_mono_set hball
          (Eventually.of_forall fun w ↦
            mul_nonneg (mul_nonneg hA0 hM0) (Real.rpow_nonneg (norm_nonneg _) _))
          (Eventually.of_forall fun w hw ↦ hs hw)
    _ = A * M * ∫ w in ball c R, ‖w - c‖ ^ (α - n) := integral_const_mul _ _
    _ = A * M * ∫ v in ball (0 : E n) R, ‖v‖ ^ (α - n) := by
        rw [setIntegral_ball_sub_right_real (fun v : E n ↦ ‖v‖ ^ (α - n)) c R]
    _ = A * M * (unitSphereArea n * (R ^ α / α)) := by
        have := setIntegral_rpow_norm_ball (V := E n) hα hR.le
        rw [hfr] at this
        rw [this]
        rfl

/-- **Cancellation on shifted balls.** For `‖h‖ ≤ d`,
`‖∫_{‖w‖ ≤ 2d} K(w − h) dw‖ ≤ A 3^n vol(B(0,1))`. -/
theorem norm_setIntegral_closedBall_shift_le {K : E n → ℂ} (hKi : Integrable K) {A : ℝ}
    (hA0 : 0 ≤ A) (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK0 : ∀ R : ℝ, 0 < R → ∫ z in closedBall (0 : E n) R, K z = 0)
    {h : E n} {d : ℝ} (hd : 0 < d) (hh : ‖h‖ ≤ d) :
    ‖∫ w in closedBall (0 : E n) (2 * d), K (w - h)‖ ≤
      A * 3 ^ n * volume.real (ball (0 : E n) 1) := by
  set T : Set (E n) := closedBall (-h) (2 * d) with hTdef
  have hpre : closedBall (0 : E n) (2 * d) = (fun w ↦ w - h) ⁻¹' T := by
    ext w
    simp [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  rw [hpre, (measurePreserving_sub_right volume h).setIntegral_preimage_emb
    (measurableEmbedding_subRight h) K T]
  have hTsub : T ⊆ closedBall (0 : E n) (3 * d) := by
    intro v hv
    rw [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hv
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v + h) - h‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖v + h‖ + ‖h‖ := norm_sub_le _ _
      _ ≤ 2 * d + d := add_le_add hv hh
      _ = 3 * d := by ring
  have hsd := setIntegral_sdiff (f := K) (μ := volume) measurableSet_closedBall
    hKi.integrableOn hTsub
  rw [hK0 (3 * d) (by positivity), zero_sub] at hsd
  rw [← norm_neg, ← hsd]
  have hpt : ∀ v ∈ closedBall (0 : E n) (3 * d) \ T, ‖K v‖ ≤ A / d ^ n := by
    rintro v ⟨-, hvT⟩
    have hv : d < ‖v‖ := by
      rw [hTdef, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le] at hvT
      have := norm_add_le v h
      linarith
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; linarith
    calc ‖K v‖ ≤ A / ‖v‖ ^ n := hK1 v hv0
      _ ≤ A / d ^ n :=
          div_le_div_of_nonneg_left hA0 (pow_pos hd n) (pow_le_pow_left₀ hd.le hv.le n)
  have hfin : volume (closedBall (0 : E n) (3 * d) \ T) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  calc ‖∫ v in closedBall (0 : E n) (3 * d) \ T, K v‖
      ≤ (A / d ^ n) * volume.real (closedBall (0 : E n) (3 * d) \ T) :=
        norm_setIntegral_le_of_norm_le_const hfin hpt
    _ ≤ (A / d ^ n) * volume.real (closedBall (0 : E n) (3 * d)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset measure_closedBall_lt_top.ne)
          (by positivity)
    _ = (A / d ^ n) * ((3 * d) ^ n * volume.real (ball (0 : E n) 1)) := by
        rw [Measure.addHaar_real_closedBall volume 0 (by positivity), finrank_euclideanSpace_fin]
    _ = A * 3 ^ n * volume.real (ball (0 : E n) 1) := by
        rw [mul_pow]
        field_simp

/-- **Far-field bound.** For `‖h‖ ≤ d` and `‖g(w)‖ ≤ M ‖w‖^α`,
`‖∫_{‖w‖>2d} (K(w) − K(w − h)) g(w) dw‖ ≤ 2^{n+1} A M σ_n (2d)^{α−1}/(1−α) · d`. -/
theorem norm_setIntegral_far_le (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K) {A : ℝ}
    (hA0 : 0 ≤ A) (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1)) {α : ℝ}
    (hα1 : α < 1) {M : ℝ} {g : E n → ℂ} (hg : ∀ w, ‖g w‖ ≤ M * ‖w‖ ^ α)
    {h : E n} {d : ℝ} (hd : 0 < d) (hh : ‖h‖ ≤ d) :
    ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖ ≤
      2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d := by
  have hmeas : MeasurableSet {w : E n | 2 * d < ‖w‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hpt : ∀ w ∈ {w : E n | 2 * d < ‖w‖},
      ‖(K w - K (w - h)) * g w‖ ≤ 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) := by
    intro w hw
    have hw : 2 * d < ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := by linarith
    have h1 : ‖K w - K (w - h)‖ ≤ 2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1) := by
      rw [norm_sub_rev]
      calc ‖K (w - h) - K w‖ ≤ 2 ^ (n + 1) * A * ‖h‖ / ‖w‖ ^ (n + 1) :=
            CZKernel.norm_sub_le_of_fderiv_bound hKd hA0 hK2 (by linarith)
        _ ≤ 2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1) := by gcongr
    rw [norm_mul]
    calc ‖K w - K (w - h)‖ * ‖g w‖
        ≤ (2 ^ (n + 1) * A * d / ‖w‖ ^ (n + 1)) * (M * ‖w‖ ^ α) :=
          mul_le_mul h1 (hg w) (norm_nonneg _) (by positivity)
      _ = 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) := by
          rw [show α - n - 1 = α - ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hw0,
            Real.rpow_natCast]
          ring
  have hbint : IntegrableOn (fun w : E n ↦ 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1))
      {w : E n | 2 * d < ‖w‖} :=
    (integrableOn_rpow_norm_gtNorm_E hn hα1 (by positivity)).const_mul _
  calc ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖
      ≤ ∫ w in {w : E n | 2 * d < ‖w‖}, 2 ^ (n + 1) * A * d * M * ‖w‖ ^ (α - n - 1) :=
        norm_integral_le_of_norm_le hbint (ae_restrict_of_forall_mem hmeas hpt)
    _ = 2 ^ (n + 1) * A * d * M * ∫ w in {w : E n | 2 * d < ‖w‖}, ‖w‖ ^ (α - n - 1) :=
        integral_const_mul _ _
    _ = 2 ^ (n + 1) * A * d * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) := by
        rw [setIntegral_rpow_norm_gtNorm_eq_E hn hα1 (by positivity)]
    _ = _ := by ring

/-! ### The Hölder estimate -/

/-- The constant of the whole-space singular-integral Hölder estimate
(`σ_n = |S^{n−1}|`, `ω_n = |B(0,1)|`):
`σ_n (3^α + 4^α)/α + 3^n ω_n + 2^{n+1} 2^{α−1} σ_n/(1−α)`. -/
def holderConst (n : ℕ) (α : ℝ) : ℝ :=
  unitSphereArea n * (3 ^ α / α + 4 ^ α / α) + 3 ^ n * volume.real (ball (0 : E n) 1) +
    2 ^ (n + 1) * 2 ^ (α - 1) * unitSphereArea n / (1 - α)

/-- If `0 ≤ α` and `α < 1`, then `holderConst n α` is nonnegative. -/
theorem holderConst_nonneg {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) : 0 ≤ holderConst n α := by
  unfold holderConst
  have h1 := unitSphereArea_nonneg n
  positivity

/-- The difference of a convolution at two points, split at a set `S` which contains the
singularity: the kernels are subtracted only outside `S`. -/
private theorem conv_sub_conv_eq {K : E n → ℂ} (hKi : Integrable K) {f : E n → ℂ}
    (hf : AEStronglyMeasurable f volume) {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {S : Set (E n)}
    (hSm : MeasurableSet S) (x y : E n) :
    ConvolutionL2.conv K f x - ConvolutionL2.conv K f y =
      (∫ w in S, K w * (f (x - w) - f x)) - ((∫ w in S, K (w - (x - y)) * (f (x - w) - f y)) +
        (∫ w in S, K (w - (x - y))) * (f y - f x)) +
          ∫ w in Sᶜ, (K w - K (w - (x - y))) * (f (x - w) - f x) := by
  set h : E n := x - y
  -- the measurable translate of `f`
  have hfx : AEStronglyMeasurable (fun w : E n ↦ f (x - w)) volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  set g : E n → ℂ := fun w ↦ f (x - w) - f x with hgdef
  have hgm : AEStronglyMeasurable g volume := hfx.sub aestronglyMeasurable_const
  have hgB : ∀ w, ‖g w‖ ≤ B + B := fun w ↦ (norm_sub_le _ _).trans (add_le_add (hfB _) (hfB _))
  have hKh : Integrable (fun w : E n ↦ K (w - h)) := hKi.comp_sub_right h
  have hF : Integrable (fun w ↦ (K w - K (w - h)) * g w) :=
    (hKi.sub hKh).mul_bdd hgm (Eventually.of_forall hgB)
  -- Step 0: the difference of the convolutions as a single integral
  have hconv (z : E n) : ConvolutionL2.conv K f z = ∫ w, K (w - (x - z)) * f (x - w) := by
    rw [ConvolutionL2.conv, ← integral_sub_left_eq_self (fun u ↦ K (z - u) * f u) volume x]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; congr 2; abel)
  have hrep : ConvolutionL2.conv K f x - ConvolutionL2.conv K f y =
      ∫ w, (K w - K (w - h)) * g w := by
    have e (w : E n) : K (w - (x - x)) * f (x - w) - K (w - h) * f (x - w) =
        (K w - K (w - h)) * g w + (K w - K (w - h)) * f x := by
      rw [sub_self, sub_zero]
      simp only [hgdef]
      ring
    have hc : Integrable (fun w ↦ (K w - K (w - h)) * f x) := (hKi.sub hKh).mul_const _
    rw [hconv, hconv y, ← integral_sub ((hKi.comp_sub_right _).mul_bdd hfx (.of_forall fun w ↦
      hfB _)) (hKh.mul_bdd hfx (.of_forall fun w ↦ hfB _)), integral_congr_ae (.of_forall e),
      integral_add hF hc, integral_mul_const, integral_sub hKi hKh,
      integral_sub_right_eq_self K h, sub_self, zero_mul, add_zero]
  rw [hrep]
  rw [← integral_add_compl hSm hF]
  have hnear : ∫ w in S, (K w - K (w - h)) * g w =
      (∫ w in S, K w * g w) - ((∫ w in S, K (w - h) * (f (x - w) - f y)) +
        (∫ w in S, K (w - h)) * (f y - f x)) := by
    have hI1 : IntegrableOn (fun w ↦ K w * g w) S :=
      (hKi.mul_bdd hgm (.of_forall hgB)).integrableOn
    have hI2 : IntegrableOn (fun w ↦ K (w - h) * (f (x - w) - f y)) S :=
      (hKh.mul_bdd (hfx.sub aestronglyMeasurable_const) (.of_forall fun w ↦
        (norm_sub_le _ _).trans (add_le_add (hfB _) (hfB _)))).integrableOn
    have hI3 : IntegrableOn (fun w ↦ K (w - h) * (f y - f x)) S := (hKh.mul_const _).integrableOn
    have hI4 : IntegrableOn
        (fun w ↦ K (w - h) * (f (x - w) - f y) + K (w - h) * (f y - f x)) S := hI2.add hI3
    rw [← integral_mul_const, ← integral_add hI2 hI3, ← integral_sub hI1 hI4]
    exact integral_congr_ae (.of_forall fun w ↦ by simp only [hgdef]; ring)
  rw [hnear]

/-- **Hölder estimate for singular integrals on `ℝⁿ`** (`n ≥ 1`). Let `K` be integrable and
differentiable with `‖K(x)‖ ≤ A‖x‖^{−n}`, `‖∇K(x)‖ ≤ A‖x‖^{−n−1}` (`x ≠ 0`) and
`∫_{B̄(0,R)} K = 0` for all `R > 0`. If `f` is bounded, measurable and
`‖f(x) − f(y)‖ ≤ M‖x − y‖^α` (`0 < α < 1`), then
`‖K ∗ f (x) − K ∗ f (y)‖ ≤ holderConst n α · A · M · ‖x − y‖^α`. -/
theorem norm_conv_sub_conv_le (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hK0 : ∀ R : ℝ, 0 < R → ∫ z in closedBall (0 : E n) R, K z = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α := by
  have := PDEResLib.TaylorSubtractedExtension.nontrivial_euclideanSpace hn
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow hα.ne']
  set h : E n := x - y with hhdef
  have hd : 0 < ‖h‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set d : ℝ := ‖h‖ with hddef
  have hM0 : 0 ≤ M := by
    have h1 := hM x y
    have h2 : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hd α
    by_contra hneg
    have hneg' : M < 0 := lt_of_not_ge hneg
    have := mul_neg_of_neg_of_pos hneg' h2
    linarith [norm_nonneg (f x - f y)]
  set g : E n → ℂ := fun w ↦ f (x - w) - f x with hgdef
  have hg : ∀ w, ‖g w‖ ≤ M * ‖w‖ ^ α := fun w ↦ by
    have := hM (x - w) x
    rwa [sub_sub_cancel_left, norm_neg] at this
  set S : Set (E n) := closedBall (0 : E n) (2 * d) with hSdef
  have hSc : Sᶜ = {w : E n | 2 * d < ‖w‖} := by
    ext w
    simp [hSdef, not_le]
  rw [conv_sub_conv_eq hKi hf hfB measurableSet_closedBall x y, hSc]
  have b1 : ‖∫ w in S, K w * g w‖ ≤ A * M * (unitSphereArea n * ((3 * d) ^ α / α)) := by
    have hs : S ⊆ ball (0 : E n) (3 * d) := closedBall_subset_ball (by linarith)
    have := norm_setIntegral_near_le hn hA0 hK1 hα hM0 (c := 0) (φ := g)
      (fun w ↦ by simpa using hg w) (by positivity) hs
    simpa using this
  have b2a : ‖∫ w in S, K (w - h) * (f (x - w) - f y)‖ ≤
      A * M * (unitSphereArea n * ((4 * d) ^ α / α)) := by
    have hs : S ⊆ ball h (4 * d) := by
      intro w hw
      rw [hSdef, mem_closedBall_zero_iff] at hw
      rw [mem_ball, dist_eq_norm]
      calc ‖w - h‖ ≤ ‖w‖ + ‖h‖ := norm_sub_le _ _
        _ ≤ 2 * d + d := add_le_add hw le_rfl
        _ < 4 * d := by linarith
    have hφ : ∀ w, ‖f (x - w) - f y‖ ≤ M * ‖w - h‖ ^ α := fun w ↦ by
      have := hM (x - w) y
      rwa [show x - w - y = -(w - h) by rw [hhdef]; abel, norm_neg] at this
    exact norm_setIntegral_near_le hn hA0 hK1 hα hM0 hφ (by positivity) hs
  have b2b : ‖(∫ w in S, K (w - h)) * (f y - f x)‖ ≤
      A * 3 ^ n * volume.real (ball (0 : E n) 1) * (M * d ^ α) := by
    rw [norm_mul]
    refine mul_le_mul (norm_setIntegral_closedBall_shift_le hKi hA0 hK1 hK0 hd le_rfl) ?_
      (norm_nonneg _) (by positivity)
    have := hM y x
    rwa [norm_sub_rev y x] at this
  have b3 : ‖∫ w in {w : E n | 2 * d < ‖w‖}, (K w - K (w - h)) * g w‖ ≤
      2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d :=
    norm_setIntegral_far_le hn hKd hA0 hK2 hα1 hg hd le_rfl
  have h3 : (3 * d) ^ α = 3 ^ α * d ^ α := Real.mul_rpow (by norm_num) hd.le
  have h4 : (4 * d) ^ α = 4 ^ α * d ^ α := Real.mul_rpow (by norm_num) hd.le
  have h2 : (2 * d) ^ (α - 1) * d = 2 ^ (α - 1) * d ^ α := by
    rw [Real.mul_rpow (by norm_num) hd.le, Real.rpow_sub_one hd.ne']
    field_simp
  calc _ ≤ A * M * (unitSphereArea n * ((3 * d) ^ α / α)) +
          (A * M * (unitSphereArea n * ((4 * d) ^ α / α)) +
            A * 3 ^ n * volume.real (ball (0 : E n) 1) * (M * d ^ α)) +
          2 ^ (n + 1) * A * M * (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d :=
        norm_add_le_of_le (norm_sub_le_of_le b1 (norm_add_le_of_le b2a b2b)) b3
    _ = holderConst n α * A * M * d ^ α := by
        rw [h3, h4, show 2 ^ (n + 1) * A * M *
          (unitSphereArea n * ((2 * d) ^ (α - 1) / (1 - α))) * d
          = 2 ^ (n + 1) * A * M * unitSphereArea n / (1 - α) * ((2 * d) ^ (α - 1) * d) by ring, h2]
        unfold holderConst
        ring

/-- The Hölder estimate with the cancellation hypothesis in the form of **vanishing spherical
means** at every radius. -/
theorem norm_conv_sub_conv_le_of_sphere (hn : 1 ≤ n) {K : E n → ℂ} (hKd : Differentiable ℝ K)
    (hKi : Integrable K) {A : ℝ} (hA0 : 0 ≤ A)
    (hK1 : ∀ x : E n, x ≠ 0 → ‖K x‖ ≤ A / ‖x‖ ^ n)
    (hK2 : ∀ x : E n, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ A / ‖x‖ ^ (n + 1))
    (hS : ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : E n) 1, K (r • (θ : E n)) ∂((volume : Measure (E n)).toSphere) = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (hfB : ∀ z, ‖f z‖ ≤ B) {M : ℝ} (hM : ∀ x y, ‖f x - f y‖ ≤ M * ‖x - y‖ ^ α)
    (x y : E n) :
    ‖ConvolutionL2.conv K f x - ConvolutionL2.conv K f y‖ ≤
      holderConst n α * A * M * ‖x - y‖ ^ α := by
  have := PDEResLib.TaylorSubtractedExtension.nontrivial_euclideanSpace hn
  exact norm_conv_sub_conv_le hn hKd hKi hA0 hK1 hK2
    (fun R _ ↦ setIntegral_closedBall_eq_zero_of_sphere hKi hS R) hα hα1 hf hfB hM x y

end Estimate

end SingularIntegralHolder

end

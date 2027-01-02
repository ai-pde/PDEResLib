import PDEResLib.EllipticRegularity.Foundations.Geometry.Affine
import PDEResLib.EllipticRegularity.Kinetic.Nonlocal.Geometry.TrajectoryKernel

/-!
# The representation along the trajectories

The excess of a smooth function over its average at scale `ϱ` is the integral of its transport
derivative over the curves, up to an error that comes from the change of the velocities. An
integration by parts in the parameters and the subtraction of the value at another velocity bound
the error by difference quotients of order `s` in the velocity.

## Main definitions

* `velocityDensity s F`: the `L²` norm of the difference quotients in the increment.

## Main results

* `exists_enorm_sub_trajectoryAverage_le`: the representation.
-/

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticRegularity.Kinetic.Nonlocal

variable {d : ℕ} {s : ℝ}

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### The error term at one scale -/

/-- Integration by parts in the parameters for a derivative in the velocity. The value of `F` at the
same position with another velocity `w` can be subtracted. -/
private theorem integral_mul_fderiv_jump_eq {φ : (𝔼 d) × (𝔼 d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {F : Phase d → ℝ} (hF : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r)
    (e w : 𝔼 d) :
    ∫ m, φ m * fderiv ℝ F (trajectory s r m) (jump e) =
      -∫ m, fderiv ℝ φ m (trajectoryShift s r e) * (F (trajectory s r m) -
        F ((trajectory s r m).1, (trajectory s r m).2.1, w)) := by
  have hw := contDiff_trajectory (d := d) (s := s) r
  have hφ' := hφ.continuous_fderiv (by simp)
  have hF' := hF.continuous_fderiv (by simp)
  have hH : Continuous fun m : (𝔼 d) × (𝔼 d) ↦ F (trajectory s r m) -
    F ((trajectory s r m).1, (trajectory s r m).2.1, w) := by fun_prop
  have hi {f g : (𝔼 d) × (𝔼 d) → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hfc : HasCompactSupport f) : Integrable fun m ↦ f m * g m :=
    (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f' := fun m ↦ fderiv ℝ φ m (trajectoryShift s r e))
    (g := fun m ↦ F (trajectory s r m) - F ((trajectory s r m).1, (trajectory s r m).2.1, w))
    (g' := fun m ↦ fderiv ℝ F (trajectory s r m) (jump e)) (v := trajectoryShift s r e)
    (hi (hφ'.clm_apply continuous_const) hH (hc.fderiv_apply ℝ _))
    (hi hφ.continuous ((hF'.comp hw.continuous).clm_apply continuous_const) hc)
    (hi hφ.continuous hH hc)
    (fun m _ ↦ (hφ.differentiable (by simp) m).hasFDerivAt.hasLineDerivAt _) fun m _ ↦ ?_
  have h (t : ℝ) : trajectory s r (m + t • trajectoryShift s r e) =
      trajectory s r m + t • jump e := by
    have := trajectory_add_trajectoryShift (s := s) hr m (t • e)
    simpa [trajectoryShift, jump, smul_comm t] using this
  have h1 := ((hF.differentiable (by simp) (trajectory s r m)).hasFDerivAt.hasLineDerivAt
    (jump e)).sub_const (F ((trajectory s r m).1, (trajectory s r m).2.1, w))
  refine HasDerivAt.congr_of_eventuallyEq h1 (.of_forall fun t ↦ ?_)
  simp [h, jump]

/-- The `L²` norm of the difference quotients of `F` at `z` in the increment. -/
def velocityDensity (s : ℝ) (F : Phase d → ℝ) (z : Phase d) : ℝ≥0∞ :=
  eLpNorm (fun h ↦ velocityQuotient s F (z, h)) 2 volume

/-- The difference quotients of a continuous function are measurable. -/
theorem measurable_velocityQuotient {F : Phase d → ℝ} (hF : Continuous F) :
    Measurable (velocityQuotient s F) := by
  unfold velocityQuotient; fun_prop

/-- A difference in the velocity is a multiple of the difference quotient. -/
private theorem enorm_sub_le_velocityQuotient (hs : 0 < s) (F : Phase d → ℝ) (y : Phase d) {ρ : ℝ}
    {h : 𝔼 d} (hh : ‖h‖ ≤ ρ) :
    ‖F y - F (y + jump h)‖ₑ ≤
      ENNReal.ofReal (ρ ^ (d / 2 + s)) * ‖velocityQuotient s F (y, h)‖ₑ := by
  have hρ := (norm_nonneg h).trans hh
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne h 0 with rfl | h0
  · simp [show jump (0 : 𝔼 d) = 0 from rfl, velocityQuotient]
  have hp := norm_pos_iff.2 h0
  change _ ≤ _ * ‖‖h‖ ^ (-(d / 2 + s)) * (F (y + jump h) - F y)‖
  rw [norm_mul, norm_sub_rev (F y), Real.norm_of_nonneg (by positivity : 0 ≤ ‖h‖ ^ (-(d / 2 + s))),
    ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  gcongr

/-- The constant of the means over balls of velocities. -/
private theorem exists_rpow_mul_volume_ball_le (d : ℕ) (s : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    ENNReal.ofReal ((5 * r) ^ (d / 2 + s)) * volume (ball (0 : 𝔼 d) r) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C * r ^ s) * volume (ball (0 : 𝔼 d) r) := by
  set V := volume.real (ball (0 : 𝔼 d) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨5 ^ (d / 2 + s) * V ^ (-(1 / 2) : ℝ), by positivity, fun r hr ↦ ?_⟩
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal
    (measure_ball_lt_top (μ := volume)).ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (_ * (r ^ d * V) ^ _) = ENNReal.ofReal (_ * (r ^ d * V))
  have h : V ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) = V := by rw [← Real.rpow_add hV]; norm_num
  have h' : r ^ (d / 2 : ℝ) * r ^ (d / 2 : ℝ) = r ^ d := by
    rw [← Real.rpow_add hr, add_halves, Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hV.le, Real.mul_rpow (by norm_num) hr.le, Real.rpow_add hr,
    Real.rpow_neg hV.le, ← Real.rpow_natCast_mul hr.le, mul_one_div]
  have hx : 0 < V ^ (1 / 2 : ℝ) := by positivity
  generalize V ^ (1 / 2 : ℝ) = x at h hx
  rw [← h, ← h']
  congr 1
  field_simp

/-- The mean over the velocities in `B_r` of the difference to the velocity of a point is bounded by
the density of the energy. -/
private theorem exists_lintegral_ball_enorm_sub_le (d : ℕ) (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Phase d → ℝ) (y : Phase d) (r : ℝ), Continuous F → 0 < r → ‖y.2.2‖ ≤ 4 * r →
      ∫⁻ w in ball (0 : 𝔼 d) r, ‖F y - F (y.1, y.2.1, w)‖ₑ ≤
        ENNReal.ofReal (C * r ^ s) * velocityDensity s F y * volume (ball (0 : 𝔼 d) r) := by
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_volume_ball_le d s
  refine ⟨C, hC, fun F y r hF hr hy ↦ ?_⟩
  have hQ : Measurable fun h : 𝔼 d ↦ velocityQuotient s F (y, h) :=
    (measurable_velocityQuotient hF).comp measurable_prodMk_left
  have hτ := measurePreserving_sub_right (volume : Measure (𝔼 d)) y.2.2
  calc _ ≤ ∫⁻ w in ball (0 : 𝔼 d) r, ENNReal.ofReal ((5 * r) ^ (d / 2 + s)) *
        ‖velocityQuotient s F (y, w - y.2.2)‖ₑ :=
        setLIntegral_mono' measurableSet_ball fun w hw ↦ by
          have h := enorm_sub_le_velocityQuotient hs F y (norm_sub_le_of_le
            (mem_ball_zero_iff.1 hw).le hy)
          rwa [show r + 4 * r = 5 * r by ring, show y + jump (w - y.2.2) = (y.1, y.2.1, w) by
            simp [jump, Prod.ext_iff]] at h
    _ ≤ ENNReal.ofReal ((5 * r) ^ (d / 2 + s)) * (velocityDensity s F y *
        volume (ball (0 : 𝔼 d) r) ^ (1 / 2 : ℝ)) := by
        have hQ' := (hQ.comp hτ.measurable).aestronglyMeasurable (μ := volume)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, velocityDensity,
          ← eLpNorm_comp_measurePreserving hQ.aestronglyMeasurable hτ]
        refine mul_le_mul_right ((eLpNorm_one_eq_lintegral_eNorm hQ'.restrict).symm.trans_le
          ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hQ'.restrict).trans ?_)) _
        rw [Measure.restrict_apply_univ,
          show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [mul_left_comm, h r hr]; ring

/-- The error term at scale `r` for a fixed weight and direction is bounded by the differences to
any fixed velocity. -/
private theorem exists_enorm_integral_mul_fderiv_jump_le_lintegral (hs : 0 < s) (hs1 : s < 1)
    {φ : (𝔼 d) × (𝔼 d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : tsupport φ ⊆ closedBall 0 2)
    (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Phase d → ℝ) (r : ℝ) (e w : 𝔼 d), ContDiff ℝ ∞ F → 0 < r → ‖e‖ ≤ N →
      ‖∫ m, φ m * fderiv ℝ F (trajectory s r m) (jump e)‖ₑ ≤ ENNReal.ofReal (C / r) *
        ∫⁻ m in closedBall 0 2, ‖F (trajectory s r m) -
          F ((trajectory s r m).1, (trajectory s r m).2.1, w)‖ₑ := by
  have hφc : HasCompactSupport φ := (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_tsupport φ) hc
  obtain ⟨C, h⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hC := (norm_nonneg _).trans (h 0)
  refine ⟨(C + 1) * (4 * |N|) + 1, by positivity, fun F r e w hF hr he ↦ ?_⟩
  rw [integral_mul_fderiv_jump_eq hφ hφc hF hr e w, eNorm_neg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun m hm ↦ by
      simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hm (hc h)]]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' measurableSet_closedBall
    fun m _ ↦ (eNorm_mul _ _).trans_le (mul_le_mul_left ?_ _))
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (((fderiv ℝ φ m).le_of_opNorm_le (h m) _).trans ?_)
  have := (norm_trajectoryShift_le hs hs1 hr e).trans
    (by gcongr; exact he.trans (le_abs_self N) : _ ≤ 4 * (|N| / r))
  rw [show 4 * (|N| / r) = 4 * |N| / r by ring] at this
  calc _ ≤ (C + 1) * (4 * |N| / r) := by gcongr; linarith
    _ ≤ _ := by rw [← mul_div_assoc]; gcongr; linarith

/-- **The error term at scale `r`** for a fixed weight and direction is bounded by `r^{s-1}` times
the means of the energy density. -/
private theorem exists_enorm_integral_mul_fderiv_jump_le (hs : 0 < s) (hs1 : s < 1)
    {φ : (𝔼 d) × (𝔼 d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : tsupport φ ⊆ closedBall 0 2)
    (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Phase d → ℝ) (r : ℝ) (e : 𝔼 d), ContDiff ℝ ∞ F → 0 < r → ‖e‖ ≤ N →
      ‖∫ m, φ m * fderiv ℝ F (trajectory s r m) (jump e)‖ₑ ≤ ENNReal.ofReal (C * r ^ (s - 1)) *
        ∫⁻ m in closedBall 0 2, velocityDensity s F (trajectory s r m) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_enorm_integral_mul_fderiv_jump_le_lintegral hs hs1 hφ hc N
  obtain ⟨C₂, hC₂, h2⟩ := exists_lintegral_ball_enorm_sub_le d hs
  refine ⟨C₁ * C₂, by positivity, fun F r e hF hr he ↦ ?_⟩
  have hw := (contDiff_trajectory (d := d) (s := s) r).continuous
  have hFc := hF.continuous
  let H (w : 𝔼 d) (m : (𝔼 d) × (𝔼 d)) : ℝ :=
    F (trajectory s r m) - F ((trajectory s r m).1, (trajectory s r m).2.1, w)
  have hH : Measurable (uncurry H) := by unfold H uncurry; fun_prop
  have hb : volume (ball (0 : 𝔼 d) r) ≠ 0 := (measure_ball_pos _ _ hr).ne'
  refine (ENNReal.mul_le_mul_iff_left hb measure_ball_lt_top.ne).1 ?_
  calc _ = ∫⁻ w in ball (0 : 𝔼 d) r, ‖∫ m, φ m * fderiv ℝ F (trajectory s r m) (jump e)‖ₑ :=
        (setLIntegral_const _ _).symm
    _ ≤ _ := lintegral_mono fun w ↦ h1 F r e w hF hr he
    _ = ENNReal.ofReal (C₁ / r) * ∫⁻ m in closedBall 0 2,
          ∫⁻ w in ball (0 : 𝔼 d) r, ‖H w m‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hH.eNorm.aemeasurable]
    _ ≤ ENNReal.ofReal (C₁ / r) * ∫⁻ m in closedBall 0 2, ENNReal.ofReal
          (C₂ * r ^ s) * velocityDensity s F (trajectory s r m) * volume (ball (0 : 𝔼 d) r) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_closedBall fun m hm ↦
          h2 F _ r hFc hr ((norm_trajectory_velocity_le hr.le m).trans ?_)) _
        nlinarith [mem_closedBall_zero_iff.1 hm]
    _ = _ := by
        rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne, lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          Real.rpow_sub_one hr.ne']
        congr 3; field_simp

/-- **The error term at scale `r`** is bounded by `r^{s-1}` times the means of the energy
density. -/
theorem exists_enorm_integral_trajectoryRate_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Phase d → ℝ) (r : ℝ), ContDiff ℝ ∞ F → 0 < r →
      ‖∫ m, trajectoryWeight d m * fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m))‖ₑ ≤
        ENNReal.ofReal (C * r ^ (s - 1)) *
          ∫⁻ m in closedBall 0 2, velocityDensity s F (trajectory s r m) := by
  let b := Module.finBasis ℝ ((𝔼 d) × 𝔼 d)
  let ℓ (k) : ((𝔼 d) × 𝔼 d) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord k)
  have hφ (k) : ContDiff ℝ ∞ fun m ↦ trajectoryWeight d m * ℓ k m := by fun_prop
  have hφs (k) : tsupport (fun m ↦ trajectoryWeight d m * ℓ k m) ⊆ closedBall 0 2 :=
    tsupport_trajectoryWeight (d := d) ▸ tsupport_mul_subset_left
  choose C hC h using fun k ↦
    exists_enorm_integral_mul_fderiv_jump_le hs hs1 (hφ k) (hφs k) (4 * ‖b k‖)
  have hC0 : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ ↦ (hC k).le
  refine ⟨∑ k, C k + 1, by positivity, fun F r hF hr ↦ ?_⟩
  have hF' := hF.continuous_fderiv (by simp)
  have hw := (contDiff_trajectory (d := d) (s := s) r).continuous
  have e : ∫ m, trajectoryWeight d m * fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m)) =
      ∑ k, ∫ m, trajectoryWeight d m * ℓ k m *
        fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r (b k))) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun m ↦ ?_)) (integral_finsetSum _ fun k _ ↦
      ((hφ k).continuous.mul ((hF'.comp hw).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport (hasCompactSupport_trajectoryWeight.mul_right.mul_right))
    let L : ((𝔼 d) × 𝔼 d) →L[ℝ] ℝ := (fderiv ℝ F (trajectory s r m)).comp
      ((ContinuousLinearMap.inr ℝ ℝ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
        ((Real.cos (Real.log r) - Real.sin (Real.log r)) • .fst ℝ _ _ +
          (Real.sin (Real.log r) + Real.cos (Real.log r)) • .snd ℝ _ _)))
    change _ * L m = ∑ k, _ * b.repr m k * L (b k)
    conv_lhs => rw [← b.sum_repr m, map_sum, Finset.mul_sum]
    simp [mul_assoc]
  rw [e]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    h k F r _ hF hr (norm_trajectoryRate_le r (b k))).trans ?_)
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by have := hC k; positivity,
    ← Finset.sum_mul]
  gcongr
  linarith

section Sections

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace ε]
  [ContinuousENorm ε] {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α × β → ε}

omit [SFinite ν] in
/-- The `L²` norm of a section as an integral. -/
private theorem eLpNorm_prodMk_eq (hF : StronglyMeasurable F) (x : α) :
    eLpNorm (fun y ↦ F (x, y)) 2 ν = (∫⁻ y, ‖F (x, y)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
  eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hF.comp_measurable (measurable_prodMk_left (x := x))).aestronglyMeasurable

/-- The `L²` norms of the sections of a function on a product are measurable. -/
theorem measurable_eLpNorm_prodMk (hF : StronglyMeasurable F) :
    Measurable fun x ↦ eLpNorm (fun y ↦ F (x, y)) 2 ν := by
  simp_rw [eLpNorm_prodMk_eq hF]
  exact (hF.eNorm.pow_const _).lintegral_prod_right'.pow_const _

/-- The `L²` norm on a product is an iterated norm. -/
theorem eLpNorm_eLpNorm_prodMk (hF : StronglyMeasurable F) :
    eLpNorm (fun x ↦ eLpNorm (fun y ↦ F (x, y)) 2 ν) 2 μ = eLpNorm F 2 (μ.prod ν) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_eLpNorm_prodMk hF).aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top hF.aestronglyMeasurable,
    lintegral_prod _ (hF.eNorm.pow_const _).aemeasurable]
  simp only [eLpNorm_prodMk_eq hF, eNorm_eq_self, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

end Sections

/-- The density of the energy is measurable. -/
theorem measurable_velocityDensity {F : Phase d → ℝ} (hF : Continuous F) :
    Measurable (velocityDensity s F) :=
  measurable_eLpNorm_prodMk (measurable_velocityQuotient hF).stronglyMeasurable

/-- The energy density has the norm of the difference quotients. -/
theorem eLpNorm_velocityDensity {F : Phase d → ℝ} (hF : Continuous F) :
    eLpNorm (velocityDensity s F) 2 volume = eLpNorm (velocityQuotient s F) 2 volume :=
  eLpNorm_eLpNorm_prodMk (measurable_velocityQuotient hF).stronglyMeasurable

/-! ### The representation -/

/-- The measure `dr dm` on the scales up to `ϱ` and all parameters. -/
abbrev scaleMeasure (d : ℕ) (ϱ : ℝ) : Measure (ℝ × (𝔼 d) × 𝔼 d) :=
  (volume.restrict (Ioc 0 ϱ)).prod volume

/-- The density `2s r²ˢ⁻¹ ψ(m)` of the time and the parameters of the curves. -/
def scaleWeight (s : ℝ) (x : ℝ × (𝔼 d) × 𝔼 d) : ℝ :=
  2 * s * x.1 ^ (2 * s - 1) * trajectoryWeight d x.2

/-- The density is measurable. -/
@[fun_prop]
theorem measurable_scaleWeight : Measurable (scaleWeight s : ℝ × (𝔼 d) × (𝔼 d) → ℝ) := by
  have := (contDiff_trajectoryWeight (d := d)).continuous.measurable
  unfold scaleWeight; fun_prop

/-- The weight of the parameters vanishes off the closed ball of radius `2`. -/
theorem trajectoryWeight_eq_zero {m : (𝔼 d) × 𝔼 d} (hm : m ∉ closedBall 0 2) :
    trajectoryWeight d m = 0 :=
  image_eq_zero_of_notMem_tsupport (by rwa [tsupport_trajectoryWeight])

/-- The density is integrable. -/
theorem integrable_scaleWeight (hs : 0 < s) (ϱ : ℝ) :
    Integrable (scaleWeight s) (scaleMeasure d ϱ) :=
  (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1).const_mul (2 * s)).mul_prod
    integrable_trajectoryWeight

/-- Almost all scales are positive and at most `ϱ`. -/
theorem ae_scaleMeasure (d : ℕ) (ϱ : ℝ) : ∀ᵐ x ∂scaleMeasure d ϱ, x.1 ∈ Ioc 0 ϱ :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- The curves up to scale `ϱ` stay in a bounded set. -/
theorem exists_norm_trajectory_le (d : ℕ) (hs : 0 < s) (ϱ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ trajectorySet d ϱ, ‖trajectory s x.1 x.2‖ ≤ M := by
  refine ⟨(|ϱ| ^ (2 * s) + 2 * |ϱ| ^ (2 * s + 1) + 2 * |ϱ|) * (1 + 2), by positivity,
    fun x hx ↦ (norm_trajectory_le hs hx.1.1.le x.2).trans ?_⟩
  have h1 := hx.1.1.le
  have h2 := hx.1.2.trans (le_abs_self ϱ)
  have h3 := mem_closedBall_zero_iff.1 hx.2
  gcongr

/-- Continuous functions of the curves and the derivatives of their velocities are integrable, with
the weight of the parameters and an integrable weight of the scales. -/
private theorem integrable_mul_comp_trajectory (hs : 0 < s) {w : ℝ → ℝ} {ϱ : ℝ}
    (hw : IntegrableOn w (Ioc 0 ϱ)) {G : Phase d × (𝔼 d) → ℝ} (hG : Continuous G) :
    Integrable (fun x ↦ w x.1 * trajectoryWeight d x.2 *
      G (trajectory s x.1 x.2, trajectoryRate x.1 x.2)) (scaleMeasure d ϱ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_trajectory_le d hs ϱ
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Phase d) M).prod
    (isCompact_closedBall (0 : 𝔼 d) 8)).exists_bound_of_continuousOn hG.continuousOn
  have hi := hw.integrable.mul_prod (integrable_trajectoryWeight (d := d))
  have hr : Measurable fun x : ℝ × (𝔼 d) × 𝔼 d ↦ trajectoryRate x.1 x.2 := by
    unfold trajectoryRate; fun_prop
  refine (hi.norm.mul_const C).mono' (hi.1.mul (hG.measurable.comp
    (measurable_trajectory.prodMk hr)).aestronglyMeasurable) ?_
  filter_upwards [ae_scaleMeasure d ϱ] with x hx
  by_cases h1 : x.2 ∈ closedBall 0 2
  swap
  · simp [trajectoryWeight_eq_zero h1]
  have h2 := norm_trajectoryRate_le x.1 x.2
  rw [norm_mul]
  gcongr
  exact hC _ ⟨by simpa using hM x ⟨hx, h1⟩,
    mem_closedBall_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 h1])⟩

/-- The curves start at the origin. -/
theorem trajectory_zero (hs : 0 < s) (ϱ : ℝ) (m : (𝔼 d) × 𝔼 d) :
    trajectory s 0 m = 0 ∧ ContinuousWithinAt (fun r ↦ trajectory s r m) (Icc 0 ϱ) 0 := by
  have h0 : trajectory s 0 m = 0 := by
    simp [trajectory, hs.ne', (by positivity : 2 * s + 1 ≠ 0)]
  refine ⟨h0, ?_⟩
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun r : ℝ ↦ r ^ a) (𝓝[Icc 0 ϱ] 0) (𝓝 0) := by
    simpa [ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (.inr ha.le)).continuousWithinAt.tendsto
  rw [ContinuousWithinAt, h0]
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun r hr ↦
    norm_trajectory_le hs hr.1 m) ?_
  simpa using ((((ht _ (by positivity)).add ((ht (2 * s + 1) (by positivity)).const_mul 2)).add
    ((ht 1 one_pos).const_mul 2)).mul_const (1 + ‖m‖))

/-- The change of a smooth function along a curve is the integral of its derivative. -/
private theorem integral_deriv_trajectory (hs : 0 < s) {F : Phase d → ℝ} (hF : ContDiff ℝ ∞ F)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (m : (𝔼 d) × 𝔼 d) (hi : IntegrableOn (fun r ↦ scaleWeight s (r, m) *
      transport F (trajectory s r m) - trajectoryWeight d m *
        fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m))) (Ioc 0 ϱ)) :
    ∫ r in Ioc 0 ϱ, (scaleWeight s (r, m) * transport F (trajectory s r m) -
      trajectoryWeight d m * fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m))) =
        trajectoryWeight d m * (F 0 - F (trajectory s ϱ m)) := by
  have hFd := hF.differentiable (by simp)
  obtain ⟨h0, hc0⟩ := trajectory_zero hs ϱ m
  have hc : ContinuousOn (fun r ↦ -(trajectoryWeight d m * F (trajectory s r m))) (Icc 0 ϱ) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact ((hF.continuous.continuousAt.comp_continuousWithinAt hc0).const_mul _).neg
    · exact ((hasDerivAt_comp_trajectory hFd hr0 m).continuousAt.const_mul _).neg.continuousWithinAt
  rw [← intervalIntegral.integral_of_le hϱ.le, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hϱ.le hc (fun r hr ↦ ((hasDerivAt_comp_trajectory hFd hr.1 m).const_mul _).fun_neg.congr_deriv
      (by simp only [scaleWeight]; ring)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        hϱ.le).2 hi), h0]
  ring

/-- The excess at the origin is an integral of derivatives over the curves. -/
private theorem sub_integral_trajectory_eq (hs : 0 < s) {F : Phase d → ℝ} (hF : ContDiff ℝ ∞ F)
    {ϱ : ℝ} (hϱ : 0 < ϱ) :
    F 0 - (∫ m, trajectoryWeight d m * F (trajectory s ϱ m)) -
        ∫ x, scaleWeight s x * transport F (trajectory s x.1 x.2) ∂scaleMeasure d ϱ =
      -∫ r in Ioc 0 ϱ, ∫ m, trajectoryWeight d m *
        fderiv ℝ F (trajectory s r m) (jump (trajectoryRate r m)) := by
  have hF' := hF.continuous_fderiv (by simp)
  have h1 : Integrable (fun x ↦ scaleWeight s x * transport F (trajectory s x.1 x.2))
      (scaleMeasure d ϱ) := integrable_mul_comp_trajectory hs
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul (2 * s))
      ((continuous_transport hF).comp continuous_fst)
  have h2 : Integrable (fun x ↦ trajectoryWeight d x.2 * fderiv ℝ F (trajectory s x.1 x.2)
      (jump (trajectoryRate x.1 x.2))) (scaleMeasure d ϱ) := by
    simpa using integrable_mul_comp_trajectory hs (w := 1) (integrable_const 1)
      (G := fun q ↦ fderiv ℝ F q.1 (jump q.2)) (by fun_prop)
  have h3 : Integrable fun m ↦ trajectoryWeight d m * F (trajectory s ϱ m) :=
    (contDiff_trajectoryWeight.continuous.mul (hF.continuous.comp
      (contDiff_trajectory ϱ).continuous)).integrable_of_hasCompactSupport
        hasCompactSupport_trajectoryWeight.mul_right
  have h4 := (integral_prod_symm _ (h1.sub h2)).trans (integral_congr_ae
    ((h1.sub h2).prod_left_ae.mono fun m hm ↦ integral_deriv_trajectory hs hF hϱ m hm))
  simp only [Pi.sub_apply, mul_sub] at h4
  rw [integral_sub h1 h2, integral_sub (integrable_trajectoryWeight.mul_const _) h3,
    integral_mul_const, integral_trajectoryWeight, one_mul, integral_prod _ h2] at h4
  rw [← h4, sub_sub_cancel_left]

/-- **The representation along the trajectories**: the excess over the average at scale `ϱ` is the
integral of the transport derivative over the curves, up to means of the energy density. -/
theorem exists_enorm_sub_trajectoryAverage_le (d : ℕ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Phase d → ℝ) (ϱ : ℝ) (z : Phase d), ContDiff ℝ ∞ G → 0 < ϱ →
      ‖G z - trajectoryAverage s ϱ G z - ∫ x, scaleWeight s x *
        transport G (kmul z (trajectory s x.1 x.2)) ∂scaleMeasure d ϱ‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ x in trajectorySet d ϱ, ENNReal.ofReal (x.1 ^ (s - 1)) *
        velocityDensity s G (kmul z (trajectory s x.1 x.2)) := by
  obtain ⟨C, hC, h⟩ := exists_enorm_integral_trajectoryRate_le d hs hs1
  refine ⟨C, hC, fun G ϱ z hG hϱ ↦ ?_⟩
  have hF : ContDiff ℝ ∞ fun y ↦ G (kmul z y) := by fun_prop
  have e (y : Phase d) : velocityDensity s (fun y ↦ G (kmul z y)) y =
      velocityDensity s G (kmul z y) := by
    simp [velocityDensity, velocityQuotient, kmul, jump, add_assoc]
  have h1 := sub_integral_trajectory_eq hs hF hϱ
  simp only [transport_comp_kmul (hG.differentiable (by simp)), kmul_zero] at h1
  have hD := measurable_velocityDensity (s := s) hF.continuous
  have hm : Measurable fun x : ℝ × (𝔼 d) × 𝔼 d ↦ ENNReal.ofReal (x.1 ^ (s - 1)) *
      velocityDensity s (fun y ↦ G (kmul z y)) (trajectory s x.1 x.2) := by fun_prop
  simp only [← e]
  rw [trajectoryAverage, h1, eNorm_neg, show ∫⁻ x in trajectorySet d ϱ, _ = _ from
    setLIntegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ (h _ r hF hr.1).trans_eq ?_)
  rw [lintegral_const_mul' (ENNReal.ofReal (r ^ (s - 1))) _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ENNReal.ofReal_mul hC.le]

end EllipticRegularity.Kinetic.Nonlocal

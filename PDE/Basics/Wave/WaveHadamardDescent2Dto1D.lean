import PDE.Basics.Wave.WaveIVP2D
import PDE.Basics.Wave.WaveIVP1D
import PDE.Basics.Wave.WaveIVPTimeReversal1D
import PDE.Background.CalculusMeasureTheory.SingularIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hadamard's method of descent: from the 2D Poisson formula to d'Alembert's formula

Hadamard's descent from two space dimensions to one: a classical solution `u(x,t)` of the 1D
wave equation `u_tt = c² u_xx` is lifted to the `y`-independent function `U(x,y,t) = u(x,t)`, which
solves the 2D wave equation with `y`-independent data; Poisson's formula for `U` (the library's
`Wave.IsSolutionWaveIVP2D.eq_poisson2D`) then reduces, after integrating out the extra variable
over the disk, to d'Alembert's formula for `u`.

## Main declarations

* `Wave.integral_inv_sqrt_one_sub_sq` — `∫₋₁¹ ds/√(1−s²) = π`;
* `Wave.integral_Ioo_inv_sqrt_sub_sq` — `∫_{c−r}^{c+r} db/√(r²−(b−c)²) = π`;
* `Wave.integral_ball_horizontal` — for continuous `G : ℝ → ℝ`, `x ∈ ℝ²` and `t > 0`,
  `∫_{|y−x|<t} G(y₁)/√(t²−|y−x|²) dy = π ∫_{x₁−t}^{x₁+t} G(ξ) dξ` (Fubini over the disk and the
  previous identity), together with the integrability of the integrand on the disk;
* `Wave.integrableOn_ball_div_sqrt` — `h(y)/√(t²−|y−x|²)` is integrable on the disk for continuous
  `h : ℝ² → ℝ`;
* `Wave.IsSolutionWaveIVP1D.lift2D` — the `y`-independent lift of a 1D solution is a 2D solution;
* `Wave.IsSolutionWaveIVP1D.eq_dAlembert_of_descent` — d'Alembert's formula obtained from Poisson's
  formula by descent (`t ≥ 0`);
* `Wave.IsSolutionWaveIVP1D.eq_dAlembert_of_descent_all` — the same for every `t ∈ ℝ`, the negative
  times being reached by time reversal (`IsSolutionWaveIVP1D.timeReversal`).
-/

open Real MeasureTheory Set Filter Topology InnerProductSpace Laplacian intervalIntegral
open scoped RealInnerProductSpace Interval

namespace Wave

/-- The plane `ℝ²`. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The arcsine integral -/

/-- `s ↦ 1/√(1−s²)` is interval integrable on `[−1, 1]` (integrable singularities at `±1`). -/
theorem intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2)) volume (-1) 1 := by
  refine SingularIntervalIntegral.intervalIntegrable_of_bound_Ioo (by norm_num) ?_
    ((SingularIntervalIntegral.intervalIntegrable_sub_rpow_neg_half (-1) 1).add
      (SingularIntervalIntegral.intervalIntegrable_rpow_neg_half_sub (-1) 1)) ?_
  · refine ContinuousOn.div continuousOn_const (continuousOn_const.sub (continuousOn_id.pow 2)
      |>.sqrt) fun s hs => ?_
    have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact (Real.sqrt_pos.mpr h1).ne'
  · intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have hp : 0 < 1 - s := by linarith
    have hq : 0 < 1 + s := by linarith
    set p := Real.sqrt (1 - s) with hp_def
    set q := Real.sqrt (1 + s) with hq_def
    have hp0 : 0 < p := Real.sqrt_pos.mpr hp
    have hq0 : 0 < q := Real.sqrt_pos.mpr hq
    have hpsq : p ^ 2 = 1 - s := Real.sq_sqrt hp.le
    have hqsq : q ^ 2 = 1 + s := Real.sq_sqrt hq.le
    have hsqrt : Real.sqrt (1 - s ^ 2) = p * q := by
      rw [hp_def, hq_def, ← Real.sqrt_mul hp.le]
      congr 1; ring
    have hpow1 : (1 - s) ^ (-(1 / 2 : ℝ)) = 1 / p := by
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, one_div]
    have hpow2 : (s - (-1)) ^ (-(1 / 2 : ℝ)) = 1 / q := by
      rw [show s - (-1) = 1 + s by ring, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hsqrt, hpow1, hpow2, abs_of_pos (by positivity)]
    -- `1/(pq) ≤ 1/p + 1/q ⟺ 1 ≤ p + q`, and `(p+q)² = 2 + 2pq ≥ 2`
    have hsum : 1 ≤ p + q := by nlinarith [mul_pos hp0 hq0]
    rw [div_add_div _ _ hp0.ne' hq0.ne', div_le_div_iff₀ (mul_pos hp0 hq0) (mul_pos hp0 hq0)]
    nlinarith [mul_pos hp0 hq0]

/-- **The arcsine integral**: `∫₋₁¹ ds/√(1−s²) = π`. -/
theorem integral_inv_sqrt_one_sub_sq :
    ∫ s in (-1 : ℝ)..1, 1 / Real.sqrt (1 - s ^ 2) = π := by
  have h := integral_eq_sub_of_hasDerivAt_of_le (f := Real.arcsin)
    (f' := fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2)) (by norm_num : (-1 : ℝ) ≤ 1)
    Real.continuous_arcsin.continuousOn
    (fun s hs => Real.hasDerivAt_arcsin (ne_of_gt hs.1) (ne_of_lt hs.2))
    intervalIntegrable_inv_sqrt_one_sub_sq
  rw [h, Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- `∫_{c−r}^{c+r} db/√(r²−(b−c)²) = π` for `r > 0` (interval-integral form). -/
theorem intervalIntegral_inv_sqrt_sub_sq {c r : ℝ} (hr : 0 < r) :
    ∫ b in (c - r)..(c + r), 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2) = π := by
  have hr0 : r ≠ 0 := hr.ne'
  have hpt : ∀ b : ℝ, 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2) =
      (1 / r) * (fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2)) (r⁻¹ * b + (-(c / r))) := by
    intro b
    simp only
    have h1 : 1 - (r⁻¹ * b + -(c / r)) ^ 2 = (r ^ 2 - (b - c) ^ 2) / r ^ 2 := by
      field_simp
      ring
    rw [h1, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_comp_mul_add (fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2))
    (inv_ne_zero hr0) (-(c / r))]
  have ha : r⁻¹ * (c - r) + -(c / r) = -1 := by field_simp; ring
  have hb : r⁻¹ * (c + r) + -(c / r) = 1 := by field_simp; ring
  rw [ha, hb, integral_inv_sqrt_one_sub_sq, inv_inv, smul_eq_mul]
  field_simp

/-- `b ↦ 1/√(r²−(b−c)²)` is interval integrable on `[c−r, c+r]`. -/
theorem intervalIntegrable_inv_sqrt_sub_sq {c r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun b : ℝ => 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2)) volume (c - r) (c + r) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hpt : (fun b : ℝ => 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2)) =
      fun b => (1 / r) * (fun s : ℝ => 1 / Real.sqrt (1 - s ^ 2)) (r⁻¹ * b + (-(c / r))) := by
    funext b
    simp only
    have h1 : 1 - (r⁻¹ * b + -(c / r)) ^ 2 = (r ^ 2 - (b - c) ^ 2) / r ^ 2 := by
      field_simp
      ring
    rw [h1, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp
  rw [hpt]
  have h := ((intervalIntegrable_inv_sqrt_one_sub_sq.comp_add_right (-(c / r))).comp_mul_left
    (c := r⁻¹)).const_mul (1 / r)
  rw [show (-1 - -(c / r)) / r⁻¹ = c - r by field_simp; ring,
    show (1 - -(c / r)) / r⁻¹ = c + r by field_simp; ring] at h
  exact h

/-- `∫_{Ioo (c−r) (c+r)} db/√(r²−(b−c)²) = π` for `r > 0`, together with integrability. -/
theorem integral_Ioo_inv_sqrt_sub_sq {c r : ℝ} (hr : 0 < r) :
    ∫ b in Ioo (c - r) (c + r), 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2) = π := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith)]
  exact intervalIntegral_inv_sqrt_sub_sq hr

theorem integrableOn_Ioo_inv_sqrt_sub_sq {c r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun b : ℝ => 1 / Real.sqrt (r ^ 2 - (b - c) ^ 2)) (Ioo (c - r) (c + r)) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
    (intervalIntegrable_inv_sqrt_sub_sq (c := c) hr)
  exact h.mono_set Ioo_subset_Ioc_self

/-! ### Fubini over the disk for a horizontal integrand -/

/-- The measurable equivalence `ℝ × ℝ ≃ᵐ ℝ²`, `(a, b) ↦ (a, b)`. -/
noncomputable def prodToE2 : (ℝ × ℝ) ≃ᵐ E2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem prodToE2_measurePreserving : MeasurePreserving prodToE2 volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume : Measure (ℝ × ℝ)) volume := by
    have h := measurePreserving_finTwoArrow (volume : Measure ℝ)
    rw [← volume_pi, ← Measure.volume_eq_prod ℝ ℝ] at h
    exact h.symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h1

@[simp] theorem prodToE2_apply_zero (p : ℝ × ℝ) : prodToE2 p 0 = p.1 := rfl
@[simp] theorem prodToE2_apply_one (p : ℝ × ℝ) : prodToE2 p 1 = p.2 := rfl

theorem norm_sub_sq_E2 (y x : E2) : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The vertical slice of the disk integrand `G(y₁)/√(t²−|y−x|²)` at abscissa `a`: it is the
indicator of the chord `Ioo (x₂ − r) (x₂ + r)`, `r = √(t² − (a − x₁)²)`, of `G(a)/√(r² − (b−x₂)²)`,
and it integrates to `π G(a)` when `|a − x₁| < t` and to `0` otherwise. -/
theorem integral_slice_ball_horizontal (G : ℝ → ℝ) (x : E2) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Integrable (fun b : ℝ => (Metric.ball x t).indicator
      (fun y : E2 => G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2)) (prodToE2 (a, b))) ∧
    ∫ b : ℝ, (Metric.ball x t).indicator
      (fun y : E2 => G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2)) (prodToE2 (a, b)) =
      (Ioo (x 0 - t) (x 0 + t)).indicator (fun a => π * G a) a := by
  set F : E2 → ℝ := fun y => G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2) with hF_def
  have hnorm : ∀ b : ℝ, ‖prodToE2 (a, b) - x‖ ^ 2 = (a - x 0) ^ 2 + (b - x 1) ^ 2 := by
    intro b
    rw [norm_sub_sq_E2]
    simp
  have hmem : ∀ b : ℝ, prodToE2 (a, b) ∈ Metric.ball x t ↔
      (a - x 0) ^ 2 + (b - x 1) ^ 2 < t ^ 2 := by
    intro b
    rw [Metric.mem_ball, dist_eq_norm, ← hnorm b]
    constructor
    · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    · intro h; exact lt_of_pow_lt_pow_left₀ 2 ht.le h
  by_cases ha : a ∈ Ioo (x 0 - t) (x 0 + t)
  · -- the chord has positive half-length `r`
    have hr2 : 0 < t ^ 2 - (a - x 0) ^ 2 := by
      obtain ⟨h1, h2⟩ := ha
      nlinarith
    set r := Real.sqrt (t ^ 2 - (a - x 0) ^ 2) with hr_def
    have hr : 0 < r := Real.sqrt_pos.mpr hr2
    have hrsq : r ^ 2 = t ^ 2 - (a - x 0) ^ 2 := Real.sq_sqrt hr2.le
    have hslice : (fun b : ℝ => (Metric.ball x t).indicator F (prodToE2 (a, b))) =
        (Ioo (x 1 - r) (x 1 + r)).indicator
          (fun b => G a * (1 / Real.sqrt (r ^ 2 - (b - x 1) ^ 2))) := by
      funext b
      have hiff : prodToE2 (a, b) ∈ Metric.ball x t ↔ b ∈ Ioo (x 1 - r) (x 1 + r) := by
        rw [hmem b, mem_Ioo]
        constructor
        · intro h
          have h' : (b - x 1) ^ 2 < r ^ 2 := by linarith
          have := abs_lt.mp (abs_lt_of_sq_lt_sq' h' hr.le |> fun h => abs_lt.mpr h)
          constructor <;> linarith [this.1, this.2]
        · rintro ⟨h1, h2⟩
          have h' : (b - x 1) ^ 2 < r ^ 2 := by nlinarith
          linarith
      by_cases hb : prodToE2 (a, b) ∈ Metric.ball x t
      · rw [indicator_of_mem hb, indicator_of_mem (hiff.mp hb)]
        simp only [hF_def, prodToE2_apply_zero]
        rw [hnorm b, div_eq_mul_one_div]
        congr 3
        linarith
      · rw [indicator_of_notMem hb, indicator_of_notMem (fun h => hb (hiff.mpr h))]
    rw [hslice, indicator_of_mem ha]
    have hint : IntegrableOn (fun b => G a * (1 / Real.sqrt (r ^ 2 - (b - x 1) ^ 2)))
        (Ioo (x 1 - r) (x 1 + r)) :=
      (integrableOn_Ioo_inv_sqrt_sub_sq (c := x 1) hr).const_mul (G a)
    refine ⟨hint.integrable_indicator measurableSet_Ioo, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
      integral_Ioo_inv_sqrt_sub_sq (c := x 1) hr, mul_comm]
  · -- the vertical line misses the disk
    have hslice : (fun b : ℝ => (Metric.ball x t).indicator F (prodToE2 (a, b))) = fun _ => 0 := by
      funext b
      apply indicator_of_notMem
      rw [hmem b]
      intro h
      apply ha
      have h' : (a - x 0) ^ 2 < t ^ 2 := by nlinarith [sq_nonneg (b - x 1)]
      have := abs_lt.mp (abs_lt_of_sq_lt_sq' h' ht.le |> fun h => abs_lt.mpr h)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [hslice, indicator_of_notMem ha]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

/-- **Fubini over the disk for a horizontal integrand.** For continuous `G : ℝ → ℝ`, `x ∈ ℝ²` and
`t > 0`, the function `y ↦ G(y₁)/√(t² − |y − x|²)` is integrable on the disk `B(x, t)` and

  `∫_{|y−x|<t} G(y₁)/√(t² − |y−x|²) dy = π ∫_{x₁−t}^{x₁+t} G(ξ) dξ`. -/
theorem integral_ball_horizontal (G : ℝ → ℝ) (hG : Continuous G) (x : E2) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : E2 => G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2)) (Metric.ball x t) ∧
    ∫ y in Metric.ball x t, G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2) =
      π * ∫ ξ in (x 0 - t)..(x 0 + t), G ξ := by
  set F : E2 → ℝ := fun y => G (y 0) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2) with hF_def
  have hproj : Continuous fun y : E2 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hF_meas : Measurable F := by
    apply Measurable.div (hG.comp hproj).measurable
    exact (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).sqrt.measurable
  set H : ℝ × ℝ → ℝ := fun p => (Metric.ball x t).indicator F (prodToE2 p) with hH_def
  have hH_meas : Measurable H :=
    (hF_meas.indicator Metric.isOpen_ball.measurableSet).comp prodToE2.measurable
  -- the slices and their norms
  have hslice := fun a => integral_slice_ball_horizontal G x ht a
  have hslice_abs := fun a => integral_slice_ball_horizontal (fun ξ => |G ξ|) x ht a
  have hnormH : ∀ a b : ℝ, ‖H (a, b)‖ = (Metric.ball x t).indicator
      (fun y : E2 => |G (y 0)| / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2)) (prodToE2 (a, b)) := by
    intro a b
    simp only [hH_def]
    rw [norm_indicator_eq_indicator_norm]
    congr 1
    funext y
    simp only [hF_def, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hH_int : Integrable H (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    refine (integrable_prod_iff hH_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun a => ?_, ?_⟩
    · exact (hslice a).1
    · have : (fun a : ℝ => ∫ b, ‖H (a, b)‖) =
          (Ioo (x 0 - t) (x 0 + t)).indicator (fun a => π * |G a|) := by
        funext a
        simp_rw [hnormH a]
        exact (hslice_abs a).2
      rw [this]
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
      exact ((continuous_const.mul hG.abs).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  -- integrability on the disk
  have hF_int : IntegrableOn F (Metric.ball x t) := by
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact (prodToE2_measurePreserving.integrable_comp_emb prodToE2.measurableEmbedding
      (g := (Metric.ball x t).indicator F)).mp hH_int
  refine ⟨hF_int, ?_⟩
  -- the value, by Fubini
  rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
    ← prodToE2_measurePreserving.integral_comp' (fun y => (Metric.ball x t).indicator F y)]
  change ∫ p, H p = _
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hH_int]
  have : (fun a : ℝ => ∫ b, H (a, b)) = (Ioo (x 0 - t) (x 0 + t)).indicator (fun a => π * G a) := by
    funext a
    exact (hslice a).2
  rw [this, MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le (by linarith)]

/-- For continuous `h : ℝ² → ℝ` and `t > 0`, `y ↦ h(y)/√(t² − |y − x|²)` is integrable on the
disk `B(x, t)` (the rim singularity of the weight is integrable). -/
theorem integrableOn_ball_div_sqrt {h : E2 → ℝ} (hh : Continuous h) (x : E2) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : E2 => h y / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2)) (Metric.ball x t) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x t).exists_bound_of_continuousOn hh.continuousOn
  have hw : IntegrableOn (fun y : E2 => (1 : ℝ) / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2))
      (Metric.ball x t) :=
    (integral_ball_horizontal (fun _ => (1 : ℝ)) continuous_const x ht).1
  have hmeas : Measurable fun y : E2 => h y / Real.sqrt (t ^ 2 - ‖y - x‖ ^ 2) :=
    hh.measurable.div
      (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).sqrt.measurable
  refine (hw.const_mul M).mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  refine ae_of_all _ fun y hy => ?_
  have hy' : y ∈ Metric.closedBall x t := Metric.ball_subset_closedBall hy
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_one_div]
  exact div_le_div_of_nonneg_right (hM y hy') (Real.sqrt_nonneg _)

/-! ### Lifting a 1D solution to a `y`-independent 2D solution -/

/-- The coordinate projection `ℝ² → ℝ`, `(x, y) ↦ x`, as a continuous linear map. -/
noncomputable abbrev proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

@[simp] theorem proj0_apply (y : E2) : proj0 y = y 0 := rfl

/-- **Laplacian of a `y`-independent function on `ℝ²`**: for `C²` `h : ℝ → ℝ`,
`Δ (h ∘ π₁) x = h''(x₁)`. -/
theorem laplacian_comp_proj0 (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (x : E2) :
    Δ (fun y : E2 => h (y 0)) x = deriv (deriv h) (x 0) := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hfun : (fun y : E2 => h (y 0)) = h ∘ proj0 := rfl
  rw [hfun, laplacian_eq_iteratedFDeriv_orthonormalBasis (h ∘ proj0) b]
  have hcomp : iteratedFDeriv ℝ 2 (h ∘ proj0) x =
      (iteratedFDeriv ℝ 2 h (proj0 x)).compContinuousLinearMap (fun _ => proj0) :=
    ContinuousLinearMap.iteratedFDeriv_comp_right proj0 hh x le_rfl
  have h_eq : ∀ v w : E2, (iteratedFDeriv ℝ 2 (h ∘ proj0) x) ![v, w] =
      (iteratedFDeriv ℝ 2 h (x 0)) ![proj0 v, proj0 w] := by
    intro v w
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext j; fin_cases j <;> rfl
  simp only [h_eq, Fin.sum_univ_two]
  have hb0 : proj0 (b 0) = 1 := by simp [b]
  have hb1 : proj0 (b 1) = 0 := by simp [b]
  rw [hb0, hb1, show (iteratedFDeriv ℝ 2 h (x 0)) ![(0 : ℝ), 0] = 0 from
    (iteratedFDeriv ℝ 2 h (x 0)).map_coord_zero 0 rfl, add_zero]
  have h2 : deriv (deriv h) (x 0) = iteratedDeriv 2 h (x 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_eq_iteratedFDeriv]
  congr 1
  funext i; fin_cases i <;> rfl

/-- **Gradient of a `y`-independent function on `ℝ²`**: `⟪∇(f ∘ π₁)(y), v⟫ = f'(y₁) v₁`. -/
theorem inner_gradient_comp_proj0 (f : ℝ → ℝ) (hf : Differentiable ℝ f) (y v : E2) :
    ⟪gradient (fun z : E2 => f (z 0)) y, v⟫ = deriv f (y 0) * v 0 := by
  rw [inner_gradient_left]
  have hchain : HasFDerivAt (fun z : E2 => f (z 0)) (deriv f (y 0) • (proj0 : E2 →L[ℝ] ℝ)) y :=
    (hf (y 0)).hasDerivAt.comp_hasFDerivAt y proj0.hasFDerivAt
  rw [hchain.fderiv]
  simp

/-- The `y`-independent lift `U(x, y, t) = u(x, t)` of a function of one space variable. -/
noncomputable def lift2D (u : ℝ → ℝ → ℝ) : E2 → ℝ → ℝ := fun y t => u (y 0) t

/-- **Lifting a 1D solution to 2D.** If `u` solves the 1D wave IVP with data `f, g`, then the
`y`-independent function `U(x, y, t) = u(x, t)` solves the 2D wave IVP with data
`f ∘ π₁`, `g ∘ π₁`. -/
theorem IsSolutionWaveIVP1D.lift2D {c : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c f g u) :
    IsSolutionWaveIVP2D c (fun y => f (y 0)) (fun y => g (y 0)) (Wave.lift2D u) where
  contDiff := by
    have : Function.uncurry (Wave.lift2D u) =
        Function.uncurry u ∘ (fun p : E2 × ℝ => (p.1 0, p.2)) := rfl
    rw [this]
    exact hu.contDiff.comp ((proj0.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  waveEq := by
    intro y t _
    have hslice : ContDiff ℝ 2 (fun ξ : ℝ => u ξ t) :=
      hu.contDiff.comp (contDiff_id.prodMk contDiff_const)
    show deriv (deriv (u (y 0))) t = c ^ 2 * Δ (fun z : E2 => u (z 0) t) y
    rw [laplacian_comp_proj0 (fun ξ => u ξ t) hslice y]
    exact hu.waveEq (y 0) t
  initPos := fun y => hu.initPos (y 0)
  initVel := fun y => hu.initVel (y 0)

/-! ### D'Alembert's formula by descent -/

/-- **Hadamard's descent 2D → 1D.** Let `u` be a classical solution of the 1D wave IVP
`u_tt = c² u_xx`, `u(·,0) = f`, `u_t(·,0) = g` with smooth data. Lifting `u` to the `y`-independent
2D solution `U(x,y,t) = u(x,t)`, applying Poisson's formula to `U` and integrating out `y` over the
disk gives d'Alembert's formula

  `u(x,t) = (f(x+ct) + f(x−ct))/2 + (1/(2c)) ∫_{x−ct}^{x+ct} g(ξ) dξ`  for `t ≥ 0`. -/
theorem IsSolutionWaveIVP1D.eq_dAlembert_of_descent {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c f g u) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    u x t = dAlembert c f g x t := by
  rcases ht.eq_or_lt with rfl | ht
  · -- `t = 0`: both sides equal `f x`
    rw [hu.initPos]
    simp [dAlembert]
  -- the lifted 2D solution and its data
  have hU := hu.lift2D
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : E2 => f (y 0)) := hf.comp proj0.contDiff
  have hg2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : E2 => g (y 0)) := hg.comp proj0.contDiff
  set X : E2 := prodToE2 (x, 0) with hX_def
  have hX0 : X 0 = x := rfl
  have hct : 0 < c * t := mul_pos hc ht
  -- Poisson's formula for the lift at `X = (x, 0)`
  have hP := hU.eq_poisson2D hc hf2 hg2 X ht
  have huX : u x t = Wave.lift2D u X t := rfl
  rw [huX, hP]
  unfold poisson2D
  -- the integrand only depends on `y₁`
  set Hf : ℝ → ℝ := fun ξ => f ξ + deriv f ξ * (ξ - x) + t * g ξ with hHf_def
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hf1 : Differentiable ℝ f := (hf.of_le h1top).differentiable one_ne_zero
  have h_integrand : ∀ y : E2,
      ((fun y : E2 => f (y 0)) y + ⟪gradient (fun y : E2 => f (y 0)) y, y - X⟫ +
        t * (fun y : E2 => g (y 0)) y) / Real.sqrt (c ^ 2 * t ^ 2 - ‖y - X‖ ^ 2) =
      Hf (y 0) / Real.sqrt ((c * t) ^ 2 - ‖y - X‖ ^ 2) := by
    intro y
    rw [inner_gradient_comp_proj0 f hf1 y (y - X)]
    simp only [hHf_def, PiLp.sub_apply, hX0]
    congr 2
    ring
  simp_rw [h_integrand]
  have hHf_cont : Continuous Hf := by
    have hdf : Continuous (deriv f) := hf.continuous_deriv h1top
    exact (hf.continuous.add (hdf.mul (continuous_id.sub continuous_const))).add
      (continuous_const.mul hg.continuous)
  rw [(integral_ball_horizontal Hf hHf_cont X hct).2, hX0]
  -- the one-dimensional integral
  have hderiv : ∀ ξ ∈ uIcc (x - c * t) (x + c * t),
      HasDerivAt (fun ξ => f ξ * (ξ - x)) (deriv f ξ * (ξ - x) + f ξ) ξ := by
    intro ξ _
    have h := (hf1 ξ).hasDerivAt.mul ((hasDerivAt_id' ξ).sub_const x)
    exact h.congr_deriv (by ring)
  have hFTC : ∫ ξ in (x - c * t)..(x + c * t), (deriv f ξ * (ξ - x) + f ξ) =
      c * t * (f (x + c * t) + f (x - c * t)) := by
    rw [integral_eq_sub_of_hasDerivAt hderiv]
    · ring
    · exact ((hf.continuous_deriv h1top).mul (continuous_id.sub continuous_const)
        |>.add hf.continuous).intervalIntegrable _ _
  have hsplit : ∫ ξ in (x - c * t)..(x + c * t), Hf ξ =
      (∫ ξ in (x - c * t)..(x + c * t), (deriv f ξ * (ξ - x) + f ξ)) +
        t * ∫ ξ in (x - c * t)..(x + c * t), g ξ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · congr 1; funext ξ; simp only [hHf_def]; ring
    · exact ((hf.continuous_deriv h1top).mul (continuous_id.sub continuous_const)
        |>.add hf.continuous).intervalIntegrable _ _
    · exact (continuous_const.mul hg.continuous).intervalIntegrable _ _
  rw [hsplit, hFTC]
  unfold dAlembert
  have hπ : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- **Hadamard's descent 2D → 1D, all times.** D'Alembert's formula for every `t ∈ ℝ`: for
`t ≥ 0` by descent from Poisson's formula, and for `t < 0` by applying the descent to the
time-reversed solution `(x, t) ↦ u(x, −t)` (data `(f, −g)`) at the time `−t > 0`. -/
theorem IsSolutionWaveIVP1D.eq_dAlembert_of_descent_all {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) {u : ℝ → ℝ → ℝ}
    (hu : IsSolutionWaveIVP1D c f g u) (x t : ℝ) :
    u x t = dAlembert c f g x t := by
  rcases le_or_gt 0 t with ht | ht
  · exact hu.eq_dAlembert_of_descent hc hf hg x ht
  · have h := hu.timeReversal.eq_dAlembert_of_descent hc hf hg.neg x (neg_nonneg.mpr ht.le)
    rw [dAlembert_neg_time] at h
    simpa using h

end Wave

import PDEResearchLib.KineticTheory.Landau.Conservation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutoff approximation of Schwartz functions in weighted `H¹`

The density step extending the coercivity of the linearized Landau operator from `C²_c` to
Schwartz functions (BCGJVY, arXiv 2602.05981, Lemma 6.4; Guo 2002, Lemma 5) approximates a
Schwartz `g` by `χₙ g`, `χₙ(v) = χ(v/(n + 1))`, with a fixed smooth bump `χ` (`χ = 1` on the unit
ball, supported in the ball of radius `2`). This file collects the generic facts:

* `cutoff n`: the cutoffs `χₙ` (smooth, compactly supported, `0 ≤ χₙ ≤ 1`, `‖∇χₙ‖ ≤ B`
  uniformly, and `χₙ = 1` near any fixed `v` for large `n`);
* `cutoffErr n g = (χₙ − 1) g`: the approximation error;
* `tendsto_integral_weight_cutoffErr`: `∫ (1 + |v|)^p (|(χₙ − 1)g|² + |∇((χₙ − 1)g)|²) → 0`
  for Schwartz `g`;
* `tendsto_integral_cutoffErr_mul`: `∫ (χₙ − 1) g h → 0` when `g h ∈ L¹`;
* `tendsto_integral_of_eventually_zero`: the dominated-convergence pattern used throughout.
-/

open MeasureTheory Real Filter Topology
open scoped SchwartzMap ContDiff

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### The cutoffs -/

/-- The fixed bump `χ`: smooth, `χ = 1` on the closed unit ball, supported in the ball of radius
`2`. -/
def cutoffBump (d : ℕ) : ContDiffBump (0 : Vel d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoffs `χₙ(v) = χ(v/(n + 1))`. -/
def cutoff (n : ℕ) (v : Vel d) : ℝ := cutoffBump d (((n : ℝ) + 1)⁻¹ • v)

/-- `cutoff (d := d) n` is smooth. -/
theorem contDiff_cutoff (n : ℕ) : ContDiff ℝ ∞ (cutoff (d := d) n) :=
  (cutoffBump d).contDiff.comp (contDiff_const_smul _)

/-- `cutoff (d := d) n` has compact support. -/
theorem hasCompactSupport_cutoff (n : ℕ) : HasCompactSupport (cutoff (d := d) n) :=
  (cutoffBump d).hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

/-- `cutoff n v` is nonnegative. -/
theorem cutoff_nonneg (n : ℕ) (v : Vel d) : 0 ≤ cutoff n v := (cutoffBump d).nonneg

/-- `cutoff n v` is bounded above by `1`. -/
theorem cutoff_le_one (n : ℕ) (v : Vel d) : cutoff n v ≤ 1 := (cutoffBump d).le_one

/-- For large `n`, `χₙ = 1` near any fixed `v`. -/
theorem cutoff_eventually_one (v : Vel d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in 𝓝 v, cutoff n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖v‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : ‖v‖ < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn'] with x hx
  refine (cutoffBump d).one_of_mem_closedBall ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos]
  change ‖x‖ ≤ ((n : ℝ) + 1) * 1
  have : ‖x‖ < (n : ℝ) + 1 := hx
  linarith

/-- The gradients of the cutoffs are uniformly bounded. -/
theorem exists_norm_fderiv_cutoff_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (v : Vel d), ‖fderiv ℝ (cutoff n) v‖ ≤ B := by
  have hχ : ContDiff ℝ 1 (cutoffBump d) := (cutoffBump d).contDiff
  obtain ⟨B, hB⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((cutoffBump d).hasCompactSupport.fderiv (𝕜 := ℝ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B, hB0, fun n v => ?_⟩
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hd : HasFDerivAt (cutoff (d := d) n)
      ((fderiv ℝ (cutoffBump d) (c • v)).comp (c • ContinuousLinearMap.id ℝ (Vel d))) v :=
    ((hχ.differentiable one_ne_zero (c • v)).hasFDerivAt).comp v
      ((hasFDerivAt_id v).const_smul c)
  rw [hd.fderiv]
  calc ‖(fderiv ℝ (cutoffBump d) (c • v)).comp (c • ContinuousLinearMap.id ℝ (Vel d))‖
      ≤ ‖fderiv ℝ (cutoffBump d) (c • v)‖ * ‖c • ContinuousLinearMap.id ℝ (Vel d)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * (c * 1) := by
        gcongr
        · exact hB _
        · refine (norm_smul_le c (ContinuousLinearMap.id ℝ (Vel d))).trans ?_
          rw [Real.norm_eq_abs, abs_of_nonneg hc0]
          gcongr
          exact ContinuousLinearMap.norm_id_le
    _ ≤ B * 1 := by gcongr; linarith
    _ = B := mul_one B

/-! ### The approximation error `(χₙ − 1) g` -/

/-- The approximation error `(χₙ − 1) g`. -/
def cutoffErr (n : ℕ) (g : Vel d → ℝ) (v : Vel d) : ℝ := (cutoff n v - 1) * g v

/-- `cutoff n v * g v` equals `g v + cutoffErr n g v`. -/
theorem cutoff_mul_eq (n : ℕ) (g : Vel d → ℝ) (v : Vel d) :
    cutoff n v * g v = g v + cutoffErr n g v := by
  rw [cutoffErr]; ring

/-- If `g` is of differentiability order `m`, then `cutoffErr n g` is of differentiability order
`m`. -/
theorem contDiff_cutoffErr {m : ℕ∞} (n : ℕ) {g : Vel d → ℝ} (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (cutoffErr n g) :=
  (((contDiff_cutoff n).of_le (by exact_mod_cast le_top)).sub contDiff_const).mul hg

/-- For large `n`, `(χₙ − 1) g = 0` near any fixed `v`. -/
theorem cutoffErr_eventually_zero (g : Vel d → ℝ) (v : Vel d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in 𝓝 v, cutoffErr n g x = 0 := by
  filter_upwards [cutoff_eventually_one v] with n hn
  filter_upwards [hn] with x hx
  rw [cutoffErr, hx, sub_self, zero_mul]

/-- The absolute value of `cutoffErr n g v` is bounded above by the absolute value of `g v`. -/
theorem abs_cutoffErr_le (n : ℕ) (g : Vel d → ℝ) (v : Vel d) :
    |cutoffErr n g v| ≤ |g v| := by
  rw [cutoffErr, abs_mul]
  have h1 : |cutoff n v - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [cutoff_nonneg n v, cutoff_le_one n v]
  calc |cutoff n v - 1| * |g v| ≤ 1 * |g v| := by gcongr
    _ = |g v| := one_mul _

/-- `‖∇((χₙ − 1)g)‖ ≤ ‖∇g‖ + B|g|`, `B` the uniform bound on `‖∇χₙ‖`. -/
theorem norm_fderiv_cutoffErr_le {B : ℝ} (hB : ∀ (n : ℕ) (v : Vel d), ‖fderiv ℝ (cutoff n) v‖ ≤ B)
    (n : ℕ) {g : Vel d → ℝ} (hg : Differentiable ℝ g) (v : Vel d) :
    ‖fderiv ℝ (cutoffErr n g) v‖ ≤ ‖fderiv ℝ g v‖ + B * |g v| := by
  have hc : DifferentiableAt ℝ (fun x => cutoff (d := d) n x - 1) v :=
    (((contDiff_cutoff n).differentiable (by simp)) v).sub_const 1
  have he : fderiv ℝ (cutoffErr n g) v =
      (cutoff n v - 1) • fderiv ℝ g v + g v • fderiv ℝ (cutoff n) v := by
    have h := fderiv_mul hc (hg v)
    rw [fderiv_sub_const] at h
    exact h
  rw [he]
  have h1 : |cutoff n v - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [cutoff_nonneg n v, cutoff_le_one n v]
  calc ‖(cutoff n v - 1) • fderiv ℝ g v + g v • fderiv ℝ (cutoff n) v‖
      ≤ ‖(cutoff n v - 1) • fderiv ℝ g v‖ + ‖g v • fderiv ℝ (cutoff n) v‖ := norm_add_le _ _
    _ = |cutoff n v - 1| * ‖fderiv ℝ g v‖ + |g v| * ‖fderiv ℝ (cutoff n) v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖fderiv ℝ g v‖ + |g v| * B := by gcongr; exact hB n v
    _ = _ := by ring

/-! ### Convergence -/

/-- **Dominated convergence with eventually vanishing integrands.** -/
theorem tendsto_integral_of_eventually_zero {F : ℕ → Vel d → ℝ} {Φ : Vel d → ℝ}
    (hΦ : Integrable Φ) (hF : ∀ n, AEStronglyMeasurable (F n)) (hb : ∀ n v, |F n v| ≤ Φ v)
    (h0 : ∀ v, ∀ᶠ n in atTop, F n v = 0) :
    Tendsto (fun n => ∫ v, F n v) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence Φ hF hΦ
    (fun n => Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hb n v)
    (Eventually.of_forall fun v => tendsto_const_nhds.congr' (by
      filter_upwards [h0 v] with n hn; rw [hn]))
  simpa using h

/-- `∫ (χₙ − 1) g h → 0` when `g h ∈ L¹` and `g` is continuous. -/
theorem tendsto_integral_cutoffErr_mul {g h : Vel d → ℝ} (hgc : Continuous g)
    (hhm : AEStronglyMeasurable h) (hgh : Integrable fun v => g v * h v) :
    Tendsto (fun n => ∫ v, cutoffErr n g v * h v) atTop (𝓝 0) := by
  refine tendsto_integral_of_eventually_zero hgh.abs (fun n => ?_) (fun n v => ?_) (fun v => ?_)
  · exact ((((contDiff_cutoff n).continuous.sub continuous_const).mul
      hgc).aestronglyMeasurable).mul hhm
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_cutoffErr_le n g v) (abs_nonneg _)
  · filter_upwards [cutoffErr_eventually_zero g v] with n hn
    rw [hn.self_of_nhds, zero_mul]

/-- `∫ |(χₙ − 1) g|² → 0` for continuous `g ∈ L²`. -/
theorem tendsto_integral_cutoffErr_sq {g : Vel d → ℝ} (hgc : Continuous g)
    (hg : Integrable fun v => g v ^ 2) :
    Tendsto (fun n => ∫ v, cutoffErr n g v ^ 2) atTop (𝓝 0) := by
  refine tendsto_integral_of_eventually_zero hg (fun n => ?_) (fun n v => ?_) (fun v => ?_)
  · exact ((((contDiff_cutoff n).continuous.sub continuous_const).mul hgc).pow
      2).aestronglyMeasurable
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (g v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutoffErr_le n g v) 2
  · filter_upwards [cutoffErr_eventually_zero g v] with n hn
    rw [hn.self_of_nhds]; ring

/-- The weighted `H¹` integrand of the error. -/
def cutoffErrH1 (p : ℝ) (n : ℕ) (g : Vel d → ℝ) (v : Vel d) : ℝ :=
  (1 + ‖v‖) ^ p * (cutoffErr n g v ^ 2 + ‖fderiv ℝ (cutoffErr n g) v‖ ^ 2)

/-- The dominating function for `cutoffErrH1`. -/
theorem cutoffErrH1_le {B : ℝ} (hB : ∀ (n : ℕ) (v : Vel d), ‖fderiv ℝ (cutoff n) v‖ ≤ B)
    {p : ℝ} (n : ℕ) {g : Vel d → ℝ} (hg : Differentiable ℝ g) (v : Vel d) :
    cutoffErrH1 p n g v ≤ (1 + 2 * B ^ 2) * ((1 + ‖v‖) ^ p * g v ^ 2) +
      2 * ((1 + ‖v‖) ^ p * ‖fderiv ℝ g v‖ ^ 2) := by
  have hw : 0 ≤ (1 + ‖v‖) ^ p := by positivity
  have h1 : cutoffErr n g v ^ 2 ≤ g v ^ 2 := by
    rw [← sq_abs, ← sq_abs (g v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutoffErr_le n g v) 2
  have h2 := norm_fderiv_cutoffErr_le hB n hg v
  have h2' : ‖fderiv ℝ (cutoffErr n g) v‖ ^ 2 ≤ 2 * ‖fderiv ℝ g v‖ ^ 2 + 2 * B ^ 2 * g v ^ 2 := by
    have h3 : ‖fderiv ℝ (cutoffErr n g) v‖ ^ 2 ≤ (‖fderiv ℝ g v‖ + B * |g v|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (‖fderiv ℝ g v‖ + B * |g v|) ^ 2 ≤ 2 * ‖fderiv ℝ g v‖ ^ 2 + 2 * B ^ 2 * g v ^ 2 := by
      have := sq_nonneg (‖fderiv ℝ g v‖ - B * |g v|)
      have e : (B * |g v|) ^ 2 = B ^ 2 * g v ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith
    linarith
  rw [cutoffErrH1]
  calc (1 + ‖v‖) ^ p * (cutoffErr n g v ^ 2 + ‖fderiv ℝ (cutoffErr n g) v‖ ^ 2)
      ≤ (1 + ‖v‖) ^ p * (g v ^ 2 + (2 * ‖fderiv ℝ g v‖ ^ 2 + 2 * B ^ 2 * g v ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- If `g` is continuously differentiable, then `cutoffErrH1 p n g` is continuous. -/
theorem continuous_cutoffErrH1 {p : ℝ} (n : ℕ) {g : Vel d → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (cutoffErrH1 p n g) := by
  have he := contDiff_cutoffErr (m := 1) n hg
  exact ((continuous_const.add continuous_norm).rpow_const fun v =>
    Or.inl (by positivity : (1 : ℝ) + ‖v‖ ≠ 0)).mul
    ((he.continuous.pow 2).add ((he.continuous_fderiv one_ne_zero).norm.pow 2))

/-- If `0 ≤ p`, then `cutoffErrH1 p n g` is integrable. -/
theorem integrable_cutoffErrH1 (g : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    Integrable (cutoffErrH1 p n g) := by
  obtain ⟨B, -, hB⟩ := exists_norm_fderiv_cutoff_le (d := d)
  obtain ⟨i1, i2⟩ := integrable_weight_mul_sq_and_sq_schwartz g hp
  refine ((i1.const_mul (1 + 2 * B ^ 2)).add (i2.const_mul 2)).mono'
    (continuous_cutoffErrH1 n (g.smooth 1)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have h0 : 0 ≤ cutoffErrH1 p n g v := by rw [cutoffErrH1]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact cutoffErrH1_le hB n g.differentiable v

/-- **Weighted `H¹` convergence of the cutoff approximation** for Schwartz `g`:
`∫ (1 + |v|)^p (|(χₙ − 1)g|² + |∇((χₙ − 1)g)|²) → 0`. -/
theorem tendsto_integral_weight_cutoffErr (g : 𝓢(Vel d, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun n => ∫ v, cutoffErrH1 p n g v) atTop (𝓝 0) := by
  obtain ⟨B, -, hB⟩ := exists_norm_fderiv_cutoff_le (d := d)
  obtain ⟨i1, i2⟩ := integrable_weight_mul_sq_and_sq_schwartz g hp
  refine tendsto_integral_of_eventually_zero ((i1.const_mul (1 + 2 * B ^ 2)).add (i2.const_mul 2))
    (fun n => (continuous_cutoffErrH1 n (g.smooth 1)).aestronglyMeasurable) (fun n v => ?_)
    (fun v => ?_)
  · have h0 : 0 ≤ cutoffErrH1 p n g v := by rw [cutoffErrH1]; positivity
    rw [abs_of_nonneg h0]
    exact cutoffErrH1_le hB n g.differentiable v
  · filter_upwards [cutoffErr_eventually_zero g v] with n hn
    have hn' : cutoffErr n g =ᶠ[𝓝 v] fun _ => (0 : ℝ) := hn
    have hf : fderiv ℝ (cutoffErr n g) v = 0 := by
      rw [hn'.fderiv_eq]; exact fderiv_const_apply _
    rw [cutoffErrH1, hn'.eq_of_nhds, hf]; simp

end KineticTheory.Landau

end

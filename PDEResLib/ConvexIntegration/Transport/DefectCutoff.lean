import PDEResLib.ConvexIntegration.Transport.SmoothFamilies
import PDEResLib.ConvexIntegration.Torus.LpTools
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The cutoff `ψ` of the defect size (equation (54))

For a smooth periodic defect field `R₀` and `δ > 0`, a `DefectCutoff R₀ δ` is a smooth
`ψ : ℝ → [0, 1]` such that

* `ψ(t) ≠ 0 ⇒ ‖R₀(t)‖_{L¹} ≥ m` for a fixed `m > 0` (so the perturbation is only switched on where
  the defect is not small — this is what allows the error terms of (39a) to be absorbed);
* `ψ(t) ≠ 1 ⇒ ‖R₀(t)‖_{L¹} ≤ δ/4` (the estimate `‖R_ψ(t)‖_{L¹} ≤ δ/4` of Lemma 6.3);
* `R₀(t) = 0 ⇒ ψ = 0` near `t` (the exact-preservation clause of Proposition 4.1).

The paper defines `ψ` through `‖R₀(t)‖_{L¹}` itself, which is not smooth in `t`; we use the
smooth surrogate `g(t) = ∫ Σⱼ (√(ε² + R₀,ⱼ(t, x)²) − ε) dx`, which satisfies
`‖R₀(t)‖_{L¹} − ε ≤ g(t) ≤ d ‖R₀(t)‖_{L¹}` (`exists_defectCutoff`).
-/

open MeasureTheory Set Filter Topology Torus
open scoped ENNReal ContDiff

namespace ConvexIntegration

variable {d : ℕ}

/-- The cutoff of the defect size. -/
structure DefectCutoff (R₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (δ : ℝ) where
  /-- the cutoff -/
  ψ : ℝ → ℝ
  /-- `ψ` is smooth. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- For every `t`, `ψ t` is nonnegative. -/
  nonneg : ∀ t, 0 ≤ ψ t
  /-- For every `t`, `ψ t` is bounded above by `1`. -/
  le_one : ∀ t, ψ t ≤ 1
  /-- the lower bound of the defect where the perturbation is active -/
  m : ℝ
  /-- `m` is positive. -/
  m_pos : 0 < m
  /-- For every `t`, if `ψ t` is nonzero, then `m` is bounded above by `(eLpNorm (R₀ t) 1 (vol
  (Fin d))).toReal`. -/
  lower : ∀ t, ψ t ≠ 0 → m ≤ (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal
  /-- For every `t`, if `ψ t` differs from `1`, then `(eLpNorm (R₀ t) 1 (vol (Fin d))).toReal` is
  bounded above by `δ / 4`. -/
  upper : ∀ t, ψ t ≠ 1 → (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal ≤ δ / 4
  /-- For every `t`, if `R₀ t` vanishes, then eventually along `𝓝 t` in the variable `s`, `ψ s`
  vanishes. -/
  eventually_zero : ∀ t, R₀ t = 0 → ∀ᶠ s in 𝓝 t, ψ s = 0

namespace DefectCutoff

variable {R₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ} {δ : ℝ} (ψ : DefectCutoff R₀ δ)

/-- If `R₀ t = 0`, then `ψ.ψ t` vanishes. -/
theorem eq_zero_of_R₀ {t : ℝ} (h : R₀ t = 0) : ψ.ψ t = 0 := (ψ.eventually_zero t h).self_of_nhds

/-- If `R₀ t = 0`, then the derivative of `ψ.ψ` at `t` vanishes. -/
theorem deriv_eq_zero_of_R₀ {t : ℝ} (h : R₀ t = 0) : deriv ψ.ψ t = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (ψ.eventually_zero t h), deriv_const]

/-- The absolute value of `ψ.ψ t` is bounded above by `1`. -/
theorem abs_le_one (t : ℝ) : |ψ.ψ t| ≤ 1 := abs_le.2 ⟨by linarith [ψ.nonneg t], ψ.le_one t⟩

/-- `‖(1 − ψ²) R₀(t)‖_{L¹}`-type bound: `(1 − ψ(t)²) ‖R₀(t)‖_{L¹} ≤ δ/4`. -/
theorem one_sub_sq_mul_le (hδ : 0 < δ) (t : ℝ) :
    (1 - ψ.ψ t ^ 2) * (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal ≤ δ / 4 := by
  have h0 := ψ.nonneg t
  have h1 := ψ.le_one t
  have hN : 0 ≤ (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal := ENNReal.toReal_nonneg
  by_cases hψ : ψ.ψ t = 1
  · rw [hψ]; norm_num; linarith
  · have hu := ψ.upper t hψ
    have : 0 ≤ 1 - ψ.ψ t ^ 2 := by nlinarith
    have : 1 - ψ.ψ t ^ 2 ≤ 1 := by nlinarith
    nlinarith

end DefectCutoff

/-! ### Construction -/

section construction

/-- `h_ε(a) = √(ε² + a²) − ε`, a smooth version of `|a|`. -/
noncomputable def sabs (ε a : ℝ) : ℝ := Real.sqrt (ε ^ 2 + a ^ 2) - ε

/-- If `0 ≤ ε`, then `sabs ε a` is nonnegative. -/
theorem sabs_nonneg {ε : ℝ} (_hε : 0 ≤ ε) (a : ℝ) : 0 ≤ sabs ε a := by
  unfold sabs
  have : ε ≤ Real.sqrt (ε ^ 2 + a ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  linarith

/-- If `0 ≤ ε`, then `sabs ε a` is bounded above by the absolute value of `a`. -/
theorem sabs_le {ε : ℝ} (_hε : 0 ≤ ε) (a : ℝ) : sabs ε a ≤ |a| := by
  unfold sabs
  have : Real.sqrt (ε ^ 2 + a ^ 2) ≤ ε + |a| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs a, abs_nonneg a]
  linarith

/-- `|a| - ε` is bounded above by `sabs ε a`. -/
theorem abs_sub_le_sabs (ε a : ℝ) : |a| - ε ≤ sabs ε a := by
  unfold sabs
  have : |a| ≤ Real.sqrt (ε ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  linarith

/-- If `0 < ε`, then `sabs ε` is smooth. -/
theorem contDiff_sabs {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (sabs ε) := by
  unfold sabs
  refine ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun a => ?_).sub contDiff_const
  positivity

/-- `‖v‖ − ε ≤ Σⱼ h_ε(vⱼ) ≤ d ‖v‖`. -/
theorem norm_sub_le_sum_sabs {ε : ℝ} (hε : 0 ≤ ε) (v : Fin d → ℝ) :
    ‖v‖ - ε ≤ ∑ j, sabs ε (v j) := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · have : ‖v‖ = 0 := by simp [Subsingleton.elim v 0]
    rw [this]; simp; linarith
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
      Finset.univ_nonempty
    have hnorm : ‖v‖ = |v j₀| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_)
        (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j₀)
      rw [Real.norm_eq_abs]; exact hj₀ j (Finset.mem_univ j)
    rw [hnorm]
    calc |v j₀| - ε ≤ sabs ε (v j₀) := abs_sub_le_sabs ε _
      _ ≤ ∑ j, sabs ε (v j) := Finset.single_le_sum (f := fun j => sabs ε (v j))
          (fun j _ => sabs_nonneg hε _) (Finset.mem_univ j₀)

/-- If `0 ≤ ε`, then `∑ j, sabs ε (v j)` is bounded above by `d * ‖v‖`. -/
theorem sum_sabs_le {ε : ℝ} (hε : 0 ≤ ε) (v : Fin d → ℝ) : ∑ j, sabs ε (v j) ≤ d * ‖v‖ := by
  calc ∑ j, sabs ε (v j) ≤ ∑ _j : Fin d, ‖v‖ := Finset.sum_le_sum fun j _ =>
        (sabs_le hε _).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j)
    _ = d * ‖v‖ := by simp

variable {R₀ : ℝ → (Fin d → ℝ) → Fin d → ℝ}

/-- `‖R₀(t)‖_{L¹} = ∫ ‖R₀(t, x)‖ dx`. -/
theorem toReal_eLpNorm_one (hR : IsSmoothPeriodic R₀) (t : ℝ) :
    (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal = ∫ x, ‖R₀ t x‖ ∂(vol (Fin d)) := by
  rw [← eLpNorm_norm _ (hR.continuous_slice t).aestronglyMeasurable,
    Torus.eLpNorm_one_eq (hR.continuous_slice t).norm,
    ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]
  simp

/-- **Existence of the cutoff.** -/
theorem exists_defectCutoff (hR : IsSmoothPeriodic R₀) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (DefectCutoff R₀ δ) := by
  set ε : ℝ := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  set a : ℝ := δ / 16 with ha
  set b : ℝ := δ / 8 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  -- the smooth surrogate `g` of `‖R₀(t)‖_{L¹}`
  set H : ℝ → (Fin d → ℝ) → ℝ := fun t x => ∑ j, sabs ε (R₀ t x j) with hH
  have hHs : IsSmoothPeriodic H :=
    IsSmoothPeriodic.sum Finset.univ fun j _ =>
      ⟨(contDiff_sabs hε0).comp (hR.apply j).contDiff, fun t => ((hR.apply j).periodic t).comp' _⟩
  set g : ℝ → ℝ := fun t => ∫ x, H t x ∂(vol (Fin d)) with hg
  have hgs : ContDiff ℝ ∞ g := hHs.contDiff_integral
  set N : ℝ → ℝ := fun t => (eLpNorm (R₀ t) 1 (vol (Fin d))).toReal with hN
  have hint : ∀ t, Integrable (fun x => ‖R₀ t x‖) (vol (Fin d)) := fun t =>
    integrable_vol_of_continuous (hR.continuous_slice t).norm
  have hintH : ∀ t, Integrable (H t) (vol (Fin d)) := fun t =>
    integrable_vol_of_continuous (hHs.continuous_slice t)
  have hlow : ∀ t, N t - ε ≤ g t := by
    intro t
    have h1 : ∫ x, (‖R₀ t x‖ - ε) ∂(vol (Fin d)) ≤ g t :=
      integral_mono ((hint t).sub (integrable_const ε)) (hintH t) fun x =>
        norm_sub_le_sum_sabs hε0.le (R₀ t x)
    rw [integral_sub (hint t) (integrable_const ε), integral_const, ← toReal_eLpNorm_one hR t]
      at h1
    simpa [Measure.real, vol_univ] using h1
  have hup : ∀ t, g t ≤ d * N t := by
    intro t
    have h1 : g t ≤ ∫ x, (d : ℝ) * ‖R₀ t x‖ ∂(vol (Fin d)) :=
      integral_mono (hintH t) ((hint t).const_mul _) fun x => sum_sabs_le hε0.le (R₀ t x)
    rwa [integral_const_mul, ← toReal_eLpNorm_one hR t] at h1
  -- the cutoff
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition ((g t - a) / (b - a)) with hψ
  have hba : 0 < b - a := by linarith
  refine ⟨⟨ψ, Real.smoothTransition.contDiff.comp ((hgs.sub contDiff_const).div_const _),
    fun t => Real.smoothTransition.nonneg _, fun t => Real.smoothTransition.le_one _,
    a / (d + 1), by positivity, ?_, ?_, ?_⟩⟩
  · -- lower bound
    intro t ht
    have hpos : 0 < (g t - a) / (b - a) := by
      by_contra hc
      push Not at hc
      exact ht (Real.smoothTransition.zero_of_nonpos hc)
    have hga : a < g t := by
      have := (div_pos_iff_of_pos_right hba).1 hpos
      linarith
    have hNt : 0 ≤ N t := ENNReal.toReal_nonneg
    have h1 := hup t
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · -- upper bound
    intro t ht
    have hlt : (g t - a) / (b - a) < 1 := by
      by_contra hc
      push Not at hc
      exact ht (Real.smoothTransition.one_of_one_le hc)
    have hgb : g t < b := by
      rw [div_lt_one hba] at hlt
      linarith
    have := hlow t
    show N t ≤ δ / 4
    linarith
  · -- vanishing near the zeros of `R₀`
    intro t ht
    have hg0 : g t = 0 := by
      simp [hg, hH, ht, sabs, Real.sqrt_sq hε0.le]
    have hcont : ContinuousAt g t := hgs.continuous.continuousAt
    have hev : ∀ᶠ s in 𝓝 t, g s < a := hcont.eventually (gt_mem_nhds (by rw [hg0]; positivity))
    filter_upwards [hev] with s hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hba.le)

end construction

end ConvexIntegration

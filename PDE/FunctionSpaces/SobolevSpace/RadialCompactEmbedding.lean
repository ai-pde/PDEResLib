import PDE.Inequalities.RellichKondrachovBall
import PDE.Inequalities.LionsVanishingLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ingredients of the compact radial embedding `H¹_rad(ℝᵈ) ↪ L^q(ℝᵈ)`

The compactness of `H¹_rad(ℝᵈ) ↪ L^q(ℝᵈ)`, `2 < q < 2*` (Strauss; Problem 1334) rests on

1. the **Strauss radial lemma** `|u(x)| ≤ C_d |x|^{−(d−1)/2} ‖u‖₂^{1/2} ‖∇u‖₂^{1/2}`, whose
   one-dimensional core for a smooth compactly supported profile `U` is
   `U(r)² ≤ 2 ∫_r^∞ |U||U'| ≤ 2 r^{1−d} ∫_r^∞ |U||U'| s^{d−1} ds`
   (`Sobolev.sq_le_two_mul_integral_abs_mul_abs_deriv`, `Sobolev.sq_le_two_mul_inv_pow_mul_integral`);
2. the **uniform tail estimate**: a pointwise decay `|u(x)| ≤ K |x|^{−β}` for `|x| ≥ R` gives
   `∫_{|x| ≥ R} |u|^q ≤ (K R^{−β})^{q−2} ∫ |u|²` (`Sobolev.lintegral_tail_le_of_decay`, stated for
   an arbitrary "radius" function `ρ`);
3. **Rellich–Kondrachov in `L^q`** on the sup-norm unit ball `B = (-1,1)ᵈ`, `d ≥ 3`, `2 ≤ q < 2*`:
   every bounded sequence in `H¹(B)` has a subsequence converging strongly in `L^q(B)`
   (`Sobolev.rellich_kondrachov_ball_Lq`, `Sobolev.rellich_kondrachov_ball_Lq_tendsto`). Proof:
   the `L²`-compactness `Sobolev.rellich_kondrachov_ball`, the `L^{2*}(B)`-bound obtained from the
   extension operator and the Sobolev embedding on `ℝᵈ`, and `L^q` interpolation between `L²` and
   `L^{2*}`;
4. the diagonal argument over the balls `B(0, m)` and the ball/complement splitting.

This file provides items 1–3 (item 1 for smooth profiles only).
-/

open MeasureTheory ENNReal Filter Topology Set

namespace Sobolev

/-! ### The tail estimate from pointwise decay -/

/-- **Tail estimate from pointwise decay.** If `|u x| ≤ K ρ(x)^{−β}` whenever `ρ x ≥ R` (`K ≥ 0`,
`R > 0`, `β ≥ 0`) and `q ≥ 2`, then `∫_{ρ ≥ R} |u|^q ≤ (K R^{−β})^{q−2} ∫ |u|²`. -/
theorem lintegral_tail_le_of_decay {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u ρ : α → ℝ} (hρ : Measurable ρ) {K R β q : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hβ : 0 ≤ β)
    (hq : 2 ≤ q) (hdecay : ∀ x, R ≤ ρ x → |u x| ≤ K * ρ x ^ (-β)) :
    ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hs : MeasurableSet {x | R ≤ ρ x} := measurableSet_le measurable_const hρ
  have hpt : ∀ x, R ≤ ρ x →
      ‖u x‖ₑ ^ q ≤ ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) := by
    intro x hx
    have hρx : 0 < ρ x := hR.trans_le hx
    have h1 : ρ x ^ (-β) ≤ R ^ (-β) := Real.rpow_le_rpow_of_nonpos hR hx (by linarith)
    have h2 : |u x| ≤ K * R ^ (-β) :=
      (hdecay x hx).trans (mul_le_mul_of_nonneg_left h1 hK)
    have h3 : ‖u x‖ₑ ≤ ENNReal.ofReal (K * R ^ (-β)) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal h2
    calc ‖u x‖ₑ ^ q = ‖u x‖ₑ ^ ((q - 2) + 2) := by ring_nf
      _ = ‖u x‖ₑ ^ (q - 2) * ‖u x‖ₑ ^ (2 : ℝ) :=
          ENNReal.rpow_add_of_nonneg (x := ‖u x‖ₑ) (q - 2) 2 (by linarith) (by norm_num)
      _ ≤ ENNReal.ofReal (K * R ^ (-β)) ^ (q - 2) * ‖u x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow h3 (by linarith)) le_rfl
      _ = ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
  calc ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ q ∂μ
      ≤ ∫⁻ x in {x | R ≤ ρ x}, ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hs]
        exact ae_of_all _ hpt
    _ = ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x in {x | R ≤ ρ x}, ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((K * R ^ (-β)) ^ (q - 2)) * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono_set (subset_univ _) |>.trans (by
          rw [Measure.restrict_univ]))

/-! ### The one-dimensional Strauss inequality -/

/-- **Strauss' one-dimensional inequality** for a `C¹` compactly supported profile:
`U(r)² ≤ 2 ∫_r^∞ |U(s)| |U'(s)| ds`. -/
theorem sq_le_two_mul_integral_abs_mul_abs_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hUc : HasCompactSupport U) (r : ℝ) :
    U r ^ 2 ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := by
  obtain ⟨R₀, hR₀⟩ := hUc.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ r + 1 with hRdef
  have hrR : r ≤ R := by
    have := le_max_right R₀ r
    linarith
  have hUR : U R = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have h1 := le_max_left R₀ r
    have h2 : R₀ + 1 ≤ R := by linarith
    have h3 : |R| ≥ R := le_abs_self R
    linarith
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hderiv : ∀ s, HasDerivAt (fun s ↦ U s ^ 2) (2 * U s * deriv U s) s := by
    intro s
    have h := (hUd s).hasDerivAt.pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h
  have hcont : Continuous fun s ↦ 2 * U s * deriv U s :=
    (continuous_const.mul hU.continuous).mul (hU.continuous_deriv le_rfl)
  have hcs : HasCompactSupport fun s ↦ 2 * U s * deriv U s :=
    (hUc.mul_left).mul_right
  have hint : Integrable fun s ↦ 2 * U s * deriv U s := hcont.integrable_of_hasCompactSupport hcs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := R)
    (fun s _ ↦ hderiv s) hint.intervalIntegrable
  rw [hUR] at hftc
  -- `U(r)² = −∫_r^R 2 U U'`
  have h1 : U r ^ 2 = -∫ s in r..R, 2 * U s * deriv U s := by
    rw [hftc]
    ring
  have hcont' : Continuous fun s ↦ |U s| * |deriv U s| :=
    (hU.continuous.abs).mul (hU.continuous_deriv le_rfl).abs
  have hcs' : HasCompactSupport fun s ↦ |U s| * |deriv U s| := by
    have : (fun s ↦ |U s| * |deriv U s|) = fun s ↦ |U s * deriv U s| := by
      funext s; rw [abs_mul]
    rw [this]
    exact (hUc.mul_right).abs
  have hint' : Integrable fun s ↦ |U s| * |deriv U s| :=
    hcont'.integrable_of_hasCompactSupport hcs'
  calc U r ^ 2 = -∫ s in r..R, 2 * U s * deriv U s := h1
    _ ≤ |∫ s in r..R, 2 * U s * deriv U s| := neg_le_abs _
    _ = ‖∫ s in r..R, 2 * U s * deriv U s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in r..R, ‖2 * U s * deriv U s‖ := intervalIntegral.norm_integral_le_integral_norm hrR
    _ = ∫ s in r..R, 2 * (|U s| * |deriv U s|) := by
        congr 1
        funext s
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        ring
    _ = 2 * ∫ s in Ioc r R, |U s| * |deriv U s| := by
        rw [intervalIntegral.integral_of_le hrR, integral_const_mul]
    _ ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact setIntegral_mono_set hint'.integrableOn
          (ae_of_all _ fun s ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (ae_of_all _ fun s hs ↦ hs.1)

/-- **Strauss' one-dimensional inequality, weighted form**: for `r > 0` and `d ≥ 1`,
`U(r)² ≤ 2 r^{1−d} ∫_r^∞ |U(s)| |U'(s)| s^{d−1} ds`. -/
theorem sq_le_two_mul_inv_pow_mul_integral {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hUc : HasCompactSupport U) {r : ℝ} (hr : 0 < r) (d : ℕ) :
    U r ^ 2 ≤ 2 * (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by
  have h1 := sq_le_two_mul_integral_abs_mul_abs_deriv hU hUc r
  have hrp : 0 < r ^ (d - 1) := pow_pos hr _
  have hcont : Continuous fun s ↦ |U s| * |deriv U s| * s ^ (d - 1) :=
    ((hU.continuous.abs).mul (hU.continuous_deriv le_rfl).abs).mul (continuous_pow _)
  have hcs : HasCompactSupport fun s ↦ |U s| * |deriv U s| * s ^ (d - 1) := by
    have : (fun s ↦ |U s| * |deriv U s| * s ^ (d - 1)) =
        fun s ↦ |U s| * (|deriv U s| * s ^ (d - 1)) := by
      funext s; ring
    rw [this]
    exact (hUc.abs).mul_right
  have hint : Integrable fun s ↦ |U s| * |deriv U s| * s ^ (d - 1) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hcont0 : Continuous fun s ↦ |U s| * |deriv U s| :=
    (hU.continuous.abs).mul (hU.continuous_deriv le_rfl).abs
  have hcs0 : HasCompactSupport fun s ↦ |U s| * |deriv U s| := by
    have : (fun s ↦ |U s| * |deriv U s|) = fun s ↦ |U s * deriv U s| := by
      funext s; rw [abs_mul]
    rw [this]
    exact (hUc.mul_right).abs
  have hint0 : Integrable fun s ↦ |U s| * |deriv U s| :=
    hcont0.integrable_of_hasCompactSupport hcs0
  have h2 : ∫ s in Ioi r, |U s| * |deriv U s| ≤
      (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint0.integrableOn (hint.const_mul _).integrableOn
      measurableSet_Ioi fun s hs ↦ ?_
    · have hs' : r ≤ s := le_of_lt hs
      have hpow : r ^ (d - 1) ≤ s ^ (d - 1) := pow_le_pow_left₀ hr.le hs' _
      have hnn : 0 ≤ |U s| * |deriv U s| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      calc |U s| * |deriv U s| = |U s| * |deriv U s| * (r ^ (d - 1) * (r ^ (d - 1))⁻¹) := by
            rw [mul_inv_cancel₀ hrp.ne', mul_one]
        _ ≤ |U s| * |deriv U s| * (s ^ (d - 1) * (r ^ (d - 1))⁻¹) := by
            gcongr
        _ = (r ^ (d - 1))⁻¹ * (|U s| * |deriv U s| * s ^ (d - 1)) := by ring
  calc U r ^ 2 ≤ 2 * ∫ s in Ioi r, |U s| * |deriv U s| := h1
    _ ≤ 2 * ((r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1)) := by gcongr
    _ = 2 * (r ^ (d - 1))⁻¹ * ∫ s in Ioi r, |U s| * |deriv U s| * s ^ (d - 1) := by ring

/-! ### Rellich–Kondrachov in `L^q` on the unit ball -/

variable {d : ℕ+}

/-- **Rellich–Kondrachov in `L^q`, Cauchy form**: for `d ≥ 3`, `2 ≤ q < 2*`, every bounded sequence
in `H¹(B)`, `B = (-1,1)ᵈ`, has a subsequence that is Cauchy in `L^q(B)`. -/
theorem rellich_kondrachov_ball_Lq (hd : (2 : ℝ) < d) {q : ℝ} (hq2 : 2 ≤ q)
    (hq : q < Inequalities.sobolevConjugate d 2)
    (u : ℕ → HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      Tendsto (fun jk : ℕ × ℕ ↦
        eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
          (ENNReal.ofReal q) (μU d (Metric.ball 0 1))) atTop (𝓝 0) := by
  set B := Metric.ball (0 : Fin d → ℝ) 1 with hBdef
  obtain ⟨m, a, hm, ha⟩ := rellich_kondrachov_ball u hbdd
  refine ⟨m, hm, ?_⟩
  -- the `L²` differences tend to zero (Cauchy)
  have hc2 : Tendsto (fun jk : ℕ × ℕ ↦
      eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ)) 2 (μU d B))
      atTop (𝓝 0) := by
    have hcs := ha.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hcs
    have heq : ∀ jk : ℕ × ℕ, dist (WkpU.toLp (u (m jk.1))) (WkpU.toLp (u (m jk.2))) =
        (eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ)) 2
          (μU d B)).toReal := by
      intro jk
      rw [WkpU.dist_toLp_eq]
      congr 1
      exact eLpNorm_congr_ae (WkpU.coeFn_sub' _ _)
    simp_rw [heq] at hcs
    have hne : ∀ jk : ℕ × ℕ,
        eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ)) 2 (μU d B) ≠ ⊤ :=
      fun jk ↦ ((WkpU.memLp (u (m jk.1))).sub (WkpU.memLp (u (m jk.2)))).eLpNorm_ne_top
    have := (ENNReal.tendsto_toReal_iff hne ENNReal.zero_ne_top).mp (by simpa using hcs)
    exact this
  -- the `L^{2*}` bound of the differences via the extension operator
  obtain ⟨CE, hCE0, hE⟩ := exists_extension_ball (d := d) (p := 2)
  choose E hE_ae hE_zero hE_norm using hE
  obtain ⟨C₁, hC₁, hgns⟩ := Inequalities.exists_bound_eLpNorm_sobolevConjugate_of_H1 (d := d) hd
  set B₀ : ℝ≥0∞ := C₁ * ENNReal.ofReal (2 * CE * C) with hB₀def
  have hB₀ : B₀ ≠ ⊤ := ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top
  have hbound : ∀ jk : ℕ × ℕ,
      eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
        (ENNReal.ofReal (Inequalities.sobolevConjugate d 2)) (μU d B) ≤ B₀ := by
    intro jk
    set v := E (u (m jk.1)) - E (u (m jk.2)) with hvdef
    have hv_ae : ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
        =ᵐ[μU d B] (v : (Fin d → ℝ) → ℝ) := by
      filter_upwards [hE_ae (u (m jk.1)), hE_ae (u (m jk.2)),
        ae_mono (Measure.restrict_mono (subset_univ B) le_rfl)
          (WkpU.coeFn_sub' (E (u (m jk.1))) (E (u (m jk.2))))] with x h1 h2 h3
      have h3' : (v : (Fin d → ℝ) → ℝ) x =
          (E (u (m jk.1)) : (Fin d → ℝ) → ℝ) x - (E (u (m jk.2)) : (Fin d → ℝ) → ℝ) x := h3
      show (u (m jk.1) : (Fin d → ℝ) → ℝ) x - (u (m jk.2) : (Fin d → ℝ) → ℝ) x =
        (v : (Fin d → ℝ) → ℝ) x
      rw [h3', h1, h2]
    have hvnorm : ‖v‖ ≤ 2 * CE * C := by
      calc ‖v‖ ≤ ‖E (u (m jk.1))‖ + ‖E (u (m jk.2))‖ := norm_sub_le _ _
        _ ≤ CE * ‖u (m jk.1)‖ + CE * ‖u (m jk.2)‖ := add_le_add (hE_norm _) (hE_norm _)
        _ ≤ CE * C + CE * C :=
            add_le_add (mul_le_mul_of_nonneg_left (hbdd _) hCE0)
              (mul_le_mul_of_nonneg_left (hbdd _) hCE0)
        _ = 2 * CE * C := by ring
    calc eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
          (ENNReal.ofReal (Inequalities.sobolevConjugate d 2)) (μU d B)
        = eLpNorm (v : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
            (μU d B) := eLpNorm_congr_ae hv_ae
      _ ≤ eLpNorm (v : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
            (μU d univ) := eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ B) le_rfl)
      _ ≤ C₁ * ENNReal.ofReal ‖v‖ := hgns v
      _ ≤ B₀ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hvnorm)
  -- interpolation between `L²` and `L^{2*}`
  set s : ℝ := Inequalities.sobolevConjugate d 2 with hsdef
  have hs2 : 2 < s := Inequalities.lt_sobolevConjugate (by norm_num) hd
  have hspos : 0 < s := by linarith
  have hqpos : 0 < q := by linarith
  set θ : ℝ := (1 / q - 1 / s) / (1 / 2 - 1 / s) with hθdef
  have hden : 0 < 1 / 2 - 1 / s := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by norm_num) hs2
  have hnum : 0 < 1 / q - 1 / s := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hqpos hq
  have hθ0 : 0 < θ := div_pos hnum hden
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one hden]
    have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hrel : 1 / q = θ / 2 + (1 - θ) / s := by
    have hθm : θ * (1 / 2 - 1 / s) = 1 / q - 1 / s := by
      rw [hθdef]
      exact div_mul_cancel₀ _ hden.ne'
    have : θ / 2 + (1 - θ) / s = θ * (1 / 2 - 1 / s) + 1 / s := by ring
    rw [this, hθm]
    ring
  have hmeas : ∀ jk : ℕ × ℕ, AEStronglyMeasurable
      ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ)) (μU d B) :=
    fun jk ↦ (WkpU.aestronglyMeasurable (u (m jk.1))).sub (WkpU.aestronglyMeasurable (u (m jk.2)))
  have := Inequalities.tendsto_eLpNorm_zero_of_interpolate (l := atTop) hmeas
    (by norm_num : (0 : ℝ) < 2) hspos hqpos hθ0 hθ1 hrel hB₀ hbound (by
      rw [ENNReal.ofReal_ofNat]
      exact hc2)
  exact this

/-- **Rellich–Kondrachov in `L^q`**: for `d ≥ 3`, `2 ≤ q < 2*`, every bounded sequence in `H¹(B)`,
`B = (-1,1)ᵈ`, has a subsequence converging strongly in `L^q(B)` to some `a ∈ L^q(B)`. -/
theorem rellich_kondrachov_ball_Lq_tendsto (hd : (2 : ℝ) < d) {q : ℝ} (hq2 : 2 ≤ q)
    (hq : q < Inequalities.sobolevConjugate d 2)
    (u : ℕ → HkU d 1 (Metric.ball (0 : Fin d → ℝ) 1) Metric.isOpen_ball)
    {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ a : (Fin d → ℝ) → ℝ,
      MemLp a (ENNReal.ofReal q) (μU d (Metric.ball 0 1)) ∧
      Tendsto (fun j ↦ eLpNorm ((u (m j) : (Fin d → ℝ) → ℝ) - a) (ENNReal.ofReal q)
        (μU d (Metric.ball 0 1))) atTop (𝓝 0) := by
  set B := Metric.ball (0 : Fin d → ℝ) 1 with hBdef
  obtain ⟨m, hm, hcauchy⟩ := rellich_kondrachov_ball_Lq hd hq2 hq u hbdd
  -- each `u n` lies in `L^q(B)`
  haveI : IsFiniteMeasure (μU d B) := ⟨measure_lt_top_of_isBounded Metric.isBounded_ball⟩
  haveI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨CE, hCE0, hE⟩ := exists_extension_ball (d := d) (p := 2)
  obtain ⟨C₁, hC₁, hgns⟩ := Inequalities.exists_bound_eLpNorm_sobolevConjugate_of_H1 (d := d) hd
  have hmem : ∀ n, MemLp (u n : (Fin d → ℝ) → ℝ) (ENNReal.ofReal q) (μU d B) := by
    intro n
    obtain ⟨v, hv_ae, -, -⟩ := hE (u n)
    have hs : MemLp (u n : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (Inequalities.sobolevConjugate d 2))
        (μU d B) := by
      refine (memLp_iff_eLpNorm_of_ne_zero ?_).2 ?_
      · simpa using (by linarith : (0 : ℝ) < q).trans hq
      calc eLpNorm (u n : (Fin d → ℝ) → ℝ) _ (μU d B)
          = eLpNorm (v : (Fin d → ℝ) → ℝ) _ (μU d B) := eLpNorm_congr_ae hv_ae.symm
        _ ≤ eLpNorm (v : (Fin d → ℝ) → ℝ) _ (μU d univ) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ B) le_rfl)
        _ ≤ C₁ * ENNReal.ofReal ‖v‖ := hgns v
        _ < ⊤ := ENNReal.mul_lt_top hC₁.lt_top ENNReal.ofReal_lt_top
    exact hs.mono_exponent (ENNReal.ofReal_le_ofReal hq.le)
  -- the Cauchy sequence in `L^q(B)` and its limit
  set w : ℕ → Lp ℝ (ENNReal.ofReal q) (μU d B) := fun j ↦ (hmem (m j)).toLp _ with hwdef
  have hdist : ∀ jk : ℕ × ℕ, dist (w jk.1) (w jk.2) =
      (eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
        (ENNReal.ofReal q) (μU d B)).toReal := by
    intro jk
    rw [Lp.dist_def]
    congr 1
    exact eLpNorm_congr_ae ((hmem (m jk.1)).coeFn_toLp.sub (hmem (m jk.2)).coeFn_toLp)
  have hne : ∀ jk : ℕ × ℕ,
      eLpNorm ((u (m jk.1) : (Fin d → ℝ) → ℝ) - (u (m jk.2) : (Fin d → ℝ) → ℝ))
        (ENNReal.ofReal q) (μU d B) ≠ ⊤ :=
    fun jk ↦ ((hmem (m jk.1)).sub (hmem (m jk.2))).eLpNorm_ne_top
  have hcs : CauchySeq w := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [hdist]
    have := (ENNReal.tendsto_toReal_iff hne ENNReal.zero_ne_top).mpr hcauchy
    simpa using this
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨m, hm, a, Lp.memLp a, ?_⟩
  have hdist' : ∀ j, eLpNorm ((u (m j) : (Fin d → ℝ) → ℝ) - (⇑a : (Fin d → ℝ) → ℝ))
      (ENNReal.ofReal q) (μU d B) = ENNReal.ofReal (dist (w j) a) := by
    intro j
    rw [Lp.dist_def, ENNReal.ofReal_toReal ((Lp.memLp _).sub (Lp.memLp a)).eLpNorm_ne_top]
    exact eLpNorm_congr_ae
      ((hmem (m j)).coeFn_toLp.sub (ae_eq_refl (⇑a : (Fin d → ℝ) → ℝ))).symm
  refine (Filter.tendsto_congr hdist').mpr ?_
  have := (tendsto_iff_dist_tendsto_zero.mp ha)
  have h2 := ENNReal.tendsto_ofReal this
  rwa [ENNReal.ofReal_zero] at h2

end Sobolev

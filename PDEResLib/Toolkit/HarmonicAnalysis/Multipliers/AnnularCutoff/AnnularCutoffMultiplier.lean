import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Smooth annular cutoffs, the quartic symbol `ω^I/Σωᵢ⁴`, and `L²` bounds for multipliers

Tools for truncated Fourier multipliers `(T_ε f)^ = Ψ_ε m f̂` (Calderón–Zygmund theory of
constant-coefficient operators, e.g. MIT 18.156 S16 Pset 5 Problem 2).

## The cutoff family

A **cutoff profile** `η : ℝ → ℝ` is a smooth function with `η = 1` on `[1, ∞)` and `η = 0` on
`(−∞, 1/2]` (`AnnularCutoff.IsProfile`). The associated **smooth radial cutoff** at scale `ε` is

  `cutoff η ε w = η(‖w‖/ε) · η(1/(ε‖w‖))`,

which equals `1` for `ε < ‖w‖ < ε⁻¹`, vanishes unless `ε/2 < ‖w‖ < 2ε⁻¹`, is `C^∞`
(`contDiff_cutoff`), compactly supported (`hasCompactSupport_cutoff`) and bounded uniformly in `ε`
(`exists_bound`). Multiplying a function which is smooth away from the origin by the cutoff gives a
smooth compactly supported function (`contDiff_cutoff_mul`, `hasCompactSupport_cutoff_mul`), hence
a Schwartz function and a symbol of temperate growth.

## The quartic symbol

`QuarticSymbol.symbol I w = (∏ᵢ wᵢ^{I i}) / Σᵢ wᵢ⁴` on `EuclideanSpace ℝ (Fin n)`; for `|I| = 4`
it is bounded by `1` (weighted AM–GM, `abs_symbol_le_one`) and smooth away from `0`
(`contDiffAt_symbol`).

## `L²` bound for bounded multipliers (Plancherel)

`FourierMultiplierL2ND.eLpNorm_fourierInv_mul_fourier_le`: if `m` has temperate growth and
`‖m‖ ≤ C`, then `‖𝓕⁻(m · 𝓕 f)‖_{L²} ≤ C ‖f‖_{L²}` for every Schwartz `f`, in `eLpNorm` form, on
any finite-dimensional real inner product space. Also `eLpNorm_fourier_two_eq`
(`‖𝓕 f‖_{L²} = ‖f‖_{L²}`) and the identification of `𝓕⁻(m · 𝓕 f)` with Mathlib's
`fourierMultiplierCLM` (`coe_fourierMultiplierCLM`).
-/

open MeasureTheory SchwartzMap
open scoped ContDiff FourierTransform SchwartzMap ENNReal

noncomputable section

namespace AnnularCutoff

variable {V : Type*} [NormedAddCommGroup V]

/-- A smooth profile `η` with `η = 1` on `[1, ∞)` and `η = 0` on `(−∞, 1/2]`. -/
structure IsProfile (η : ℝ → ℝ) : Prop where
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ η
  /-- The profile is `1` on `[1, ∞)`. -/
  eq_one : ∀ t : ℝ, 1 ≤ t → η t = 1
  /-- The profile vanishes on `(−∞, 1/2]`. -/
  eq_zero : ∀ t : ℝ, t ≤ 1 / 2 → η t = 0

/-- The smooth radial cutoff `Ψ_ε(w) = η(‖w‖/ε) η(1/(ε‖w‖))`: equal to `1` on
`ε < ‖w‖ < ε⁻¹` and supported in `ε/2 < ‖w‖ < 2ε⁻¹`. -/
def cutoff (η : ℝ → ℝ) (ε : ℝ) (w : V) : ℝ := η (‖w‖ / ε) * η (1 / (ε * ‖w‖))

variable {η : ℝ → ℝ}

/-- Assume `IsProfile η`, `0 < ε`, `ε < ‖w‖`, and `‖w‖ ≤ ε⁻¹`. Then `cutoff η ε w` equals one. -/
theorem cutoff_eq_one (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V} (h1 : ε < ‖w‖)
    (h2 : ‖w‖ ≤ ε⁻¹) : cutoff η ε w = 1 := by
  have hw : 0 < ‖w‖ := hε.trans h1
  unfold cutoff
  rw [hη.eq_one _ (by rw [le_div_iff₀ hε]; linarith),
    hη.eq_one _ (by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc ε * ‖w‖ ≤ ε * ε⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hε.ne'), mul_one]

/-- Assume `IsProfile η`, `0 < ε`, and `‖w‖ ≤ ε / 2`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_le (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : ‖w‖ ≤ ε / 2) : cutoff η ε w = 0 := by
  unfold cutoff
  rw [hη.eq_zero (‖w‖ / ε) (by rw [div_le_iff₀ hε]; linarith), zero_mul]

/-- Assume `IsProfile η`, `0 < ε`, and `2 * ε⁻¹ ≤ ‖w‖`. Then `cutoff η ε w` vanishes. -/
theorem cutoff_eq_zero_of_ge (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : 2 * ε⁻¹ ≤ ‖w‖) : cutoff η ε w = 0 := by
  unfold cutoff
  have hw : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h
  rw [hη.eq_zero (1 / (ε * ‖w‖)) (by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = (1 / 2) * (ε * (2 * ε⁻¹)) := by field_simp
      _ ≤ 1 / 2 * (ε * ‖w‖) := by gcongr), mul_zero]

/-- The support of the cutoff lies in the annulus `ε/2 < ‖w‖ < 2ε⁻¹`. -/
theorem norm_mem_of_cutoff_ne_zero (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {w : V}
    (h : cutoff η ε w ≠ 0) : ε / 2 < ‖w‖ ∧ ‖w‖ < 2 * ε⁻¹ := by
  constructor
  · by_contra h'
    exact h (cutoff_eq_zero_of_le hη hε (not_lt.1 h'))
  · by_contra h'
    exact h (cutoff_eq_zero_of_ge hη hε (not_lt.1 h'))

/-- A profile is bounded. -/
theorem exists_bound (hη : IsProfile η) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, |η t| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hη.smooth.continuous.continuousOn
  refine ⟨max 1 B₀, le_max_left _ _, fun t ↦ ?_⟩
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [hη.eq_zero t ht, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [hη.eq_one t ht1, abs_one]; exact le_max_left _ _
  · exact le_trans (hB₀ t ⟨ht.le, ht1.le⟩) (le_max_right _ _)

/-- Uniform bound for the cutoff family: `|Ψ_ε(w)| ≤ B²` for all `ε` and `w`. -/
theorem abs_cutoff_le (hη : IsProfile η) : ∃ B :
    ℝ, 1 ≤ B ∧ ∀ (ε : ℝ) (w : V), |cutoff η ε w| ≤ B := by
  obtain ⟨B, hB1, hB⟩ := exists_bound hη
  refine ⟨B * B, by nlinarith, fun ε w ↦ ?_⟩
  unfold cutoff
  rw [abs_mul]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) (by linarith)

variable [InnerProductSpace ℝ V]

/-- Smoothness of `w ↦ Ψ_ε(w) g(w)` for `g` smooth away from the origin. -/
theorem contDiff_cutoff_mul (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {g : V → ℝ}
    (hg : ∀ w : V, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    ContDiff ℝ ∞ (fun w ↦ cutoff η ε w * g w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge ‖w‖ (ε / 2) with hw | hw
  · -- locally zero
    have hev : (fun v : V ↦ cutoff η ε v * g v) =ᶠ[nhds w] fun _ ↦ (0 : ℝ) := by
      have hball : Metric.ball w (ε / 2 - ‖w‖) ∈ nhds w :=
        Metric.ball_mem_nhds w (by linarith)
      filter_upwards [hball] with v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have : ‖v‖ ≤ ε / 2 := by
        calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ ε / 2 := by linarith
      rw [cutoff_eq_zero_of_le hη hε this, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    have hn : ContDiffAt ℝ ∞ (fun v : V ↦ ‖v‖) w := contDiffAt_norm ℝ hw0
    have h1 : ContDiffAt ℝ ∞ (fun v : V ↦ η (‖v‖ / ε)) w :=
      hη.smooth.contDiffAt.comp w (hn.div_const ε)
    have h2 : ContDiffAt ℝ ∞ (fun v : V ↦ η (1 / (ε * ‖v‖))) w := by
      refine hη.smooth.contDiffAt.comp w ?_
      refine (contDiffAt_const (c := (1 : ℝ))).div (contDiffAt_const.mul hn) ?_
      exact mul_ne_zero hε.ne' (norm_ne_zero_iff.2 hw0)
    exact (h1.mul h2).mul (hg w hw0)

/-- If `IsProfile η` and `0 < ε`, then `(cutoff η ε : V → ℝ)` is smooth. -/
theorem contDiff_cutoff (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (cutoff η ε : V → ℝ) := by
  have := contDiff_cutoff_mul hη hε (g := fun _ : V ↦ (1 : ℝ)) (fun _ _ ↦ contDiffAt_const)
  simpa using this

omit [InnerProductSpace ℝ V] in
/-- If `IsProfile η` and `0 < ε`, then the map `fun w ↦ cutoff η ε w * g w` has compact support.
-/
theorem hasCompactSupport_cutoff_mul [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) (g : V → ℝ) : HasCompactSupport (fun w ↦ cutoff η ε w * g w) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : V) (2 * ε⁻¹)) ?_
  intro w hw
  rw [Function.mem_support] at hw
  have h : cutoff η ε w ≠ 0 := fun h0 ↦ hw (by rw [h0, zero_mul])
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_mem_of_cutoff_ne_zero hη hε h).2.le

omit [InnerProductSpace ℝ V] in
/-- Ported support declaration (see the module docstring). -/
theorem hasCompactSupport_cutoff [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (cutoff η ε : V → ℝ) := by
  have := hasCompactSupport_cutoff_mul hη hε (fun _ : V ↦ (1 : ℝ))
  simpa using this

/-- `w ↦ Ψ_ε(w) g(w)` (as a complex-valued symbol) has temperate growth. -/
theorem hasTemperateGrowth_cutoff_mul [FiniteDimensional ℝ V] (hη : IsProfile η) {ε : ℝ}
    (hε : 0 < ε) {g : V → ℝ} (hg : ∀ w : V, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    Function.HasTemperateGrowth (fun w ↦ ((cutoff η ε w * g w : ℝ) : ℂ)) := by
  have hc : HasCompactSupport (fun w ↦ ((cutoff η ε w * g w : ℝ) : ℂ)) := by
    have := hasCompactSupport_cutoff_mul hη hε g
    exact this.comp_left Complex.ofReal_zero
  exact hc.hasTemperateGrowth (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_mul hη hε hg))

end AnnularCutoff

/-! ### The quartic symbol `ω^I / Σᵢ ωᵢ⁴` -/

namespace QuarticSymbol

variable {n : ℕ}

/-- `m_I(w) = w^I / Σᵢ wᵢ⁴` on `ℝⁿ`. -/
def symbol (I : Fin n → ℕ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∏ i, w i ^ I i) / ∑ i, w i ^ 4

/-- The sum of the fourth powers of the coordinates is nonnegative. -/
theorem sum_pow_four_nonneg (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ ∑ i, w i ^ 4 :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- The sum of the fourth powers of the coordinates is positive away from the origin. -/
theorem sum_pow_four_pos {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) : 0 < ∑ i, w i ^ 4 := by
  rcases lt_or_eq_of_le (sum_pow_four_nonneg w) with h | h
  · exact h
  · exfalso
    apply hw
    have h0 : ∀ i ∈ Finset.univ, (w i) ^ 4 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 h.symm
    ext i
    simpa using pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (h0 i (Finset.mem_univ i))

/-- Weighted AM–GM: `∏ᵢ |wᵢ|^{I i} ≤ Σᵢ wᵢ⁴` when `|I| = 4`. -/
theorem prod_abs_pow_le {I : Fin n → ℕ} (hI : ∑ i, I i = 4) (w : EuclideanSpace ℝ (Fin n)) :
    ∏ i, |w i| ^ I i ≤ ∑ i, w i ^ 4 := by
  have hamgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun i ↦ (I i : ℝ) / 4) (fun i ↦ w i ^ 4) (fun i _ ↦ by positivity)
    (by rw [← Finset.sum_div, ← Nat.cast_sum, hI]; norm_num) (fun i _ ↦ by positivity)
  have hleft : ∏ i, (w i ^ 4) ^ ((I i : ℝ) / 4) = ∏ i, |w i| ^ I i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h4 : w i ^ 4 = |w i| ^ 4 := (Even.pow_abs (by decide) _).symm
    rw [h4, ← Real.rpow_natCast |w i| 4, ← Real.rpow_mul (abs_nonneg _),
      show ((4 : ℕ) : ℝ) * ((I i : ℝ) / 4) = ((I i : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hright : ∑ i, (I i : ℝ) / 4 * w i ^ 4 ≤ ∑ i, w i ^ 4 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hIi : (I i : ℝ) ≤ 4 := by
      have : I i ≤ ∑ j, I j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hI] at this
      exact_mod_cast this
    have : (I i : ℝ) / 4 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hIi
    calc (I i : ℝ) / 4 * w i ^ 4 ≤ 1 * w i ^ 4 := by gcongr
      _ = w i ^ 4 := one_mul _
  rw [hleft] at hamgm
  exact hamgm.trans hright

/-- `|m_I(w)| ≤ 1` for `|I| = 4` (also at `w = 0`, where the symbol is `0`). -/
theorem abs_symbol_le_one {I : Fin n → ℕ} (hI : ∑ i, I i = 4) (w : EuclideanSpace ℝ (Fin n)) :
    |symbol I w| ≤ 1 := by
  unfold symbol
  by_cases hw : w = 0
  · subst hw
    rw [Finset.sum_eq_zero fun i _ ↦ by simp, div_zero, abs_zero]
    exact zero_le_one
  · have hS := sum_pow_four_pos hw
    rw [abs_div, abs_of_pos hS, div_le_one hS, Finset.abs_prod]
    simp only [abs_pow]
    exact prod_abs_pow_le hI w

/-- The symbol is smooth away from the origin. -/
theorem contDiffAt_symbol (I : Fin n → ℕ) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (symbol I) w := by
  have hcoord : ∀ i : Fin n, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff
  have hnum : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ ∏ i, v i ^ I i) := by
    have := contDiff_prod' (t := Finset.univ)
      (f := fun i (v : EuclideanSpace ℝ (Fin n)) ↦ v i ^ I i) fun i _ ↦ (hcoord i).pow (I i)
    rw [Finset.prod_fn] at this
    exact this
  have hden : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i, v i ^ 4) :=
    ContDiff.sum fun i _ ↦ (hcoord i).pow _
  exact hnum.contDiffAt.div hden.contDiffAt (sum_pow_four_pos hw).ne'

end QuarticSymbol

/-! ### `L²` bounds for Fourier multipliers on Schwartz functions (Plancherel), `n` dimensions -/

namespace FourierMultiplierL2ND

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Plancherel in `eLpNorm` form: `‖𝓕 f‖_{L²} = ‖f‖_{L²}` for Schwartz `f`. -/
theorem eLpNorm_fourier_two_eq (f : 𝓢(V, ℂ)) :
    eLpNorm ((𝓕 f : 𝓢(V, ℂ)) : V → ℂ) 2 volume = eLpNorm (f : V → ℂ) 2 volume := by
  have h : ‖(𝓕 f : 𝓢(V, ℂ)).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := norm_fourier_toL2_eq f
  have h1 : ‖(𝓕 f : 𝓢(V, ℂ)).toLp 2 volume‖ =
      (eLpNorm ((𝓕 f : 𝓢(V, ℂ)) : V → ℂ) 2 volume).toReal := norm_toLp
  have h2 : ‖f.toLp 2 volume‖ = (eLpNorm (f : V → ℂ) 2 volume).toReal := norm_toLp
  rw [h1, h2] at h
  exact (ENNReal.toReal_eq_toReal_iff' (eLpNorm_lt_top (𝓕 f : 𝓢(V, ℂ)) 2 volume).ne
    (eLpNorm_lt_top f 2 volume).ne).1 h

/-- Plancherel in `eLpNorm` form, for the function-level transform `𝓕 ⇑f`. -/
theorem eLpNorm_fourier_coe_two_eq (f : 𝓢(V, ℂ)) :
    eLpNorm (𝓕 (f : V → ℂ)) 2 volume = eLpNorm (f : V → ℂ) 2 volume := by
  rw [← fourier_coe]; exact eLpNorm_fourier_two_eq f

/-- `𝓕⁻(m · 𝓕 f)` is Mathlib's Fourier multiplier `fourierMultiplierCLM ℂ m f`, as functions. -/
theorem coe_fourierMultiplierCLM {m : V → ℂ} (hm : m.HasTemperateGrowth) (f : 𝓢(V, ℂ)) :
    ((fourierMultiplierCLM ℂ m f : 𝓢(V, ℂ)) : V → ℂ) =
      𝓕⁻ (fun w ↦ m w * 𝓕 (f : V → ℂ) w) := by
  rw [fourierMultiplierCLM_apply, fourierInv_coe, smulLeftCLM_apply hm, fourier_coe]
  rfl

/-- **Bounded multipliers are `L²`-bounded**: `‖m‖_∞ ≤ C` gives
`‖𝓕⁻(m · 𝓕 f)‖_{L²} ≤ C ‖f‖_{L²}` for Schwartz `f`. -/
theorem eLpNorm_fourierInv_mul_fourier_le {m : V → ℂ} (hm : m.HasTemperateGrowth) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ w, ‖m w‖ ≤ C) (f : 𝓢(V, ℂ)) :
    eLpNorm (𝓕⁻ (fun w ↦ m w * 𝓕 (f : V → ℂ) w)) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (f : V → ℂ) 2 volume := by
  rw [← coe_fourierMultiplierCLM hm f, ← eLpNorm_fourier_two_eq (fourierMultiplierCLM ℂ m f),
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_apply hm, ← eLpNorm_fourier_two_eq f]
  have hmono : eLpNorm (fun w ↦ m w • (𝓕 f : 𝓢(V, ℂ)) w) 2 volume ≤
      eLpNorm (fun w ↦ (C : ℂ) • (𝓕 f : 𝓢(V, ℂ)) w) 2 volume := by
    refine eLpNorm_mono (hm.1.continuous.smul (𝓕 f : 𝓢(V, ℂ)).continuous).aestronglyMeasurable
      fun w ↦ ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _)
  refine hmono.trans (le_of_eq ?_)
  have h := eLpNorm_const_smul (C : ℂ) (fun w ↦ (𝓕 f : 𝓢(V, ℂ)) w) 2 (volume : Measure V)
  rw [show (fun w ↦ (C : ℂ) • (𝓕 f : 𝓢(V, ℂ)) w) = (C : ℂ) • fun w ↦ (𝓕 f : 𝓢(V, ℂ)) w from
    rfl, h, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

end FourierMultiplierL2ND

end

import PDEResLib.Toolkit.HarmonicAnalysis.FractionalLaplacian.Basic
import PDEResLib.Toolkit.MeasureTheory.Integrals.RadialIntegrals

/-!
# Bounds for the constant of the fractional Laplacian

The constant `C_{n,s}` of `(−Δ)ˢ` is comparable to `1 − s`, uniformly for `s` away from `0`. This is
the normalization in which estimates for equations of order `2s` are uniform as `s → 1`.

## Main results

* `ofReal_le_fracFourierConst`, `fracFourierConst_le_ofReal`: with `ω = |B_1|`,
  `2 ω / (1 − s) ≤ c_{n,s} ≤ 2 n ω (π² / (1 − s) + 1 / s)`.
* `exists_fracLaplacianConst_bounds`: `k (1 − s) ≤ C_{n,s} ≤ K (1 − s)` for `s ∈ [s₀, 1)`.
-/

open MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace

noncomputable section

namespace PDEResLib

variable {n : ℕ}

/-- `4 |t| ≤ |e^{2πit} − 1|` for `|t| ≤ 1/2`. -/
theorem four_mul_abs_le_norm_fourierChar_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖(Real.fourierChar t : ℂ) - 1‖ := by
  have h1 : ‖(Real.fourierChar t : ℂ) - 1‖ = 2 * |Real.sin (π * t)| := by
    rw [Real.fourierChar_apply, show ((2 * π * t : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * π * t : ℝ) : ℂ) by ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    congr 3
    ring
  have h2 := Real.mul_abs_le_abs_sin (x := π * t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
  rw [h1]
  linarith

/-- `‖z‖² ‖z‖^{−n−2s} = ‖z‖^{2(1−s)−n}` for `z ≠ 0`. -/
theorem enorm_sq_mul_inv_rpow {E : Type*} [NormedAddCommGroup E] {z : E} (hz : z ≠ 0) (a s : ℝ) :
    ‖z‖ₑ ^ 2 * (‖z‖ₑ ^ (a + 2 * s))⁻¹ = ‖z‖ₑ ^ ((1 - s) * 2 - a) := by
  rw [← ENNReal.rpow_neg, ← ENNReal.rpow_two, ← ENNReal.rpow_add _ _ (by simpa using hz)
    eNorm_ne_top]
  congr 1
  ring

/-- `16 ‖z‖² ≤ ∑ᵢ |e^{2πi zᵢ} − 1|²` for `‖z‖ < 1/2`. -/
theorem mul_enorm_sq_le_sum_translationDiffSymbol {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ < 1 / 2) :
    16 * ‖z‖ₑ ^ 2 ≤ ∑ i, ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ₑ ^ 2 := by
  have h1 : ∀ i, 16 * z i ^ 2 ≤ ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ ^ 2 :=
    fun i ↦ by
    have h := four_mul_abs_le_norm_fourierChar_sub_one (t := z i)
      ((PiLp.norm_apply_le z i).trans hz.le)
    rw [translationDiffSymbol_apply, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    calc 16 * z i ^ 2 = (4 * |z i|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  have h2 : 16 * ‖z‖ ^ 2 ≤ ∑ i, ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h1 i
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity] at h3
  simpa [ENNReal.ofReal_pow] using h3

/-- **Lower bound**: `2 |B_1| / (1 − s) ≤ c_{n,s}` for `n ≠ 0` and `0 < s < 1`. -/
theorem ofReal_le_fracFourierConst (hn : n ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (2 / (1 - s)) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      fracFourierConst n s := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero hn
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set p : ℝ := (n : ℝ) + 2 * s with hp
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hσ : 0 < 1 - s := by linarith
  -- each coordinate direction gives the constant
  have h1 : ∀ i : Fin n, ∫⁻ z : EuclideanSpace ℝ (Fin n),
      ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ =
        fracFourierConst n s := fun i ↦ by
    have := lintegral_translationDiffSymbol_unit
      (e := (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))) (by simp) s
    rwa [hfr] at this
  -- the sum over the directions controls `‖z‖²` near the origin
  have h2 : ∀ᵐ z ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)),
      16 * ‖z‖ₑ ^ ((1 - s) * 2 - n) ≤
        ∑ i, ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (Measure.ae_ne volume 0)]
      with z hz hz0
    rw [← enorm_sq_mul_inv_rpow hz0, ← mul_assoc, ← Finset.sum_mul]
    gcongr
    exact mul_enorm_sq_le_sum_translationDiffSymbol (mem_ball_zero_iff.1 hz)
  have h3 : (n : ℝ≥0∞) * fracFourierConst n s =
      ∑ i : Fin n, ∫⁻ z : EuclideanSpace ℝ (Fin n),
        ‖translationDiffSymbol z (EuclideanSpace.single i 1)‖ₑ ^ 2 * (‖z‖ₑ ^ p)⁻¹ := by
    simp [h1]
  have h4 : (n : ℝ≥0∞) * (ENNReal.ofReal (2 / (1 - s)) * V) ≤ n * fracFourierConst n s := by
    rw [h3, ← lintegral_finsetSum _ fun i _ ↦ measurable_enorm_translationDiffSymbol_sq_mul _ p]
    refine le_trans ?_ ((lintegral_mono_ae h2).trans
      (setLIntegral_le_lintegral _ _))
    have h5 := lintegral_ball_norm_rpow_near (volume : Measure (EuclideanSpace ℝ (Fin n))) hs1
      two_pos (R := 1 / 2) (by norm_num)
    rw [hfr] at h5
    rw [lintegral_const_mul _ (by fun_prop), h5, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ V
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : (1 / 4 : ℝ) ≤ (1 / 2) ^ ((1 - s) * 2) := by
      have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (show (1 - s) * 2 ≤ 2 by linarith)
      rw [Real.rpow_two] at this
      linarith
    rw [show 16 * ((n : ℝ) * (1 / 2) ^ ((1 - s) * 2) / ((1 - s) * 2)) =
      n * (8 * (1 / 2) ^ ((1 - s) * 2) / (1 - s)) by field_simp; ring]
    gcongr
    linarith
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hn) (ENNReal.natCast_ne_top n)).1 h4

/-- **Upper bound**: `c_{n,s} ≤ 2 n |B_1| (π² / (1 − s) + 1 / s)` for `0 < s < 1`. -/
theorem fracFourierConst_le_ofReal (hn : n ≠ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fracFourierConst n s ≤ ENNReal.ofReal (2 * n * (π ^ 2 / (1 - s) + 1 / s)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero hn
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hσ : 0 < 1 - s := by linarith
  have h := fracFourierConst_le_lintegral_min (E := EuclideanSpace ℝ (Fin n)) s
  rw [hfr] at h
  refine h.trans ?_
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1))]
  have hnear : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      min 4 (ENNReal.ofReal (2 * π) ^ 2 * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ ((n : ℝ) + 2 * s))⁻¹ ≤
      ENNReal.ofReal (2 * n * (π ^ 2 / (1 - s))) * V := by
    have h5 := lintegral_ball_norm_rpow_near (volume : Measure (EuclideanSpace ℝ (Fin n))) hs1
      two_pos one_pos
    rw [hfr] at h5
    calc _ ≤ ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (2 * π) ^ 2 * ‖z‖ₑ ^ ((1 - s) * 2 - n) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume 0)] with z hz0
          rw [← enorm_sq_mul_inv_rpow hz0, ← mul_assoc]
          gcongr
          exact min_le_right _ _
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), h5, ← mul_assoc,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.one_rpow]
          field_simp
  have hfar : ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      min 4 (ENNReal.ofReal (2 * π) ^ 2 * ‖z‖ₑ ^ 2) * (‖z‖ₑ ^ ((n : ℝ) + 2 * s))⁻¹ ≤
      ENNReal.ofReal (2 * n * (1 / s)) * V := by
    have h5 := lintegral_compl_ball_norm_rpow_far (volume : Measure (EuclideanSpace ℝ (Fin n))) hs0
      two_pos one_pos
    rw [hfr] at h5
    calc _ ≤ ∫⁻ z in (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
          4 * ‖z‖ₑ ^ (-((n : ℝ) + s * 2)) := by
          refine lintegral_mono fun z ↦ ?_
          rw [ENNReal.rpow_neg, mul_comm s 2]
          gcongr
          exact min_le_left _ _
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), h5, ← mul_assoc,
            show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.one_rpow]
          field_simp
          ring
  refine (add_le_add hnear hfar).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]

/-- **The constant of the fractional Laplacian is comparable to `1 − s`**, uniformly for
`s ∈ [s₀, 1)`. -/
theorem exists_fracLaplacianConst_bounds (hn : n ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ k K : ℝ, 0 < k ∧ k ≤ K ∧ ∀ s : ℝ, s₀ ≤ s → s < 1 →
      k * (1 - s) ≤ fracLaplacianConst n s ∧ fracLaplacianConst n s ≤ K * (1 - s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hV
  have hVtop : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' hVtop
  have hπ := Real.two_le_pi
  have key : ∀ s : ℝ, s₀ ≤ s → s < 1 → (2 * n * V * (π ^ 2 + 1 / s₀))⁻¹ * (1 - s) ≤
      fracLaplacianConst n s ∧ fracLaplacianConst n s ≤ (2 * π) ^ 2 / (2 * V) * (1 - s) := by
    intro s hs hs1
    have hs0 : 0 < s := hs₀.trans_le hs
    have hσ : 0 < 1 - s := by linarith
    have hct := fracFourierConst_ne_top n hs0 hs1
    have h1 := ENNReal.toReal_mono hct (ofReal_le_fracFourierConst hn hs0 hs1)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVtop)
      (fracFourierConst_le_ofReal hn hs0 hs1)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hV] at h1 h2
    have hc : 0 < (fracFourierConst n s).toReal := lt_of_lt_of_le (by positivity) h1
    have h3 : (fracFourierConst n s).toReal * (1 - s) ≤ 2 * n * V * (π ^ 2 + 1 / s₀) := by
      calc _ ≤ 2 * n * (π ^ 2 / (1 - s) + 1 / s) * V * (1 - s) := by gcongr
        _ = 2 * n * V * (π ^ 2 + 1 / s * (1 - s)) := by field_simp
        _ ≤ 2 * n * V * (π ^ 2 + 1 / s₀ * 1) := by gcongr; linarith
        _ = _ := by rw [mul_one]
    have h4 : 2 * V ≤ (fracFourierConst n s).toReal * (1 - s) := by
      calc 2 * V = 2 / (1 - s) * V * (1 - s) := by field_simp
        _ ≤ _ := by gcongr
    have hp1 : 1 ≤ (2 * π) ^ (2 * s) := Real.one_le_rpow (by linarith) (by linarith)
    have hp2 : (2 * π) ^ (2 * s) ≤ (2 * π) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    unfold fracLaplacianConst
    constructor
    · rw [le_div_iff₀ hc, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc (1 - s) * (fracFourierConst n s).toReal ≤ 1 * (2 * n * V * (π ^ 2 + 1 / s₀)) := by
            linarith
        _ ≤ _ := by gcongr
    · rw [div_le_iff₀ hc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (2 * π) ^ (2 * s) * (2 * V) ≤
          (2 * π) ^ 2 * ((fracFourierConst n s).toReal * (1 - s)) := by gcongr
        _ = _ := by ring
  refine ⟨_, max ((2 * π) ^ 2 / (2 * V)) (2 * n * V * (π ^ 2 + 1 / s₀))⁻¹, by positivity,
    le_max_right _ _, fun s hs hs1 ↦ ⟨(key s hs hs1).1, (key s hs hs1).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

end PDEResLib

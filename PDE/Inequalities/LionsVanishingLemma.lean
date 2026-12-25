import PDE.Inequalities.LpInterpolation
import PDE.Inequalities.GagliardoNirenbergSobolevWkp

/-!
# Ingredients of Lions' vanishing lemma

Lions' lemma (Problem 1358): if `(u_n)` is bounded in `H¹(ℝᵈ)`, `d ≥ 3`, and
`sup_y ∫_{B(y,R)} |u_n|^q → 0` for some `2 ≤ q < 2* = 2d/(d−2)`, then `u_n → 0` in `L^p(ℝᵈ)` for all
`q < p < 2*`. Its proof combines

1. **exponent arithmetic**: the intermediate exponent `p₀ = 2 + 2q/d` satisfies `q < p₀ < 2*`,
   `1/p₀ = (1−θ)/q + θ/2*` with `θ = 2/p₀`, and `(p₀ − 2)/q = 2/d`
   (`Inequalities.lionsExponent`, `lt_lionsExponent`, `lionsExponent_lt`, `lionsExponent_interp`,
   `lionsExponent_sub_two_div`);
2. **global boundedness**: a bounded sequence in `H¹(ℝᵈ)` is bounded in `L^r(ℝᵈ)` for every
   `2 ≤ r ≤ 2*` (Sobolev embedding `Inequalities.gns_Wkp` plus interpolation,
   `Inequalities.exists_bound_eLpNorm_of_H1`);
3. the **local estimate** `‖u_n‖_{L^{p₀}}^{p₀} ≤ C δ_n^{2/d} ‖u_n‖²_{H¹}` from a uniform Sobolev
   inequality on the cubes of a tiling (not in this file — it needs a translation/scaling-invariant
   local Sobolev inequality on cubes for `H¹(Q)` functions);
4. **interpolation**: `u_n → 0` in `L^{p₀}` and boundedness in `L^q`, `L^{2*}` give `u_n → 0` in
   `L^p` for all `q < p < 2*` (`Inequalities.tendsto_eLpNorm_zero_of_interpolate`, via the
   `ℝ`-exponent interpolation inequality `Inequalities.eLpNorm_le_interpolate_real`).

This file provides items 1, 2 and 4.
-/

open MeasureTheory ENNReal Filter Topology Set

namespace Inequalities

/-! ### Exponent arithmetic -/

/-- The intermediate exponent `p₀ = 2 + 2q/d` of Lions' lemma. -/
noncomputable def lionsExponent (d : ℕ) (q : ℝ) : ℝ := 2 + 2 * q / d

/-- `q < p₀` for `q < 2* = 2d/(d−2)` (`d ≥ 3`). -/
theorem lt_lionsExponent {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : q < 2 * d / (d - 2)) :
    q < lionsExponent d q := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < d - 2 := by linarith
  unfold lionsExponent
  rw [lt_div_iff₀ hd2] at hq
  rw [← sub_pos]
  have : 2 + 2 * q / d - q = (2 * d - q * (d - 2)) / d := by
    field_simp
    ring
  rw [this]
  exact div_pos (by linarith) hdpos

/-- `p₀ < 2*` for `q < 2*` (`d ≥ 3`). -/
theorem lionsExponent_lt {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : q < 2 * d / (d - 2)) :
    lionsExponent d q < 2 * d / (d - 2) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < d - 2 := by linarith
  unfold lionsExponent
  rw [lt_div_iff₀ hd2] at hq
  rw [lt_div_iff₀ hd2]
  have : (2 + 2 * q / d) * (d - 2) = 2 * (d - 2) + 2 * (q * (d - 2)) / d := by
    ring
  rw [this]
  have h1 : 2 * (q * (d - 2)) / d < 2 * (2 * (d : ℝ)) / d := by
    apply div_lt_div_of_pos_right _ hdpos
    linarith
  have h2 : 2 * (2 * (d : ℝ)) / d = 4 := by
    field_simp
    norm_num
  linarith

/-- `(p₀ − 2)/q = 2/d` (`q ≠ 0`). -/
theorem lionsExponent_sub_two_div {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : q ≠ 0) :
    (lionsExponent d q - 2) / q = 2 / d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold lionsExponent
  field_simp
  ring

/-- `1/p₀ = (1 − θ)/q + θ/2*` with `θ = 2/p₀` (`d ≥ 3`, `q > 0`). -/
theorem lionsExponent_interp {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : 0 < q) :
    1 / lionsExponent d q =
      (1 - 2 / lionsExponent d q) / q + (2 / lionsExponent d q) / (2 * d / (d - 2)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < d - 2 := by linarith
  have hp0 : 0 < lionsExponent d q := by
    unfold lionsExponent
    positivity
  unfold lionsExponent at hp0 ⊢
  field_simp
  ring

/-! ### Interpolation with real exponents -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Lᵖ interpolation with real exponents**: if `1/r = θ/s + (1 − θ)/t` (`s, t, r > 0`,
`0 ≤ θ ≤ 1`), then `‖f‖_{L^r} ≤ ‖f‖_{L^s}^θ ‖f‖_{L^t}^{1−θ}`. -/
theorem eLpNorm_le_interpolate_real {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {s t r θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hrel : 1 / r = θ / s + (1 - θ) / t) :
    eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal s) μ ^ θ * eLpNorm f (ENNReal.ofReal t) μ ^ (1 - θ) := by
  refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hf ?_ ?_ hθ0 hθ1 ?_
  · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hs
  · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact ht
  · rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_inv_of_pos hs,
      ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add
        (mul_nonneg hθ0 (inv_nonneg.mpr hs.le)) (mul_nonneg (by linarith) (inv_nonneg.mpr ht.le))]
    congr 1
    rw [inv_eq_one_div, hrel]
    ring

/-- **Interpolation convergence**: if `f_n → 0` in `L^s` (along any filter), `(f_n)` is bounded in
`L^t` and `1/r = θ/s + (1 − θ)/t` with `0 < θ ≤ 1`, then `f_n → 0` in `L^r`. -/
theorem tendsto_eLpNorm_zero_of_interpolate {ι : Type*} {l : Filter ι} {f : ι → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    {s t r θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hrel : 1 / r = θ / s + (1 - θ) / t)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hbound : ∀ n, eLpNorm (f n) (ENNReal.ofReal t) μ ≤ B)
    (hlim : Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal s) μ) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal r) μ) l (𝓝 0) := by
  have hbnd : ∀ n, eLpNorm (f n) (ENNReal.ofReal r) μ ≤
      eLpNorm (f n) (ENNReal.ofReal s) μ ^ θ * B ^ (1 - θ) := fun n =>
    (eLpNorm_le_interpolate_real (hf n) hs ht hr hθ0.le hθ1 hrel).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hbound n) (by linarith)))
  have h1 : Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal s) μ ^ θ) l (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := θ)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hθ0] at hc
    exact hc.comp hlim
  have h2 : Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal s) μ ^ θ * B ^ (1 - θ)) l
      (𝓝 0) := by
    have hBθ : B ^ (1 - θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hB
    have := ENNReal.Tendsto.mul_const h1 (Or.inr hBθ)
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) hbnd

/-! ### Global boundedness in `L^r`, `2 ≤ r ≤ 2*`, of bounded sets of `H¹(ℝᵈ)` -/

variable {d : ℕ+}

/-- `‖u‖_{L²} ≤ ‖u‖_{H¹}` for `u ∈ H¹(ℝᵈ)` (as `ℝ≥0∞`). -/
theorem eLpNorm_two_le_norm (u : WkpU d 1 2 univ isOpen_univ) :
    eLpNorm (u : (Fin d → ℝ) → ℝ) 2 (μU d univ) ≤ ENNReal.ofReal ‖u‖ := by
  have h := WkpU.norm_toLp_le u
  rw [Lp.norm_def] at h
  simp only [WkpU.toLp] at h
  rw [eLpNorm_congr_ae (WkpU.memLp u).coeFn_toLp] at h
  rw [← ENNReal.ofReal_toReal (WkpU.memLp u).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal h

/-- `‖∂ᵢu‖_{L²} ≤ ‖u‖_{H¹}` for `u ∈ H¹(ℝᵈ)` (as `ℝ≥0∞`). -/
theorem eLpNorm_weakDeriv_two_le_norm (u : WkpU d 1 2 univ isOpen_univ) (i : Fin d) :
    eLpNorm (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) 2 (μU d univ) ≤
      ENNReal.ofReal ‖u‖ := by
  have h := WkpU.norm_derivtoLp_le u 1 le_rfl (fun _ => i)
  rw [Lp.norm_def] at h
  simp only [WkpU.derivtoLp] at h
  rw [eLpNorm_congr_ae (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).coeFn_toLp] at h
  rw [← ENNReal.ofReal_toReal (WkpU.weakDeriv_memLp u 1 le_rfl (fun _ => i)).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal h

/-- **Sobolev embedding `H¹(ℝᵈ) ⊂ L^{2*}(ℝᵈ)`**, `d ≥ 3`, in the form
`‖u‖_{L^{2*}} ≤ C ‖u‖_{H¹}`. -/
theorem exists_bound_eLpNorm_sobolevConjugate_of_H1 (hd : (2 : ℝ) < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : WkpU d 1 2 univ isOpen_univ,
      eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal (sobolevConjugate d 2)) (μU d univ) ≤
        C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₀, hC₀, h⟩ := gns_Wkp (d := d) (p := 2) (by simp) (by simpa using hd)
  refine ⟨ENNReal.ofReal C₀ * d, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp), fun u => ?_⟩
  have h1 := h u
  simp only [ENNReal.toReal_ofNat] at h1
  refine h1.trans ?_
  calc ENNReal.ofReal C₀ * ∑ i, eLpNorm
        (WkpU.weakDeriv u 1 le_rfl (fun _ => i) : (Fin d → ℝ) → ℝ) 2 (μU d univ)
      ≤ ENNReal.ofReal C₀ * ∑ _i : Fin d, ENNReal.ofReal ‖u‖ := by
        gcongr with i
        exact eLpNorm_weakDeriv_two_le_norm u i
    _ = ENNReal.ofReal C₀ * d * ENNReal.ofReal ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Bounded sets of `H¹(ℝᵈ)` are bounded in `L^r` for all `2 ≤ r ≤ 2*`**, `d ≥ 3`:
`‖u‖_{L^r} ≤ C ‖u‖_{H¹}` with `C` independent of `r ∈ [2, 2*]`. -/
theorem exists_bound_eLpNorm_of_H1 (hd : (2 : ℝ) < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : WkpU d 1 2 univ isOpen_univ, ∀ r : ℝ, 2 ≤ r →
      r ≤ sobolevConjugate d 2 →
      eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal r) (μU d univ) ≤ C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_bound_eLpNorm_sobolevConjugate_of_H1 (d := d) hd
  set q : ℝ := sobolevConjugate d 2 with hqdef
  have hq2 : 2 < q := lt_sobolevConjugate (by norm_num) hd
  have hqpos : 0 < q := by linarith
  have hmax : max 1 C₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hC₁⟩)
      (max_le le_self_add le_add_self)
  refine ⟨max 1 C₁, hmax, fun u r hr2 hrq => ?_⟩
  have hrpos : 0 < r := by linarith
  -- the interpolation parameter
  set θ : ℝ := (1 / r - 1 / q) / (1 / 2 - 1 / q) with hθdef
  have hden : 0 < 1 / 2 - 1 / q := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by norm_num) hq2
  have hθ0 : 0 ≤ θ := by
    apply div_nonneg _ hden.le
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hrpos hrq
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one hden]
    have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
    linarith
  have hrel : 1 / r = θ / 2 + (1 - θ) / q := by
    have hθm : θ * (1 / 2 - 1 / q) = 1 / r - 1 / q := by
      rw [hθdef]
      exact div_mul_cancel₀ _ hden.ne'
    have : θ / 2 + (1 - θ) / q = θ * (1 / 2 - 1 / q) + 1 / q := by ring
    rw [this, hθm]
    ring
  have hu2 := eLpNorm_two_le_norm u
  have huq := h₁ u
  have hint := eLpNorm_le_interpolate_real (WkpU.aestronglyMeasurable u)
    (by norm_num : (0 : ℝ) < 2) hqpos hrpos hθ0 hθ1 hrel
  rw [ENNReal.ofReal_ofNat] at hint
  refine hint.trans ?_
  calc eLpNorm (u : (Fin d → ℝ) → ℝ) 2 (μU d univ) ^ θ *
        eLpNorm (u : (Fin d → ℝ) → ℝ) (ENNReal.ofReal q) (μU d univ) ^ (1 - θ)
      ≤ ENNReal.ofReal ‖u‖ ^ θ * (C₁ * ENNReal.ofReal ‖u‖) ^ (1 - θ) := by
        gcongr
    _ = C₁ ^ (1 - θ) * (ENNReal.ofReal ‖u‖ ^ θ * ENNReal.ofReal ‖u‖ ^ (1 - θ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        ring
    _ = C₁ ^ (1 - θ) * ENNReal.ofReal ‖u‖ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hθ0 (by linarith)]
        simp
    _ ≤ max 1 C₁ * ENNReal.ofReal ‖u‖ := by
        gcongr
        by_cases hC : 1 ≤ C₁
        · calc C₁ ^ (1 - θ) ≤ C₁ ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le hC (by linarith)
            _ = C₁ := ENNReal.rpow_one _
            _ ≤ max 1 C₁ := le_max_right _ _
        · rw [not_le] at hC
          calc C₁ ^ (1 - θ) ≤ (1 : ℝ≥0∞) ^ (1 - θ) := ENNReal.rpow_le_rpow hC.le (by linarith)
            _ = 1 := ENNReal.one_rpow _
            _ ≤ max 1 C₁ := le_max_left _ _

end Inequalities

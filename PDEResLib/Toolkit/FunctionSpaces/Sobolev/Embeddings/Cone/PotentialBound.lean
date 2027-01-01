import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.Cone.AveragingLp
import PDEResLib.Toolkit.HarmonicAnalysis.Potential.RieszPotentialLp
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.MemWkpDeriv

/-!
# The pointwise Riesz-potential bound for Sobolev functions on cones

Let `E` be a finite-dimensional real normed space of dimension `n ≥ 2` with an additive Haar
measure `μ`, `F` a real Banach space, `1 ≤ p < ∞`, and let `A ⊆ U` with `U` open and
`finiteCone x c h r ⊆ U` for every `x ∈ A` (cones with a fixed axis `c`, aperture `r > 0` and
height `h > 0`, `Sobolev/Domains/Cone/Basic.lean`). This file proves that every
`f ∈ W^{1,p}(U; F)` satisfies, for a.e. `x ∈ A`,
`‖f(x) - A_{h/2} f(x)‖ ≤ Λ I₁(1_U ‖Df‖)(x)`,
where `A_ρ` is the cone average of `Sobolev/Embeddings/Cone/Averaging.lean`,
`I₁ g (x) = ∫ ‖x - z‖^{1-n} g(z) dz` is the Riesz potential of order one
(`PDEResLib.rieszPotential`) and `Λ = 2^{3n+1} (‖c‖ + r)^{2n} / (μ(B₁) r^{2n})`
(`PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`). No density argument is used.

## Main results

* `PDEResLib.convex_finiteCone`: finite cones are convex.
* `PDEResLib.MemWkp.enorm_coneAverage_half_sub_le`: the **dyadic increment in `L¹`**,
  `‖A_{ρ/2} f(x) - A_ρ f(x)‖ ≤ Λ₀ ρ^{1-n} ∫_{finiteCone x c (2ρ) r} ‖Df‖`.
* `PDEResLib.tsum_rpow_indicator_finiteCone_le`: the **dyadic kernel bound**
  `∑ⱼ ρⱼ^{1-n} 1_{finiteCone x c (2ρⱼ) r}(z) ≤ 2 (2(‖c‖+r))^{n-1} ‖z - x‖^{1-n}`, `ρⱼ = ρ₀ 2^{-j}`.
* `PDEResLib.MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`: the pointwise bound above.

Auxiliary: `PDEResLib.ae_enorm_sub_le_tsum_of_tendsto_eLpNorm` (telescoping along an `Lᵖ`
convergent sequence),
`PDEResLib.tsum_indicator_two_pow_rpow_le` (`∑_{2ʲ < Q} 2^{ja} ≤ 2 Qᵃ`, `a ≥ 1`).

## Implementation notes

* The increments `A_{ρ/2} f - A_ρ f` are bounded by the `L¹` translation estimate on the convex
  open cone `finiteCone x c (2ρ) r` (Jensen and Tonelli, `enorm_coneAverage_half_sub_rpow_le`),
  so they only see `Df` on that cone. Summing over `ρⱼ = (h/2) 2^{-j}`, the cones overlap near the
  vertex, and the geometric sum `∑_{ρⱼ ≳ ‖z - x‖} ρⱼ^{1-n} ≲ ‖z - x‖^{1-n}` (which needs `n ≥ 2`)
  produces the Riesz kernel.
* `A_{ρⱼ} f → f` in `Lᵖ(A)` (`MemWkp.eLpNorm_sub_coneAverage_le`), hence a.e. along a subsequence,
  and telescoping gives the bound at a.e. vertex.
-/

open MeasureTheory Set Metric Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace PDEResLib

/-! ### Convexity of finite cones -/

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite cone (without its vertex) is convex. -/
theorem convex_finiteCone (x d : E) (h θ : ℝ) : Convex ℝ (finiteCone x d h θ) := by
  rintro _ ⟨t₁, ht₁, w₁, hw₁, rfl⟩ _ ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b ha hb hab
  set τ := a * t₁ + b * t₂
  have hτ0 : 0 < τ := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp only [τ, zero_mul, zero_add, one_mul]; exact ht₂.1
    exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁.1) (mul_nonneg hb ht₂.1.le)
  have hτh : τ < h := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp only [τ, zero_mul, zero_add, one_mul]; exact ht₂.2
    calc τ < a * h + b * h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁.2 ha')
          (mul_le_mul_of_nonneg_left ht₂.2.le hb)
      _ = h := by rw [← add_mul, hab, one_mul]
  refine ⟨τ, ⟨hτ0, hτh⟩, (a * t₁ / τ) • w₁ + (b * t₂ / τ) • w₂, ?_, ?_⟩
  · refine convex_ball d θ hw₁ hw₂ (by have := ht₁.1; positivity)
      (by have := ht₂.1; positivity) ?_
    rw [← add_div, div_self hτ0.ne']
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hτ0.ne', mul_div_cancel₀ _ hτ0.ne',
      smul_add, smul_add, smul_smul, smul_smul]
    calc x + ((a * t₁) • w₁ + (b * t₂) • w₂)
        = (a + b) • x + ((a * t₁) • w₁ + (b * t₂) • w₂) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul]; abel

end Convex

/-! ### Dyadic sums -/

/-- **A geometric sum**: `∑_{j : 2ʲ < Q} (2ʲ)ᵃ ≤ 2 Qᵃ` for `a ≥ 1`. -/
theorem tsum_indicator_two_pow_rpow_le {a : ℝ} (ha : 1 ≤ a) (Q : ℝ) :
    ∑' j : ℕ, {j : ℕ | (2 : ℝ) ^ j < Q}.indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ a)) j
      ≤ ENNReal.ofReal (2 * Q ^ a) := by
  set y : ℝ := (2 : ℝ) ^ a
  have hy : 2 ≤ y := Real.self_le_rpow_of_one_le one_le_two ha
  have hpow (j : ℕ) : ((2 : ℝ) ^ j) ^ a = y ^ j := (Real.rpow_pow_comm zero_le_two a j).symm
  have hgeom (N : ℕ) : ∑ j ∈ Finset.range (N + 1), y ^ j ≤ 2 * y ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [pow_pos (two_pos.trans_le hy) N]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : (2 : ℝ) ^ N < Q
    · refine (Finset.sum_le_sum fun j _ ↦ indicator_le_self _ _ j).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hpow]
      refine (hgeom N).trans ?_
      rw [← hpow]
      gcongr
    · rw [Finset.sum_range_succ, indicator_of_notMem (by exact hN), add_zero]
      exact ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The dyadic kernel bound**: for `n = dim E ≥ 2`, `r > 0`, `ρ₀ > 0` and `ρⱼ = ρ₀ 2^{-j}`,
`∑ⱼ ρⱼ^{1-n} 1_{finiteCone x c (2ρⱼ) r}(z) ≤ 2 (2(‖c‖+r))^{n-1} ‖z - x‖^{1-n}`. -/
theorem tsum_rpow_indicator_finiteCone_le (hn : 2 ≤ finrank ℝ E)
    {c : E} {r ρ₀ : ℝ} (hr : 0 < r) (hρ₀ : 0 < ρ₀) (x z : E) :
    ∑' j : ℕ, ENNReal.ofReal ((ρ₀ * (1 / 2) ^ j) ^ (1 - (finrank ℝ E : ℝ))) *
        (finiteCone x c (2 * (ρ₀ * (1 / 2) ^ j)) r).indicator 1 z ≤
      ENNReal.ofReal (2 * (2 * (‖c‖ + r)) ^ ((finrank ℝ E : ℝ) - 1)) *
        ‖z - x‖ₑ ^ (1 - (finrank ℝ E : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by simp only [n]; exact_mod_cast hn
  have hL : 0 < ‖c‖ + r := by positivity
  rcases eq_or_ne z x with rfl | hzx
  · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set s := ‖z - x‖
  have hs : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  set Q : ℝ := 2 * (‖c‖ + r) * ρ₀ / s
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((ρ₀ * (1 / 2) ^ j) ^ (1 - n)) *
      (finiteCone x c (2 * (ρ₀ * (1 / 2) ^ j)) r).indicator 1 z ≤ ENNReal.ofReal (ρ₀ ^ (1 - n)) *
        {j : ℕ | (2 : ℝ) ^ j < Q}.indicator
          (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (n - 1))) j := fun j ↦ by
    by_cases hz : z ∈ finiteCone x c (2 * (ρ₀ * (1 / 2) ^ j)) r
    · have hlt := finiteCone_subset_ball x c _ r hz
      rw [mem_ball, dist_eq_norm] at hlt
      have hjQ : (2 : ℝ) ^ j < Q := by
        rw [lt_div_iff₀ hs]
        have e : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ j * s < 2 ^ j * (2 * (ρ₀ * (1 / 2) ^ j) * (‖c‖ + r)) := by gcongr
          _ = 2 * (‖c‖ + r) * ρ₀ := by linear_combination 2 * (‖c‖ + r) * ρ₀ * e
      rw [indicator_of_mem hz, indicator_of_mem (show j ∈ {j : ℕ | (2 : ℝ) ^ j < Q} from hjQ),
        Pi.one_apply, mul_one, ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.mul_rpow hρ₀.le (by positivity), one_div, inv_pow, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_sub]
    · rw [indicator_of_notMem hz, mul_zero]; exact bot_le
  calc ∑' j : ℕ, ENNReal.ofReal ((ρ₀ * (1 / 2) ^ j) ^ (1 - n)) *
        (finiteCone x c (2 * (ρ₀ * (1 / 2) ^ j)) r).indicator 1 z
      ≤ ∑' j : ℕ, ENNReal.ofReal (ρ₀ ^ (1 - n)) * {j : ℕ | (2 : ℝ) ^ j < Q}.indicator
          (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (n - 1))) j := tsum_le_tsum hterm
    _ = ENNReal.ofReal (ρ₀ ^ (1 - n)) * ∑' j : ℕ, {j : ℕ | (2 : ℝ) ^ j < Q}.indicator
          (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (n - 1))) j := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (ρ₀ ^ (1 - n)) * ENNReal.ofReal (2 * Q ^ (n - 1)) := by
        gcongr; exact tsum_indicator_two_pow_rpow_le (by linarith) Q
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
          ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hρ₀.le,
          show (1 : ℝ) - n = -(n - 1) by ring, Real.rpow_neg hρ₀.le, Real.rpow_neg hs.le]
        have : 0 < ρ₀ ^ (n - 1) := by positivity
        have : 0 < s ^ (n - 1) := by positivity
        field_simp

/-! ### The dyadic increments -/

section Increment

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The constant `Λ₀ = 2^{2n+1} (‖c‖ + r)^{n+1} / (μ(B₁) r^{2n})` of the dyadic increments. -/
private theorem coneBall_inv_mul_eq (μ : Measure E) [μ.IsAddHaarMeasure] (c : E) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (I : ℝ≥0∞) :
    (μ (coneBall c r (ρ / 2)))⁻¹ * ((μ (coneBall c r ρ))⁻¹ *
      μ (ball (0 : E) (2 * ρ * (‖c‖ + r)))) * (ENNReal.ofReal (2 * ρ * (‖c‖ + r)) * I) =
      ENNReal.ofReal (2 ^ (2 * finrank ℝ E + 1) * (‖c‖ + r) ^ (finrank ℝ E + 1) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E)) * ρ ^ (1 - (finrank ℝ E : ℝ))) * I := by
  have hω := measureReal_ball_one_pos μ
  have hL : 0 < ‖c‖ + r := by positivity
  set ω := μ.real (ball (0 : E) 1)
  set L := ‖c‖ + r
  set n := finrank ℝ E
  have key : (ω * (ρ / 2 * r) ^ n)⁻¹ * (ω * (ρ * r) ^ n)⁻¹ * (ω * (2 * ρ * L) ^ n) *
      (2 * ρ * L) = 2 ^ (2 * n + 1) * L ^ (n + 1) / (ω * r ^ (2 * n)) * ρ ^ (1 - (n : ℝ)) := by
    rw [Real.rpow_sub hρ, Real.rpow_one, Real.rpow_natCast]
    have e1 : (ρ / 2 * r) ^ n = ρ ^ n * r ^ n / 2 ^ n := by
      rw [div_mul_eq_mul_div, div_pow, mul_pow]
    have e3 : (2 * ρ * L) ^ n = 2 ^ n * ρ ^ n * L ^ n := by rw [mul_pow, mul_pow]
    rw [e1, mul_pow, e3]
    field_simp
    ring
  rw [measure_coneBall μ c hr (half_pos hρ), measure_coneBall μ c hr hρ,
    measure_ball_eq_ofReal μ 0 (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2

/-- **The dyadic increment in `L¹`**: if `g ∈ W^{1,p}(U; F)` is strongly measurable, `1 ≤ p`,
`r, ρ > 0` and `finiteCone x c (2ρ) r ⊆ U`, then
`‖A_{ρ/2} g(x) - A_ρ g(x)‖ ≤ Λ₀ ρ^{1-n} ∫_{finiteCone x c (2ρ) r} ‖Dg‖` with
`Λ₀ = 2^{2n+1} (‖c‖ + r)^{n+1} / (μ(B₁) r^{2n})`. -/
theorem MemWkp.enorm_coneAverage_half_sub_le {U : Opens E} {g : E → F} {p : ℝ≥0∞}
    (hgW : MemWkp μ U p 1 g) (hg : StronglyMeasurable g) (hp1 : 1 ≤ p) {c : E} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {x : E} (hcone : finiteCone x c (2 * ρ) r ⊆ U) :
    ‖coneAverage μ g c r (ρ / 2) x - coneAverage μ g c r ρ x‖ₑ ≤
      ENNReal.ofReal (2 ^ (2 * finrank ℝ E + 1) * (‖c‖ + r) ^ (finrank ℝ E + 1) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E)) * ρ ^ (1 - (finrank ℝ E : ℝ))) *
        ∫⁻ z in finiteCone x c (2 * ρ) r, ‖weakFDeriv μ U g z‖ₑ ∂μ := by
  set V : Opens E := ⟨finiteCone x c (2 * ρ) r, isOpen_finiteCone x c _ r⟩
  have hVU : V ≤ U := hcone
  have hgV : MemWkp μ V 1 1 g := (hgW.mono_set hVU).mono_exponent hp1
    (((measure_mono (finiteCone_subset_ball x c (2 * ρ) r)).trans_lt measure_ball_lt_top).ne)
  have hBV (s) (hs : 0 < s) (hsρ : s ≤ ρ) : ∀ y ∈ coneBall c r s, x + y ∈ (V : Set E) :=
    fun y hy ↦ add_mem_finiteCone_of_mem_coneBall hs (by linarith) hy
  have hi (s) (hs : 0 < s) (hsρ : s ≤ ρ) : IntegrableOn (fun y ↦ g (x + y)) (coneBall c r s) μ :=
    integrableOn_comp_add_of_memLp hp1 hgW.memLp (measure_coneBall_ne_top μ c r s)
      fun y hy ↦ hcone (hBV s hs hsρ y hy)
  have hI : ∫⁻ z in finiteCone x c (2 * ρ) r, ‖weakFDeriv μ U g z‖ₑ ∂μ =
      eLpNorm (weakFDeriv μ V g) 1 (μ.restrict V) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hgV.memLp_weakFDeriv le_rfl).aestronglyMeasurable]
    exact lintegral_congr_ae (((hgW.hasWeakFDeriv_weakFDeriv le_rfl).mono hVU).weakFDeriv_ae_eq.mono
      fun z hz ↦ by simp only [hz])
  have h := PDEResLib.enorm_coneAverage_half_sub_le hg hr hρ
    (hi (ρ / 2) (half_pos hρ) (by linarith)) (hi ρ hρ le_rfl) le_rfl ENNReal.one_ne_top
    (K := ENNReal.ofReal (2 * ρ * (‖c‖ + r)) * eLpNorm (weakFDeriv μ V g) 1 (μ.restrict V))
    fun k ↦ ?_
  · rwa [ENNReal.toReal_one, div_one, ENNReal.rpow_one, coneBall_inv_mul_eq μ c hr hρ, ← hI] at h
  rcases Set.eq_empty_or_nonempty {z | z - x ∈ coneBall c r (ρ / 2) ∧ z - x + k ∈ coneBall c r ρ}
    with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  refine (hgV.eLpNorm_sub_comp_add_le le_rfl ENNReal.one_ne_top fun z hz t ht ↦ ?_).trans ?_
  · have h₁ : z ∈ (V : Set E) := by simpa using hBV _ (half_pos hρ) (by linarith) _ hz.1
    have h₂ : z + k ∈ (V : Set E) := by simpa [← add_assoc] using hBV ρ hρ le_rfl _ hz.2
    have := (convex_finiteCone x c (2 * ρ) r).add_smul_sub_mem h₁ h₂ ht
    rwa [add_sub_cancel_left] at this
  · gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_lt_of_add_mem_coneBall hr.le hρ hz₀.1 hz₀.2).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The constant of the pointwise bound:
`Λ₀ · 2 (2(‖c‖+r))^{n-1} = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})`. -/
private theorem cone_const_eq (hn : 1 ≤ finrank ℝ E) (ω L r : ℝ) :
    2 ^ (2 * finrank ℝ E + 1) * L ^ (finrank ℝ E + 1) / (ω * r ^ (2 * finrank ℝ E)) *
      (2 * (2 * L) ^ ((finrank ℝ E : ℝ) - 1)) =
      2 ^ (3 * finrank ℝ E + 1) * L ^ (2 * finrank ℝ E) / (ω * r ^ (2 * finrank ℝ E)) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  rw [hm, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow]
  ring

omit [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [NormedAddCommGroup E] in
/-- **Telescoping along an `Lᵖ`-convergent sequence**: if `uⱼ → f` in `Lᵖ(ν)`, `p ≠ 0`, then
`‖f x - u₀ x‖ ≤ ∑ⱼ ‖uⱼ₊₁ x - uⱼ x‖` for a.e. `x`. -/
theorem ae_enorm_sub_le_tsum_of_tendsto_eLpNorm {ν : Measure E} {p : ℝ≥0∞} (hp : p ≠ 0)
    {u : ℕ → E → F} {f : E → F} (h : Tendsto (fun j ↦ eLpNorm (u j - f) p ν) atTop (𝓝 0)) :
    ∀ᵐ x ∂ν, ‖f x - u 0 x‖ₑ ≤ ∑' j, ‖u (j + 1) x - u j x‖ₑ := by
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp h).exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  refine le_of_tendsto' (hx.sub_const (u 0 x)).eNorm fun i ↦ ?_
  rw [← Finset.sum_range_sub (fun j ↦ u j x)]
  exact (eNorm_sum_le _ _).trans (sum_le_tsum _)

/-- **Summation of the dyadic increments**: for `n = dim E ≥ 2`, `f ∈ W^{1,p}(U; F)`, `1 ≤ p`, a
cone `finiteCone x c h r ⊆ U` and `ρⱼ = (h/2) 2^{-j}`,
`∑ⱼ ‖A_{ρⱼ₊₁} f(x) - A_{ρⱼ} f(x)‖ ≤ Λ I₁(1_U ‖Df‖)(x)` with
`Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})`. -/
theorem MemWkp.tsum_enorm_coneAverage_sub_le_rieszPotential {U : Opens E} {f : E → F} {p : ℝ≥0∞}
    (hf : MemWkp μ U p 1 f) (hp1 : 1 ≤ p) (hn : 2 ≤ finrank ℝ E) {c x : E} {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) (hcone : finiteCone x c h r ⊆ U) :
    ∑' j : ℕ, ‖coneAverage μ f c r (h / 2 * (1 / 2) ^ (j + 1)) x -
        coneAverage μ f c r (h / 2 * (1 / 2) ^ j) x‖ₑ ≤
      ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) *
        rieszPotential μ 1 ((U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ) x := by
  have hfg := hf.memLp.aestronglyMeasurable.ae_eq_mk
  set g := hf.memLp.aestronglyMeasurable.mk f
  set Λ₀ : ℝ := 2 ^ (2 * finrank ℝ E + 1) * (‖c‖ + r) ^ (finrank ℝ E + 1) /
    (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))
  have hΛ₀ : 0 ≤ Λ₀ := by positivity
  set G : E → ℝ≥0∞ := (U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ
  have hG : AEMeasurable G μ := (aemeasurable_indicator_iff U.isOpen.measurableSet).2
    (hf.memLp_weakFDeriv le_rfl).aestronglyMeasurable.eNorm
  set ρ : ℕ → ℝ := fun j ↦ h / 2 * (1 / 2) ^ j
  have hρ (j) : 0 < ρ j := by positivity
  have hρh (j) : ρ j ≤ h / 2 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcj (j) : finiteCone x c (2 * ρ j) r ⊆ U :=
    (finiteCone_mono (by linarith [hρh j]) le_rfl).trans hcone
  have hCm (j) := (isOpen_finiteCone x c (2 * ρ j) r).measurableSet
  set K : ℕ → E → ℝ≥0∞ := fun j z ↦ ENNReal.ofReal (ρ j ^ (1 - (finrank ℝ E : ℝ))) *
    (finiteCone x c (2 * ρ j) r).indicator 1 z
  have hterm (j) : ‖coneAverage μ f c r (ρ (j + 1)) x - coneAverage μ f c r (ρ j) x‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal Λ₀ * K j z * G z ∂μ := by
    have hA (i) : coneAverage μ f c r (ρ i) x = coneAverage μ g c r (ρ i) x :=
      coneAverage_congr_ae hfg fun y hy ↦
        hcone (add_mem_finiteCone_of_mem_coneBall (hρ i) (by linarith [hρh i]) hy)
    rw [hA, hA, show ρ (j + 1) = ρ j / 2 by simp only [ρ, pow_succ]; ring]
    refine ((hf.congr_ae hfg).enorm_coneAverage_half_sub_le
      hf.memLp.aestronglyMeasurable.stronglyMeasurable_mk hp1 hr (hρ j) (hcj j)).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (hCm j)]
    refine lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 (weakFDeriv_congr_ae hfg)] with z hz
    by_cases hzj : z ∈ finiteCone x c (2 * ρ j) r
    · simp [G, K, hzj, indicator_of_mem (hcj j hzj), hz (hcj j hzj), Λ₀, ENNReal.ofReal_mul hΛ₀]
    · simp [K, hzj]
  refine (tsum_le_tsum hterm).trans ?_
  rw [← lintegral_tsum (f := fun j z ↦ ENNReal.ofReal Λ₀ * K j z * G z) fun j ↦
    (((measurable_one.indicator (hCm j)).const_mul _).const_mul _).aemeasurable.mul hG]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal Λ₀ * (ENNReal.ofReal (2 * (2 * (‖c‖ + r)) ^
          ((finrank ℝ E : ℝ) - 1)) * ‖x - z‖ₑ ^ (1 - (finrank ℝ E : ℝ))) * G z ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, eNorm_sub_rev]
        gcongr
        exact tsum_rpow_indicator_finiteCone_le hn hr (half_pos hh) x z
    _ = _ := by
        simp_rw [rieszPotential, mul_assoc]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hΛ₀, cone_const_eq (by omega)]

/-- **The pointwise Riesz-potential bound on cones**: let `n = dim E ≥ 2`, `1 ≤ p < ∞`,
`r, h > 0`, `A ⊆ U` measurable with `finiteCone x c h r ⊆ U` for all `x ∈ A`. Every
`f ∈ W^{1,p}(U; F)` satisfies, for a.e. `x ∈ A`,
`‖f(x) - A_{h/2} f(x)‖ ≤ Λ I₁(1_U ‖Df‖)(x)`, `Λ = 2^{3n+1} (‖c‖+r)^{2n} / (μ(B₁) r^{2n})`. -/
theorem MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential {U : Opens E} {A : Set E}
    {f : E → F} {p : ℝ≥0∞} (hf : MemWkp μ U p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hn : 2 ≤ finrank ℝ E) {c : E} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) :
    ∀ᵐ x ∂μ.restrict A, ‖f x - coneAverage μ f c r (h / 2) x‖ₑ ≤
      ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) *
        rieszPotential μ 1 ((U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ) x := by
  have hlim : Tendsto (fun j : ℕ ↦ eLpNorm (coneAverage μ f c r (h / 2 * (1 / 2) ^ j) - f) p
      (μ.restrict A)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j : ℕ ↦ h / 2 * (1 / 2) ^ j * (‖c‖ + r)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (h / 2)).mul_const (‖c‖ + r)
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0)
      (Or.inr (hf.memLp_weakFDeriv le_rfl).eLpNorm_ne_top)
    rw [ENNReal.ofReal_zero, zero_mul] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le)
      fun j ↦ ?_
    rw [eLpNorm_sub_comm]
    exact hf.eLpNorm_sub_coneAverage_le μ F hp1 hp hr (by positivity) ((mul_le_of_le_one_right
      (half_pos hh).le (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (half_lt_self hh))
      hA hAU hcone
  filter_upwards [ae_enorm_sub_le_tsum_of_tendsto_eLpNorm (zero_lt_one.trans_le hp1).ne' hlim,
    ae_restrict_mem hA] with x hx hxA
  simpa using hx.trans (hf.tsum_enorm_coneAverage_sub_le_rieszPotential hp1 hn hr hh (hcone x hxA))

/-- **Pointwise representation on cones**: under the hypotheses of
`MemWkp.ae_enorm_sub_coneAverage_le_rieszPotential`, for a.e. `x ∈ A`,
`‖f(x)‖ ≤ μ(coneBall c r (h/2))^{-1/p} ‖f‖_{Lᵖ(U)} + Λ I₁(1_U ‖Df‖)(x)`. -/
theorem MemWkp.ae_enorm_le_add_rieszPotential {U : Opens E} {A : Set E}
    {f : E → F} {p : ℝ≥0∞} (hf : MemWkp μ U p 1 f) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hn : 2 ≤ finrank ℝ E) {c : E} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hcone : ∀ x ∈ A, finiteCone x c h r ⊆ U) :
    ∀ᵐ x ∂μ.restrict A, ‖f x‖ₑ ≤
      (μ (coneBall c r (h / 2)))⁻¹ ^ (1 / p.toReal) * eLpNorm f p (μ.restrict U) +
      ENNReal.ofReal (2 ^ (3 * finrank ℝ E + 1) * (‖c‖ + r) ^ (2 * finrank ℝ E) /
        (μ.real (ball (0 : E) 1) * r ^ (2 * finrank ℝ E))) *
        rieszPotential μ 1 ((U : Set E).indicator fun z ↦ ‖weakFDeriv μ U f z‖ₑ) x := by
  filter_upwards [hf.ae_enorm_sub_coneAverage_le_rieszPotential hp1 hp hn hr hh hA hAU hcone,
    ae_restrict_mem hA] with x hx hxA
  have hBU : ∀ y ∈ coneBall c r (h / 2), x + y ∈ (U : Set E) := fun y hy ↦
    hcone x hxA (add_mem_finiteCone_of_mem_coneBall (half_pos hh) (half_lt_self hh) hy)
  have h₁ := enorm_coneAverage_le hf.memLp.aestronglyMeasurable hr (half_pos hh) hBU
    (integrableOn_comp_add_of_memLp hp1 hf.memLp (measure_coneBall_ne_top μ c r _) hBU) hp1 hp
  simpa using (eNorm_add_le (coneAverage μ f c r (h / 2) x)
    (f x - coneAverage μ f c r (h / 2) x)).trans (add_le_add h₁ hx)

end Increment

end PDEResLib

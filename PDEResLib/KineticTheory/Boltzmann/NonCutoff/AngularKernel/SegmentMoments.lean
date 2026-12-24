import PDEResLib.KineticTheory.Boltzmann.NonCutoff.AngularKernel.AngularMoments

/-!
# Angular moments at a fixed Taylor point (He (2.9))

In the proof of He, *Sharp bounds for Boltzmann and Landau collision operators* (Ann. Sci. ÉNS
2018), Lemma 2.1, Step 1.1, the variables `v` are changed into the Taylor points `u₂ = κ(v)` of the
segment `[v, v′]` at fixed `v⋆, σ, κ` (`Boltzmann/SegmentGeometry`). In the relative variables
`w = u₂ − v⋆ = a u + b|u|σ`, `u = v − v⋆`, `a + b = 1`, `0 ≤ b < a` (both parametrizations (2.6),
(2.12)), He then bounds the `σ`-integral at fixed `w`,

  `∫ b(cos θ) sin²(θ/2) ψ(r|u| sin(θ/2)) |u|^{2−2s} dσ ≲ r^{−(2−2s)}`   (2.9, `r = 2^l`),

where `u = u(σ)` is the preimage of `w` and `cos θ = ⟪û, σ⟫`.

## Main statement

* `HasAngularTailBound.lintegral_sphere_smulAddNormSmulInv_le`: (2.9) with the constant
  `2^{1−s} c C M (R/r)^{2−2s}`, `c = angularMomentConst d s`, uniformly in `w` and in `(a, b)`.

## Proof and hypotheses compared with He 2018

He uses the pointwise bound (A2) on `b` after the comparison `θ/2 ≤ θ̃ ≤ θ`. Here the only angular
hypotheses are the tail bound `HasAngularTailBound K s C` (`s < 1`) and forward support: the zonal
formula around `w` and the substitution `θ̃ ↦ θ`
(`PDEResLib.lintegral_toSphere_smulAddNormSmulInv_le`: `sin θ̃ ≤ sin θ`, `dθ̃/dθ ≤ 1` on the
forward hemisphere) reduce the integral to a `σ`-integral in a fixed direction with
`|u| = |w|/q(θ) ∈ [|w|, √2|w|]`, which is the minimum moment
`HasAngularTailBound.lintegral_sphere_min_le`. Any `d ≥ 2`, no `s > 0`, and `ψ` only bounded by
`M` and vanishing beyond `R` (no measurability, no smoothness). The endpoint `b = a` (`κ = 1` in
(2.12), `κ = 0` in (2.6)), where the preimage is not unique, is a null set of `κ`.
-/

open MeasureTheory Real Set Metric PDEResLib
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace KineticTheory.Boltzmann.NonCutoff

variable {d : ℕ} {K : CollisionKernel d} {s : ℝ} {C : ℝ≥0}

/-- `(√2)^{2−2s} = 2^{1−s}`. -/
private theorem sqrt_two_rpow (s : ℝ) : √2 ^ (2 - 2 * s) = (2 : ℝ) ^ (1 - s) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- **He (2.9) under the tail bound**: for `w = a u + b|u|σ` (`a + b = 1`, `0 ≤ b < a`) fixed and
`u = u(σ)` its preimage, `cos θ = ⟪û, σ⟫`,
`∫ b(cos θ) sin²(θ/2) |ψ(r|u| sin(θ/2))| |u|^{2−2s} dσ ≤ 2^{1−s} c C M (R/r)^{2−2s}`, for
`|ψ| ≤ M`, `ψ = 0` on `(R, ∞)`, uniformly in `w` and `(a, b)`; `c = angularMomentConst d s`. -/
theorem HasAngularTailBound.lintegral_sphere_smulAddNormSmulInv_le (h : HasAngularTailBound K s C)
    (hK : IsForwardSupported K) (hd : 2 ≤ d) (hs : s < 1) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hab : a + b = 1) (w : Vel d) {ψ : ℝ → ℝ} {M R : ℝ} (hψ : ∀ x, |ψ x| ≤ M)
    (hsupp : ∀ x, R < x → ψ x = 0) (hR : 0 < R) {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ, ENNReal.ofReal
        (K.ang (⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) *
          ((1 - ⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) / 2) *
          |ψ (r * (‖smulAddNormSmulInv a b ↑σ w‖ * √((1 - ⟪smulAddNormSmulInv a b ↑σ w,
            (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) / 2)))| *
          ‖smulAddNormSmulInv a b ↑σ w‖ ^ (2 - 2 * s)) ∂sphereMeasure d ≤
      C * ENNReal.ofReal (2 ^ (1 - s) * angularMomentConst d s * M * (R / r) ^ (2 - 2 * s)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ 0)
  have hp : 0 < 2 - 2 * s := by linarith
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : ∀ σ : Vel d, smulAddNormSmulInv a b σ 0 = 0 := fun σ => by
      simp [smulAddNormSmulInv]
    simp only [h0, norm_zero, zero_rpow hp.ne', mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact bot_le
  set N := ‖w‖
  have hN : 0 < N := norm_pos_iff.2 hw
  have hn : 2 ≤ Module.finrank ℝ (Vel d) := by simpa using hd
  -- `ψ` replaced by `M 1_{[0, R]}`
  set f : ℝ → ℝ → ℝ≥0∞ := fun t ρ => ENNReal.ofReal (K.ang t * ((1 - t) / 2) *
    (if r * (ρ * √((1 - t) / 2)) ≤ R then M else 0) * ρ ^ (2 - 2 * s))
  have hf : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × ℝ => ENNReal.ofReal (K.ang p.1 * ((1 - p.1) / 2) *
      (if r * (p.2 * √((1 - p.1) / 2)) ≤ R then M else 0) * p.2 ^ (2 - 2 * s))
    have ht : Measurable (fun p : ℝ × ℝ => (1 - p.1) / 2) :=
      (measurable_const.sub measurable_fst).div_const _
    have hR : Measurable (fun p : ℝ × ℝ => r * (p.2 * √((1 - p.1) / 2))) :=
      measurable_const.mul (measurable_snd.mul (Real.continuous_sqrt.measurable.comp ht))
    exact (((h.measurable_ang.comp measurable_fst).mul ht).mul
      (Measurable.ite (measurableSet_le hR measurable_const) measurable_const measurable_const)).mul
        (measurable_snd.pow_const _) |>.ennreal_ofReal
  have hf0 : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ ρ, f t ρ = 0 := fun t ht ρ => by
    simp [f, hK.ang_eq_zero ⟨ht.1.le, ht.2⟩]
  have step1 : ∀ σ : sphere (0 : Vel d) 1, ENNReal.ofReal
      (K.ang (⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) *
        ((1 - ⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) / 2) *
        |ψ (r * (‖smulAddNormSmulInv a b ↑σ w‖ * √((1 - ⟪smulAddNormSmulInv a b ↑σ w,
          (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖) / 2)))| *
        ‖smulAddNormSmulInv a b ↑σ w‖ ^ (2 - 2 * s)) ≤
      f (⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖)
        ‖smulAddNormSmulInv a b ↑σ w‖ := fun σ => by
    set u := smulAddNormSmulInv a b (σ : Vel d) w
    have ht := (abs_le.1 (abs_inner_div_norm_le_one u (norm_eq_of_mem_sphere σ))).2
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (K.ang_nonneg _) (by linarith))) (by positivity))
    split_ifs with hx
    · exact hψ _
    · rw [hsupp _ (not_le.1 hx), abs_zero]
  set e : Vel d := N⁻¹ • w
  have he : ‖e‖ = 1 := norm_smul_inv_norm hw
  -- pointwise bound in the fixed direction `e`
  have step3 : ∀ σ : sphere (0 : Vel d) 1,
      f ⟪e, (σ : Vel d)⟫ (N / √(a ^ 2 + 2 * a * b * ⟪e, (σ : Vel d)⟫ + b ^ 2)) ≤
        ENNReal.ofReal (2 ^ (1 - s) * M * N ^ (2 - 2 * s)) * ENNReal.ofReal
          (K.ang ⟪e, (σ : Vel d)⟫ * min ((1 - ⟪e, (σ : Vel d)⟫) / 2) ((R / (r * N)) ^ 2)) := by
    intro σ
    set t := ⟪e, (σ : Vel d)⟫
    obtain ⟨ht1, ht2⟩ := abs_le.1 ((abs_real_inner_le_norm e σ).trans
      (by rw [he, norm_eq_of_mem_sphere σ, one_mul]))
    rcases lt_or_ge t 0 with ht0 | ht0
    · have h0 : K.ang t = 0 := hK.ang_eq_zero ⟨ht1, ht0⟩
      simp only [f]
      rw [h0, zero_mul, zero_mul, zero_mul, ENNReal.ofReal_zero]
      exact bot_le
    set Q := a ^ 2 + 2 * a * b * t + b ^ 2
    have hab0 : 0 ≤ a * b := mul_nonneg (hb.trans hba.le) hb
    have hQ1 : Q ≤ 1 := by nlinarith [mul_nonneg hab0 (sub_nonneg.2 ht2)]
    have hQ2 : 1 ≤ 2 * Q := by nlinarith [sq_nonneg (a - b), mul_nonneg hab0 ht0]
    have hS : 0 < √Q := Real.sqrt_pos.2 (by linarith)
    have hρN : N ≤ N / √Q :=
      (le_div_iff₀ hS).2 (mul_le_of_le_one_right hN.le (Real.sqrt_le_one.mpr hQ1))
    have h2S : 1 ≤ √2 * √Q := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.one_le_sqrt.2 hQ2
    have hρ2 : N / √Q ≤ √2 * N := (div_le_iff₀ hS).2 (by nlinarith)
    have hrpow : (N / √Q) ^ (2 - 2 * s) ≤ 2 ^ (1 - s) * N ^ (2 - 2 * s) := by
      rw [← sqrt_two_rpow, ← mul_rpow (by positivity) hN.le]
      exact rpow_le_rpow (by positivity) hρ2 hp.le
    simp only [f]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hx
    · have hsq : √((1 - t) / 2) ≤ R / (r * N) := by
        rw [le_div_iff₀ (mul_pos hr hN)]
        calc √((1 - t) / 2) * (r * N) = r * (N * √((1 - t) / 2)) := by ring
          _ ≤ r * (N / √Q * √((1 - t) / 2)) := by gcongr
          _ ≤ R := hx
      have hmin : min ((1 - t) / 2) ((R / (r * N)) ^ 2) = (1 - t) / 2 := by
        refine min_eq_left ?_
        calc (1 - t) / 2 = √((1 - t) / 2) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      have hA : 0 ≤ K.ang t * ((1 - t) / 2) * M :=
        mul_nonneg (mul_nonneg (K.ang_nonneg _) (by linarith)) hM
      rw [hmin]
      calc K.ang t * ((1 - t) / 2) * M * (N / √Q) ^ (2 - 2 * s) ≤
            K.ang t * ((1 - t) / 2) * M * (2 ^ (1 - s) * N ^ (2 - 2 * s)) :=
          mul_le_mul_of_nonneg_left hrpow hA
        _ = _ := by ring
    · rw [mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity))
        (mul_nonneg (K.ang_nonneg _) (le_min (by linarith) (sq_nonneg _)))
  calc _ ≤ ∫⁻ σ, f (⟪smulAddNormSmulInv a b ↑σ w, (σ : Vel d)⟫ / ‖smulAddNormSmulInv a b ↑σ w‖)
          ‖smulAddNormSmulInv a b ↑σ w‖ ∂sphereMeasure d := lintegral_mono step1
    _ ≤ ∫⁻ σ, f ⟪e, (σ : Vel d)⟫ (N / √(a ^ 2 + 2 * a * b * ⟪e, (σ : Vel d)⟫ + b ^ 2))
          ∂sphereMeasure d :=
        lintegral_toSphere_smulAddNormSmulInv_le hn hb hba hw he hf hf0
    _ ≤ ENNReal.ofReal (2 ^ (1 - s) * M * N ^ (2 - 2 * s)) *
          (C * ENNReal.ofReal (angularMomentConst d s * (R / (r * N)) ^ (2 - 2 * s))) := by
        refine (lintegral_mono step3).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (h.lintegral_sphere_min_le hd hs he (div_pos hR (mul_pos hr hN))) _
    _ = _ := by
        have hNp := (rpow_pos_of_pos hN (2 - 2 * s)).ne'
        rw [mul_left_comm, ← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg (by positivity) hM) (by positivity)), ← div_div,
          div_rpow (div_pos hR hr).le hN.le]
        congr 2
        field_simp

/-- The large-displacement companion to He (2.9), after the change to a
fixed point on the collision segment. The radial weight cancels the
relative-velocity factor in the angular tail. -/
theorem HasAngularTailBound.lintegral_sphere_smulAddNormSmulInv_gt_le
    (h : HasAngularTailBound K s C) (hK : IsForwardSupported K) (hd : 2 ≤ d)
    (hs₀ : 0 ≤ s) (hs : s < 1) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hab : a + b = 1) (w : Vel d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ σ : sphere (0 : Vel d) 1,
      (let u := smulAddNormSmulInv a b (σ : Vel d) w
       let t := ⟪u, (σ : Vel d)⟫ / ‖u‖
       if r < ‖u‖ * √((1 - t) / 2) then ENNReal.ofReal (K.ang t * ‖u‖ ^ (-2 * s)) else 0)
      ∂sphereMeasure d ≤
        C * ENNReal.ofReal (2 ^ s * angularMomentConst d s * r ^ (-2 * s)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [smulAddNormSmulInv, not_lt.mpr hr.le]
  let N := ‖w‖
  have hN : 0 < N := norm_pos_iff.2 hw
  let e : Vel d := N⁻¹ • w
  have he : ‖e‖ = 1 := norm_smul_inv_norm hw
  let f (t ρ : ℝ) : ℝ≥0∞ :=
    if r < ρ * √((1 - t) / 2) then ENNReal.ofReal (K.ang t * ρ ^ (-2 * s)) else 0
  have hf : Measurable (Function.uncurry f) := by
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    · exact ((h.measurable_ang.comp measurable_fst).mul
        (measurable_snd.pow_const _)).ennreal_ofReal
    · exact measurable_const
  have hf0 : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ ρ, f t ρ = 0 := fun t ht ρ => by
    simp [f, hK.ang_eq_zero ⟨ht.1.le, ht.2⟩]
  let δ := r / (√2 * N)
  have hδ : 0 < δ := by positivity
  let A := N ^ (-2 * s) / δ ^ 2
  have hA : 0 ≤ A := by positivity
  have hpt (σ : sphere (0 : Vel d) 1) :
      f ⟪e, (σ : Vel d)⟫ (N / √(a ^ 2 + 2 * a * b * ⟪e, (σ : Vel d)⟫ + b ^ 2)) ≤
        ENNReal.ofReal A * ENNReal.ofReal
          (K.ang ⟪e, (σ : Vel d)⟫ * min ((1 - ⟪e, (σ : Vel d)⟫) / 2) (δ ^ 2)) := by
    let t := ⟪e, (σ : Vel d)⟫
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 ((abs_real_inner_le_norm e σ).trans
      (by rw [he, norm_eq_of_mem_sphere σ, one_mul]))
    let Q := a ^ 2 + 2 * a * b * t + b ^ 2
    change f t (N / √Q) ≤ ENNReal.ofReal A *
      ENNReal.ofReal (K.ang t * min ((1 - t) / 2) (δ ^ 2))
    rcases lt_or_ge t 0 with ht | ht
    · simp [f, show K.ang t = 0 from hK.ang_eq_zero ⟨ht₁, ht⟩]
    have hab₀ : 0 ≤ a * b := mul_nonneg (hb.trans hba.le) hb
    have hQ₁ : Q ≤ 1 := by nlinarith [mul_nonneg hab₀ (sub_nonneg.2 ht₂)]
    have hQ₂ : 1 ≤ 2 * Q := by nlinarith [sq_nonneg (a - b), mul_nonneg hab₀ ht]
    have hS : 0 < √Q := Real.sqrt_pos.2 (by linarith)
    have hρN : N ≤ N / √Q :=
      (le_div_iff₀ hS).2 (mul_le_of_le_one_right hN.le (Real.sqrt_le_one.mpr hQ₁))
    have h₂S : 1 ≤ √2 * √Q := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.one_le_sqrt.2 hQ₂
    have hρ₂ : N / √Q ≤ √2 * N := (div_le_iff₀ hS).2 (by nlinarith)
    unfold f
    split_ifs with hx
    · have hδ' : δ ≤ √((1 - t) / 2) := by
        apply (div_le_iff₀ (by positivity : 0 < √2 * N)).2
        calc r ≤ (N / √Q) * √((1 - t) / 2) := hx.le
          _ ≤ (√2 * N) * √((1 - t) / 2) :=
            mul_le_mul_of_nonneg_right hρ₂ (Real.sqrt_nonneg _)
          _ = _ := mul_comm _ _
      rw [min_eq_right ((pow_le_pow_left₀ hδ.le hδ' 2).trans_eq
        (Real.sq_sqrt (by linarith))), ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ K.ang t * N ^ (-2 * s) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hN hρN (by linarith)) (K.ang_nonneg _)
        _ = _ := by dsimp [A]; field_simp
    · exact bot_le
  calc
    _ ≤ ∫⁻ σ : sphere (0 : Vel d) 1,
        f ⟪e, (σ : Vel d)⟫ (N / √(a ^ 2 + 2 * a * b * ⟪e, (σ : Vel d)⟫ + b ^ 2))
        ∂sphereMeasure d :=
      lintegral_toSphere_smulAddNormSmulInv_le (by simpa using hd) hb hba hw he hf hf0
    _ ≤ ENNReal.ofReal A *
        (C * ENNReal.ofReal (angularMomentConst d s * δ ^ (2 - 2 * s))) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (h.lintegral_sphere_min_le hd hs he hδ) _
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul hA]
      congr 2
      have hδpow : δ ^ (2 - 2 * s) = δ ^ 2 * δ ^ (-2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hδ]
        norm_num [sub_eq_add_neg]
      have hpow : N ^ (-2 * s) * δ ^ (-2 * s) = 2 ^ s * r ^ (-2 * s) := by
        rw [← Real.mul_rpow hN.le hδ.le, show N * δ = r / √2 by dsimp [δ]; field_simp,
          Real.div_rpow hr.le (by positivity)]
        have hsqrt : (√2 : ℝ) ^ (-2 * s) = (2 ^ s)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
            show (1 / 2 : ℝ) * (-2 * s) = -s by ring, Real.rpow_neg (by norm_num)]
        rw [hsqrt, div_inv_eq_mul, mul_comm]
      rw [hδpow, show A * (angularMomentConst d s * (δ ^ 2 * δ ^ (-2 * s))) =
          angularMomentConst d s * (N ^ (-2 * s) * δ ^ (-2 * s)) by dsimp [A]; field_simp,
        hpow]
      ring

end KineticTheory.Boltzmann.NonCutoff

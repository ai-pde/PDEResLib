import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.HarnackProof

/-!
# The nonlocal Hölder estimate: decay of oscillation

Caffarelli–Silvestre (CPAM 2009), Lemma 11.2, with the ratio `N` of consecutive balls large enough
for the `L^ε` lemma:

* `exists_le_of_half_volume_le_of_isNonlocalPucciSuper` — **measure to pointwise**: a
  supersolution `v ≥ 0` in `B_1`, with small right-hand side and small nonlocal tail of `v⁻`,
  which is `≥ 1` on half of `B_{1/N}`, is `≥ θ` on `B_{1/N}`;
* `tail_le_of_growth` — the tail of `v⁻` is small when `v ≥ −2((N|x|)^α − 1)` outside `B_1` and
  `α` is small;
* `exists_oscillation_decay_of_isNonlocalPucci` — the oscillation of `u` on `B_{N^{−k}}` is
  `≤ N^{−αk}`, for `|u| ≤ 1/2`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), Lemma 11.2.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

variable (d) in
/-- **Measure to pointwise** for nonnegative supersolutions with small tails: a step in the proof
of the nonlocal Hölder estimate (Caffarelli–Silvestre, Lemma 11.2). -/
theorem exists_le_of_half_volume_le_of_isNonlocalPucciSuper (hd : 0 < d) {lam Lam σ₀ : ℝ}
    (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ (N : ℕ) (θ ε₂ : ℝ), 2 ≤ N ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < ε₂ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ v : E → ℝ, IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₂) (ball 0 1) v →
      (∀ y ∈ ball (0 : E) 1, 0 ≤ v y) →
      (∀ x ∈ ball (0 : E) (1 / 2), ENNReal.ofReal (2 * (2 - σ) * Lam) *
        ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤ ENNReal.ofReal ε₂) →
      ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
        volume {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ v y} →
      ∀ y ∈ ball (0 : E) (1 / N), θ ≤ v y := by
  obtain ⟨ε, CL, K, hε, hCL, hK, hLE⟩ := lEps_isNonlocalPucciSuper d hd hl hlL hσ₀
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  set N : ℕ := ⌈4 * K + 2⌉₊ with hN_def
  have hN : 4 * K + 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  set θ : ℝ := min (1 / 2) ((ω / (2 ^ (d + 2) * CL)) ^ (1 / ε) / 2) with hθ_def
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθCL : CL * (2 * θ) ^ ε ≤ ω / 2 ^ (d + 2) := by
    have h1 : 2 * θ ≤ (ω / (2 ^ (d + 2) * CL)) ^ (1 / ε) := by
      have := min_le_right (1 / 2 : ℝ) ((ω / (2 ^ (d + 2) * CL)) ^ (1 / ε) / 2); linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
    calc CL * (2 * θ) ^ ε ≤ CL * (ω / (2 ^ (d + 2) * CL)) := mul_le_mul_of_nonneg_left h2 hCL.le
      _ = ω / 2 ^ (d + 2) := by field_simp
  refine ⟨N, θ, θ / 4, hN2, hθ, min_le_left _ _, by positivity, ?_⟩
  intro σ hσ hσ2 v hv hv0 htail hdens x hx
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hx1 : x ∈ ball (0 : E) 1 := ball_subset_ball (by
    rw [div_le_one hN0]; linarith) hx
  by_contra hvx
  rw [not_le] at hvx
  -- `w = v⁺` is a supersolution in `B_{1/2}`
  have hw := (hv.mono (ball_subset_ball (by norm_num) : ball (0 : E) (1 / 2) ⊆ ball 0 1)
    fun _ _ ↦ le_rfl).max_zero hd hσ0 hσ2 hl hlL (U := ball 0 1)
    (ball_subset_ball (by norm_num)) hv0 (by positivity) (by positivity : (0 : ℝ) ≤ θ / 4) htail
  set ρ : ℝ := 2 / N with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ_def, div_le_one hN0]; linarith
  have hball : ball x (K * ρ) ⊆ ball (0 : E) (1 / 2) := ball_subset_ball' (by
    rw [dist_zero_right]
    rw [mem_ball_zero_iff] at hx
    have : K * ρ + 1 / N ≤ 1 / 2 := by
      rw [hρ_def, mul_div_assoc', ← add_div, div_le_iff₀ hN0]; linarith
    linarith)
  have hwx : max (v x) 0 ≤ θ := by rw [max_eq_left (hv0 x hx1)]; exact hvx.le
  have hρσ : (θ / 4 + θ / 4) * ρ ^ σ ≤ θ := by
    have : ρ ^ σ ≤ 1 := Real.rpow_le_one hρ.le hρ1 hσ0.le
    nlinarith [Real.rpow_nonneg hρ.le σ]
  have hLEx := hLE σ hσ hσ2 x ρ (θ / 4 + θ / 4) θ (fun y ↦ max (v y) 0) hρ (by positivity) hθ
    (hw.mono hball fun _ _ ↦ le_rfl) (fun _ ↦ le_max_right _ _) hwx hρσ (1 / 2) (by norm_num)
  have hsub : {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ v y} ⊆
      {y | y ∈ ball x ρ ∧ 1 / 2 < max (v y) 0} := by
    rintro y ⟨hy, hvy⟩
    refine ⟨?_, by linarith [le_max_left (v y) 0]⟩
    rw [mem_ball_zero_iff] at hy hx
    rw [mem_ball, dist_eq_norm, hρ_def]
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < 1 / N + 1 / N := add_lt_add hy hx
      _ = 2 / N := by ring
  have key := hdens.trans ((measure_mono hsub).trans hLEx)
  rw [volume_ball_eq _ (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have h1 : (θ / (1 / 2)) = 2 * θ := by ring
  rw [h1] at key
  have h2 : ρ ^ d = 2 ^ d * (1 / N) ^ d := by rw [hρ_def, ← mul_pow]; ring
  have h3 : CL * ρ ^ d * (2 * θ) ^ ε ≤ (1 / N) ^ d * ω / 4 := by
    rw [h2]
    calc CL * (2 ^ d * (1 / N) ^ d) * (2 * θ) ^ ε = 2 ^ d * (1 / N) ^ d * (CL * (2 * θ) ^ ε) := by
          ring
      _ ≤ 2 ^ d * (1 / N) ^ d * (ω / 2 ^ (d + 2)) := by gcongr
      _ = (1 / N) ^ d * ω / 4 := by rw [pow_add]; field_simp; norm_num
  have h4 : 0 < (1 / (N : ℝ)) ^ d * ω := by positivity
  linarith

/-- `∫_{|y| ≥ 1/2} 2((2N|y|)^α − 1) |y|^{−d−σ} dy = 2 d |B_1| 2^σ (N^α/(σ − α) − 1/σ)`. -/
theorem integral_growth (hd : 0 < d) {N α σ : ℝ} (hN : 0 < N) (hα : 0 < α) (hασ : α < σ) :
    IntegrableOn (fun y : E ↦ 2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y) (ball 0 (1 / 2))ᶜ ∧
    ∫ y in (ball (0 : E) (1 / 2))ᶜ, 2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y =
      2 * d * volume.real (ball (0 : E) 1) * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ) := by
  have hσ : 0 < σ := hα.trans hασ
  have h1 := integrableOn_compl_ball_rpow hd (by linarith : 0 < σ - α)
    (by norm_num : (0 : ℝ) < 1 / 2) (d := d)
  have h2 := integrableOn_compl_ball_kernel hd hσ (by norm_num : (0 : ℝ) < 1 / 2) (d := d)
  have heq : EqOn (fun y : E ↦ 2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y)
      (fun y ↦ 2 * (2 * N) ^ α * ‖y‖ ^ (-((d : ℝ) + (σ - α))) - 2 * nlKernel d σ y)
      (ball 0 (1 / 2))ᶜ := fun y hy ↦ by
    have hy0 : 0 < ‖y‖ := by
      have : (1 / 2 : ℝ) ≤ ‖y‖ := by simpa using hy
      linarith
    simp only [nlKernel]
    rw [Real.mul_rpow (by positivity) hy0.le, show -((d : ℝ) + (σ - α)) = α + -((d : ℝ) + σ) by
      ring, Real.rpow_add hy0]
    ring
  have hint : IntegrableOn
      (fun y : E ↦ 2 * (2 * N) ^ α * ‖y‖ ^ (-((d : ℝ) + (σ - α))) - 2 * nlKernel d σ y)
      (ball 0 (1 / 2))ᶜ := (h1.const_mul _).sub (h2.const_mul 2)
  refine ⟨hint.congr_fun heq.symm measurableSet_ball.compl, ?_⟩
  rw [setIntegral_congr_fun measurableSet_ball.compl heq, integral_sub (h1.const_mul _)
    (h2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_compl_ball_rpow hd (by linarith) (by norm_num), integral_compl_ball_kernel hd hσ
    (by norm_num)]
  have e1 : (1 / 2 : ℝ) ^ (-(σ - α)) = 2 ^ σ * 2 ^ (-α) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
      Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have e2 : (1 / 2 : ℝ) ^ (-σ) = 2 ^ σ := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  have e3 : (2 * N) ^ α * 2 ^ (-α) = N ^ α := by
    rw [Real.mul_rpow (by norm_num) hN.le, mul_comm (2 ^ α), mul_assoc, ← Real.rpow_add
      (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
  rw [e1, e2]
  have e4 : 2 * (2 * N) ^ α * (d * volume.real (ball (0 : E) 1) * (2 ^ σ * 2 ^ (-α)) / (σ - α)) =
      2 * d * volume.real (ball (0 : E) 1) * 2 ^ σ * (((2 * N) ^ α * 2 ^ (-α)) / (σ - α)) := by
    ring
  rw [e4, e3]
  ring

variable (d) in
/-- **Small tails from slow growth**: if `v ≥ 0` in `B_1` and `v ≥ −2((N|x|)^α − 1)` outside,
then for small `α` the nonlocal effect of `v⁻` at points of `B_{1/2}` is `≤ ε₂`, uniformly in
`σ ∈ [σ₀, 2)`. -/
theorem tail_le_of_growth (hd : 0 < d) {σ₀ Lam N ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hL : 0 ≤ Lam)
    (hN : 1 < N) (hε₂ : 0 < ε₂) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ σ₀ / 2 ∧ ∀ α, 0 < α → α ≤ α₀ → ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ v : E → ℝ, (∀ y ∈ ball (0 : E) 1, 0 ≤ v y) →
      (∀ y : E, 1 ≤ ‖y‖ → -(2 * ((N * ‖y‖) ^ α - 1)) ≤ v y) →
      ∀ x ∈ ball (0 : E) (1 / 2), ENNReal.ofReal (2 * (2 - σ) * Lam) *
        ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤ ENNReal.ofReal ε₂ := by
  set ω := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := volume_real_ball_pos d
  set δ : ℝ := ε₂ * σ₀ ^ 2 / (192 * Lam * d * ω + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hlogN : 0 < Real.log N := Real.log_pos hN
  set α₀ : ℝ := min (σ₀ / 2) (min δ (Real.log (1 + δ) / Real.log N))
  have hα₀ : 0 < α₀ := lt_min (by positivity) (lt_min hδ (div_pos (Real.log_pos (by linarith))
    hlogN))
  refine ⟨α₀, hα₀, min_le_left _ _, fun α hα hαα₀ σ hσ hσ2 v hv0 hvg x hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hασ : α ≤ σ₀ / 2 := hαα₀.trans (min_le_left _ _)
  have hαδ : α ≤ δ := hαα₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNα : N ^ α ≤ 1 + δ := by
    have h1 : α ≤ Real.log (1 + δ) / Real.log N :=
      hαα₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hlogN] at h1
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by linarith : (0 : ℝ) < 1 + δ)]
    exact Real.exp_le_exp.2 (by linarith)
  have hNα1 : 1 ≤ N ^ α := Real.one_le_rpow hN.le hα.le
  obtain ⟨hBint, hBeq⟩ := integral_growth hd (by linarith : (0 : ℝ) < N) hα
    (by linarith : α < σ) (d := d)
  rw [mem_ball_zero_iff] at hx
  -- pointwise domination
  have hdom : ∀ y : E, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤
      (ball (0 : E) (1 / 2))ᶜ.indicator
        (fun y ↦ ENNReal.ofReal (2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y)) y := by
    intro y
    have hk := nlKernel_nonneg σ y
    by_cases hxy : x + y ∈ ball (0 : E) 1
    · rw [max_eq_right (by linarith [hv0 _ hxy]), zero_mul, ENNReal.ofReal_zero]
      exact bot_le
    · rw [mem_ball_zero_iff, not_lt] at hxy
      have hy : (1 / 2 : ℝ) ≤ ‖y‖ := by linarith [norm_add_le x y]
      rw [indicator_of_mem (show y ∈ (ball (0 : E) (1 / 2))ᶜ by simpa using hy)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hk)
      refine max_le ?_ ?_
      · have h1 := hvg (x + y) hxy
        have h2 : N * ‖x + y‖ ≤ 2 * N * ‖y‖ := by nlinarith [norm_add_le x y]
        have h3 : (N * ‖x + y‖) ^ α ≤ (2 * N * ‖y‖) ^ α :=
          Real.rpow_le_rpow (by positivity) h2 hα.le
        linarith
      · have : 1 ≤ (2 * N * ‖y‖) ^ α := Real.one_le_rpow (by nlinarith) hα.le
        linarith
  have hlin : ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤
      ENNReal.ofReal (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ)) := by
    refine (lintegral_mono hdom).trans (le_of_eq ?_)
    rw [lintegral_indicator measurableSet_ball.compl, ← hBeq,
      ofReal_integral_eq_lintegral_ofReal hBint]
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall fun y hy ↦ ?_)
    have hy : (1 / 2 : ℝ) ≤ ‖y‖ := by simpa using hy
    have : 1 ≤ (2 * N * ‖y‖) ^ α := Real.one_le_rpow (by nlinarith) hα.le
    exact mul_nonneg (by linarith) (nlKernel_nonneg σ y)
  -- the numerical bound
  have hbr : N ^ α / (σ - α) - 1 / σ ≤ 2 * (2 * δ + δ) / σ₀ ^ 2 := by
    have hσα : σ₀ / 2 ≤ σ - α := by linarith
    rw [div_sub_div _ _ (by linarith) hσ0.ne', div_le_div_iff₀ (by nlinarith) (by positivity)]
    have h1 : N ^ α * σ - (σ - α) * 1 ≤ 2 * δ + δ := by nlinarith
    have h2 : σ₀ ^ 2 / 2 ≤ (σ - α) * σ := by nlinarith
    nlinarith
  have hfin : 2 * (2 - σ) * Lam * (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ)) ≤ ε₂ := by
    have h2σ : (2 : ℝ) ^ σ ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ2.le
      norm_num at this; linarith
    have hpos : 0 ≤ N ^ α / (σ - α) - 1 / σ := by
      rw [sub_nonneg, div_le_div_iff₀ hσ0 (by linarith)]; nlinarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc 2 * (2 - σ) * Lam * (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ))
        ≤ 2 * 2 * Lam * (2 * d * ω * 4 * (2 * (2 * δ + δ) / σ₀ ^ 2)) := by
          gcongr
          · linarith
      _ = 192 * Lam * d * ω * δ / σ₀ ^ 2 := by ring
      _ ≤ ε₂ := by
          rw [hδ_def, div_le_iff₀ (by positivity)]
          rw [show 192 * Lam * d * ω * (ε₂ * σ₀ ^ 2 / (192 * Lam * d * ω + 1)) =
            ε₂ * σ₀ ^ 2 * (192 * Lam * d * ω / (192 * Lam * d * ω + 1)) by ring]
          have : 192 * Lam * d * ω / (192 * Lam * d * ω + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_le_of_le_one_right (by positivity) this
  calc ENNReal.ofReal (2 * (2 - σ) * Lam) *
        ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y)
      ≤ ENNReal.ofReal (2 * (2 - σ) * Lam) *
          ENNReal.ofReal (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ)) := by gcongr
    _ ≤ ENNReal.ofReal ε₂ := by
        rw [← ENNReal.ofReal_mul (by nlinarith)]; exact ENNReal.ofReal_le_ofReal hfin

/-- **Rescaling a supersolution** to unit scale: from `𝓜⁻ u ≤ ε` in `B_1` to
`𝓜⁻ (a (u(r ·) + c)) ≤ a r^σ ε` in `B_1`, for `0 < r ≤ 1`, `a > 0`. -/
theorem IsNonlocalPucciSuper.rescale {σ lam Lam ε : ℝ} (hσ0 : 0 < σ) {u : E → ℝ}
    (hu : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε) (ball 0 1) u) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IsNonlocalPucciSuper σ lam Lam (fun _ ↦ a * (r ^ σ * ε)) (ball 0 1)
      (fun z ↦ a * (u (r • z) + c)) := by
  have h1 : ball (0 : E) (r * r⁻¹) = ball 0 1 := by rw [mul_inv_cancel₀ hr.ne']
  rw [← h1] at hu
  have h2 := ((hu.comp_affine hσ0.le hr).mono (ball_subset_ball (one_le_inv_iff₀.2 ⟨hr, hr1⟩))
    (fun _ _ ↦ le_rfl)).add_const hσ0 c |>.const_mul ha
  simpa using h2

variable (d) in
/-- **Measure to pointwise with growth**: `exists_le_of_half_volume_le_of_isNonlocalPucciSuper`
with the tail controlled by `tail_le_of_growth`. -/
theorem exists_le_of_half_volume_le_of_isNonlocalPucciSuper_of_growth (hd : 0 < d)
    {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ (N : ℕ) (θ ε₂ α₀ : ℝ), 2 ≤ N ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < ε₂ ∧ 0 < α₀ ∧ α₀ ≤ σ₀ / 2 ∧
      ∀ α, 0 < α → α ≤ α₀ → ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ v : E → ℝ, IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₂) (ball 0 1) v →
      (∀ y ∈ ball (0 : E) 1, 0 ≤ v y) →
      (∀ y : E, 1 ≤ ‖y‖ → -(2 * (((N : ℝ) * ‖y‖) ^ α - 1)) ≤ v y) →
      ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
        volume {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ v y} →
      ∀ y ∈ ball (0 : E) (1 / N), θ ≤ v y := by
  obtain ⟨N, θ, ε₂, hN, hθ, hθ1, hε₂, hdec⟩ := exists_le_of_half_volume_le_of_isNonlocalPucciSuper d
    hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨α₀, hα₀, hα₀σ, htail⟩ := tail_le_of_growth d hd hσ₀ (hl.le.trans hlL) hN1 hε₂
  exact ⟨N, θ, ε₂, α₀, hN, hθ, hθ1, hε₂, hα₀, hα₀σ, fun α hα hαα₀ σ hσ hσ2 v hv hv0 hvg hdens ↦
    hdec σ hσ hσ2 v hv hv0 (htail α hα hαα₀ σ hσ hσ2 v hv0 hvg) hdens⟩

/-- `(N^{−α})^n = (N^n)^{−α}`. -/
theorem rpow_neg_pow {N α : ℝ} (hN : 0 ≤ N) (n : ℕ) : (N ^ (-α)) ^ n = (N ^ n) ^ (-α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN, ← Real.rpow_natCast N, ← Real.rpow_mul hN,
    mul_comm]

/-- **Growth from the history of the iteration.** If `m_i ≤ u ≤ M_i` on `B_{N^{−i}}` with
`M_i − m_i = q^i`, `q = N^{−α}`, for `i ≤ k`, `m` increasing, `M` decreasing, `M₀ = 1/2` and
`|u| ≤ 1/2`, then outside `B_1` both normalized functions `2(u(N^{−k}·) − m_k)/q^k` and
`2(M_k − u(N^{−k}·))/q^k` are `≥ −2((N|z|)^α − 1)`. -/
theorem growth_of_history {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 ≤ α) {u : E → ℝ}
    (hu : ∀ x, |u x| ≤ 1 / 2) {m M : ℕ → ℝ} (hm : Monotone m) (hM : Antitone M) {k : ℕ}
    (hM0 : M 0 = 1 / 2)
    (hlen : ∀ i ≤ k, M i - m i = ((N : ℝ) ^ (-α)) ^ i)
    (hbd : ∀ i ≤ k, ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i), m i ≤ u y ∧ u y ≤ M i)
    (z : E) (hz : 1 ≤ ‖z‖) :
    -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤
        2 / ((N : ℝ) ^ (-α)) ^ k * (u ((1 / (N : ℝ)) ^ k • z) - m k) ∧
      -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤
        2 / ((N : ℝ) ^ (-α)) ^ k * (M k - u ((1 / (N : ℝ)) ^ k • z)) := by
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set q : ℝ := (N : ℝ) ^ (-α) with hq_def
  have hq : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hqk : 0 < q ^ k := pow_pos hq k
  have hm0 : m 0 = -1 / 2 := by
    have := hlen 0 (Nat.zero_le _); rw [hM0] at this; simp at this; linarith
  -- a common lower bound: `X ≥ q^k − q^k P` with `P ≤ (N|z|)^α` gives the claim
  have key : ∀ X P : ℝ, q ^ k - q ^ k * P ≤ X → P ≤ ((N : ℝ) * ‖z‖) ^ α →
      -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤ 2 / q ^ k * X := by
    intro X P hX hP
    have : 2 / q ^ k * X ≥ 2 / q ^ k * (q ^ k - q ^ k * P) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have e : 2 / q ^ k * (q ^ k - q ^ k * P) = 2 * (1 - P) := by field_simp
    linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hz hN1
  have hNz : (0 : ℝ) ≤ N * ‖z‖ := by positivity
  by_cases hnk : n + 1 ≤ k
  · -- `z` lies in the ball of generation `i = k − (n+1)`
    set i := k - (n + 1) with hi
    have hik : i + (n + 1) = k := by omega
    have hmem : (1 / (N : ℝ)) ^ k • z ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), ← hik, pow_add,
        mul_assoc]
      refine mul_lt_of_lt_one_right (by positivity) ?_
      rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; exact hn2
    obtain ⟨h1, h2⟩ := hbd i (by omega) _ hmem
    have hqi : q ^ k = q ^ i * q ^ (n + 1) := by rw [← pow_add, hik]
    have hP : 1 / q ^ (n + 1) ≤ ((N : ℝ) * ‖z‖) ^ α := by
      rw [hq_def, rpow_neg_pow hN0.le, Real.rpow_neg (by positivity), one_div, inv_inv]
      exact Real.rpow_le_rpow (by positivity) (by rw [pow_succ']; nlinarith) hα
    have hqq : q ^ i = q ^ k * (1 / q ^ (n + 1)) := by rw [hqi]; field_simp
    have hli := hlen i (by omega)
    have hlk := hlen k le_rfl
    have hmi := hm (show i ≤ k by omega)
    have hMi := hM (show i ≤ k by omega)
    constructor
    · exact key _ _ (by rw [← hqq]; linarith) hP
    · exact key _ _ (by rw [← hqq]; linarith) hP
  · -- far away: the global bound `|u| ≤ 1/2`
    rw [not_le] at hnk
    have hP : 1 / q ^ k ≤ ((N : ℝ) * ‖z‖) ^ α := by
      rw [hq_def, rpow_neg_pow hN0.le, Real.rpow_neg (by positivity), one_div, inv_inv]
      refine Real.rpow_le_rpow (by positivity) ?_ hα
      calc (N : ℝ) ^ k ≤ N ^ n := pow_le_pow_right₀ hN1.le (by omega)
        _ ≤ ‖z‖ := hn1
        _ ≤ N * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hN1.le
    have hqq : (1 : ℝ) = q ^ k * (1 / q ^ k) := by field_simp
    have hlk := hlen k le_rfl
    have hmk := hm (Nat.zero_le k)
    have hMk := hM (Nat.zero_le k)
    have hu' := abs_le.1 (hu ((1 / (N : ℝ)) ^ k • z))
    constructor
    · exact key _ _ (by rw [← hqq]; linarith) hP
    · exact key _ _ (by rw [← hqq]; linarith) hP

/-- Extending monotone sequences after the index `k`. -/
theorem extend_seq {m M : ℕ → ℝ} (hm : Monotone m) (hM : Antitone M) {k : ℕ} {a b : ℝ}
    (ha : m k ≤ a) (hb : b ≤ M k) :
    Monotone (fun i ↦ if i ≤ k then m i else a) ∧ Antitone
        (fun i ↦ if i ≤ k then M i else b) := by
  constructor
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    rcases lt_trichotomy n k with h | rfl | h
    · simp [h.le, Nat.succ_le_of_lt h, hm (Nat.le_succ n)]
    · simpa using ha
    · simp [h.not_ge, (h.trans (Nat.lt_succ_self n)).not_ge]
  · refine antitone_nat_of_succ_le fun n ↦ ?_
    rcases lt_trichotomy n k with h | rfl | h
    · simp [h.le, Nat.succ_le_of_lt h, hM (Nat.le_succ n)]
    · simpa using hb
    · simp [h.not_ge, (h.trans (Nat.lt_succ_self n)).not_ge]

/-- `(N^{−k})^σ ≤ (N^{−α})^k` for `N ≥ 1`, `α ≤ σ`. -/
theorem pow_rpow_le_rpow_pow {N α σ : ℝ} (hN : 1 ≤ N) (hασ : α ≤ σ) (k : ℕ) :
    ((1 / N) ^ k) ^ σ ≤ (N ^ (-α)) ^ k := by
  have hN0 : 0 < N := by linarith
  rw [rpow_neg_pow hN0.le, one_div_pow, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg
    (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hN) (by linarith)

variable (d) in
/-- **Iterated oscillation decay** (CS Lemma 11.2): the decay of oscillation behind the nonlocal
Hölder estimate. -/
theorem exists_oscillation_decay_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ (N : ℕ) (α ε₄ : ℝ), 2 ≤ N ∧ 0 < α ∧ 0 < ε₄ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ u : E → ℝ,
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -ε₄) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₄) (ball 0 1) u → (∀ x, |u x| ≤ 1 / 2) →
      ∀ k : ℕ, ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ M 0 = 1 / 2 ∧
        ∀ i ≤ k, M i - m i = ((N : ℝ) ^ (-α)) ^ i ∧
          ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i), m i ≤ u y ∧ u y ≤ M i := by
  obtain ⟨N, θ, ε₂, α₀, hN, hθ, hθ1, hε₂, hα₀, hα₀σ, hdec⟩ :=
    exists_le_of_half_volume_le_of_isNonlocalPucciSuper_of_growth d hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hθ2 : 0 < 1 - θ / 2 := by linarith
  set α₁ : ℝ := Real.log (1 / (1 - θ / 2)) / Real.log N
  have hα₁ : 0 < α₁ := div_pos (Real.log_pos (by rw [lt_div_iff₀ hθ2]; linarith)) hlogN
  set α := min α₀ α₁
  have hα : 0 < α := lt_min hα₀ hα₁
  have hq1 : 1 - θ / 2 ≤ (N : ℝ) ^ (-α) := by
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_log hθ2]
    refine Real.exp_le_exp.2 ?_
    have h1 : α ≤ α₁ := min_le_right _ _
    have h2 : α * Real.log N ≤ Real.log (1 / (1 - θ / 2)) := by
      have := mul_le_mul_of_nonneg_right h1 hlogN.le
      rwa [div_mul_cancel₀ _ hlogN.ne'] at this
    rw [one_div, Real.log_inv] at h2
    linarith
  refine ⟨N, α, ε₂ / 2, hN, hα, by positivity, ?_⟩
  intro σ hσ hσ2 u hsub hsup hu k
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hασ : α ≤ σ := (min_le_left _ _).trans (hα₀σ.trans (by linarith))
  set q : ℝ := (N : ℝ) ^ (-α) with hq_def
  have hq0 : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hq1' : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)
  induction k with
  | zero =>
    refine ⟨fun _ ↦ -1 / 2, fun _ ↦ 1 / 2, monotone_const, antitone_const, rfl,
      fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    refine ⟨by norm_num, fun y _ ↦ ?_⟩
    have := abs_le.1 (hu y)
    constructor <;> linarith [this.1, this.2]
  | succ k ih =>
    obtain ⟨m, M, hm, hM, hM0, h⟩ := ih
    obtain ⟨hlenk, hbdk⟩ := h k le_rfl
    set s := q ^ k with hs_def
    have hs : 0 < s := pow_pos hq0 k
    set r : ℝ := (1 / (N : ℝ)) ^ k with hr_def
    have hr : 0 < r := by positivity
    have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hN0]; linarith)
    have hrσ : 2 / s * (r ^ σ * (ε₂ / 2)) ≤ ε₂ := by
      have := pow_rpow_le_rpow_pow hN1.le hασ k
      rw [← hr_def, ← hq_def, ← hs_def] at this
      calc 2 / s * (r ^ σ * (ε₂ / 2)) = r ^ σ / s * ε₂ := by ring
        _ ≤ 1 * ε₂ := by gcongr; rw [div_le_one hs]; exact this
        _ = ε₂ := one_mul _
    -- the two normalized functions
    have hv := (hsup.rescale hσ0 hr hr1 (-m k) (by positivity : 0 < 2 / s)).mono subset_rfl
      (g := fun _ ↦ ε₂) fun _ _ ↦ hrσ
    have hv' := ((hsub.neg.mono subset_rfl (g := fun _ ↦ ε₂ / 2)
      fun _ _ ↦ by simp).rescale hσ0 hr hr1 (M k) (by positivity : 0 < 2 / s)).mono subset_rfl
      (g := fun _ ↦ ε₂) fun _ _ ↦ hrσ
    have hmemr : ∀ y ∈ ball (0 : E) 1, r • y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ k) := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hy
    have hv0 : ∀ y ∈ ball (0 : E) 1, 0 ≤ 2 / s * (u (r • y) + -m k) := fun y hy ↦ by
      have := (hbdk _ (hmemr y hy)).1; exact mul_nonneg (by positivity) (by linarith)
    have hv'0 : ∀ y ∈ ball (0 : E) 1, 0 ≤ 2 / s * (-u (r • y) + M k) := fun y hy ↦ by
      have := (hbdk _ (hmemr y hy)).2; exact mul_nonneg (by positivity) (by linarith)
    have hgrowth := fun z hz ↦ growth_of_history hN hα.le hu hm hM hM0
      (fun i hi ↦ (h i hi).1) (fun i hi ↦ (h i hi).2) z hz
    have hvg : ∀ z : E, 1 ≤ ‖z‖ → -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤
        2 / s * (u (r • z) + -m k) := fun z hz ↦ by
      have := (hgrowth z hz).1
      rw [← hq_def, ← hs_def, ← hr_def] at this
      rwa [← sub_eq_add_neg]
    have hv'g : ∀ z : E, 1 ≤ ‖z‖ → -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤
        2 / s * (-u (r • z) + M k) := fun z hz ↦ by
      have := (hgrowth z hz).2
      rw [← hq_def, ← hs_def, ← hr_def] at this
      rwa [neg_add_eq_sub]
    -- a point of `B_{N^{−(k+1)}}` comes from `B_{1/N}`
    have hback : ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ (k + 1)),
        r⁻¹ • y ∈ ball (0 : E) (1 / N) ∧ r • (r⁻¹ • y) = y := fun y hy ↦ by
      refine ⟨?_, smul_inv_smul₀ hr.ne' y⟩
      rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr]
      rwa [pow_succ, ← hr_def] at hy
    have hsub' : ball (0 : E) ((1 / (N : ℝ)) ^ (k + 1)) ⊆ ball 0 ((1 / (N : ℝ)) ^ k) :=
      ball_subset_ball (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hN0]; linarith)
        (Nat.le_succ k))
    have hsq : q ^ (k + 1) = s * q := by rw [hs_def, pow_succ]
    -- the dichotomy
    have hcov : ball (0 : E) (1 / N) ⊆ {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ 2 / s * (u
        (r • y) + -m k)} ∪
        {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ 2 / s * (-u (r • y) + M k)} := fun y hy ↦ by
      by_cases h1 : 1 ≤ 2 / s * (u (r • y) + -m k)
      · exact Or.inl ⟨hy, h1⟩
      · refine Or.inr ⟨hy, ?_⟩
        have e : 2 / s * (u (r • y) + -m k) + 2 / s * (-u (r • y) + M k) = 2 := by
          have e2 : u (r • y) + -m k + (-u (r • y) + M k) = s := by linarith [hlenk, hs_def]
          rw [← mul_add, e2]
          field_simp
        linarith
    have hdich : ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
          volume {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ 2 / s * (u (r • y) + -m k)} ∨
        ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
          volume {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ 2 / s * (-u (r • y) + M k)} := by
      by_contra hcon
      push Not at hcon
      have hV := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
      have hlt := ENNReal.add_lt_add hcon.1 hcon.2
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hlt
      exact (hV.trans_lt hlt).false
    rcases hdich with hd1 | hd2
    · have hθv := hdec α hα (min_le_left _ _) σ hσ hσ2 _ hv hv0 hvg hd1
      obtain ⟨hmono, hanti⟩ := extend_seq hm hM (k := k) (a := M k - q ^ (k + 1)) (b := M k)
        (by rw [hsq]; nlinarith) le_rfl
      refine ⟨_, _, hmono, hanti, by simpa using hM0, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · have hik' : i ≤ k := Nat.lt_succ_iff.1 hik
        simpa [hik'] using h i hik'
      · obtain rfl : i = k + 1 := le_antisymm hi hik
        simp only [show ¬ k + 1 ≤ k from Nat.not_succ_le_self k, ite_false]
        refine ⟨by ring, fun y hy ↦ ⟨?_, (hbdk y (hsub' hy)).2⟩⟩
        obtain ⟨hy', hry⟩ := hback y hy
        have := hθv _ hy'
        rw [hry] at this
        have hθs : M k - q ^ (k + 1) ≤ m k + θ * s / 2 := by
          rw [hsq]; nlinarith
        have h3 : θ * s / 2 ≤ u y + -m k := by
          have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ s / 2)
          rw [← mul_assoc, show s / 2 * (2 / s) = 1 by field_simp, one_mul] at h4
          linarith
        linarith
    · have hθv := hdec α hα (min_le_left _ _) σ hσ hσ2 _ hv' hv'0 hv'g hd2
      obtain ⟨hmono, hanti⟩ := extend_seq hm hM (k := k) (a := m k) (b := m k + q ^ (k + 1))
        le_rfl (by rw [hsq]; nlinarith)
      refine ⟨_, _, hmono, hanti, by simpa using hM0, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · have hik' : i ≤ k := Nat.lt_succ_iff.1 hik
        simpa [hik'] using h i hik'
      · obtain rfl : i = k + 1 := le_antisymm hi hik
        simp only [show ¬ k + 1 ≤ k from Nat.not_succ_le_self k, ite_false]
        refine ⟨by ring, fun y hy ↦ ⟨(hbdk y (hsub' hy)).1, ?_⟩⟩
        obtain ⟨hy', hry⟩ := hback y hy
        have := hθv _ hy'
        rw [hry] at this
        have hθs : M k - θ * s / 2 ≤ m k + q ^ (k + 1) := by
          rw [hsq]; nlinarith
        have h3 : θ * s / 2 ≤ -u y + M k := by
          have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ s / 2)
          rw [← mul_assoc, show s / 2 * (2 / s) = 1 by field_simp, one_mul] at h4
          linarith
        linarith

variable (d) in
/-- **Hölder continuity at the origin** for `|u| ≤ 1/2` with small right-hand sides. -/
theorem holder_at_zero (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ α C ε₄ : ℝ, 0 < α ∧ 0 < C ∧ 0 < ε₄ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ u : E → ℝ,
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -ε₄) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₄) (ball 0 1) u → (∀ x, |u x| ≤ 1 / 2) →
      ∀ z ∈ ball (0 : E) 1, |u z - u 0| ≤ C * ‖z‖ ^ α := by
  obtain ⟨N, α, ε₄, hN, hα, hε₄, hit⟩ := exists_oscillation_decay_of_isNonlocalPucci d hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨α, (N : ℝ) ^ (2 * α), ε₄, hα, by positivity, hε₄, ?_⟩
  intro σ hσ hσ2 u hsub hsup hu z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp only [sub_self, abs_zero]; positivity
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / ‖z‖) (y := (N : ℝ))
    (by rw [le_div_iff₀ hz']; linarith) hN1
  set q : ℝ := (N : ℝ) ^ (-α) with hq_def
  have hq0 : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)
  obtain ⟨m, M, -, -, -, h⟩ := hit σ hσ hσ2 u hsub hsup hu (n - 1)
  obtain ⟨hlen, hbd⟩ := h (n - 1) le_rfl
  have hzmem : z ∈ ball (0 : E) ((1 / (N : ℝ)) ^ (n - 1)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hz
    · rw [mem_ball_zero_iff]
      have h1 : ‖z‖ ≤ (1 / (N : ℝ)) ^ n := by
        rw [one_div_pow, le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hz'] at hn1; linarith
      calc ‖z‖ ≤ (1 / (N : ℝ)) ^ n := h1
        _ < (1 / (N : ℝ)) ^ (n - 1) := pow_lt_pow_right_of_lt_one₀ (by positivity)
            (by rw [div_lt_one hN0]; exact hN1) (by omega)
  have h0mem : (0 : E) ∈ ball (0 : E) ((1 / (N : ℝ)) ^ (n - 1)) := mem_ball_self (by positivity)
  have hdiff : |u z - u 0| ≤ q ^ (n - 1) := by
    rw [← hlen, abs_le]
    obtain ⟨a1, a2⟩ := hbd z hzmem
    obtain ⟨b1, b2⟩ := hbd 0 h0mem
    constructor <;> linarith
  -- `q^{n−1} ≤ N^{2α} q^{n+1}` and `q^{n+1} ≤ |z|^α`
  have hstep : q ^ (n - 1) ≤ (N : ℝ) ^ (2 * α) * q ^ (n + 1) := by
    have hq2 : (N : ℝ) ^ (2 * α) * q ^ 2 = 1 := by
      rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      norm_num; ring_nf; simp
    have : q ^ (n + 1) ≥ q ^ (n - 1) * q ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp; nlinarith
      · rw [← pow_add]; exact le_of_eq (by congr 1; omega)
    calc q ^ (n - 1) = (N : ℝ) ^ (2 * α) * q ^ 2 * q ^ (n - 1) := by rw [hq2, one_mul]
      _ = (N : ℝ) ^ (2 * α) * (q ^ (n - 1) * q ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (2 * α) * q ^ (n + 1) := by gcongr
  have hqz : q ^ (n + 1) ≤ ‖z‖ ^ α := by
    rw [hq_def, rpow_neg_pow hN0.le, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hα.le
    rw [div_lt_iff₀ hz'] at hn2
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  calc |u z - u 0| ≤ q ^ (n - 1) := hdiff
    _ ≤ (N : ℝ) ^ (2 * α) * q ^ (n + 1) := hstep
    _ ≤ (N : ℝ) ^ (2 * α) * ‖z‖ ^ α := by gcongr

end EllipticRegularity

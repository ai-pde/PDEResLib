import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Holder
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

open MeasureTheory Metric Set Filter
open scoped Topology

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
  obtain ⟨ε, CL, K, hε, hCL, hK, hLE⟩ := lEps_isNonlocalPucciSuper_of_tail d hd hl hlL hσ₀
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * K + 4)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; linarith
  obtain ⟨δ, hδ, -, hδω⟩ :=
    exists_mul_rpow_le_of_pos hε CL (by positivity : 0 < ω / 2 ^ (d + 2)) one_pos
  obtain ⟨θ, hθ, hθ1, hθδ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ θ / (1 / 2) ≤ δ :=
    ⟨min (1 / 2) (δ / 2), by positivity, min_le_left _ _, by
      rw [div_le_iff₀ (by norm_num)]; linarith [min_le_right (1 / 2) (δ / 2)]⟩
  refine ⟨N, θ, θ / 4, by exact_mod_cast (by linarith : (2 : ℝ) ≤ N), hθ, hθ1, by positivity,
    fun σ hσ hσ2 v hv hv0 htail hdens x hx ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  by_contra! hvx
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = 2 * (1 / N) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  have hρN : (K + 1) * ρ ≤ 1 / 2 := by
    rw [hρ_def, mul_one_div, mul_div_assoc', div_le_iff₀ hN0]; linarith
  have hx' := mem_ball_zero_iff.1 hx
  have hhalf : ball x (K * ρ) ⊆ ball 0 (1 / 2) := ball_subset_ball' (by
    rw [dist_zero_right]; linarith)
  have hball := hhalf.trans (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hLEx := hLE σ hσ hσ2 x ρ (θ / 4) (θ / 4) θ v hρ (by positivity) (by positivity) hθ
    (hv.mono hball fun _ _ ↦ le_rfl) (fun y hy ↦ hv0 y (hball hy)) (fun y hy ↦ htail y (hhalf hy))
    hvx.le ((mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hρ.le (by nlinarith)
      hσ0.le)).trans (by linarith)) (1 / 2) (by norm_num)
  have hsub : {y | y ∈ ball (0 : E) (1 / N) ∧ 1 ≤ v y} ⊆ {y | y ∈ ball x ρ ∧ 1 / 2 < v y} :=
    fun y ⟨hy, hvy⟩ ↦ ⟨mem_ball_iff_norm.2 (by
      linarith [norm_sub_le y x, mem_ball_zero_iff.1 hy]), by linarith⟩
  have key := hdens.trans ((measure_mono hsub).trans hLEx)
  rw [volume_ball_eq _ (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have h3 : CL * ρ ^ d * (θ / (1 / 2)) ^ ε ≤ (1 / N) ^ d * ω / 4 := by
    calc CL * ρ ^ d * (θ / (1 / 2)) ^ ε ≤ CL * ρ ^ d * δ ^ ε := by gcongr
      _ = 2 ^ d * (1 / N) ^ d * (CL * δ ^ ε) := by rw [hρ_def, mul_pow]; ring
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
  have hσα : 0 < σ - α := by linarith
  have h1 := (integrableOn_compl_ball_rpow hd hσα one_half_pos).const_mul (2 * (2 * N) ^ α)
  have h2 := (integrableOn_compl_ball_kernel hd hσ one_half_pos).const_mul 2
  have heq : EqOn (fun y : E ↦ 2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y)
      (fun y ↦ 2 * (2 * N) ^ α * ‖y‖ ^ (-((d : ℝ) + (σ - α))) - 2 * nlKernel d σ y)
      (ball 0 (1 / 2))ᶜ := fun y hy ↦ by
    have hy0 : 0 < ‖y‖ := one_half_pos.trans_le (by simpa using hy)
    simp only [nlKernel]
    rw [Real.mul_rpow (by positivity) hy0.le, show -((d : ℝ) + (σ - α)) = α + -((d : ℝ) + σ) by
      ring, Real.rpow_add hy0]
    ring
  refine ⟨MeasureTheory.IntegrableOn.congr_fun (h1.sub h2) heq.symm measurableSet_ball.compl, ?_⟩
  have hhalf (x : ℝ) : (1 / 2 : ℝ) ^ (-x) = 2 ^ x := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
  rw [setIntegral_congr_fun measurableSet_ball.compl heq, integral_sub h1 h2, integral_const_mul,
    integral_const_mul, integral_compl_ball_rpow hd hσα one_half_pos,
    integral_compl_ball_kernel hd hσ one_half_pos, hhalf, hhalf, Real.rpow_sub two_pos,
    Real.mul_rpow two_pos.le hN.le]
  field_simp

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
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  obtain ⟨δ, hδ, hδX⟩ : ∃ δ : ℝ, 0 < δ ∧ 192 * Lam * d * ω * δ ≤ ε₂ * σ₀ ^ 2 := by
    refine ⟨ε₂ * σ₀ ^ 2 / (192 * Lam * d * ω + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [(by positivity : 0 < ε₂ * σ₀ ^ 2)]
  refine ⟨min (σ₀ / 2) (min δ (Real.logb N (1 + δ))), lt_min (by positivity) (lt_min hδ
    (Real.logb_pos hN (by linarith))), min_le_left _ _,
    fun α hα hαα₀ σ hσ hσ2 v hv0 hvg x hx ↦ ?_⟩
  obtain ⟨hασ, hαδ, hαN⟩ := (le_min_iff.1 hαα₀).imp_right le_min_iff.1
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have hN0 : 0 < N := by linarith
  have hNα : N ^ α ≤ 1 + δ := (Real.rpow_le_rpow_of_exponent_le hN.le hαN).trans_eq
    (Real.rpow_logb hN0 hN.ne' (by linarith))
  have hNα1 : 1 ≤ N ^ α := Real.one_le_rpow hN.le hα.le
  obtain ⟨hBint, hBeq⟩ := integral_growth hd hN0 hα (by linarith : α < σ) (d := d)
  rw [mem_ball_zero_iff] at hx
  have hgrow (y : E) (hy : y ∈ (ball (0 : E) (1 / 2))ᶜ) : 1 ≤ (2 * N * ‖y‖) ^ α :=
    Real.one_le_rpow (by nlinarith [(by simpa using hy : (2 : ℝ)⁻¹ ≤ ‖y‖)]) hα.le
  -- pointwise domination
  have hdom (y : E) : ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤
      (ball (0 : E) (1 / 2))ᶜ.indicator
        (fun y ↦ ENNReal.ofReal (2 * ((2 * N * ‖y‖) ^ α - 1) * nlKernel d σ y)) y := by
    by_cases hxy : x + y ∈ ball (0 : E) 1
    · rw [max_eq_right (by linarith [hv0 _ hxy]), zero_mul, ENNReal.ofReal_zero]
      exact bot_le
    · rw [mem_ball_zero_iff, not_lt] at hxy
      have hy : y ∈ (ball (0 : E) (1 / 2))ᶜ := by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith [norm_add_le x y]
      rw [indicator_of_mem hy]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (max_le ?_
        (by linarith [hgrow y hy])) (nlKernel_nonneg σ y))
      have h3 : (N * ‖x + y‖) ^ α ≤ (2 * N * ‖y‖) ^ α :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [norm_add_le x y]) hα.le
      linarith [hvg (x + y) hxy]
  have hlin : ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤
      ENNReal.ofReal (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ)) := by
    refine (lintegral_mono hdom).trans_eq ?_
    rw [lintegral_indicator measurableSet_ball.compl, ← hBeq,
      ofReal_integral_eq_lintegral_ofReal hBint (ae_restrict_of_forall_mem
        measurableSet_ball.compl fun y hy ↦ mul_nonneg (by linarith [hgrow y hy])
          (nlKernel_nonneg σ y))]
  -- the numerical bound
  have hbr : N ^ α / (σ - α) - 1 / σ ≤ 6 * δ / σ₀ ^ 2 := by
    rw [div_sub_div _ _ (by linarith) hσ0.ne', div_le_div_iff₀ (by nlinarith) (by positivity)]
    have h1 : N ^ α * σ - (σ - α) * 1 ≤ 3 * δ := by nlinarith
    have h2 : σ₀ ^ 2 / 2 ≤ (σ - α) * σ := by nlinarith
    nlinarith
  have hpos : 0 ≤ N ^ α / (σ - α) - 1 / σ :=
    sub_nonneg.2 (div_le_div₀ (by positivity) hNα1 (by linarith) (by linarith))
  have h2σ : (2 : ℝ) ^ σ ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hσ2.le).trans_eq (by norm_num)
  refine (mul_le_mul' le_rfl hlin).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) hL)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * (2 - σ) * Lam * (2 * d * ω * 2 ^ σ * (N ^ α / (σ - α) - 1 / σ))
      ≤ 2 * 2 * Lam * (2 * d * ω * 4 * (6 * δ / σ₀ ^ 2)) := by
        gcongr
        linarith
    _ = 192 * Lam * d * ω * δ / σ₀ ^ 2 := by ring
    _ ≤ ε₂ := by rwa [div_le_iff₀ (by positivity)]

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
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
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
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set q : ℝ := (N : ℝ) ^ (-α) with hq_def
  have hq : 0 < q ^ k := by positivity
  set w := (1 / (N : ℝ)) ^ k • z
  -- a generation `i ≤ k` whose bounds hold at `w` and with `q^i ≤ q^k (N |z|)^α`
  obtain ⟨i, hik, hw, hqi⟩ : ∃ i ≤ k, (m i ≤ u w ∧ u w ≤ M i) ∧
      q ^ i ≤ (N * ‖z‖) ^ α * q ^ k := by
    have hpow (i : ℕ) (h : (N : ℝ) ^ k ≤ N * ‖z‖ * N ^ i) : q ^ i ≤ (N * ‖z‖) ^ α * q ^ k := by
      rw [hq_def, rpow_neg_pow hN0.le, rpow_neg_pow hN0.le]
      exact rpow_neg_le_of_le_mul (by positivity) (by positivity) (by positivity) hα h
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hz hN1
    rcases lt_or_ge n k with hnk | hnk
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hnk
      refine ⟨i, by omega, hbd i (by omega) _ ?_, hpow i ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), one_div_pow,
          one_div_pow, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        calc ‖z‖ * N ^ i < N ^ (n + 1) * N ^ i := by gcongr
          _ = _ := by ring
      · calc (N : ℝ) ^ (n + i + 1) = N * N ^ n * N ^ i := by ring
          _ ≤ _ := by gcongr
    · have h0 := hlen 0 (Nat.zero_le k)
      rw [pow_zero, hM0] at h0
      have := abs_le.1 (hu w)
      refine ⟨0, Nat.zero_le k, ⟨by linarith, by linarith⟩, hpow 0 ?_⟩
      rw [pow_zero, mul_one]
      exact ((pow_le_pow_right₀ hN1.le hnk).trans hn1).trans
        (le_mul_of_one_le_left (norm_nonneg _) hN1.le)
  have h1 := hlen i hik
  have h2 := hlen k le_rfl
  have key {X : ℝ} (hX : q ^ k - q ^ i ≤ X) :
      -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤ 2 / q ^ k * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith
  exact ⟨key (by linarith [hM hik]), key (by linarith [hm hik])⟩

/-- `a^γ → 1` as `γ → 0⁺`, for `a > 0`. -/
theorem tendsto_const_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun γ : ℝ ↦ a ^ γ) (𝓝[>] 0) (𝓝 1) :=
  ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero a)).mono_left
    nhdsWithin_le_nhds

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
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  -- `α ≤ α₀` with `q = N^{−α} ≥ 1 − θ/2`
  obtain ⟨α, hq1, hα, hαα₀⟩ := (((tendsto_const_rpow_nhdsGT_zero (inv_pos.2 hN0)).eventually
    (lt_mem_nhds (by linarith : 1 - θ / 2 < 1))).and (Ioc_mem_nhdsGT hα₀)).exists
  rw [Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le] at hq1
  refine ⟨N, α, ε₂ / 2, hN, hα, by positivity, fun σ hσ hσ2 u hsub hsup hu k ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  set q : ℝ := (N : ℝ) ^ (-α) with hq_def
  have hq0 : 0 < q := Real.rpow_pos_of_pos hN0 _
  have hq1' : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1.le (by linarith)
  suffices h : ∃ m M : ℕ → ℝ, Monotone m ∧ Antitone M ∧ m 0 = -1 / 2 ∧ M 0 = 1 / 2 ∧
      ∀ i ≤ k, M i - m i = q ^ i ∧ ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i), m i ≤ u y ∧ u y ≤ M i by
    obtain ⟨m, M, hm, hM, -, hM0, h⟩ := h
    exact ⟨m, M, hm, hM, hM0, h⟩
  refine exists_nested_bounds (P := fun i a b ↦ b - a = q ^ i ∧
    ∀ y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ i), a ≤ u y ∧ u y ≤ b) ⟨by norm_num, fun y _ ↦ by
      rw [neg_div]; exact abs_le.1 (hu y)⟩ (fun k m M hm hM _ hM0 h ↦ ?_) k
  obtain ⟨hlenk, hbdk⟩ := h k le_rfl
  have hgrowth := growth_of_history hN hα.le hu hm hM hM0 (fun i hi ↦ (h i hi).1)
    fun i hi ↦ (h i hi).2
  have hrs := pow_rpow_le_rpow_pow hN1.le (hαα₀.trans (hα₀σ.trans (by linarith)) : α ≤ σ) k
  rw [← hq_def] at hgrowth hrs
  set s := q ^ k
  have hs : 0 < s := pow_pos hq0 k
  have hsq : q ^ (k + 1) = s * q := pow_succ q k
  have hN1' : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN1.le
  have hball : ball (0 : E) ((1 / (N : ℝ)) ^ (k + 1)) ⊆ ball 0 ((1 / (N : ℝ)) ^ k) :=
    ball_subset_ball (pow_le_pow_of_le_one (by positivity) hN1' k.le_succ)
  set r : ℝ := (1 / (N : ℝ)) ^ k with hr_def
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) hN1'
  -- a function `w ≥ l` on `B_r` which is large on half of `B_{r/N}` gains `θ s / 2` there
  have hstep {w : E → ℝ} {l : ℝ}
      (hw : IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₂ / 2) (ball 0 1) w)
      (hwl : ∀ y ∈ ball (0 : E) r, l ≤ w y)
      (hwg : ∀ z : E, 1 ≤ ‖z‖ → -(2 * (((N : ℝ) * ‖z‖) ^ α - 1)) ≤ 2 / s * (w (r • z) + -l))
      (hwd : ENNReal.ofReal (1 / 2) * volume (ball (0 : E) (1 / N)) ≤
        volume {y | y ∈ ball (0 : E) (1 / N) ∧ l + s / 2 - w (r • y) ≤ 0}) (y : E)
      (hy : y ∈ ball (0 : E) ((1 / (N : ℝ)) ^ (k + 1))) : l + θ * s / 2 ≤ w y := by
    have hrhs : 2 / s * (r ^ σ * (ε₂ / 2)) ≤ ε₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]; nlinarith
    have := hdec α hα hαα₀ σ hσ hσ2 _
      ((hw.rescale hσ0 hr hr1 (-l) (by positivity : 0 < 2 / s)).mono subset_rfl fun _ _ ↦ hrhs)
      (fun z hz ↦ mul_nonneg (by positivity) (by
        rw [← sub_eq_add_neg, sub_nonneg]
        refine hwl _ (mem_ball_zero_iff.2 ?_)
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz))) hwg
      (hwd.trans (measure_mono fun z ⟨hz, hzl⟩ ↦ ⟨hz, by
        rw [div_mul_eq_mul_div, one_le_div hs]; linarith⟩)) (r⁻¹ • y) (by
        rw [pow_succ] at hy
        simpa using inv_smul_sub_mem_ball hr hy)
    rw [smul_inv_smul₀ hr.ne', div_mul_eq_mul_div, le_div_iff₀ hs] at this
    linarith
  -- the dichotomy
  rcases le_measure_nonpos_or_le_measure_neg_nonpos volume (le_refl (1 / 2)) (ball (0 : E) (1 / N))
    (fun y ↦ m k + s / 2 - u (r • y)) with hd1 | hd2
  · have := hstep hsup (fun y hy ↦ (hbdk y hy).1)
      (fun z hz ↦ by rw [← sub_eq_add_neg]; exact (hgrowth z hz).1) hd1
    refine ⟨M k - q ^ (k + 1), M k, by rw [hsq]; nlinarith, le_rfl, by ring, fun y hy ↦
      ⟨?_, (hbdk y (hball hy)).2⟩⟩
    rw [hsq]; nlinarith [this y hy]
  · have := hstep (w := fun y ↦ -u y) (l := -M k)
      (hsub.neg.mono subset_rfl fun _ _ ↦ (neg_neg _).le) (fun y hy ↦ neg_le_neg (hbdk y hy).2)
      (fun z hz ↦ by rw [neg_neg, neg_add_eq_sub]; exact (hgrowth z hz).2)
        (by convert hd2 using 6; linarith)
    refine ⟨m k, m k + q ^ (k + 1), le_rfl, by rw [hsq]; nlinarith, by ring, fun y hy ↦
      ⟨(hbdk y (hball hy)).1, ?_⟩⟩
    rw [hsq]; nlinarith [this y hy]

variable (d) in
/-- **Hölder continuity at the origin** for `|u| ≤ 1/2` with small right-hand sides. -/
theorem holder_at_zero (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam) (hlL : lam ≤ Lam)
    (hσ₀ : 0 < σ₀) :
    ∃ α C ε₄ : ℝ, 0 < α ∧ 0 < C ∧ 0 < ε₄ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 → ∀ u : E → ℝ,
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -ε₄) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ ε₄) (ball 0 1) u → (∀ x, |u x| ≤ 1 / 2) →
      ∀ z ∈ ball (0 : E) 1, |u z - u 0| ≤ C * ‖z‖ ^ α := by
  obtain ⟨N, α, ε₄, hN, hα, hε₄, hit⟩ := exists_oscillation_decay_of_isNonlocalPucci d hd hl hlL hσ₀
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨α, (N : ℝ) ^ α * ((1 / (N : ℝ)) ^ α)⁻¹, ε₄, hα, by positivity, hε₄,
    fun σ hσ hσ2 u hsub hsup hu z hz ↦ le_rpow_of_forall_pow (by positivity)
      ((div_lt_one hN0).2 hN1) hα (by positivity) (norm_nonneg z) (mem_ball_zero_iff.1 hz).le
      fun k hzk ↦ ?_⟩
  obtain ⟨m, M, -, -, -, h⟩ := hit σ hσ hσ2 u hsub hsup hu (k - 1)
  obtain ⟨hlen, hbd⟩ := h (k - 1) le_rfl
  have hzmem : z ∈ ball (0 : E) ((1 / (N : ℝ)) ^ (k - 1)) := by
    rcases k with _ | k
    · simpa using hz
    · exact mem_ball_zero_iff.2 (hzk.trans_lt (pow_lt_pow_right_of_lt_one₀ (by positivity)
        ((div_lt_one hN0).2 hN1) k.lt_succ_self))
  obtain ⟨a1, a2⟩ := hbd z hzmem
  obtain ⟨b1, b2⟩ := hbd 0 (mem_ball_self (by positivity))
  calc |u z - u 0| ≤ ((N : ℝ) ^ (-α)) ^ (k - 1) := by
        rw [← hlen, abs_le]; constructor <;> linarith
    _ = ((N : ℝ) ^ (k - 1)) ^ (-α) := rpow_neg_pow hN0.le _
    _ ≤ (N : ℝ) ^ α * ((N : ℝ) ^ k) ^ (-α) := by
        refine rpow_neg_le_of_le_mul (by positivity) (by positivity) (by positivity) hα.le ?_
        rw [← pow_succ']; exact pow_le_pow_right₀ hN1.le (by omega)
    _ = (N : ℝ) ^ α * ((1 / (N : ℝ)) ^ k) ^ α := by
        rw [one_div_pow, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

end EllipticRegularity

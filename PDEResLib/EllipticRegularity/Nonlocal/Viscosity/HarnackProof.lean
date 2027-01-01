import PDEResLib.EllipticRegularity.Foundations.Mechanisms.Iteration
import PDEResLib.EllipticRegularity.Foundations.Mechanisms.LocalMaximum
import PDEResLib.EllipticRegularity.Nonlocal.Viscosity.PointEstimate

/-!
# The nonlocal Harnack inequality: the core estimate

Caffarelli–Silvestre (CPAM 2009), Theorem 10.1. For `u ≥ 0` with `𝓜⁺ u ≥ −C₀`, `𝓜⁻ u ≤ C₀` in
`B_1`, `C₀ ≤ 1`, `u(0) ≤ 1`, the quantity `u(x) (R₀ − |x|)^γ` is bounded on `B̄_{R₀}` by a constant
depending only on `d, λ, Λ, σ₀` (`exists_mul_rpow_le_of_isNonlocalPucci`). At a maximum point `x₀`
with value `t`:

* the `L^ε` lemma at `0` makes `{u > u(x₀)/4}` small in `B_{R₀}` (relative to `B_ρ(x₀)`);
* `w = s^{−γ} u(x₀) − u`, with `s < 1` close to `1`, is a nonnegative supersolution near `x₀`, and
  the `L^ε` lemma with a tail (`lEps_isNonlocalPucciSuper_of_tail`), where the tail is controlled at
  a touching point `x₁`, makes `{u ≤ u(x₀)/2}` small in `B_ρ(x₀)`;

which is impossible for large `t`.

## References

* L. Caffarelli, L. Silvestre, *Regularity theory for fully nonlinear integro-differential
  equations*, Comm. Pure Appl. Math. 62 (2009), Theorem 10.1.
-/

open MeasureTheory Metric Set

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The choice of `θ`: `0 < θ ≤ 1` and `(1 − θ/2)^{−γ} ≤ 1 + δ`. -/
theorem exists_theta {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (1 - θ / 2) ^ (-γ) ≤ 1 + δ := by
  set a := (1 + δ) ^ (-γ⁻¹)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by simpa using hγ)
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨min 1 (2 * (1 - a)), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  have h1 : a ≤ 1 - min 1 (2 * (1 - a)) / 2 := by linarith [min_le_right 1 (2 * (1 - a))]
  calc (1 - min 1 (2 * (1 - a)) / 2) ^ (-γ) ≤ a ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos ha0 h1 (by linarith)
    _ = 1 + δ := by
        rw [← Real.rpow_mul (by linarith), show -γ⁻¹ * -γ = 1 by field_simp, Real.rpow_one]

variable (d) in
/-- **The `L^ε` lemma with a tail**: the estimate `lEps_isNonlocalPucciSuper` for a function `v`
which is nonnegative only on `B_{K r}(x₀)`, if the effect of `v⁻` is at most `T`. -/
theorem lEps_isNonlocalPucciSuper_of_tail (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ K ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (x₀ : E) (r C₀ T η : ℝ) (v : E → ℝ), 0 < r → 0 ≤ C₀ → 0 ≤ T → 0 < η →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball x₀ (K * r)) v →
      (∀ y ∈ ball x₀ (K * r), 0 ≤ v y) →
      (∀ x ∈ ball x₀ (K * r), ENNReal.ofReal (2 * (2 - σ) * Lam) *
        ∫⁻ y, ENNReal.ofReal (max (-v (x + y)) 0 * nlKernel d σ y) ≤ ENNReal.ofReal T) →
      v x₀ ≤ η → (C₀ + T) * r ^ σ ≤ η → ∀ t : ℝ, 0 < t →
        volume {y | y ∈ ball x₀ r ∧ t < v y} ≤ ENNReal.ofReal (C * r ^ d * (η / t) ^ ε) := by
  obtain ⟨ε, C, K, hε, hC, hK, h⟩ := lEps_isNonlocalPucciSuper d hd hl hlL hσ₀
  refine ⟨ε, C, K, hε, hC, hK,
    fun σ hσ hσ2 x₀ r C₀ T η v hr hC₀ hT hη hv hv0 htail hvx hrhs t ht ↦ ?_⟩
  have hw := hv.max_zero hd (hσ₀.trans_le hσ) hσ2 hl hlL subset_rfl hv0 hC₀ hT htail
  refine (measure_mono ?_).trans (h σ hσ hσ2 x₀ r (C₀ + T) η _ hr (by positivity) hη hw
    (fun _ ↦ le_max_right _ _) (max_le hvx hη.le) hrhs t ht)
  exact fun y hy ↦ ⟨hy.1, lt_max_of_lt_left hy.2⟩

/-- **The effect of the negative part of `c − u`**: if `u ≤ c` on `B_{2ρ}(x₀)`, `c ≥ 2`, then for
`x ∈ B_ρ(x₀)` the tail of `(c − u)⁻` at `x` is bounded by the one of `(u − 2)⁺` at `x₁`. -/
private theorem lintegral_neg_part_const_sub_le (hd : 0 < d) {Lam σ c ρ C : ℝ} (hL : 0 ≤ Lam)
    (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) (hc : 2 ≤ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {u : E → ℝ} {x₀ x₁ x : E}
    (hu : ∀ y, ‖y - x₀‖ < 2 * ρ → u y ≤ c) (hx : ‖x - x₀‖ < ρ) (hxx : ‖x - x₁‖ ≤ 1)
    (hT : ENNReal.ofReal (2 - σ) * ∫⁻ y, ENNReal.ofReal (max (u (x₁ + y) - 2) 0 * nlKernel d σ y) ≤
      ENNReal.ofReal C) :
    ENNReal.ofReal (2 * (2 - σ) * Lam) *
        ∫⁻ y, ENNReal.ofReal (max (-(-u (x + y) + c)) 0 * nlKernel d σ y) ≤
      ENNReal.ofReal (2 * Lam * (2 / ρ) ^ (d + 2) * C) := by
  have hs := lintegral_shift_le hd hσ0 hσ2 (g := fun z ↦ max (u z - c) 0)
    (g₂ := fun z ↦ max (u z - 2) 0) (fun z ↦ max_le_max (by linarith) le_rfl) hρ hρ1 hxx
    fun y hy ↦ max_le (by linarith [hu (x + y) (by
      rw [add_sub_right_comm]; linarith [norm_add_le (x - x₀) y])]) le_rfl
  simp_rw [neg_add, neg_neg, ← sub_eq_add_neg]
  refine (mul_le_mul' le_rfl hs).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hL),
    show 2 * (2 - σ) * Lam * (2 / ρ) ^ (d + 2) = 2 * Lam * (2 / ρ) ^ (d + 2) * (2 - σ) by ring,
    ENNReal.ofReal_mul' (sub_nonneg.2 hσ2), mul_assoc]
  exact (mul_le_mul' le_rfl hT).trans_eq (ENNReal.ofReal_mul (by positivity)).symm

/-- **Two sets which cover a ball**: if `B_r(x₀) ⊆ B_R` and `0 < U ≤ c`, then at each point of
`B_r(x₀)` either `c − u > U/2` or `u > U/4`. -/
private theorem rpow_mul_volume_ball_le_add {u : E → ℝ} {x₀ : E} {r R U c a b : ℝ} (hr : 0 < r)
    (hU : 0 < U) (hUc : U ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsub : ball x₀ r ⊆ ball 0 R)
    (h1 : volume {y | y ∈ ball x₀ r ∧ U / 2 < -u y + c} ≤ ENNReal.ofReal a)
    (h2 : volume {y | y ∈ ball (0 : E) R ∧ U / 4 < u y} ≤ ENNReal.ofReal b) :
    r ^ d * volume.real (ball (0 : E) 1) ≤ a + b := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← volume_ball_eq x₀ hr,
    ENNReal.ofReal_add ha hb]
  refine ((measure_mono fun y hy ↦ ?_).trans (measure_union_le _ _)).trans (add_le_add h1 h2)
  exact (lt_or_ge (U / 2) (-u y + c)).imp (⟨hy, ·⟩) fun h ↦ ⟨hsub hy, by linarith⟩

variable (d) in
/-- **The core Harnack estimate** (CS Theorem 10.1). -/
theorem exists_mul_rpow_le_of_isNonlocalPucci (hd : 0 < d) {lam Lam σ₀ : ℝ} (hl : 0 < lam)
    (hlL : lam ≤ Lam) (hσ₀ : 0 < σ₀) :
    ∃ R₀ T₀ γ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ 0 ≤ T₀ ∧ 0 < γ ∧ ∀ σ, σ₀ ≤ σ → σ < 2 →
      ∀ (C₀ : ℝ) (u : E → ℝ), 0 ≤ C₀ → C₀ ≤ 1 →
      IsNonlocalPucciSub σ lam Lam (fun _ ↦ -C₀) (ball 0 1) u →
      IsNonlocalPucciSuper σ lam Lam (fun _ ↦ C₀) (ball 0 1) u → (∀ x, 0 ≤ u x) → u 0 ≤ 1 →
      ∀ x ∈ closedBall (0 : E) R₀, u x * (R₀ - ‖x‖) ^ γ ≤ T₀ := by
  obtain ⟨ε, CL, K, hε, hCL, hK, hLE⟩ := lEps_isNonlocalPucciSuper_of_tail d hd hl hlL hσ₀
  obtain ⟨C₁, hC₁, hTP⟩ := exists_tail_point d hd hl hlL hσ₀
  have hL : 0 < Lam := hl.trans_le hlL
  have hω : 0 < volume.real (ball (0 : E) 1) := volume_real_ball_pos d
  set ω := volume.real (ball (0 : E) 1)
  obtain ⟨R₀, hR₀, hR₀1, hKR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ K * R₀ = 1 / 2 :=
    ⟨1 / (2 * K), by positivity, one_div_le_one_div_of_le two_pos (by linarith), by field_simp⟩
  obtain ⟨γ, hγε, hγd⟩ : ∃ γ : ℝ, (d : ℝ) / ε ≤ γ ∧ ((d + 2 : ℕ) : ℝ) ≤ γ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) hγd
  obtain ⟨δ, hδ, -, hδω⟩ := exists_mul_rpow_le_of_pos hε CL (half_pos hω) one_pos
  obtain ⟨s, hs, hs1, hsγ⟩ := exists_rpow_neg_lt_one_add γ (half_pos hδ)
  obtain ⟨κ, hκ, hκs⟩ : ∃ κ : ℝ, 0 < κ ∧ 2 * κ = 1 - s := ⟨(1 - s) / 2, by linarith, by ring⟩
  obtain ⟨δ₂, hδ₂, -, hδ₂ω⟩ := exists_mul_rpow_le_of_pos hε (CL * R₀ ^ d * (K / κ) ^ d)
    (by positivity : 0 < ω / 4) one_pos
  refine ⟨R₀, max 2 (max ((1 + 2 * Lam * C₁) * (2 / κ) ^ (d + 2) / (δ / 2)) (4 / δ₂)), γ, hR₀,
    hR₀1, by positivity, hγ, fun σ hσ hσ2 C₀ u hC₀ hC₀1 hsub hsup hu0 hu00 ↦ ?_⟩
  have hσ0 : 0 < σ := hσ₀.trans_le hσ
  have h2σ : 0 ≤ 2 - σ := by linarith
  refine mul_rpow_le_of_isCompact (isCompact_closedBall (0 : E) R₀)
    (hsup.2.1.mono (closedBall_subset_ball (by linarith))) (by fun_prop)
    (fun z hz ↦ sub_nonneg.2 (mem_closedBall_zero_iff.1 hz))
    (fun z _ ↦ by linarith [norm_nonneg z]) hγ (by linarith : 0 < s)
    (one_le_two.trans (le_max_left _ _)) fun x₀ hx₀ hD hU1 hmax ↦ ?_
  by_contra ht
  simp only [not_le, max_lt_iff] at ht
  obtain ⟨ht2, htB, htδ⟩ := ht
  set D := R₀ - ‖x₀‖ with hDdef
  set U := u x₀
  set c := s ^ (-γ) * U
  have hU : 0 < U := by linarith
  have hD1 : D ≤ 1 / 2 := by linarith [norm_nonneg x₀]
  have hexp {a : ℝ} (ha : a ≤ γ) : U * D ^ γ ≤ U * D ^ a := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hD (by linarith) ha) hU.le
  have hU2 : 2 < U := ht2.trans_le (by simpa using hexp hγ.le)
  have hUc : U ≤ c := le_mul_of_one_le_left hU.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) hs1.le (by linarith))
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = κ * D := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  have hρD : 2 * ρ = (1 - s) * D := by rw [hρ_def, ← hκs]; ring
  have hρ1 : 2 * ρ ≤ D := hρD.trans_le (mul_le_of_le_one_left hD.le (by linarith))
  have hcU (y : E) (hy : ‖y - x₀‖ < 2 * ρ) : ‖y‖ < R₀ ∧ u y ≤ c := by
    have := norm_le_insert' y x₀
    exact ⟨by linarith, hmax y (mem_closedBall_zero_iff.2 (by linarith)) (by linarith)⟩
  -- Step A: the `L^ε` lemma for `u` at `0`
  have hA := hLE σ hσ hσ2 0 R₀ C₀ 0 1 u hR₀ hC₀ le_rfl one_pos
    (hsup.mono (ball_subset_ball (by rw [hKR₀]; norm_num)) fun _ _ ↦ le_rfl) (fun y _ ↦ hu0 y)
    (fun x _ ↦ by simp [hu0]) hu00 (by
      rw [add_zero]
      exact (mul_le_of_le_one_right hC₀ (Real.rpow_le_one hR₀.le (by linarith) hσ0.le)).trans hC₀1)
    (U / 4) (by positivity)
  -- Step B: the tail point
  obtain ⟨x₁, hx₁, hTail⟩ := hTP σ hσ hσ2 C₀ u hC₀1 hu0 hsup hu00
  -- Step C: the `L^ε` lemma for `c - u` at `x₀`
  set T := 2 * Lam * (2 / ρ) ^ (d + 2) * C₁
  have hT : 0 < T := by positivity
  obtain ⟨ρ', hρ', hKρ', hρ'ρ⟩ : ∃ ρ', 0 < ρ' ∧ K * ρ' = ρ ∧ ρ' ≤ ρ :=
    ⟨ρ / K, by positivity, mul_div_cancel₀ _ (by positivity), div_le_self hρ.le hK⟩
  have hCT : (C₀ + T) * ρ' ^ σ ≤ δ / 2 * U := by
    have h1 : 1 ≤ (2 / ρ) ^ (d + 2) := one_le_pow₀ (by rw [le_div_iff₀ hρ]; linarith)
    have h2 := hexp hγd
    rw [Real.rpow_natCast] at h2
    rw [div_lt_iff₀ (by positivity)] at htB
    calc (C₀ + T) * ρ' ^ σ ≤ C₀ + T := mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hρ'.le (by linarith) hσ0.le)
      _ ≤ (1 + 2 * Lam * C₁) * (2 / ρ) ^ (d + 2) := by simp only [T]; linarith
      _ ≤ δ / 2 * U := by
          refine le_of_mul_le_mul_right ?_ (by positivity : 0 < D ^ (d + 2))
          rw [mul_assoc, ← mul_pow, show 2 / ρ * D = 2 / κ by rw [hρ_def]; field_simp]
          linarith [mul_le_mul_of_nonneg_left h2 (half_pos hδ).le]
  have hC := hLE σ hσ hσ2 x₀ ρ' C₀ T (δ / 2 * U) (fun z ↦ -u z + c) hρ' hC₀ hT.le (by positivity)
    ((hsub.neg.add_const hσ0 c).mono (fun y hy ↦ mem_ball_zero_iff.2 (by
      rw [hKρ', mem_ball_iff_norm] at hy
      linarith [(hcU y (by linarith)).1])) fun _ _ ↦ (neg_neg C₀).le)
    (fun y hy ↦ by
      rw [hKρ', mem_ball_iff_norm] at hy
      linarith [(hcU y (by linarith)).2]) (fun x hx ↦ by
      rw [hKρ', mem_ball_iff_norm] at hx
      exact lintegral_neg_part_const_sub_le hd hL.le hσ0.le hσ2.le (by linarith) hρ (by linarith)
        (fun y hy ↦ (hcU y hy).2) hx
        (by linarith [norm_sub_le x x₁, (hcU x (by linarith)).1]) hTail)
    (by linarith [mul_le_mul_of_nonneg_right hsγ.le hU.le]) hCT (U / 2) (by positivity)
  rw [show δ / 2 * U / (U / 2) = δ by field_simp] at hC
  -- Step D: `B_{ρ'}(x₀)` is covered by the two small sets
  have hvol := rpow_mul_volume_ball_le_add hρ' hU hUc (by positivity) (by positivity)
    (fun y hy ↦ mem_ball_zero_iff.2 (hcU y (by linarith [mem_ball_iff_norm.1 hy])).1) hC hA
  have hU4 : 1 / (U / 4) ≤ δ₂ * D ^ ((d : ℝ) / ε) := by
    rw [div_lt_iff₀ hδ₂] at htδ
    rw [one_div_div, div_le_iff₀ hU]
    linarith [mul_le_mul_of_nonneg_left (hexp hγε) hδ₂.le]
  have hF : CL * R₀ ^ d * (1 / (U / 4)) ^ ε ≤ ω / 4 * ρ' ^ d := by
    calc CL * R₀ ^ d * (1 / (U / 4)) ^ ε
        ≤ CL * R₀ ^ d * (δ₂ * D ^ ((d : ℝ) / ε)) ^ ε := by gcongr
      _ = CL * R₀ ^ d * (K / κ) ^ d * δ₂ ^ ε * ρ' ^ d := by
          rw [Real.mul_rpow hδ₂.le (by positivity), ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ hε.ne', Real.rpow_natCast,
            show D = K / κ * ρ' by rw [div_mul_eq_mul_div, hKρ', hρ_def]; field_simp, mul_pow]
          ring
      _ ≤ ω / 4 * ρ' ^ d := by gcongr
  have hρω : 0 < ρ' ^ d * ω := by positivity
  linarith [mul_le_mul_of_nonneg_left hδω (by positivity : 0 ≤ ρ' ^ d)]

end EllipticRegularity

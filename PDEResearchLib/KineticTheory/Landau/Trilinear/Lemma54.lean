import PDEResearchLib.KineticTheory.Landau.Trilinear.SigmaNorm

/-!
# Landau trilinear estimates: Lemma 5.4 (BCGJVY §5.2)

Part of `KineticTheory/Equations/Landau/Trilinear.lean`. The trilinear estimate, Lemma 5.4.
-/

open MeasureTheory Real Filter Metric
open scoped RealInnerProductSpace

noncomputable section

namespace KineticTheory.Landau

variable {d : ℕ}

/-! ### Lemma 5.4: the trilinear estimate -/

section TrilinearEst

variable {γ θ : ℝ} {u : Vel d}

/-- If `z ≤ t X + Y/t` for all `t > 0` (`X, Y ≥ 0`), then `z ≤ 2 √X √Y`. -/
theorem le_two_sqrt_mul_sqrt {z X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ t > 0, z ≤ t * X + Y / t) : z ≤ 2 * √X * √Y := by
  rcases hX.lt_or_eq with hX' | hX'
  · rcases hY.lt_or_eq with hY' | hY'
    · have hsX := Real.sqrt_pos.2 hX'
      have hsY := Real.sqrt_pos.2 hY'
      have h1 := h (√Y / √X) (by positivity)
      have e1 : √Y / √X * X = √X * √Y := by
        calc √Y / √X * X = √Y / √X * (√X * √X) := by rw [Real.mul_self_sqrt hX]
          _ = √X * √Y := by field_simp
      have e2 : Y / (√Y / √X) = √X * √Y := by
        calc Y / (√Y / √X) = (√Y * √Y) / (√Y / √X) := by rw [Real.mul_self_sqrt hY]
          _ = √X * √Y := by field_simp
      linarith
    · subst hY'
      simp only [Real.sqrt_zero, mul_zero]
      refine le_of_not_gt fun hz => ?_
      have h1 := h (z / (2 * X)) (by positivity)
      have : z / (2 * X) * X = z / 2 := by field_simp
      simp only [zero_div, add_zero, this] at h1
      linarith
  · subst hX'
    simp only [Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_not_gt fun hz => ?_
    have h1 := h (2 * (Y + 1) / z) (by positivity)
    have : Y / (2 * (Y + 1) / z) < z := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    simp only [mul_zero, zero_add] at h1
    linarith

/-- **Polarization** (paper Corollary 5.2, pointwise): if the symmetric `A[F](v)` satisfies
`|⟪A ξ, ξ⟫| ≤ K Σ(ξ)`, then `|⟪A x, y⟫| ≤ K (t Σ(x) + Σ(y)/t)` for every `t > 0`. -/
theorem abs_inner_diffMatrix_le_polar (hγ : -1 < γ) {F : Vel d → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) {K : ℝ} (hK0 : 0 ≤ K) (v : Vel d)
    (hK : ∀ ξ, |⟪diffMatrix γ F v ξ, ξ⟫| ≤ K * sigmaForm u γ v ξ) (x y : Vel d) {t : ℝ}
    (ht : 0 < t) :
    |⟪diffMatrix γ F v x, y⟫| ≤ K * (t * sigmaForm u γ v x + sigmaForm u γ v y / t) := by
  have hFm : AEStronglyMeasurable F := hF.aestronglyMeasurable
  have hFi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * F w :=
    integrable_weight_mul_of_hasCompactSupport (by linarith) hF hFc
  have hFiu : Integrable fun w => (1 + ‖w - u‖) ^ (γ + 2) * F w :=
    (Continuous.rpow_const (f := fun w : Vel d => 1 + ‖w - u‖) (by fun_prop)
      (fun w => Or.inl (by positivity)) |>.mul hF).integrable_of_hasCompactSupport hFc.mul_left
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht
  have hst : √t * √t = t := Real.mul_self_sqrt ht.le
  set A := diffMatrix γ F v
  have hadd : ∀ a b, A (a + b) = A a + A b := diffMatrix_add_right hγ hFm hFi v
  have hsm : ∀ (c : ℝ) a, A (c • a) = c • A a := fun c a => diffMatrix_smul_right γ F v c a
  have hsym : ∀ a b, ⟪A a, b⟫ = ⟪A b, a⟫ := fun a b => by
    rw [inner_diffMatrix_comm (by linarith) hFm hFiu, real_inner_comm]
  have h4 : ∀ a b, 4 * ⟪A a, b⟫ =
      ⟪A (a + b), a + b⟫ - ⟪A (a + (-1 : ℝ) • b), a + (-1 : ℝ) • b⟫ := by
    intro a b
    rw [hadd, hadd, hsm]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hsym b a]
    ring
  have hB : ⟪A (√t • x), (√t)⁻¹ • y⟫ = ⟪A x, y⟫ := by
    rw [hsm, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hs0.ne', one_mul]
  have hS1 := sigmaForm_add_le (u := u) (γ := γ) v (√t • x) ((√t)⁻¹ • y)
  have hS2 := sigmaForm_add_le (u := u) (γ := γ) v (√t • x) ((-1 : ℝ) • (√t)⁻¹ • y)
  rw [sigmaForm_smul (-1 : ℝ), neg_one_sq, one_mul] at hS2
  have hx' : sigmaForm u γ v (√t • x) = t * sigmaForm u γ v x := by
    rw [sigmaForm_smul, sq, hst]
  have hy' : sigmaForm u γ v ((√t)⁻¹ • y) = sigmaForm u γ v y / t := by
    rw [sigmaForm_smul, inv_pow, sq, hst, inv_mul_eq_div]
  rw [hx', hy'] at hS1 hS2
  have e1 := hK (√t • x + (√t)⁻¹ • y)
  have e2 := hK (√t • x + (-1 : ℝ) • (√t)⁻¹ • y)
  have hm1 := mul_le_mul_of_nonneg_left hS1 hK0
  have hm2 := mul_le_mul_of_nonneg_left hS2 hK0
  have h44 := h4 (√t • x) ((√t)⁻¹ • y)
  rw [hB] at h44
  have : |4 * ⟪A x, y⟫| ≤ K * (4 * (t * sigmaForm u γ v x + sigmaForm u γ v y / t)) := by
    rw [h44]
    refine (abs_sub _ _).trans ?_
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
  linarith

/-- AM–GM with weights: `D ⟨v⟩^{γ+1} |G| Y ≤ D (t ⟨v⟩^{γ+2} G² + ⟨v⟩^γ Y²/t)`. -/
theorem weight_amgm {W G Y t D : ℝ} (γ : ℝ) (hW : 0 < W) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (ht : 0 < t) :
    D * (W ^ (γ + 1) * |G| * Y) ≤ D * (t * (W ^ (γ + 2) * G ^ 2) + W ^ γ * Y ^ 2 / t) := by
  apply mul_le_mul_of_nonneg_left _ hD
  have ha : 0 < W ^ γ := rpow_pos_of_pos hW γ
  rw [rpow_add_one hW.ne', rpow_add hW, rpow_two]
  have hG : |G| ^ 2 = G ^ 2 := sq_abs G
  rw [← sub_nonneg]
  have e : t * (W ^ γ * W ^ 2 * G ^ 2) + W ^ γ * Y ^ 2 / t - W ^ γ * W * |G| * Y =
      W ^ γ * (t * W * |G| - Y) ^ 2 / t + W ^ γ * W * |G| * Y := by
    field_simp
    rw [← hG]
    ring
  rw [e]
  positivity

/-- Pointwise form of Lemma 5.4. -/
theorem trilinear_pointwise (hθ : 0 < θ) (hγ' : -1 < γ) {F : Vel d → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) {K D : ℝ} (hK0 : 0 ≤ K) (hD0 : 0 ≤ D) (v : Vel d)
    (hK : ∀ ξ, |⟪diffMatrix γ F v ξ, ξ⟫| ≤ K * sigmaForm u γ v ξ) {b : Vel d}
    (hb : ‖b‖ ≤ D * (1 + ‖v - u‖) ^ (γ + 1)) (G H : ℝ) (gG gH : Vel d) {t : ℝ} (ht : 0 < t) :
    |⟪diffMatrix γ F v (gG - G • ((2 * θ)⁻¹ • (v - u))) - G • b,
        gH + H • ((2 * θ)⁻¹ • (v - u))⟫| ≤
      (K + D) * (2 + 2 * (2 * θ)⁻¹ ^ 2) *
        (t * (sigmaForm u γ v gG + (1 + ‖v - u‖) ^ (γ + 2) * G ^ 2) +
          (sigmaForm u γ v gH + (1 + ‖v - u‖) ^ (γ + 2) * H ^ 2) / t) := by
  set ℓ : Vel d := (2 * θ)⁻¹ • (v - u) with hℓ
  set q : ℝ := (2 * θ)⁻¹ ^ 2 with hq
  set E : ℝ := 2 + 2 * q
  set W : ℝ := 1 + ‖v - u‖ with hWdef
  have hW : 0 < W := by rw [hWdef]; linarith [norm_nonneg (v - u)]
  have hq0 : 0 ≤ q := by positivity
  have hE1 : 1 ≤ E := by linarith
  have hSℓ : sigmaForm u γ v ℓ ≤ q * W ^ (γ + 2) := by
    rw [hℓ, sigmaForm_radial]
    have := weight_mul_sq_le γ u v
    nlinarith [mul_le_mul_of_nonneg_left this hq0]
  set x := gG - G • ℓ
  set y := gH + H • ℓ
  set Jg := sigmaForm u γ v gG + W ^ (γ + 2) * G ^ 2
  set Jh := sigmaForm u γ v gH + W ^ (γ + 2) * H ^ 2
  have hSg := sigmaForm_nonneg (u := u) (γ := γ) v gG
  have hSh := sigmaForm_nonneg (u := u) (γ := γ) v gH
  have hPG : 0 ≤ W ^ (γ + 2) * G ^ 2 := by positivity
  have hPH : 0 ≤ W ^ (γ + 2) * H ^ 2 := by positivity
  have hx : sigmaForm u γ v x ≤ E * Jg := by
    have h1 := sigmaForm_add_le (u := u) (γ := γ) v gG ((-G) • ℓ)
    have hxe : gG + (-G) • ℓ = x := by rw [neg_smul, ← sub_eq_add_neg]
    rw [hxe, sigmaForm_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left hSℓ (sq_nonneg (-G))
    rw [neg_sq] at h2
    nlinarith
  have hy : sigmaForm u γ v y ≤ E * Jh := by
    have h1 := sigmaForm_add_le (u := u) (γ := γ) v gH (H • ℓ)
    rw [sigmaForm_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left hSℓ (sq_nonneg H)
    nlinarith
  have hyW : W ^ γ * ‖y‖ ^ 2 ≤ sigmaForm u γ v y := le_sigmaForm v y
  have hpol := abs_inner_diffMatrix_le_polar hγ' hF hFc hK0 v hK x y ht
  have hdr : |G * ⟪b, y⟫| ≤ D * (W ^ (γ + 1) * |G| * ‖y‖) := by
    rw [abs_mul]
    have h1 : |⟪b, y⟫| ≤ ‖b‖ * ‖y‖ := abs_real_inner_le_norm _ _
    calc |G| * |⟪b, y⟫| ≤ |G| * (D * W ^ (γ + 1) * ‖y‖) := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have hdr2 := weight_amgm (G := G) (Y := ‖y‖) γ hW (norm_nonneg y) hD0 ht
  have e0 : ⟪diffMatrix γ F v x - G • b, y⟫ = ⟪diffMatrix γ F v x, y⟫ - G * ⟪b, y⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [e0]
  have f1 : K * (t * sigmaForm u γ v x) ≤ K * (t * (E * Jg)) := by gcongr
  have f2 : K * (sigmaForm u γ v y / t) ≤ K * (E * Jh / t) := by gcongr
  have hJg : W ^ (γ + 2) * G ^ 2 ≤ E * Jg := by
    have := mul_le_mul_of_nonneg_right hE1 (add_nonneg hSg hPG : (0 : ℝ) ≤ Jg)
    linarith
  have f3 : D * (t * (W ^ (γ + 2) * G ^ 2)) ≤ D * (t * (E * Jg)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJg ht.le) hD0
  have f4 : D * (W ^ γ * ‖y‖ ^ 2 / t) ≤ D * (E * Jh / t) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) ht.le) hD0
  have eR : (K + D) * E * (t * Jg + Jh / t) =
      K * (t * (E * Jg)) + K * (E * Jh / t) + D * (t * (E * Jg)) + D * (E * Jh / t) := by ring
  rw [eR]
  have := abs_sub (⟪diffMatrix γ F v x, y⟫) (G * ⟪b, y⟫)
  nlinarith

/-- `fun w : Vel d => (1 + ‖w - u‖) ^ k` is continuous. -/
theorem continuous_weight (u : Vel d) (k : ℝ) : Continuous fun w : Vel d => (1 + ‖w - u‖) ^ k :=
  Continuous.rpow_const (f := fun w : Vel d => 1 + ‖w - u‖) (by fun_prop)
    fun w => Or.inl (by positivity)

/-- If `g` is continuously differentiable and `g` has compact support, then `fun v => sigmaForm u
γ v (gradient g v)` is integrable. -/
theorem integrable_sigmaForm_gradient {g : Vel d → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) : Integrable fun v => sigmaForm u γ v (gradient g v) := by
  have hgr := continuous_gradient hg
  have hW := continuous_weight u (γ + 2)
  refine Integrable.mono' (g := fun v => (1 + ‖v - u‖) ^ (γ + 2) * ‖gradient g v‖ ^ 2)
    (integrable_of_gradient hgc (by fun_prop) fun x h1 h2 => by simp [h2])
    (measurable_sigmaForm hgr.measurable).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sigmaForm_nonneg v _)]
  exact sigmaForm_le v _

/-- **The trilinear estimate** (paper Lemma 5.4, normalized: `C̄_s = 1`, centre `u`): for
`d ≥ 2`, `γ ≥ 0`, `N ≥ 0` there is `C` with
`|∫ N(f, g) h| ≤ C ‖⟨v⟩^{−N} f‖_{L²} |g|_σ |h|_σ` for all `f, g, h ∈ C²_c`, where
`N(f, g) = M₁^{−1/2} Q(M₁^{1/2} f, M₁^{1/2} g)` and `|·|_σ` is taken w.r.t. `M₁ = M_{1,u,θ}`.
Proof: the weak form (5.12) (`integral_nonlinOp_mul`), polarization of `±A[M₁^{1/2} f] ⪯ C Σ`
(Corollary 5.2), the drift bound, Cauchy–Schwarz in `v` and Corollary 5.3. -/
theorem exists_abs_integral_nonlinOp_mul_le (hd : 2 ≤ d) (hγ : 0 ≤ γ) (hθ : 0 < θ)
    (u : Vel d) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C, ∀ f g h : Vel d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ContDiff ℝ 2 g →
      HasCompactSupport g → ContDiff ℝ 2 h → HasCompactSupport h →
        |∫ v, nonlinOp γ u θ f g v * h v| ≤
          C * √(∫ v, (1 + ‖v - u‖) ^ (-2 * N) * f v ^ 2) * √(sigmaNormSq γ 1 u θ g) *
            √(sigmaNormSq γ 1 u θ h) := by
  obtain ⟨C₃, hC₃, h53⟩ := exists_sigmaNormSq_equiv hd hγ hθ u
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 + 2 * (2 * θ)⁻¹ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ,
    C0 = √(∫ w, (1 + ‖w - u‖) ^ (2 * (γ + 2 + N)) * maxwellian 1 u θ w) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ,
    C2 = √(∫ w, (1 + ‖w - u‖) ^ (2 * (γ + 4 + N)) * maxwellian 1 u θ w) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ,
    C1 = √(∫ w, (1 + ‖w - u‖) ^ (2 * (γ + 1 + N)) * maxwellian 1 u θ w) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  refine ⟨2 * E * C₃ * (16 * (C0 + C2) + |(d : ℝ) - 1| * C1),
    fun f g h hf hfc hg hgc hh hhc => ?_⟩
  -- the function `F = M₁^{1/2} f`
  have hFc : Continuous fun w => sqrtMaxwellian u θ w * f w :=
    (contDiff_sqrtMaxwellian (n := 0) hθ).continuous.mul hf.continuous
  have hFcs : HasCompactSupport fun w => sqrtMaxwellian u θ w * f w := hfc.mul_left
  have hfm : AEStronglyMeasurable f := hf.continuous.aestronglyMeasurable
  have hfN : Integrable fun w => (1 + ‖w - u‖) ^ (-2 * N) * f w ^ 2 :=
    integrable_of_gradient hfc ((continuous_weight u _).mul (hf.continuous.pow 2))
      fun x h1 _ => by simp [h1]
  obtain ⟨nf, hnf⟩ : ∃ nf : ℝ, nf = √(∫ w, (1 + ‖w - u‖) ^ (-2 * N) * f w ^ 2) := ⟨_, rfl⟩
  have hnf0 : 0 ≤ nf := by rw [hnf]; positivity
  have hm0 : ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * |sqrtMaxwellian u θ w * f w| ≤ C0 * nf := by
    rw [hC0, hnf]
    exact (integral_weight_mul_abs_sqrt_maxwellian_mul_le (k := γ + 2) hθ (by linarith) hfm
      hfN).2
  have hm4 : ∫ w, (1 + ‖w - u‖) ^ (γ + 4) * |sqrtMaxwellian u θ w * f w| ≤ C2 * nf := by
    rw [hC2, hnf]
    exact (integral_weight_mul_abs_sqrt_maxwellian_mul_le (k := γ + 4) hθ (by linarith) hfm
      hfN).2
  have hW2 := continuous_weight u (γ + 2)
  have hW4 := continuous_weight u (γ + 4)
  have hi1 : Integrable fun w => (1 + ‖w - u‖) ^ (γ + 2) * (sqrtMaxwellian u θ w * f w) :=
    (hW2.mul hFc).integrable_of_hasCompactSupport hFcs.mul_left
  have hi2 : Integrable fun w =>
      (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * (sqrtMaxwellian u θ w * f w)) :=
    (hW2.mul ((by fun_prop : Continuous fun w : Vel d => ‖w - u‖ ^ 2).mul hFc)
      ).integrable_of_hasCompactSupport hFcs.mul_left.mul_left
  have hK := abs_inner_diffMatrix_le_aniso (by linarith) hFc.aestronglyMeasurable hi1 hi2
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 16 * ((∫ w, (1 + ‖w - u‖) ^ (γ + 2) *
      |sqrtMaxwellian u θ w * f w|) + ∫ w, (1 + ‖w - u‖) ^ (γ + 2) *
        (‖w - u‖ ^ 2 * |sqrtMaxwellian u θ w * f w|)) := ⟨_, rfl⟩
  have hK' : ∀ v ξ, |⟪diffMatrix γ (fun w => sqrtMaxwellian u θ w * f w) v ξ, ξ⟫| ≤
      K * sigmaForm u γ v ξ := fun v ξ => by rw [hKdef]; exact hK v ξ
  have hm2 : ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * (‖w - u‖ ^ 2 * |sqrtMaxwellian u θ w * f w|) ≤
      ∫ w, (1 + ‖w - u‖) ^ (γ + 4) * |sqrtMaxwellian u θ w * f w| := by
    refine integral_mono ((hW2.mul ((by fun_prop : Continuous fun w : Vel d => ‖w - u‖ ^ 2).mul
      hFc.abs)).integrable_of_hasCompactSupport hFcs.abs.mul_left.mul_left)
      ((hW4.mul hFc.abs).integrable_of_hasCompactSupport hFcs.abs.mul_left) fun w => ?_
    have hWp : 0 < 1 + ‖w - u‖ := by positivity
    have e : (1 + ‖w - u‖) ^ (γ + 4) = (1 + ‖w - u‖) ^ (γ + 2) * (1 + ‖w - u‖) ^ 2 := by
      rw [show γ + 4 = (γ + 2) + 2 by ring, rpow_add hWp, rpow_two]
    have hr : ‖w - u‖ ^ 2 ≤ (1 + ‖w - u‖) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ (1 + ‖w - u‖) ^ (γ + 2) * |sqrtMaxwellian u θ w * f w| := by positivity
    simp only
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hr h0]
  have hm0' : 0 ≤ ∫ w, (1 + ‖w - u‖) ^ (γ + 2) *
      (‖w - u‖ ^ 2 * |sqrtMaxwellian u θ w * f w|) := integral_nonneg fun w => by positivity
  have hm00 : 0 ≤ ∫ w, (1 + ‖w - u‖) ^ (γ + 2) * |sqrtMaxwellian u θ w * f w| :=
    integral_nonneg fun w => by positivity
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hKle : K ≤ 16 * (C0 + C2) * nf := by rw [hKdef]; nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(d : ℝ) - 1| * C1 * nf := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hb : ∀ v, ‖drift γ (fun w => sqrtMaxwellian u θ w * f w) v‖ ≤
      D * (1 + ‖v - u‖) ^ (γ + 1) := fun v => by
    have := norm_drift_sqrt_maxwellian_mul_le (γ := γ) (by linarith) hθ hN hfm hfN v
    rw [hD, hC1, hnf]
    calc _ ≤ _ := this
      _ = _ := by ring
  -- integrate the pointwise bound
  rw [integral_nonlinOp_mul (by linarith) hθ hf hfc hg hgc hh hhc, abs_neg]
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hP : ∀ (k : Vel d → ℝ), ContDiff ℝ 1 k → HasCompactSupport k →
      Integrable fun v => (1 + ‖v - u‖) ^ (γ + 2) * k v ^ 2 := fun k hk hkc =>
    integrable_of_gradient hkc (hW2.mul (hk.continuous.pow 2)) fun x h1 _ => by simp [h1]
  have hJ : ∀ (k : Vel d → ℝ), ContDiff ℝ 1 k → HasCompactSupport k →
      Integrable fun v => sigmaForm u γ v (gradient k v) + (1 + ‖v - u‖) ^ (γ + 2) * k v ^ 2 :=
    fun k hk hkc => (integrable_sigmaForm_gradient hk hkc).add (hP k hk hkc)
  have hJle : ∀ (k : Vel d → ℝ), ContDiff ℝ 2 k → HasCompactSupport k →
      ∫ v, (sigmaForm u γ v (gradient k v) + (1 + ‖v - u‖) ^ (γ + 2) * k v ^ 2) ≤
        C₃ * sigmaNormSq γ 1 u θ k := fun k hk hkc => by
    have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
    rw [integral_add (integrable_sigmaForm_gradient hk1 hkc) (hP k hk1 hkc)]
    linarith [(h53 k hk hkc).1]
  have hσ0 : ∀ (k : Vel d → ℝ), ContDiff ℝ 2 k → HasCompactSupport k →
      0 ≤ sigmaNormSq γ 1 u θ k := fun k hk hkc => by
    have h1 := (h53 k hk hkc).1
    have : 0 ≤ (∫ v, (1 + ‖v - u‖) ^ (γ + 2) * k v ^ 2) +
        ∫ v, sigmaForm u γ v (gradient k v) :=
      add_nonneg (integral_nonneg fun v => by positivity)
        (integral_nonneg fun v => sigmaForm_nonneg v _)
    exact nonneg_of_mul_nonneg_right (this.trans h1) hC₃
  set L := (K + D) * E with hL
  have hL0 : 0 ≤ L := by positivity
  have key : ∀ t > 0, |∫ v, ⟪diffMatrix γ (fun w => sqrtMaxwellian u θ w * f w) v
        (gradient g v - g v • ((2 * θ)⁻¹ • (v - u))) -
        g v • drift γ (fun w => sqrtMaxwellian u θ w * f w) v,
      gradient h v + h v • ((2 * θ)⁻¹ • (v - u))⟫| ≤
      t * (L * C₃ * sigmaNormSq γ 1 u θ g) + L * C₃ * sigmaNormSq γ 1 u θ h / t := by
    intro t ht
    have hbd := fun v => trilinear_pointwise hθ (by linarith) hFc hFcs hK0 hD0 v (hK' v) (hb v)
      (g v) (h v) (gradient g v) (gradient h v) ht
    rw [← hE] at hbd
    have hint : Integrable fun v => L * (t * (sigmaForm u γ v (gradient g v) +
        (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2) + (sigmaForm u γ v (gradient h v) +
        (1 + ‖v - u‖) ^ (γ + 2) * h v ^ 2) / t) :=
      (((hJ g hg1 hgc).const_mul t).add ((hJ h hh1 hhc).div_const t)).const_mul L
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun v => ?_)).trans ?_
    · rw [Real.norm_eq_abs, hL]; exact hbd v
    · rw [integral_const_mul, integral_add ((hJ g hg1 hgc).const_mul t)
        ((hJ h hh1 hhc).div_const t), integral_const_mul, integral_div]
      have e1 := hJle g hg hgc
      have e2 := hJle h hh hhc
      set Ig := ∫ v, (sigmaForm u γ v (gradient g v) + (1 + ‖v - u‖) ^ (γ + 2) * g v ^ 2)
      set Ih := ∫ v, (sigmaForm u γ v (gradient h v) + (1 + ‖v - u‖) ^ (γ + 2) * h v ^ 2)
      have e3 : L * (t * Ig + Ih / t) = t * (L * Ig) + L * Ih / t := by ring
      rw [e3]
      have a1 : t * (L * Ig) ≤ t * (L * (C₃ * sigmaNormSq γ 1 u θ g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hL0) ht.le
      have a2 : L * Ih / t ≤ L * (C₃ * sigmaNormSq γ 1 u θ h) / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hL0) ht.le
      calc t * (L * Ig) + L * Ih / t
          ≤ t * (L * (C₃ * sigmaNormSq γ 1 u θ g)) + L * (C₃ * sigmaNormSq γ 1 u θ h) / t :=
            add_le_add a1 a2
        _ = _ := by ring
  have hσg := hσ0 g hg hgc
  have hσh := hσ0 h hh hhc
  have hLC : 0 ≤ L * C₃ := mul_nonneg hL0 hC₃.le
  have hfin := le_two_sqrt_mul_sqrt (mul_nonneg hLC hσg) (mul_nonneg hLC hσh) key
  rw [Real.sqrt_mul hLC, Real.sqrt_mul hLC] at hfin
  have hs : √(L * C₃) * √(L * C₃) = L * C₃ := Real.mul_self_sqrt hLC
  have hLle : L ≤ (16 * (C0 + C2) + |(d : ℝ) - 1| * C1) * nf * E := by
    rw [hL, hD]; nlinarith
  refine hfin.trans ?_
  rw [← hnf]
  have hsg := Real.sqrt_nonneg (sigmaNormSq γ 1 u θ g)
  have hsh := Real.sqrt_nonneg (sigmaNormSq γ 1 u θ h)
  calc 2 * (√(L * C₃) * √(sigmaNormSq γ 1 u θ g)) * (√(L * C₃) * √(sigmaNormSq γ 1 u θ h))
      = 2 * (√(L * C₃) * √(L * C₃)) *
          (√(sigmaNormSq γ 1 u θ g) * √(sigmaNormSq γ 1 u θ h)) := by ring
    _ = 2 * (L * C₃) * (√(sigmaNormSq γ 1 u θ g) * √(sigmaNormSq γ 1 u θ h)) := by rw [hs]
    _ ≤ 2 * ((16 * (C0 + C2) + |(d : ℝ) - 1| * C1) * nf * E * C₃) *
          (√(sigmaNormSq γ 1 u θ g) * √(sigmaNormSq γ 1 u θ h)) := by
        gcongr
    _ = _ := by ring

end TrilinearEst

end KineticTheory.Landau

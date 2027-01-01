import PDEResLib.EllipticRegularity.Nonlocal.Parabolic.Class

/-!
# Local boundedness for parabolic fractional De Giorgi classes

For `u` in the upper class on `[−1, 0] × B_1`, with `Tail(u₊(t); 0, 1/2) ≤ T` for almost every `t`,
and `0 < δ ≤ 1`:

  `u ≤ k` on `[−1/2, 0] × B_{1/2}` whenever `k ≥ δ T` and `k² ≥ C_δ ∫_{−1}^0 ∫_{B_1} u₊²`.

The bound holds at every time, for almost every point. The proof is a De Giorgi iteration. In one
step, the energies at a fixed time are bounded with an intermediate level, which bounds the measure
of the level sets at every time; the fractional Faber–Krahn inequality is then applied at almost
every time.

## References

* L. Caffarelli, C. H. Chan, A. Vasseur, *Regularity theory for parabolic nonlinear integral
  operators*, J. Amer. Math. Soc. 24 (2011).
-/

open MeasureTheory Metric Set Filter Topology PDEResLib
open scoped ENNReal NNReal

noncomputable section

namespace EllipticRegularity

variable {d : ℕ} {s μ H : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∫_S (u(t) − k)₊²` is measurable in time. -/
theorem measurable_lintegral_sq_posPart_sub (hu : Measurable (Function.uncurry u)) (k : ℝ)
    (S : Set E) :
    Measurable fun t ↦ ∫⁻ x in S, ENNReal.ofReal (max (u t x - k) 0 ^ 2) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict S)
    (f := fun p : ℝ × E ↦ ENNReal.ofReal (max (u p.1 p.2 - k) 0 ^ 2)) (by fun_prop)

/-- **Energy bounds from a lower level**: the bound of the energies of `(u − κ)₊` at all times in
`[T', b]` and of the integrated energy, for levels `κ ≥ ℓ + e`, in terms of
`∫_T^b ∫_{B_r} (u − ℓ)₊²`. -/
theorem MemPFDGPlus.energy_le {Ω : Set E} (hH : 0 ≤ H)
    {T T' b : ℝ} (hP : MemPFDGPlus s μ H (Icc T b) Ω u) (hu : Measurable (Function.uncurry u))
    (hT : T < T') (hTb : T' ≤ b) {x₀ : E} {ρ r ℓ e y τ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hr : ball x₀ r ⊆ Ω) (he : 0 < e) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (hY : ∫⁻ t in Icc T b, ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2) ≤
      ENNReal.ofReal y)
    (htail : ∀ᵐ t ∂volume.restrict (Icc T b),
      fractionalTail d s (fun x ↦ max (u t x - ℓ) 0) x₀ r ≤ ENNReal.ofReal τ)
    {κ t : ℝ} (hκ : ℓ + e ≤ κ) (ht : t ∈ Icc T' b) :
    (∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u t x - κ) 0 ^ 2)) + ENNReal.ofReal μ *
        (∫⁻ t in Icc T' t, (gagliardoBall s (fun x ↦ max (u t x - κ) 0) x₀ ρ +
          fdgGoodTerm s (u t) κ x₀ ρ)) ≤
      ENNReal.ofReal ((T' - T)⁻¹ * y + H * (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 * y +
        (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * (e⁻¹ * y) * τ)) := by
  have hr0 : 0 < r := hρ.trans hρr
  have hrρ : 0 < r - ρ := sub_pos.2 hρr
  have hT0 : 0 < T' - T := sub_pos.2 hT
  -- a good initial time
  obtain ⟨a, ha, haY⟩ := exists_le_setLAverage (μ := volume) (s := Icc T T') (by simp [hT])
    (by simp) (measurable_lintegral_sq_posPart_sub hu ℓ (ball x₀ r)).aemeasurable
  replace haY := haY.trans (show _ ≤ ENNReal.ofReal ((T' - T)⁻¹ * y) by
    rw [setLAverage_eq, Real.volume_Icc, inv_mul_eq_div, ENNReal.ofReal_div_of_pos hT0]
    gcongr
    exact (lintegral_mono_set (Icc_subset_Icc_right hTb)).trans hY)
  have hκ' : ℓ < κ := by linarith
  have hsub : Icc a t ⊆ Icc T b := Icc_subset_Icc ha.1 ht.2
  have hmain := hP x₀ r hr ρ hρ hρr κ a t (ha.2.trans ht.1) hsub
  set c₁ := r ^ (2 * (1 - s)) / (r - ρ) ^ 2 with hc₁
  set c₂ := (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hlow : ∫⁻ t in Icc a t, fdgLowerTerms s (u t) κ x₀ ρ r ≤
      ENNReal.ofReal (c₁ * y + c₂ * (e⁻¹ * y) * τ) := by
    have hpt : ∀ᵐ t ∂volume.restrict (Icc a t), fdgLowerTerms s (u t) κ x₀ ρ r ≤
        ENNReal.ofReal (c₁ + c₂ * e⁻¹ * τ) *
          ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub htail] with t ht
      have h1 := (fractionalTail_mono (fun x ↦ abs_le_abs_of_nonneg (le_max_right _ _) (max_le_max
        (by linarith : u t x - κ ≤ u t x - ℓ) (le_refl (0 : ℝ)))) x₀ r).trans ht
      have h2 := (setLIntegral_pos_part_le (u := u t) hκ' (ball x₀ r)).trans (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (inv_anti₀ he (by linarith : e ≤ κ - ℓ))) le_rfl)
      refine (add_le_add (mul_le_mul' le_rfl (setLIntegral_sq_pos_part_anti hκ'.le _))
        (mul_le_mul' (mul_le_mul' le_rfl h2) h1)).trans_eq ?_
      rw [← hc₁, ← hc₂, ENNReal.ofReal_add hc₁0 (by positivity),
        ENNReal.ofReal_mul (p := c₂ * e⁻¹) (by positivity), ENNReal.ofReal_mul hc₂0]
      ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show c₁ * y + c₂ * (e⁻¹ * y) * τ =
      (c₁ + c₂ * e⁻¹ * τ) * y by ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans hY)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hH]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono_set (Icc_subset_Icc_left
    ha.2)))).trans (hmain.trans (add_le_add ((setLIntegral_sq_pos_part_anti hκ'.le _).trans haY)
      (mul_le_mul' le_rfl hlow)))

/-- **One De Giorgi step in space-time.** The number `Z` is the bound of the energies in
`MemPFDGPlus.energy_le`. -/
theorem exists_lintegral_lintegral_sq_le (hd : 0 < d) (hs : 0 < s) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → E → ℝ, Measurable (Function.uncurry u) →
      ∀ (x₀ : E) {T' b ρ' ρ m ℓ' y Z : ℝ}, 0 < ρ' → ρ' < ρ → m < ℓ' → 0 ≤ y → 0 ≤ Z →
      (∀ t ∈ Icc T' b, ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u t x - m) 0 ^ 2) ≤
        ENNReal.ofReal Z) →
      ENNReal.ofReal μ * (∫⁻ t in Icc T' b, gagliardoBall s (fun x ↦ max (u t x - ℓ') 0) x₀ ρ) ≤
        ENNReal.ofReal Z →
      ∫⁻ t in Icc T' b, ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u t x - ℓ') 0 ^ 2) ≤
        ENNReal.ofReal y →
      ∫⁻ t in Icc T' b, ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (max (u t x - ℓ') 0 ^ 2) ≤
        ENNReal.ofReal (C * (((ℓ' - m) ^ 2)⁻¹ * Z) ^ (2 * s / d) *
          (μ⁻¹ * Z + (ρ - ρ') ^ (-(2 * s)) * y)) := by
  obtain ⟨C, hC, hstep⟩ := exists_setLIntegral_sq_posPart_sub_le (d := d) hd hs
  refine ⟨C, hC, fun u hu x₀ T' b ρ' ρ m ℓ' y Z hρ' hρ hm hy hZ h1 h2 h3 ↦ ?_⟩
  have hρ0 : 0 < ρ - ρ' := sub_pos.2 hρ
  have hE : ∫⁻ t in Icc T' b, gagliardoBall s (fun x ↦ max (u t x - ℓ') 0) x₀ ρ ≤
      ENNReal.ofReal (μ⁻¹ * Z) := by
    rw [inv_mul_eq_div, ENNReal.ofReal_div_of_pos hμ, ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.2 hμ).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  refine (setLIntegral_mono' measurableSet_Icc fun t ht ↦
    hstep (u t) (hu.comp measurable_prodMk_left) x₀ hρ' hρ hm hZ (h1 t ht)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
    ((measurable_lintegral_sq_posPart_sub hu ℓ' _).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := C * (((ℓ' - m) ^ 2)⁻¹ * Z) ^ (2 * s / d)) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := (ρ - ρ') ^ (-(2 * s))) (by positivity)]
  gcongr
  exact hE

/-- The recursion of the `j`-th step, with `P = 2^{j+4}`. -/
private theorem recursion_le {C B γ k y Z X c₃ P : ℝ} {n : ℕ} (hC : 0 ≤ C) (hμ : 0 < μ) (hB : 1 ≤ B)
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) (hk : 0 < k) (hy : 0 ≤ y) (hP : 1 ≤ P) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ B * P ^ (n + 3) * y) (hX0 : 0 ≤ X) (hX : X ≤ P ^ 2 / k ^ 2) (hc₃ : c₃ ≤ P ^ 2) :
    C * (X * Z) ^ γ * (μ⁻¹ * Z + c₃ * y) ≤
      C * (μ⁻¹ + 1) * B ^ (1 + γ) * ((k ^ 2) ^ γ)⁻¹ * P ^ (3 * n + 13) * y ^ (1 + γ) := by
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith
  have h3 : P ^ 2 ≤ B * P ^ (n + 3) :=
    (pow_le_pow_right₀ hP (by omega)).trans (le_mul_of_one_le_left (by positivity) hB)
  calc C * (X * Z) ^ γ * (μ⁻¹ * Z + c₃ * y)
      ≤ C * (X * Z) ^ γ * (μ⁻¹ * (B * P ^ (n + 3) * y) + B * P ^ (n + 3) * y) := by
        gcongr
        exact hc₃.trans h3
    _ ≤ C * (P ^ 2 / k ^ 2 * (B * P ^ (n + 3) * y)) ^ γ *
          (μ⁻¹ * (B * P ^ (n + 3) * y) + B * P ^ (n + 3) * y) := by gcongr
    _ = C * ((P ^ (n + 5)) ^ γ * (B ^ γ * (y ^ γ * ((k ^ 2) ^ γ)⁻¹))) *
          ((μ⁻¹ + 1) * B * P ^ (n + 3) * y) := by
        rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow hy (by positivity),
          ← Real.mul_rpow hB0.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
        ring_nf
    _ ≤ C * ((P ^ (n + 5)) ^ (2 : ℝ) * (B ^ γ * (y ^ γ * ((k ^ 2) ^ γ)⁻¹))) *
          ((μ⁻¹ + 1) * B * P ^ (n + 3) * y) := by
        gcongr
        exact one_le_pow₀ hP
    _ = _ := by
        rw [Real.rpow_one_add' hy (by linarith), Real.rpow_one_add' hB0.le (by linarith),
          Real.rpow_two]
        ring

/-- The dyadic numbers `2^{−j}`. -/
private def dyad (j : ℕ) : ℝ := (1 / 2) ^ j

/-- The dyadic numbers are positive. -/
private theorem dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity

/-- The dyadic numbers are at most `1`. -/
private theorem dyad_le_one (j : ℕ) : dyad j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The dyadic numbers are halved at each step. -/
private theorem dyad_succ (j : ℕ) : dyad (j + 1) = dyad j / 2 := by
  simp only [dyad, pow_succ]; ring

/-- A shifted dyadic number in terms of `dyad`. -/
private theorem dyad_four (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1 + 3) = dyad j / 16 := by
  simp only [dyad, pow_add]; ring

/-- The powers of two in the coefficients are the inverses of `dyad j / 16`. -/
private theorem two_pow_eq_inv_dyad (j : ℕ) : (2 : ℝ) ^ (j + 1 + 3) = (dyad j / 16)⁻¹ := by
  rw [← dyad_four, one_div_pow, one_div, inv_inv]

/-- The energies of the iteration: `∫ ∫ (u − k(1 − 2^{−j}))₊²` over `[−R_j, 0] × B_{R_j}` with
`R_j = 3/4 + 2^{−j}/4`. -/
private def iterEnergy (u : ℝ → E → ℝ) (k : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (-(3 / 4 + dyad j / 4)) 0, ∫⁻ x in ball (0 : E) (3 / 4 + dyad j / 4),
    ENNReal.ofReal (max (u t x - k * (1 - dyad j)) 0 ^ 2)

/-- The tails of the truncations at unit scale. -/
private theorem tail_trunc_le (hs : 0 < s) (hs1 : s < 1) {T : ℝ}
    (htail : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 0),
      fractionalTail d s (fun x ↦ max (u t x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T) :
    ∀ ρ, 1 / 2 ≤ ρ → ρ ≤ 1 → ∀ c, 0 ≤ c → ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 0),
      fractionalTail d s (fun x ↦ max (u t x - c) 0) 0 ρ ≤ ENNReal.ofReal (4 * T) := by
  intro ρ h1 h2 c hc
  filter_upwards [htail] with t ht
  refine (fractionalTail_posPart_sub_le_four_mul hs.le hs1.le _ hc h1 h2).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

/-- The energies of the `j`-th step: with `G = 2^{−j}/16`, `R = 3/4 + 2^{−j}/4` and `ℓ` the `j`-th
level, the energies on `[−R + 2G, 0] × B_{R−G}` above the level `ℓ + 4kG`. -/
private theorem exists_step_energy_le (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hu : Measurable (Function.uncurry u))
    (hP : MemPFDGPlus s μ H (Icc (-1) 0) (ball 0 1) u) {T k : ℝ} (hT : 0 ≤ T) (hk : 0 < k)
    (hTk : δ * T ≤ k) (htail : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 0),
      fractionalTail d s (fun x ↦ max (u t x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T)
    (j : ℕ) (hfin : iterEnergy u k j ≠ ⊤) {G : ℝ} (hG : G = dyad j / 16) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      Z ≤ (17 * H + 1) / δ * (2 ^ (j + 1 + 3)) ^ (d + 3) * (iterEnergy u k j).toReal ∧
      ∀ κ, k * (1 - dyad j) + 4 * k * G ≤ κ → ∀ t ∈ Icc (-(3 / 4 + dyad j / 4) + 2 * G) 0,
        (∫⁻ x in ball (0 : E) (3 / 4 + dyad j / 4 - G), ENNReal.ofReal (max (u t x - κ) 0 ^ 2)) +
          ENNReal.ofReal μ * (∫⁻ t in Icc (-(3 / 4 + dyad j / 4) + 2 * G) t,
            (gagliardoBall s (fun x ↦ max (u t x - κ) 0) 0 (3 / 4 + dyad j / 4 - G) +
              fdgGoodTerm s (u t) κ 0 (3 / 4 + dyad j / 4 - G))) ≤ ENNReal.ofReal Z := by
  have hTk' : T ≤ k / δ := (le_div_iff₀ hδ).2 (by rwa [mul_comm])
  have htail' := tail_trunc_le hs hs1 htail
  set Y := (iterEnergy u k j).toReal with hY
  have hJY : iterEnergy u k j = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hfin).symm
  have hY0 : 0 ≤ Y := ENNReal.toReal_nonneg
  have hg0 := dyad_pos j
  have hg1 := dyad_le_one j
  set r := 3 / 4 + dyad j / 4 with hr
  set ℓ := k * (1 - dyad j) with hℓ
  have hℓ0 : 0 ≤ ℓ := mul_nonneg hk.le (by linarith)
  have hG0 : 0 < G := by rw [hG]; positivity
  set P : ℝ := 2 ^ (j + 1 + 3) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ one_le_two
  have hPG : P = G⁻¹ := by rw [hG, hPdef, two_pow_eq_inv_dyad]
  have hr1 : r ≤ 1 := by linarith
  have he0 : 0 < 4 * k * G := by positivity
  have hc₁ := coeff₁_le (s := s) hs1.le (by linarith : 0 ≤ r) hr1 (j + 1)
  have hc₂ := coeff₂_le (d := d) hs.le hs1.le (by linarith : 1 / 2 ≤ r) hr1 (j + 1)
  rw [dyad_four, ← hG] at hc₁ hc₂
  refine ⟨(-r + 2 * G - -r)⁻¹ * Y + H * (r ^ (2 * (1 - s)) / (r - (r - G)) ^ 2 * Y +
    (r / (r - (r - G))) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * ((4 * k * G)⁻¹ * Y) * (4 * T)),
    ?_, ?_, fun κ hκ t ht ↦ ?_⟩
  · rw [show r - (r - G) = G by ring, show -r + 2 * G - -r = 2 * G by ring]
    positivity
  · rw [show r - (r - G) = G by ring, show -r + 2 * G - -r = 2 * G by ring,
      div_eq_mul_inv (17 * H + 1)]
    refine energy_bound_le hH hδ hδ1 hk hY0 hP1 ?_ hc₁ hc₂ ?_ (by positivity) ?_ (by positivity)
    · refine le_trans ?_ (le_self_pow₀ hP1 two_ne_zero)
      rw [hPG]
      exact inv_anti₀ hG0 (by linarith)
    · rw [hPG, div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (by nlinarith [mul_pos hG0 hk])
    · rw [mul_div_assoc]
      gcongr
  · exact (hP.mono (Icc_subset_Icc (by linarith : -1 ≤ -r) le_rfl) subset_rfl).energy_le hH hu
      (by linarith) (by linarith) (by linarith) (by linarith) (ball_subset_ball hr1) he0 hY0
      (by positivity) hJY.le (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (by linarith) le_rfl) (htail' r (by linarith) hr1 _ hℓ0)) hκ ht

/-- The recursion of the iteration. -/
private theorem exists_iterEnergy_recursion (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hμ : 0 < μ) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : ℝ → E → ℝ, Measurable (Function.uncurry u) →
      MemPFDGPlus s μ H (Icc (-1) 0) (ball 0 1) u → ∀ T k : ℝ, 0 ≤ T → 0 < k → δ * T ≤ k →
      (∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 0),
        fractionalTail d s (fun x ↦ max (u t x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T) →
      (∀ j, iterEnergy u k j ≠ ⊤) → ∀ j, (iterEnergy u k (j + 1)).toReal ≤
        A * ((k ^ 2) ^ (2 * s / d))⁻¹ * (2 ^ (3 * d + 13)) ^ j *
          (iterEnergy u k j).toReal ^ (1 + 2 * s / d) := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_lintegral_lintegral_sq_le (d := d) hd hs hμ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < 2 * s / d := by positivity
  have hγ2 : 2 * s / d ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hB1 : 1 ≤ (17 * H + 1) / δ := (one_le_div hδ).2 (by linarith)
  refine ⟨C₁ * (μ⁻¹ + 1) * ((17 * H + 1) / δ) ^ (1 + 2 * s / d) * (2 : ℝ) ^ (4 * (3 * d + 13)),
    by positivity, fun u hu hP T k hT hk hTk htail hfin j ↦ ?_⟩
  obtain ⟨Z, hZ0, hZ, hE⟩ := exists_step_energy_le hs hs1 hH hδ hδ1 hu hP hT hk hTk htail j (hfin j)
    rfl
  have hJY : iterEnergy u k j = ENNReal.ofReal (iterEnergy u k j).toReal :=
    (ENNReal.ofReal_toReal (hfin j)).symm
  have hY0 : 0 ≤ (iterEnergy u k j).toReal := ENNReal.toReal_nonneg
  have hg0 := dyad_pos j
  have hg1 := dyad_le_one j
  have hG0 : 0 < dyad j / 16 := by positivity
  have hc₃ := coeff₃_le hs1.le (j + 1)
  rw [dyad_four] at hc₃
  have hX : ((k * (1 - dyad j / 2) - (k * (1 - dyad j) + 4 * k * (dyad j / 16))) ^ 2)⁻¹ ≤
      (2 ^ (j + 1 + 3)) ^ 2 / k ^ 2 := by
    rw [two_pow_eq_inv_dyad, ← div_pow, ← inv_pow, div_eq_mul_inv _ k, ← mul_inv]
    have h1 := mul_pos hG0 hk
    refine pow_le_pow_left₀ (inv_nonneg.2 (by nlinarith)) (inv_anti₀ h1 (by nlinarith)) 2
  have hreal := recursion_le hC₁.le hμ hB1 hγ0 hγ2 hk hY0 (one_le_pow₀ one_le_two) hZ0 hZ
    (by positivity) hX hc₃
  have hkey := hstep u hu 0 (T' := -(3 / 4 + dyad j / 4) + 2 * (dyad j / 16)) (b := 0)
    (ρ' := 3 / 4 + dyad j / 4 - dyad j / 16 - dyad j / 16) (ρ := 3 / 4 + dyad j / 4 - dyad j / 16)
    (m := k * (1 - dyad j) + 4 * k * (dyad j / 16)) (ℓ' := k * (1 - dyad j / 2)) (Z := Z)
    (by linarith) (by linarith) (by nlinarith) hY0 hZ0
    (fun t ht ↦ le_self_add.trans (hE _ le_rfl t ht))
    ((mul_le_mul' le_rfl (lintegral_mono fun t ↦ le_self_add)).trans
      (le_add_self.trans (hE _ (by nlinarith) 0 (right_mem_Icc.2 (by linarith))))) ?_
  · rw [sub_sub_cancel] at hkey
    have e1 : iterEnergy u k (j + 1) = ∫⁻ t in Icc (-(3 / 4 + dyad j / 4) + 2 * (dyad j / 16)) 0,
        ∫⁻ x in ball (0 : E) (3 / 4 + dyad j / 4 - dyad j / 16 - dyad j / 16),
          ENNReal.ofReal (max (u t x - k * (1 - dyad j / 2)) 0 ^ 2) := by
      rw [iterEnergy, dyad_succ,
        show -(3 / 4 + dyad j / 4) + 2 * (dyad j / 16) = -(3 / 4 + dyad j / 2 / 4) by ring,
        show 3 / 4 + dyad j / 4 - dyad j / 16 - dyad j / 16 = 3 / 4 + dyad j / 2 / 4 by ring]
    rw [← e1] at hkey
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hkey).trans (hreal.trans_eq ?_)
    rw [show ((2 : ℝ) ^ (j + 1 + 3)) ^ (3 * d + 13) = 2 ^ (4 * (3 * d + 13)) *
      (2 ^ (3 * d + 13)) ^ j by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf]
    ring
  · refine (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
      ((lintegral_mono fun t ↦ ?_).trans hJY.le)
    exact (lintegral_mono_set (ball_subset_ball (by linarith))).trans
      (setLIntegral_sq_pos_part_anti (by nlinarith) _)

/-- **Local boundedness with tail** at unit scale: for every `δ` there is a constant `C` such that
`u ≤ k` on `[−1/2, 0] × B_{1/2}` if `k ≥ δ T` and `k² ≥ C ∫_{−1}^0 ∫_{B_1} u₊²`, where `T` bounds
the tails of `u₊(t)`. -/
theorem exists_unit_localBound_of_memPFDGPlus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hμ : 0 < μ) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → E → ℝ, Measurable (Function.uncurry u) →
      MemPFDGPlus s μ H (Icc (-1) 0) (ball 0 1) u → ∀ T k : ℝ, 0 ≤ T → 0 < k → δ * T ≤ k →
      (∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 0),
        fractionalTail d s (fun x ↦ max (u t x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T) →
      ENNReal.ofReal C * (∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ x in ball (0 : E) 1,
        ENNReal.ofReal (max (u t x) 0 ^ 2)) ≤ ENNReal.ofReal (k ^ 2) →
      ∀ t ∈ Icc (-(1 / 2) : ℝ) 0, ∀ᵐ x ∂volume.restrict (ball (0 : E) (1 / 2)), u t x ≤ k := by
  obtain ⟨A, hA, hrec⟩ := exists_iterEnergy_recursion (d := d) hd hs hs1 hμ hH hδ hδ1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : (1 : ℝ) < 2 ^ (3 * d + 13) := one_lt_pow₀ one_lt_two (by omega)
  refine ⟨A ^ (1 / (2 * s / d)) * (2 ^ (3 * d + 13)) ^ (1 / (2 * s / d) ^ 2), by positivity,
    fun u hu hP T k hT hk hTk htail hI t ht ↦ ?_⟩
  set K₀ := A ^ (1 / (2 * s / d)) * (2 ^ (3 * d + 13)) ^ (1 / (2 * s / d) ^ 2)
  have hK₀ : 0 < K₀ := by positivity
  set I₀ := ∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u t x) 0 ^ 2)
  have hI₀ : I₀ ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.mul_top (by simpa using hK₀)] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hI)
  have hJI (j : ℕ) : iterEnergy u k j ≤ I₀ := by
    have hg1 := dyad_le_one j
    refine (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
      (lintegral_mono fun t ↦ (lintegral_mono_set (ball_subset_ball
        (by linarith : 3 / 4 + dyad j / 4 ≤ 1))).trans ?_)
    simpa only [sub_zero] using setLIntegral_sq_pos_part_anti (u := u t)
      (mul_nonneg hk.le (sub_nonneg.2 hg1)) (ball 0 1)
  have hne (j : ℕ) : iterEnergy u k j ≠ ⊤ := ne_top_of_le_ne_top hI₀ (hJI j)
  have hlim := tendsto_zero_of_le_mul_inv_sq_rpow hA hb (by positivity) hk
    (fun j ↦ ENNReal.toReal_nonneg) (hrec u hu hP T k hT hk hTk htail hne) (by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₀.le, ENNReal.toReal_ofReal
        (by positivity)] at h1
      exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hI₀ (hJI 0)) hK₀.le).trans h1)
  -- the limit
  have hzero : ∫⁻ t in Icc (-(3 / 4) : ℝ) 0, ∫⁻ x in ball (0 : E) (3 / 4),
      ENNReal.ofReal (max (u t x - k) 0 ^ 2) ≤ ENNReal.ofReal 0 := by
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hlim) fun j ↦ ?_
    rw [Function.comp_apply, ENNReal.ofReal_toReal (hne j)]
    have hg0 := dyad_pos j
    exact (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
      (lintegral_mono fun t ↦ (lintegral_mono_set (ball_subset_ball
        (by linarith : 3 / 4 ≤ 3 / 4 + dyad j / 4))).trans (setLIntegral_sq_pos_part_anti
        (mul_le_of_le_one_right hk.le (by linarith)) _))
  have hle (n : ℕ) :
      ∀ᵐ x ∂volume.restrict (ball (0 : E) (1 / 2)), u t x ≤ k + 1 / ((n : ℝ) + 1) := by
    have h1 := (hP.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ -(3 / 4)) le_rfl)
      subset_rfl).energy_le
      hH hu (T' := -(1 / 2)) (by norm_num) (by norm_num) (x₀ := 0) (ρ := 1 / 2) (r := 3 / 4)
      (by norm_num) (by norm_num) (ball_subset_ball (by norm_num))
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) le_rfl (by positivity : 0 ≤ 4 * T) hzero
      (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (by norm_num) le_rfl)
        (tail_trunc_le hs hs1 htail (3 / 4) (by norm_num) (by norm_num) k hk.le)) le_rfl ht
    exact ae_le_of_setLIntegral_sq_posPart_eq_zero (hu.comp measurable_prodMk_left)
      (le_antisymm (le_self_add.trans (h1.trans_eq (by simp))) zero_le)
  filter_upwards [ae_all_iff.2 hle] with x hx
  exact ge_of_tendsto' (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add k) hx

/-- **Local boundedness with tail** on the cylinders `[t₀ − r^{2s}, t₀] × B_r(x₀)`: `u ≤ k` on `[t₀
− r^{2s}/2, t₀] × B_{r/2}(x₀)` if `k ≥ δ T` and `k²` is at least `C` times the average of `u₊²`,
where `T` bounds the tails of `u₊(t)`. -/
theorem exists_localBound_of_memPFDGPlus (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hμ : 0 < μ) (hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (t₀ r : ℝ), 0 < r → ∀ u : ℝ → E → ℝ,
      Measurable (Function.uncurry u) →
      MemPFDGPlus s μ H (Icc (t₀ - r ^ (2 * s)) t₀) (ball x₀ r) u → ∀ T k : ℝ, 0 ≤ T → 0 < k →
      δ * T ≤ k →
      (∀ᵐ t ∂volume.restrict (Icc (t₀ - r ^ (2 * s)) t₀),
        fractionalTail d s (fun x ↦ max (u t x) 0) x₀ (r / 2) ≤ ENNReal.ofReal T) →
      ENNReal.ofReal C * (∫⁻ t in Icc (t₀ - r ^ (2 * s)) t₀, ∫⁻ x in ball x₀ r,
        ENNReal.ofReal (max (u t x) 0 ^ 2)) ≤ ENNReal.ofReal (r ^ (2 * s) * r ^ d * k ^ 2) →
      ∀ t ∈ Icc (t₀ - r ^ (2 * s) / 2) t₀, ∀ᵐ x ∂volume.restrict (ball x₀ (r / 2)), u t x ≤ k := by
  obtain ⟨C, hC, hunit⟩ := exists_unit_localBound_of_memPFDGPlus (d := d) hd hs hs1 hμ hH hδ hδ1
  refine ⟨C, hC, fun x₀ t₀ r hr u hu hP T k hT hk hTk htail hI t ht ↦ ?_⟩
  have hl : 0 < r ^ (2 * s) := by positivity
  have hmaps : ∀ τ ∈ Icc (-1 : ℝ) 0, t₀ + r ^ (2 * s) * τ ∈ Icc (t₀ - r ^ (2 * s)) t₀ :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  set v : ℝ → E → ℝ := fun τ y ↦ u (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) with hv
  have hvP : MemPFDGPlus s μ H (Icc (-1) 0) (ball 0 1) v :=
    hP.comp_affine hr t₀ x₀ hmaps fun y hy ↦ by
      simpa only [mul_one] using add_smul_mem_ball hr x₀ hy
  have hvt : ∀ᵐ τ ∂volume.restrict (Icc (-1 : ℝ) 0),
      fractionalTail d s (fun x ↦ max (v τ x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T := by
    filter_upwards [ae_restrict_comp_affine t₀ hl measurableSet_Icc measurableSet_Icc hmaps htail]
      with τ h
    have h1 := fractionalTail_comp_affine (s := s)
      (fun y ↦ max (u (t₀ + r ^ (2 * s) * τ) y) 0) x₀ 0 hr (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [smul_zero, add_zero, mul_one_div] at h1
    exact h1.trans_le h
  have hvI : ENNReal.ofReal C * (∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ x in ball (0 : E) 1,
      ENNReal.ofReal (max (v t x) 0 ^ 2)) ≤ ENNReal.ofReal (k ^ 2) := by
    have h := setLIntegral_Icc_eq_comp_affine (fun t ↦ ∫⁻ x in ball x₀ r,
      ENNReal.ofReal (max (u t x) 0 ^ 2)) t₀ hl (-1) 0
    have h' (t : ℝ) := setLIntegral_ball_eq_comp_affine
      (fun x ↦ ENNReal.ofReal (max (u t x) 0 ^ 2)) x₀ 0 hr 1
    simp only [smul_zero, add_zero, mul_one] at h'
    rw [mul_neg_one, ← sub_eq_add_neg, mul_zero, add_zero] at h
    simp only [h'] at h hI
    rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc (ENNReal.ofReal (r ^ (2 * s))), ← ENNReal.ofReal_mul hl.le, mul_left_comm,
      ENNReal.ofReal_mul (p := r ^ (2 * s) * r ^ d) (by positivity)] at hI
    exact (ENNReal.mul_le_mul_iff_right (by simp [hr, hl]) ENNReal.ofReal_ne_top).1 hI
  have hτ : (t - t₀) / r ^ (2 * s) ∈ Icc (-(1 / 2) : ℝ) 0 :=
    ⟨by rw [le_div_iff₀ hl]; linarith [ht.1], div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
      hl.le⟩
  have hmain := hunit v (by fun_prop) hvP T k hT hk hTk hvt hvI _ hτ
  have e2 : t₀ + r ^ (2 * s) * ((t - t₀) / r ^ (2 * s)) = t := by field_simp; ring
  simp only [hv, e2] at hmain
  rw [show r / 2 = r * (1 / 2) by ring]
  exact (ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos).mpr hmain

end EllipticRegularity

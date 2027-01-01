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
    (f := fun p : ℝ × E ↦ ENNReal.ofReal (max (u p.1 p.2 - k) 0 ^ 2))
    (((hu.sub_const k).max measurable_const).pow_const 2).ennreal_ofReal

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
  obtain ⟨a, ha, haY⟩ : ∃ a ∈ Icc T T', ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u a x - ℓ) 0 ^ 2) ≤
      ENNReal.ofReal ((T' - T)⁻¹ * y) := by
    by_contra! hcon
    have h1 : ENNReal.ofReal y < ∫⁻ t in Icc T T', ∫⁻ x in ball x₀ r,
        ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2) := by
      calc ENNReal.ofReal y = ∫⁻ _ in Icc T T', ENNReal.ofReal ((T' - T)⁻¹ * y) := by
            rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
        _ < _ := by
            refine setLIntegral_strict_mono measurableSet_Icc (by simp [hT])
              (measurable_lintegral_sq_posPart_sub hu ℓ _) ?_ (.of_forall hcon)
            rw [setLIntegral_const, Real.volume_Icc]
            finiteness
    exact absurd ((lintegral_mono_set (Icc_subset_Icc le_rfl hTb)).trans hY) (not_le.2 h1)
  have hκ' : ℓ < κ := by linarith
  have hsub : Icc a t ⊆ Icc T b := Icc_subset_Icc ha.1 ht.2
  have hmain := hP x₀ r hr ρ hρ hρr κ a t (ha.2.trans ht.1) hsub
  have hlow : ∫⁻ t in Icc a t, fdgLowerTerms s (u t) κ x₀ ρ r ≤
      ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 * y +
        (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * (e⁻¹ * y) * τ) := by
    have hpt : ∀ᵐ t ∂volume.restrict (Icc a t), fdgLowerTerms s (u t) κ x₀ ρ r ≤
        ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 +
          (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * e⁻¹ * τ) *
          ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub htail] with t ht
      have h1 : fractionalTail d s (fun x ↦ max (u t x - κ) 0) x₀ r ≤ ENNReal.ofReal τ :=
        (fractionalTail_mono (fun x ↦ by
          rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
          exact max_le_max (by linarith) le_rfl) x₀ r).trans ht
      have h2 : ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - κ) 0) ≤ ENNReal.ofReal e⁻¹ *
          ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2) :=
        (setLIntegral_pos_part_le hκ' _).trans (by gcongr; linarith)
      calc fdgLowerTerms s (u t) κ x₀ ρ r ≤ ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
              (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2)) +
            ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
              (ENNReal.ofReal e⁻¹ *
                ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u t x - ℓ) 0 ^ 2)) * ENNReal.ofReal τ :=
            add_le_add (mul_le_mul' le_rfl (setLIntegral_sq_pos_part_anti hκ'.le _))
              (mul_le_mul' (mul_le_mul' le_rfl h2) h1)
        _ = _ := by
            set c := (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))
            have hc : 0 ≤ c := by positivity
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (mul_nonneg hc (inv_pos.2 he).le), ENNReal.ofReal_mul hc]
            ring
    calc _ ≤ _ := lintegral_mono_ae hpt
      _ ≤ ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 +
          (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * e⁻¹ * τ) * ENNReal.ofReal y := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans hY)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (lintegral_mono_set
          (Icc_subset_Icc ha.2 le_rfl)))
    _ ≤ _ := hmain
    _ ≤ ENNReal.ofReal ((T' - T)⁻¹ * y) + ENNReal.ofReal H * _ :=
        add_le_add ((setLIntegral_sq_pos_part_anti hκ'.le _).trans haY) (mul_le_mul' le_rfl hlow)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_add (by positivity) (by positivity)]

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
  obtain ⟨C, hC, hFK⟩ := exists_faberKrahn hd hs
  refine ⟨C, hC, fun u hu x₀ T' b ρ' ρ m ℓ' y Z hρ' hρ hm hy hZ h1 h2 h3 ↦ ?_⟩
  have hγ : 0 ≤ 2 * s / d := by positivity
  have hut (t : ℝ) : Measurable (u t) := hu.comp measurable_prodMk_left
  have hpt : ∀ t ∈ Icc T' b, ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (max (u t x - ℓ') 0 ^ 2) ≤
      ENNReal.ofReal (C * (((ℓ' - m) ^ 2)⁻¹ * Z) ^ (2 * s / d)) *
        (gagliardoBall s (fun x ↦ max (u t x - ℓ') 0) x₀ ρ + ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s)))
        *
          ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u t x - ℓ') 0 ^ 2)) := fun t ht ↦ by
    set A := {x | ℓ' < u t x} ∩ ball x₀ ρ
    have hvol : volume A ≤ ENNReal.ofReal (((ℓ' - m) ^ 2)⁻¹ * Z) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact (volume_lt_inter_le (hut t) hm measurableSet_ball).trans
        (mul_le_mul' le_rfl (h1 t ht))
    refine (hFK x₀ hρ' hρ (fun x ↦ max (u t x - ℓ') 0) A
      ((measurableSet_lt measurable_const (hut t)).inter measurableSet_ball) inter_subset_right
      fun x hx hxA ↦ max_eq_right ?_).trans ?_
    · by_contra! h
      exact hxA ⟨sub_pos.1 h, hx⟩
    · rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ]
      gcongr
      exact le_rfl
  have hE : ∫⁻ t in Icc T' b, gagliardoBall s (fun x ↦ max (u t x - ℓ') 0) x₀ ρ ≤
      ENNReal.ofReal (μ⁻¹ * Z) := by
    rw [ENNReal.ofReal_mul (inv_pos.2 hμ).le]
    calc _ = ENNReal.ofReal μ⁻¹ * (ENNReal.ofReal μ *
          ∫⁻ t in Icc T' b, gagliardoBall s (fun x ↦ max (u t x - ℓ') 0) x₀ ρ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hμ).le, inv_mul_cancel₀ hμ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h2
  refine (setLIntegral_mono' measurableSet_Icc hpt).trans ?_
  have hρ0 : 0 < ρ - ρ' := sub_pos.2 hρ
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
    ((measurable_lintegral_sq_posPart_sub hu ℓ' _).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (p := C * (((ℓ' - m) ^ 2)⁻¹ * Z) ^ (2 * s / d)) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := (ρ - ρ') ^ (-(2 * s))) (by positivity)]
  gcongr

/-- The bound of the energies in the `j`-th step, with `P = 2^{j+4}`. -/
private theorem energy_bound_le {δ k y τ c₀ c₁ c₂ q P : ℝ} {n : ℕ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 0 < k) (hy : 0 ≤ y) (hP : 1 ≤ P) (hc₀ : c₀ ≤ P) (hc₁ : c₁ ≤ P ^ 2)
    (hc₂ : c₂ ≤ 4 * P ^ (n + 2)) (hq : q ≤ P / k) (hq0 : 0 ≤ q) (hτ : τ ≤ 4 * k / δ)
    (hτ0 : 0 ≤ τ) :
    c₀ * y + H * (c₁ * y + c₂ * (q * y) * τ) ≤ (17 * H + 1) / δ * P ^ (n + 3) * y := by
  have hP0 : 0 < P := by linarith
  have hδ' : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have e1 : c₂ * (q * y) * τ ≤ 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) := by gcongr
  have e2 : 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) = 16 * (δ⁻¹ * P ^ (n + 3) * y) := by
    field_simp
    ring
  have hpow : ∀ i, i ≤ n + 3 → P ^ i * y ≤ δ⁻¹ * P ^ (n + 3) * y := fun i hi ↦ by
    have : P ^ i ≤ δ⁻¹ * P ^ (n + 3) := by
      calc P ^ i ≤ 1 * P ^ (n + 3) := by rw [one_mul]; exact pow_le_pow_right₀ hP hi
        _ ≤ _ := by gcongr
    gcongr
  have e3 := hpow 1 (by omega)
  have e4 := hpow 2 (by omega)
  rw [pow_one] at e3
  have e5 : c₀ * y ≤ P * y := by gcongr
  have e6 : c₁ * y ≤ P ^ 2 * y := by gcongr
  calc _ ≤ δ⁻¹ * P ^ (n + 3) * y + H * (17 * (δ⁻¹ * P ^ (n + 3) * y)) :=
        add_le_add (e5.trans e3) (mul_le_mul_of_nonneg_left (by linarith) hH)
    _ = _ := by ring

/-- The recursion of the `j`-th step, with `P = 2^{j+4}`. -/
private theorem recursion_le {C B γ k y Z X c₃ P : ℝ} {n : ℕ} (hC : 0 ≤ C) (hμ : 0 < μ) (hB : 1 ≤ B)
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) (hk : 0 < k) (hy : 0 ≤ y) (hP : 1 ≤ P) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ B * P ^ (n + 3) * y) (hX0 : 0 ≤ X) (hX : X ≤ P ^ 2 / k ^ 2) (hc₃ : c₃ ≤ P ^ 2) :
    C * (X * Z) ^ γ * (μ⁻¹ * Z + c₃ * y) ≤
      C * (μ⁻¹ + 1) * B ^ (1 + γ) * ((k ^ 2) ^ γ)⁻¹ * P ^ (3 * n + 13) * y ^ (1 + γ) := by
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith
  have h1 : (X * Z) ^ γ ≤ P ^ (2 * (n + 5)) * B ^ γ * y ^ γ * ((k ^ 2) ^ γ)⁻¹ := by
    calc (X * Z) ^ γ ≤ (P ^ 2 / k ^ 2 * (B * P ^ (n + 3) * y)) ^ γ := by gcongr
      _ = (P ^ (n + 5) * (B * (y * (k ^ 2)⁻¹))) ^ γ := by
          congr 1
          rw [show n + 5 = 2 + (n + 3) by ring, pow_add]
          ring
      _ = (P ^ (n + 5)) ^ γ * (B ^ γ * (y ^ γ * ((k ^ 2) ^ γ)⁻¹)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB0.le (by positivity),
            Real.mul_rpow hy (by positivity), Real.inv_rpow (by positivity)]
      _ ≤ (P ^ (n + 5)) ^ (2 : ℝ) * (B ^ γ * (y ^ γ * ((k ^ 2) ^ γ)⁻¹)) := by
          gcongr
          exact one_le_pow₀ hP
      _ = _ := by
          rw [Real.rpow_two, ← pow_mul]
          ring
  have h2 : μ⁻¹ * Z + c₃ * y ≤ (μ⁻¹ + 1) * B * P ^ (n + 3) * y := by
    have h3 : P ^ 2 ≤ B * P ^ (n + 3) := by
      calc P ^ 2 ≤ 1 * P ^ (n + 3) := by rw [one_mul]; exact pow_le_pow_right₀ hP (by omega)
        _ ≤ _ := by gcongr
    calc μ⁻¹ * Z + c₃ * y ≤ μ⁻¹ * (B * P ^ (n + 3) * y) + B * P ^ (n + 3) * y := by
          gcongr
          exact hc₃.trans h3
      _ = _ := by ring
  calc C * (X * Z) ^ γ * (μ⁻¹ * Z + c₃ * y)
      ≤ C * (X * Z) ^ γ * ((μ⁻¹ + 1) * B * P ^ (n + 3) * y) := by gcongr
    _ ≤ C * (P ^ (2 * (n + 5)) * B ^ γ * y ^ γ * ((k ^ 2) ^ γ)⁻¹) *
          ((μ⁻¹ + 1) * B * P ^ (n + 3) * y) := by gcongr
    _ = _ := by
        rw [Real.rpow_one_add' hy (by linarith), Real.rpow_one_add' hB0.le (by linarith),
          show 3 * n + 13 = 2 * (n + 5) + (n + 3) by ring, pow_add]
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
  calc _ ≤ fractionalTail d s (fun y ↦ max (u t y) 0) 0 ρ := fractionalTail_mono (fun y ↦ by
          rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
          exact max_le_max (by linarith) le_rfl) 0 _
    _ ≤ ENNReal.ofReal ((ρ / (1 / 2)) ^ (2 * s)) * _ :=
        fractionalTail_le_of_le _ 0 (by norm_num) h1
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal T := by
        gcongr
        calc (ρ / (1 / 2)) ^ (2 * s) ≤ 2 ^ (2 * s) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
    _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm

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
  have hPG : P * G = 1 := by
    have := two_pow_mul_half_pow (j + 1)
    rwa [dyad_four, ← hG] at this
  have hPG' : P = G⁻¹ := eq_inv_of_mul_eq_one_left hPG
  have hr1 : r ≤ 1 := by linarith
  have hr2 : 3 / 4 ≤ r := by linarith
  have hGr : 2 * G ≤ r := by linarith
  have he0 : 0 < 4 * k * G := by positivity
  have hc₁ := coeff₁_le (s := s) hs1.le (by linarith : 0 ≤ r) hr1 (j + 1)
  have hc₂ := coeff₂_le (d := d) hs.le hs1.le (by linarith : 1 / 2 ≤ r) hr1 (j + 1)
  rw [dyad_four, ← hG] at hc₁ hc₂
  refine ⟨(-r + 2 * G - -r)⁻¹ * Y + H * (r ^ (2 * (1 - s)) / (r - (r - G)) ^ 2 * Y +
    (r / (r - (r - G))) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * ((4 * k * G)⁻¹ * Y) * (4 * T)),
    ?_, ?_, fun κ hκ t ht ↦ ?_⟩
  · rw [show r - (r - G) = G by ring, show -r + 2 * G - -r = 2 * G by ring]
    positivity
  · rw [show r - (r - G) = G by ring, show -r + 2 * G - -r = 2 * G by ring]
    refine energy_bound_le hH hδ hδ1 hk hY0 hP1 ?_ hc₁ hc₂ ?_ (by positivity) ?_ (by positivity)
    · rw [hPG']
      exact inv_anti₀ hG0 (by linarith)
    · rw [hPG', div_eq_mul_inv, ← mul_inv]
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
  have hP1 : (1 : ℝ) ≤ 2 ^ (j + 1 + 3) := one_le_pow₀ one_le_two
  have hPG : (2 : ℝ) ^ (j + 1 + 3) = (dyad j / 16)⁻¹ := by
    have := two_pow_mul_half_pow (j + 1)
    rw [dyad_four] at this
    exact eq_inv_of_mul_eq_one_left this
  have hc₃ := coeff₃_le hs1.le (j + 1)
  rw [dyad_four] at hc₃
  have hX : ((k * (1 - dyad j / 2) - (k * (1 - dyad j) + 4 * k * (dyad j / 16))) ^ 2)⁻¹ ≤
      (2 ^ (j + 1 + 3)) ^ 2 / k ^ 2 := by
    rw [hPG, ← div_pow, ← inv_pow, div_eq_mul_inv _ k, ← mul_inv]
    have h1 := mul_pos hG0 hk
    refine pow_le_pow_left₀ (inv_nonneg.2 (by nlinarith)) (inv_anti₀ h1 (by nlinarith)) 2
  have hreal := recursion_le hC₁.le hμ hB1 hγ0 hγ2 hk hY0 hP1 hZ0 hZ (by positivity) hX hc₃
  have hp : ((2 : ℝ) ^ (j + 1 + 3)) ^ (3 * d + 13) =
      2 ^ (4 * (3 * d + 13)) * (2 ^ (3 * d + 13)) ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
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
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hkey).trans (hreal.trans (le_of_eq ?_))
    rw [hp]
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
  set γ := 2 * s / d with hγ_def
  have hγ0 : 0 < γ := by positivity
  set b : ℝ := 2 ^ (3 * d + 13) with hbdef
  have hb : 1 < b := one_lt_pow₀ one_lt_two (by omega)
  set K₀ := A ^ (1 / γ) * b ^ (1 / γ ^ 2) with hK₀def
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨K₀, hK₀, fun u hu hP T k hT hk hTk htail hI t ht ↦ ?_⟩
  set I₀ := ∫⁻ t in Icc (-1 : ℝ) 0, ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u t x) 0 ^ 2)
    with hI₀def
  have hI₀ : I₀ ≠ ⊤ := fun h ↦ by
    rw [h, ENNReal.mul_top (by simpa using hK₀)] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hI)
  have hJI : ∀ j, iterEnergy u k j ≤ I₀ := fun j ↦ by
    have hg1 := dyad_le_one j
    refine (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
      (lintegral_mono fun t ↦ (lintegral_mono_set (ball_subset_ball
        (by linarith : 3 / 4 + dyad j / 4 ≤ 1))).trans ?_)
    simpa only [sub_zero] using setLIntegral_sq_pos_part_anti (u := u t)
      (mul_nonneg hk.le (sub_nonneg.2 hg1)) (ball 0 1)
  have hne : ∀ j, iterEnergy u k j ≠ ⊤ := fun j ↦ ((hJI j).trans_lt hI₀.lt_top).ne
  have hrec' := hrec u hu hP T k hT hk hTk htail hne
  have htail' := tail_trunc_le hs hs1 htail
  set Y : ℕ → ℝ := fun j ↦ (iterEnergy u k j).toReal with hY
  have hJY : ∀ j, iterEnergy u k j = ENNReal.ofReal (Y j) := fun j ↦
    (ENNReal.ofReal_toReal (hne j)).symm
  have hY0 : ∀ j, 0 ≤ Y j := fun j ↦ ENNReal.toReal_nonneg
  set C₀ := A * ((k ^ 2) ^ γ)⁻¹ with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  have hinit : Y 0 ≤ C₀ ^ (-1 / γ) * b ^ (-1 / γ ^ 2) := by
    have e1 : C₀ ^ (-1 / γ) = k ^ 2 * (A ^ (1 / γ))⁻¹ := by
      rw [Real.mul_rpow hA.le (by positivity), Real.inv_rpow (by positivity), neg_div,
        Real.rpow_neg hA.le, Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hγ0.ne', Real.rpow_one]
      ring
    have e2 : b ^ (-1 / γ ^ 2) = (b ^ (1 / γ ^ 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity)]
    have h1 : K₀ * I₀.toReal ≤ k ^ 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₀.le, ENNReal.toReal_ofReal
        (by positivity)] at this
    have h2 : Y 0 ≤ I₀.toReal := ENNReal.toReal_mono hI₀ (hJI 0)
    rw [e1, e2, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hK₀]
    nlinarith
  have hlim := (DeGiorgi.tendsto_zero_of_le_mul_rpow hC₀ hb hγ0 hY0 hrec' hinit).2
  -- the limit
  have hzero : ∫⁻ t in Icc (-(3 / 4) : ℝ) 0, ∫⁻ x in ball (0 : E) (3 / 4),
      ENNReal.ofReal (max (u t x - k) 0 ^ 2) ≤ ENNReal.ofReal 0 := by
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hlim) fun j ↦ ?_
    rw [Function.comp_apply, ← hJY]
    have hg0 := dyad_pos j
    exact (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)).trans
      (lintegral_mono fun t ↦ (lintegral_mono_set (ball_subset_ball
        (by linarith : 3 / 4 ≤ 3 / 4 + dyad j / 4))).trans (setLIntegral_sq_pos_part_anti (by
        nlinarith) _))
  have hle : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (ball (0 : E) (1 / 2)), u t x ≤ k + 1 / ((n : ℝ) + 1) :=
      fun n ↦ by
    have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 := (hP.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ -(3 / 4)) le_rfl)
      subset_rfl).energy_le
      hH hu (T' := -(1 / 2)) (by norm_num) (by norm_num) (x₀ := 0) (ρ := 1 / 2) (r := 3 / 4)
      (by norm_num) (by norm_num) (ball_subset_ball (by norm_num)) he le_rfl
      (by positivity : 0 ≤ 4 * T) hzero (ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc (by norm_num) le_rfl) (htail' (3 / 4) (by norm_num) (by norm_num) k hk.le))
      le_rfl ht
    have h2 : ∫⁻ x in ball (0 : E) (1 / 2),
        ENNReal.ofReal (max (u t x - (k + 1 / ((n : ℝ) + 1))) 0 ^ 2) = 0 := by
      refine le_antisymm (le_self_add.trans (h1.trans (le_of_eq ?_))) zero_le
      simp
    have hut : Measurable (u t) := hu.comp measurable_prodMk_left
    filter_upwards [(lintegral_eq_zero_iff
      (((hut.sub_const _).max measurable_const).pow_const 2).ennreal_ofReal).1 h2] with x hx
    have h3 : max (u t x - (k + 1 / ((n : ℝ) + 1))) 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
    have h4 : max (u t x - (k + 1 / ((n : ℝ) + 1))) 0 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith [le_max_left (u t x - (k + 1 / ((n : ℝ) + 1))) 0]
  filter_upwards [ae_all_iff.2 hle] with x hx
  have hl : Tendsto (fun n : ℕ ↦ k + 1 / ((n : ℝ) + 1)) atTop (𝓝 (k + 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_add k
  rw [add_zero] at hl
  exact ge_of_tendsto' hl hx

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
  have e0 : t₀ + r ^ (2 * s) * (-1) = t₀ - r ^ (2 * s) := by ring
  have e1 : t₀ + r ^ (2 * s) * 0 = t₀ := by ring
  set v : ℝ → E → ℝ := fun τ y ↦ u (t₀ + r ^ (2 * s) * τ) (x₀ + r • y) with hv
  have hvm : Measurable (Function.uncurry v) := by
    refine hu.comp (f := fun p : ℝ × E ↦ (t₀ + r ^ (2 * s) * p.1, x₀ + r • p.2)) ?_
    fun_prop
  have hvP : MemPFDGPlus s μ H (Icc (-1) 0) (ball 0 1) v := by
    refine hP.comp_affine hr t₀ x₀ (fun τ hτ ↦ ⟨?_, ?_⟩) fun y hy ↦ ?_
    · nlinarith [hτ.1]
    · nlinarith [hτ.2]
    · rw [mem_ball_zero_iff] at hy
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  have hvt : ∀ᵐ τ ∂volume.restrict (Icc (-1 : ℝ) 0),
      fractionalTail d s (fun x ↦ max (v τ x) 0) 0 (1 / 2) ≤ ENNReal.ofReal T := by
    rw [← e0] at htail
    nth_rw 2 [← e1] at htail
    filter_upwards [ae_restrict_Icc_comp_affine t₀ hl htail] with τ h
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
    rw [e0, e1] at h
    simp only [h'] at h hI
    rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc (ENNReal.ofReal (r ^ (2 *
      s))),
      ← ENNReal.ofReal_mul hl.le, mul_left_comm, ENNReal.ofReal_mul (p := r ^ (2 * s) * r ^ d)
        (by positivity)] at hI
    exact (ENNReal.mul_le_mul_iff_right (by simp [hr, hl]) ENNReal.ofReal_ne_top).1 hI
  have hτ : (t - t₀) / r ^ (2 * s) ∈ Icc (-(1 / 2) : ℝ) 0 :=
    ⟨by rw [le_div_iff₀ hl]; linarith [ht.1], div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
      hl.le⟩
  have hmain := hunit v hvm hvP T k hT hk hTk hvt hvI _ hτ
  have e2 : t₀ + r ^ (2 * s) * ((t - t₀) / r ^ (2 * s)) = t := by field_simp; ring
  simp only [hv, e2] at hmain
  rw [show r / 2 = r * (1 / 2) by ring]
  exact (ae_restrict_cyl_iff (G := euclidean d) hr one_half_pos).mpr hmain

end EllipticRegularity

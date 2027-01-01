import PDEResLib.EllipticRegularity.Nonlocal.Energy.Iteration

/-!
# Local boundedness with tail at unit scale

For `u` measurable on `E = EuclideanSpace ℝ (Fin d)` satisfying the fractional Caccioppoli
inequalities with tail on the concentric balls `B_ρ ⊂ B_r ⊆ B_1` at all levels `k ≥ 0`
(`ConcentricCacc`), and `0 < δ ≤ 1` (Di Castro–Kuusi–Palatucci 2016, Thm 1.1, `p = 2`):

  `u ≤ δ Tail(u₊; 0, 1/2) + C δ^{−β} (∫_{B_1} u₊²)^{1/2}` a.e. in `B_{1/2}`, `β = d/(4s)`

(`exists_unit_localBound`). Proof: De Giorgi iteration with radii `ρ_j = 1/2 + 2^{−(j+1)}`, levels
`k_j = k(1 − 2^{−j})` and `Y_j = ∫_{B_{ρ_j}} (u − k_j)₊²`. One step
(`exists_lintegral_max_sub_sq_le_of_fractionalTail_le`)
with `Tail((u − k_{j+1})₊; 0, ρ_j) ≤ 4 Tail(u₊; 0, 1/2) ≤ 4k/δ` gives
`Y_{j+1} ≤ A δ⁻¹ k^{−2γ} bʲ Y_j^{1+γ}` (`γ = 2s/d`), and De Giorgi's lemma
(`DeGiorgi.tendsto_zero_of_le_mul_rpow`) gives `Y_j → 0` once `k² ≳ δ^{−1/γ} Y_0`.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016), Theorem 1.1.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The fractional Caccioppoli inequalities with tail for `(u − k)₊`, `k ≥ 0`, on all concentric
balls `B_ρ(0) ⊂ B_r(0) ⊆ B_1(0)`. -/
def ConcentricCacc (s H : ℝ) (u : E → ℝ) : Prop :=
  ∀ ρ r k : ℝ, 0 < ρ → ρ < r → r ≤ 1 → 0 ≤ k →
    (∫⁻ x in ball (0 : E) ρ, ∫⁻ x' in ball (0 : E) ρ, ENNReal.ofReal
        ((max (u x - k) 0 - max (u x' - k) 0) ^ 2 * ‖x - x'‖ ^ (-((d : ℝ) + 2 * s)))) ≤
      ENNReal.ofReal H *
        (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
            (∫⁻ x in ball (0 : E) r, ENNReal.ofReal (max (u x - k) 0 ^ 2)) +
          ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
            (∫⁻ x in ball (0 : E) r, ENNReal.ofReal (max (u x - k) 0)) *
              fractionalTail d s (fun x ↦ max (u x - k) 0) 0 r)

/-! ### The coefficients of the `j`-th step -/

/-- `2^{j+3} · 2^{−(j+3)} = 1`. -/
theorem two_pow_mul_half_pow (j : ℕ) : (2 : ℝ) ^ (j + 3) * (1 / 2) ^ (j + 3) = 1 := by
  rw [← mul_pow]; norm_num

/-- `r^{2(1−s)} / (2^{−(j+3)})² ≤ (2^{j+3})²` for `0 ≤ r ≤ 1`, `s ≤ 1`. -/
theorem coeff₁_le {s r : ℝ} (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    r ^ (2 * (1 - s)) / ((1 / 2 : ℝ) ^ (j + 3)) ^ 2 ≤ ((2 : ℝ) ^ (j + 3)) ^ 2 := by
  rw [div_le_iff₀ (by positivity), ← mul_pow, two_pow_mul_half_pow, one_pow]
  exact Real.rpow_le_one hr0 hr1 (by linarith)

/-- `(r / 2^{−(j+3)})^{d+2s} r^{−2s} ≤ 4 (2^{j+3})^{d+2}` for `1/2 ≤ r ≤ 1`, `0 ≤ s ≤ 1`. -/
theorem coeff₂_le {s r : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    (r / (1 / 2 : ℝ) ^ (j + 3)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) ≤
      4 * ((2 : ℝ) ^ (j + 3)) ^ (d + 2) := by
  set P : ℝ := 2 ^ (j + 3)
  have hP : 1 ≤ P := one_le_pow₀ one_le_two
  have hrP : r / (1 / 2 : ℝ) ^ (j + 3) = r * P := by
    rw [div_eq_iff (by positivity), mul_assoc, two_pow_mul_half_pow, mul_one]
  have h1 : (r * P) ^ ((d : ℝ) + 2 * s) ≤ P ^ (d + 2) := by
    calc (r * P) ^ ((d : ℝ) + 2 * s) ≤ P ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ ≤ P ^ (((d + 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
      _ = P ^ (d + 2) := Real.rpow_natCast _ _
  have h2 : r ^ (-(2 * s)) ≤ 4 := by
    calc r ^ (-(2 * s)) ≤ (1 / 2 : ℝ) ^ (-(2 * s)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hr0 (by linarith)
      _ = 2 ^ (2 * s) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 4 := by norm_num
  rw [hrP, mul_comm 4]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- `(2^{−(j+3)})^{−2s} ≤ (2^{j+3})²` for `s ≤ 1`. -/
theorem coeff₃_le {s : ℝ} (hs1 : s ≤ 1) (j : ℕ) :
    ((1 / 2 : ℝ) ^ (j + 3)) ^ (-(2 * s)) ≤ ((2 : ℝ) ^ (j + 3)) ^ 2 := by
  have hP : (1 : ℝ) ≤ 2 ^ (j + 3) := one_le_pow₀ one_le_two
  rw [one_div_pow, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
    ← Real.rpow_natCast _ 2]
  exact Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)

/-- `((k 2^{−(j+1)})^{−2} y)^γ ≤ (2^{j+3})⁴ (k²)^{−γ} y^γ` for `γ ≤ 2`. -/
theorem level_rpow_le {k y γ : ℝ} (hk : 0 < k) (hy : 0 ≤ y) (hγ2 : γ ≤ 2)
    (j : ℕ) :
    (((k * (1 / 2) ^ (j + 1)) ^ 2)⁻¹ * y) ^ γ ≤
      ((2 : ℝ) ^ (j + 3)) ^ 4 * ((k ^ 2) ^ γ)⁻¹ * y ^ γ := by
  have he : ((k * (1 / 2) ^ (j + 1)) ^ 2)⁻¹ = ((2 : ℝ) ^ (j + 1)) ^ 2 * (k ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv, mul_comm]
    congr 1
    simp only [one_div, inv_pow, inv_inv]
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  rw [he, Real.mul_rpow (by positivity) hy, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity)]
  gcongr
  calc (((2 : ℝ) ^ (j + 1)) ^ 2) ^ γ ≤ (((2 : ℝ) ^ (j + 1)) ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hγ2
    _ = ((2 : ℝ) ^ (j + 1)) ^ 4 := by rw [Real.rpow_two, ← pow_mul]
    _ ≤ ((2 : ℝ) ^ (j + 3)) ^ 4 := by gcongr <;> norm_num

/-- **The real recursion of one step**: the output of
`exists_lintegral_max_sub_sq_le_of_fractionalTail_le`, with the
coefficient bounds of the `j`-th step (`P = 2^{j+3}`), is at most
`C (17H + 1) δ⁻¹ (k²)^{−γ} P^{d+7} y^{1+γ}`. -/
theorem step_real_le {C H γ δ k y t c₁ c₂ c₃ q X P : ℝ} {n : ℕ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hy : 0 ≤ y) (hP : 1 ≤ P)
    (hX0 : 0 ≤ X) (hX : (X * y) ^ γ ≤ P ^ 4 * ((k ^ 2) ^ γ)⁻¹ * y ^ γ) (hc₁ : c₁ ≤ P ^ 2)
    (hc₂ : c₂ ≤ 4 * P ^ (n + 2)) (hq : q ≤ P / k) (hc₃ : c₃ ≤ P ^ 2) (ht : t ≤ 4 * k / δ)
    (hq0 : 0 ≤ q) (ht0 : 0 ≤ t) :
    C * (X * y) ^ γ * (H * (c₁ * y + c₂ * (q * y) * t) + c₃ * y) ≤
      C * (17 * H + 1) * δ⁻¹ * ((k ^ 2) ^ γ)⁻¹ * P ^ (n + 7) * y ^ (1 + γ) := by
  have hP0 : 0 ≤ P := by linarith
  have hδ' : 1 ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ1
  have hP2 : P ^ 2 ≤ P ^ (n + 3) := pow_le_pow_right₀ hP (by omega)
  have hin : H * (c₁ * y + c₂ * (q * y) * t) + c₃ * y ≤ (17 * H + 1) * δ⁻¹ * P ^ (n + 3) * y := by
    have e1 : c₂ * (q * y) * t ≤ 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) := by gcongr
    have e2 : 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) = 16 * δ⁻¹ * P ^ (n + 3) * y := by
      field_simp; ring
    have e3 : c₁ * y ≤ δ⁻¹ * P ^ (n + 3) * y := by
      have := mul_le_mul hP2 hδ' zero_le_one (by positivity)
      calc c₁ * y ≤ P ^ 2 * y := by gcongr
        _ ≤ _ := by gcongr; linarith
    have e4 : c₃ * y ≤ δ⁻¹ * P ^ (n + 3) * y := by
      have := mul_le_mul hP2 hδ' zero_le_one (by positivity)
      calc c₃ * y ≤ P ^ 2 * y := by gcongr
        _ ≤ _ := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hH, mul_le_mul_of_nonneg_left e1 hH]
  have hin0 : 0 ≤ (17 * H + 1) * δ⁻¹ * P ^ (n + 3) * y := by positivity
  calc C * (X * y) ^ γ * (H * (c₁ * y + c₂ * (q * y) * t) + c₃ * y)
      ≤ C * (P ^ 4 * ((k ^ 2) ^ γ)⁻¹ * y ^ γ) * ((17 * H + 1) * δ⁻¹ * P ^ (n + 3) * y) := by
        rcases le_or_gt 0 (H * (c₁ * y + c₂ * (q * y) * t) + c₃ * y) with h | h
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hX hC) hin h (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC (Real.rpow_nonneg
            (mul_nonneg hX0 hy) _)) h.le).trans (mul_nonneg (mul_nonneg hC (by positivity)) hin0)
    _ = _ := by
        rw [Real.rpow_one_add' hy (by linarith), show n + 7 = 4 + (n + 3) by ring, pow_add]
        ring

/-! ### The iteration -/

/-- **Local boundedness with tail** at unit scale. -/
theorem exists_unit_localBound (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ u : E → ℝ, Measurable u →
      (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)) ≠ ⊤ → ConcentricCacc s H u →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        ENNReal.ofReal (u y) ≤
          ENNReal.ofReal δ * fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2) +
            ENNReal.ofReal (C * δ ^ (-β)) *
              (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_lintegral_max_sub_sq_le_of_fractionalTail_le hd hs hH
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set γ := 2 * s / d with hγ_def
  have hγ0 : 0 < γ := by positivity
  have hγ2 : γ ≤ 2 := by
    rw [hγ_def, div_le_iff₀ (by positivity)]; nlinarith
  set A := C₁ * (17 * H + 1) * (2 : ℝ) ^ (3 * (d + 7))
  set b : ℝ := 2 ^ (d + 7)
  have hA : 0 < A := by positivity
  have hb : 1 < b := one_lt_pow₀ one_lt_two (by omega)
  set K₀ := A ^ (1 / γ) * b ^ (1 / γ ^ 2)
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨Real.sqrt K₀, 1 / (2 * γ), Real.sqrt_pos.mpr hK₀, by positivity, ?_⟩
  intro u hu hu2 hcacc δ hδ hδ1
  set Tl := fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2)
  set I₀ := ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)
  have hmeas : ∀ c : ℝ, Measurable fun x ↦ ENNReal.ofReal (max (u x - c) 0 ^ 2) := fun c ↦
    (((hu.sub measurable_const).max measurable_const).pow_const 2).ennreal_ofReal
  -- trivial cases
  by_cases hT : Tl = ⊤
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [hT, ENNReal.mul_top (by simpa using hδ), top_add]
    exact le_top
  set y₀ := I₀.toReal
  have hI₀ : I₀ = ENNReal.ofReal y₀ := (ENNReal.ofReal_toReal hu2).symm
  rcases (ENNReal.toReal_nonneg (a := I₀)).eq_or_lt with h0 | hy₀
  · have hz : I₀ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right hu2
    have hm0 : Measurable fun x ↦ ENNReal.ofReal (max (u x) 0 ^ 2) := by
      simpa using hmeas 0
    have hae := (lintegral_eq_zero_iff hm0).mp hz
    refine ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) ?_
    filter_upwards [hae] with y hy
    have : max (u y) 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    rw [ENNReal.ofReal_eq_zero.mpr (by nlinarith [le_max_left (u y) 0, le_max_right (u y) 0])]
    exact bot_le
  set t₀ := Tl.toReal
  have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  set β := 1 / (2 * γ)
  set k := δ * t₀ + Real.sqrt K₀ * δ ^ (-β) * Real.sqrt y₀ with hk_def
  have hk : 0 < k := by
    have : 0 < Real.sqrt K₀ * δ ^ (-β) * Real.sqrt y₀ := by
      have := Real.sqrt_pos.mpr hy₀; have := Real.sqrt_pos.mpr hK₀; positivity
    positivity
  have hδt : δ * t₀ ≤ k := le_add_of_nonneg_right (by positivity)
  -- radii, levels and energies
  set ρ : ℕ → ℝ := fun j ↦ 1 / 2 + (1 / 2) ^ (j + 1)
  set kl : ℕ → ℝ := fun j ↦ k * (1 - (1 / 2) ^ j)
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j ↦ by
    have : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num)
        (by norm_num))
    simp only [ρ]; linarith
  have hρ2 : ∀ j, 1 / 2 ≤ ρ j := fun j ↦ by
    simp only [ρ]
    have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)
    linarith
  have hkl0 : ∀ j, 0 ≤ kl j := fun j ↦
    mul_nonneg hk.le
      (by linarith [pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)])
  have hklk : ∀ j, kl j ≤ k := fun j ↦ by
    simp only [kl]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]
  set J : ℕ → ENNReal := fun j ↦
    ∫⁻ x in ball (0 : E) (ρ j), ENNReal.ofReal (max (u x - kl j) 0 ^ 2)
  have hJI : ∀ j, J j ≤ I₀ := fun j ↦
    (lintegral_mono_set (ball_subset_ball (hρ1 j))).trans (lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by linarith [hkl0 j]) le_rfl) 2))
  set Y : ℕ → ℝ := fun j ↦ (J j).toReal
  have hJY : ∀ j, J j = ENNReal.ofReal (Y j) := fun j ↦
    (ENNReal.ofReal_toReal ((hJI j).trans_lt hu2.lt_top).ne).symm
  have hY0 : ∀ j, 0 ≤ Y j := fun j ↦ ENNReal.toReal_nonneg
  -- the tail of the truncations
  have htail : ∀ j c, 0 ≤ c → fractionalTail d s (fun x ↦ max (u x - c) 0) 0 (ρ j) ≤
      ENNReal.ofReal (4 * t₀) := fun j c hc ↦ by
    calc _ ≤ fractionalTail d s (fun y ↦ max (u y) 0) 0 (ρ j) :=
          fractionalTail_mono (fun y ↦ by
            rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
            exact max_le_max (by linarith) le_rfl) 0 _
      _ ≤ ENNReal.ofReal ((ρ j / (1 / 2)) ^ (2 * s)) * Tl :=
          fractionalTail_le_of_le _ 0 (by norm_num) (hρ2 j)
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal t₀ := by
          rw [ENNReal.ofReal_toReal hT]
          gcongr
          calc (ρ j / (1 / 2)) ^ (2 * s) ≤ 2 ^ (2 * s) :=
                Real.rpow_le_rpow (by linarith [hρ2 j]) (by linarith [hρ1 j]) (by positivity)
            _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 4 := by norm_num
      _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
  -- the recursion
  set C₀ := A * δ⁻¹ * ((k ^ 2) ^ γ)⁻¹
  have hC₀ : 0 < C₀ := by positivity
  have hrec : ∀ j, Y (j + 1) ≤ C₀ * b ^ j * Y j ^ (1 + γ) := fun j ↦ by
    set g : ℝ := (1 / 2) ^ (j + 3)
    have hg : 0 < g := by positivity
    have hgρ : g < ρ j - ρ (j + 1) := by
      simp only [ρ, g]; rw [pow_succ _ (j + 1), pow_succ, pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)]
    have hgap₁ : ρ j - (ρ j - g) = g := by ring
    have hgap₂ : ρ j - g - ρ (j + 1) = g := by
      simp only [ρ, g]; rw [pow_succ _ (j + 1), pow_succ _ (j + 2), pow_succ _ (j + 1)]; ring
    have hlev : kl (j + 1) - kl j = k * (1 / 2) ^ (j + 1) := by
      simp only [kl]; rw [pow_succ]; ring
    have hstep' := hstep u hu 0 (ρ' := ρ (j + 1)) (ρ := ρ j - g) (r := ρ j) (ℓ := kl j)
      (ℓ' := kl (j + 1)) (y := Y j) (t := 4 * t₀) (by linarith [hρ2 (j + 1)]) (by linarith)
      (by linarith) (by rw [← sub_pos, hlev]; positivity) (hY0 j) (by positivity)
      (hcacc _ _ _ (by linarith [hρ2 (j + 1)]) (by linarith) (hρ1 j) (hkl0 _))
      (hJY j).le (htail j _ (hkl0 _))
    rw [hgap₁, hgap₂, hlev] at hstep'
    have hY1 : Y (j + 1) ≤ _ := ENNReal.toReal_le_of_le_ofReal (by
      have := coeff₂_le (d := d) hs.le hs1.le (hρ2 j) (hρ1 j) j
      positivity) hstep'
    refine hY1.trans ((step_real_le hC₁.le hH hγ0.le hδ hδ1 hk (hY0 j)
      (one_le_pow₀ one_le_two) (by positivity) (level_rpow_le hk (hY0 j) hγ2 j)
      (coeff₁_le hs1.le (by linarith [hρ2 j]) (hρ1 j) j)
      (coeff₂_le hs.le hs1.le (hρ2 j) (hρ1 j) j) ?_ (coeff₃_le hs1.le j) ?_
      (by positivity) (by positivity)).trans (le_of_eq ?_))
    · have h4 : (2 : ℝ) ^ (j + 3) * (1 / 2) ^ (j + 1) = 4 := by
        rw [show j + 3 = (j + 1) + 2 by ring, pow_add, mul_right_comm, ← mul_pow]; norm_num
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk]
      nlinarith
    · rw [le_div_iff₀ hδ]; linarith
    · have hp : ((2 : ℝ) ^ (j + 3)) ^ (d + 7) = 2 ^ (3 * (d + 7)) * ((2 : ℝ) ^ (d + 7)) ^ j := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      simp only [C₀, A, b]
      rw [hp]; ring
  -- the initial condition
  have hY00 : Y 0 = y₀ := by
    have h1 : (1 / 2 : ℝ) + (1 / 2) ^ (0 + 1) = 1 := by norm_num
    simp only [Y, J, ρ, kl, h1, pow_zero, sub_self, mul_zero, sub_zero, y₀, I₀]
  have hinit : Y 0 ≤ C₀ ^ (-1 / γ) * b ^ (-1 / γ ^ 2) := by
    have hy : 0 < y₀ := hy₀
    clear_value A b γ y₀ t₀
    have e1 : C₀ ^ (-1 / γ) = δ ^ (1 / γ) * k ^ 2 * (A ^ (1 / γ))⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA.le (by positivity),
        Real.inv_rpow hδ.le, Real.inv_rpow (by positivity), neg_div, Real.rpow_neg hA.le,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_inv, inv_inv,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hγ0.ne', Real.rpow_one]
      ring
    have e2 : b ^ (-1 / γ ^ 2) = (b ^ (1 / γ ^ 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity)]
    have hk2 : K₀ * δ ^ (-(1 / γ)) * y₀ ≤ k ^ 2 := by
      clear_value K₀
      have hsq : (Real.sqrt K₀ * δ ^ (-β) * Real.sqrt y₀) ^ 2 = K₀ * δ ^ (-(1 / γ)) * y₀ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK₀.le, Real.sq_sqrt hy.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hδ.le]
        have he : -β * (↑(2 : ℕ) : ℝ) = -(1 / γ) := by
          simp only [β, Nat.cast_ofNat]
          field_simp
        rw [he]
      rw [← hsq]
      rw [hk_def]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (mul_nonneg hδ.le ht₀)) 2
    rw [hY00, e1, e2]
    have hδγ : δ ^ (1 / γ) * δ ^ (-(1 / γ)) = 1 := by
      rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
    have hpos : 0 < A ^ (1 / γ) * b ^ (1 / γ ^ 2) := by positivity
    rw [show δ ^ (1 / γ) * k ^ 2 * (A ^ (1 / γ))⁻¹ * (b ^ (1 / γ ^ 2))⁻¹ =
      δ ^ (1 / γ) * k ^ 2 / K₀ by simp only [K₀]; field_simp, le_div_iff₀ hK₀]
    calc y₀ * K₀ = δ ^ (1 / γ) * (K₀ * δ ^ (-(1 / γ)) * y₀) := by
          rw [show δ ^ (1 / γ) * (K₀ * δ ^ (-(1 / γ)) * y₀) =
            (δ ^ (1 / γ) * δ ^ (-(1 / γ))) * K₀ * y₀ by ring, hδγ]; ring
      _ ≤ δ ^ (1 / γ) * k ^ 2 := by gcongr
  have hlim := (DeGiorgi.tendsto_zero_of_le_mul_rpow hC₀ hb hγ0 hY0 hrec hinit).2
  -- conclusion: `(u − k)₊ = 0` a.e. on `B_{1/2}`
  have hfin : ∀ j, ∫⁻ x in ball (0 : E) (1 / 2), ENNReal.ofReal (max (u x - k) 0 ^ 2) ≤
      ENNReal.ofReal (Y j) := fun j ↦ by
    rw [← hJY]
    exact (lintegral_mono_set (ball_subset_ball (hρ2 j))).trans (lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by linarith [hklk j]) le_rfl) 2))
  have hzero : ∫⁻ x in ball (0 : E) (1 / 2), ENNReal.ofReal (max (u x - k) 0 ^ 2) = 0 := by
    have hle : ∀ j, (∫⁻ x in ball (0 : E) (1 / 2), ENNReal.ofReal (max (u x - k) 0 ^ 2)).toReal ≤
        Y j := fun j ↦ ENNReal.toReal_le_of_le_ofReal (hY0 j) (hfin j)
    have h0 := ge_of_tendsto' hlim hle
    have hne : ∫⁻ x in ball (0 : E) (1 / 2), ENNReal.ofReal (max (u x - k) 0 ^ 2) ≠ ⊤ :=
      ((hfin 0).trans_lt ENNReal.ofReal_lt_top).ne
    exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h0 ENNReal.toReal_nonneg) |>.resolve_right
      hne
  filter_upwards [(lintegral_eq_zero_iff (hmeas k)).mp hzero] with y hy
  have hyk : u y ≤ k := by
    have : max (u y - k) 0 ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    nlinarith [le_max_left (u y - k) 0, le_max_right (u y - k) 0]
  calc ENNReal.ofReal (u y) ≤ ENNReal.ofReal k := ENNReal.ofReal_le_ofReal hyk
    _ = ENNReal.ofReal δ * ENNReal.ofReal t₀ +
          ENNReal.ofReal (Real.sqrt K₀ * δ ^ (-β)) * ENNReal.ofReal (Real.sqrt y₀) := by
        rw [hk_def, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [ENNReal.ofReal_toReal hT, Real.sqrt_eq_rpow y₀,
          ← ENNReal.ofReal_rpow_of_nonneg hy₀.le (by norm_num), ← hI₀]

end EllipticRegularity

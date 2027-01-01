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

/-- `x^{2s} ≤ 4` for `0 ≤ x ≤ 2`, `0 ≤ s ≤ 1`. -/
private theorem rpow_two_mul_le_four {s x : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x)
    (hx2 : x ≤ 2) : x ^ (2 * s) ≤ 4 := by
  calc x ^ (2 * s) ≤ 2 ^ (2 * s) := Real.rpow_le_rpow hx hx2 (by positivity)
    _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 4 := by norm_num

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
    rw [Real.rpow_neg_eq_inv_rpow]
    exact rpow_two_mul_le_four hs hs1 (by positivity) (inv_le_of_inv_le₀ two_pos (by linarith))
  rw [hrP, mul_comm 4]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The tails of the truncations `(u − c)₊`, `c ≥ 0`, on `B_ρ(0)`, `1/2 ≤ ρ ≤ 1`. -/
theorem fractionalTail_posPart_sub_le_four_mul {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (u : E → ℝ)
    {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 1) :
    fractionalTail d s (fun x ↦ max (u x - c) 0) 0 ρ ≤
      4 * fractionalTail d s (fun x ↦ max (u x) 0) 0 (1 / 2) := by
  calc _ ≤ fractionalTail d s (fun x ↦ max (u x) 0) 0 ρ := by
        simpa only [sub_zero] using fractionalTail_posPart_sub_anti u hc 0 ρ
    _ ≤ ENNReal.ofReal ((ρ / (1 / 2)) ^ (2 * s)) * _ :=
        fractionalTail_le_of_le _ 0 one_half_pos hρ
    _ ≤ _ := by
        gcongr
        exact ENNReal.ofReal_le_ofNat.2
          (rpow_two_mul_le_four hs hs1 (by linarith) (by linarith))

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
    rw [one_div, inv_pow, mul_pow, inv_pow, mul_inv, inv_inv, mul_comm]
  rw [he, Real.mul_rpow (by positivity) hy, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity)]
  gcongr
  calc (((2 : ℝ) ^ (j + 1)) ^ 2) ^ γ ≤ (((2 : ℝ) ^ (j + 1)) ^ 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one_le_pow₀ one_le_two)) hγ2
    _ = ((2 : ℝ) ^ (j + 1)) ^ 4 := by rw [Real.rpow_two, ← pow_mul]
    _ ≤ ((2 : ℝ) ^ (j + 3)) ^ 4 := by gcongr <;> norm_num

/-- The bound of the energy in one step of the iteration, with `P` a power of `2`. -/
theorem energy_bound_le {H δ k y t c₀ c₁ c₂ q P : ℝ} {n : ℕ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 0 < k) (hy : 0 ≤ y) (hP : 1 ≤ P) (hc₀ : c₀ ≤ P ^ 2) (hc₁ : c₁ ≤ P ^ 2)
    (hc₂ : c₂ ≤ 4 * P ^ (n + 2)) (hq : q ≤ P / k) (hq0 : 0 ≤ q) (ht : t ≤ 4 * k / δ)
    (ht0 : 0 ≤ t) :
    c₀ * y + H * (c₁ * y + c₂ * (q * y) * t) ≤ (17 * H + 1) * δ⁻¹ * P ^ (n + 3) * y := by
  have hP0 : 0 < P := by linarith
  have e1 : c₂ * (q * y) * t ≤ 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) := by gcongr
  have e2 : 4 * P ^ (n + 2) * (P / k * y) * (4 * k / δ) = 16 * (δ⁻¹ * P ^ (n + 3) * y) := by
    field_simp
    ring
  have e3 : P ^ 2 * y ≤ δ⁻¹ * P ^ (n + 3) * y := by
    gcongr
    exact (pow_le_pow_right₀ hP (by omega)).trans
      (le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hδ).2 hδ1))
  calc _ ≤ δ⁻¹ * P ^ (n + 3) * y + H * (17 * (δ⁻¹ * P ^ (n + 3) * y)) :=
        add_le_add ((mul_le_mul_of_nonneg_right hc₀ hy).trans e3) (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_right hc₁ hy]) hH)
    _ = _ := by ring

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
  have hin := energy_bound_le (n := n) hH hδ hδ1 hk hy hP hc₃ hc₁ hc₂ hq hq0 ht ht0
  rw [add_comm] at hin
  calc C * (X * y) ^ γ * (H * (c₁ * y + c₂ * (q * y) * t) + c₃ * y)
      ≤ C * (P ^ 4 * ((k ^ 2) ^ γ)⁻¹ * y ^ γ) * ((17 * H + 1) * δ⁻¹ * P ^ (n + 3) * y) :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hX hC) hin (by positivity) (by positivity)
    _ = _ := by
        rw [Real.rpow_one_add' hy (by linarith), show n + 7 = 4 + (n + 3) by ring, pow_add]
        ring

/-! ### The iteration -/

/-- The energies of the iteration: `∫ (u − k(1 − 2^{−j}))₊²` over `B_{ρ_j}`,
`ρ_j = 1/2 + 2^{−(j+1)}`. -/
private def iterEnergy (u : E → ℝ) (k : ℝ) (j : ℕ) : ENNReal :=
  ∫⁻ x in ball (0 : E) (1 / 2 + (1 / 2) ^ (j + 1)),
    ENNReal.ofReal (max (u x - k * (1 - (1 / 2) ^ j)) 0 ^ 2)

/-- The recursion of the iteration. -/
private theorem exists_iterEnergy_recursion (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hH : 0 ≤ H) : ∃ A : ℝ, 0 < A ∧ ∀ u : E → ℝ, Measurable u → ConcentricCacc s H u →
      ∀ δ T k : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ T → 0 < k → δ * T ≤ k →
      fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2) ≤ ENNReal.ofReal T →
      (∀ j, iterEnergy u k j ≠ ⊤) → ∀ j, (iterEnergy u k (j + 1)).toReal ≤
        A * δ⁻¹ * ((k ^ 2) ^ (2 * s / d))⁻¹ * (2 ^ (d + 7)) ^ j *
          (iterEnergy u k j).toReal ^ (1 + 2 * s / d) := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_lintegral_max_sub_sq_le_of_fractionalTail_le hd hs hH
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ2 : 2 * s / d ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨C₁ * (17 * H + 1) * (2 : ℝ) ^ (3 * (d + 7)), by positivity,
    fun u hu hcacc δ T k hδ hδ1 hT hk hTk htail hfin j ↦ ?_⟩
  have hY0 : 0 ≤ (iterEnergy u k j).toReal := ENNReal.toReal_nonneg
  have hJ := (ENNReal.ofReal_toReal (hfin j)).ge
  have e2 : (1 / 2 : ℝ) ^ (j + 1 + 1) = (1 / 2) ^ j / 4 := by ring
  have e3 : (1 / 2 : ℝ) ^ (j + 3) = (1 / 2) ^ j / 8 := by ring
  have hc₂ := coeff₂_le (d := d) (r := 1 / 2 + (1 / 2) ^ (j + 1)) hs.le hs1.le
    (le_add_of_nonneg_right (by positivity))
    (by linarith [pow_le_one₀ (n := j) (one_half_pos (α := ℝ)).le one_half_lt_one.le,
      pow_succ (1 / 2 : ℝ) j]) j
  have hlev : k * (1 - (1 / 2) ^ (j + 1)) - k * (1 - (1 / 2) ^ j) = k * (1 / 2) ^ (j + 1) := by ring
  unfold iterEnergy at *
  rw [e2]
  have e1 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by ring
  set e := (1 / 2 : ℝ) ^ j
  set Y := (∫⁻ x in ball (0 : E) (1 / 2 + (1 / 2) ^ (j + 1)),
    ENNReal.ofReal (max (u x - k * (1 - e)) 0 ^ 2)).toReal
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := pow_le_one₀ one_half_pos.le one_half_lt_one.le
  have hkl : 0 ≤ k * (1 - (1 / 2) ^ (j + 1)) := mul_nonneg hk.le (by linarith)
  have hstep' := hstep u hu 0 (ρ' := 1 / 2 + e / 4) (ρ := 1 / 2 + (1 / 2) ^ (j + 1) - e / 8)
    (ℓ := k * (1 - e)) (ℓ' := k * (1 - (1 / 2) ^ (j + 1))) (y := Y) (t := 4 * T)
    (by positivity) (by linarith) (by linarith) (by rw [← sub_pos, hlev]; positivity) hY0
    (by positivity) (hcacc _ _ _ (by linarith) (by linarith) (by linarith) hkl) hJ
    ((fractionalTail_posPart_sub_le_four_mul hs.le hs1.le u hkl (by linarith) (by linarith)).trans
      (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; gcongr))
  rw [hlev, sub_sub_cancel, show 1 / 2 + (1 / 2) ^ (j + 1) - e / 8 - (1 / 2 + e / 4) = e / 8 by
    rw [e1]; ring, ← e3] at hstep'
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hstep').trans
    ((step_real_le hC₁.le hH (by positivity) hδ hδ1 hk hY0 (one_le_pow₀ one_le_two) (by positivity)
      (level_rpow_le hk hY0 hγ2 j) (coeff₁_le hs1.le (by linarith) (by linarith) j) hc₂ ?_
      (coeff₃_le hs1.le j) ?_ (by positivity) (by positivity)).trans_eq ?_)
  · have h4 := two_pow_mul_half_pow j
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk]
    rw [e3] at h4
    nlinarith
  · rw [le_div_iff₀ hδ]
    linarith
  · rw [show ((2 : ℝ) ^ (j + 3)) ^ (d + 7) = 2 ^ (3 * (d + 7)) * (2 ^ (d + 7)) ^ j by
      rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf]
    ring

/-- **Local boundedness with tail** at unit scale. -/
theorem exists_unit_localBound (hd : 0 < d) {s H : ℝ} (hs : 0 < s) (hs1 : s < 1) (hH : 0 ≤ H) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ u : E → ℝ, Measurable u →
      (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)) ≠ ⊤ → ConcentricCacc s H u →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)),
        ENNReal.ofReal (u y) ≤
          ENNReal.ofReal δ * fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2) +
            ENNReal.ofReal (C * δ ^ (-β)) *
              (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hrec⟩ := exists_iterEnergy_recursion hd hs hs1 hH
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set γ := 2 * s / d
  have hγ0 : 0 < γ := by positivity
  have hb : (1 : ℝ) < 2 ^ (d + 7) := one_lt_pow₀ one_lt_two (by omega)
  set K₀ := A ^ (1 / γ) * (2 ^ (d + 7)) ^ (1 / γ ^ 2)
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨√K₀, 1 / (2 * γ), Real.sqrt_pos.mpr hK₀, by positivity,
    fun u hu hu2 hcacc δ hδ hδ1 ↦ ?_⟩
  set Tl := fractionalTail d s (fun y ↦ max (u y) 0) 0 (1 / 2)
  set I₀ := ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (max (u x) 0 ^ 2)
  by_cases hT : Tl = ⊤
  · simp [hT, hδ]
  set t₀ := Tl.toReal
  set y₀ := I₀.toReal
  have ht₀ : 0 ≤ t₀ := ENNReal.toReal_nonneg
  have hy₀ : 0 ≤ y₀ := ENNReal.toReal_nonneg
  set k := δ * t₀ + √K₀ * δ ^ (-(1 / (2 * γ))) * √y₀ with hk_def
  have hk0 : 0 ≤ k := by positivity
  suffices h : ∀ᵐ y ∂volume.restrict (ball (0 : E) (1 / 2)), u y ≤ k by
    filter_upwards [h] with y hy
    refine (ENNReal.ofReal_le_ofReal hy).trans_eq ?_
    rw [hk_def, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hδ.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hT, Real.sqrt_eq_rpow y₀,
      ← ENNReal.ofReal_rpow_of_nonneg hy₀ (by norm_num), ENNReal.ofReal_toReal hu2]
  have hJI : ∀ j, iterEnergy u k j ≤ I₀ := fun j ↦ by
    have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ one_half_pos.le one_half_lt_one.le
    refine (lintegral_mono_set (ball_subset_ball
      (by rw [pow_succ]; linarith : 1 / 2 + (1 / 2 : ℝ) ^ (j + 1) ≤ 1))).trans ?_
    simpa only [sub_zero] using setLIntegral_sq_pos_part_anti (u := u)
      (mul_nonneg hk0 (sub_nonneg.2 h1)) (ball 0 1)
  refine ae_le_of_setLIntegral_sq_posPart_eq_zero hu (le_antisymm ?_ zero_le)
  rcases hk0.eq_or_lt with hk | hk
  · -- `k = 0`: then `u₊ = 0` on `B_1`
    have h0 : I₀ = 0 := by
      by_contra h
      have : 0 < y₀ := ENNReal.toReal_pos h hu2
      have : 0 < √K₀ * δ ^ (-(1 / (2 * γ))) * √y₀ := by positivity
      linarith [mul_nonneg hδ.le ht₀]
    rw [← hk, ← h0]
    simp only [sub_zero]
    exact lintegral_mono_set (ball_subset_ball (by norm_num))
  have hne : ∀ j, iterEnergy u k j ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top hu2 (hJI j)
  have hlim := tendsto_zero_of_le_mul_inv_sq_rpow (by positivity) hb hγ0 hk
    (fun j ↦ ENNReal.toReal_nonneg) (hrec u hu hcacc δ t₀ k hδ hδ1 ht₀ hk
      (le_add_of_nonneg_right (by positivity)) (ENNReal.ofReal_toReal hT).ge hne) ?_
  · rw [← ENNReal.ofReal_zero]
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hlim) fun j ↦ ?_
    rw [Function.comp_apply, ENNReal.ofReal_toReal (hne j)]
    exact (lintegral_mono_set (ball_subset_ball (le_add_of_nonneg_right (by positivity)))).trans
      (setLIntegral_sq_pos_part_anti
        (mul_le_of_le_one_right hk.le (sub_le_self _ (by positivity))) _)
  · have hsq : (√K₀ * δ ^ (-(1 / (2 * γ))) * √y₀) ^ 2 = K₀ * δ ^ (-(1 / γ)) * y₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK₀.le, Real.sq_sqrt hy₀, ← Real.rpow_mul_natCast hδ.le]
      congr 3
      field_simp
      norm_num
    calc _ = K₀ * δ ^ (-(1 / γ)) * (iterEnergy u k 0).toReal := by
          rw [Real.mul_rpow hA.le (by positivity), Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
          ring
      _ ≤ K₀ * δ ^ (-(1 / γ)) * y₀ := by
          gcongr
          exact ENNReal.toReal_mono hu2 (hJI 0)
      _ ≤ k ^ 2 := hsq ▸ pow_le_pow_left₀ (by positivity)
          (le_add_of_nonneg_left (mul_nonneg hδ.le ht₀)) 2

end EllipticRegularity

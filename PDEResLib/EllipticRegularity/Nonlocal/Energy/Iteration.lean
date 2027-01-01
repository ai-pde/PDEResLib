import PDEResLib.EllipticRegularity.Nonlocal.Energy.FaberKrahn

/-!
# One step of the fractional De Giorgi iteration

For `u` measurable on `E = EuclideanSpace ℝ (Fin d)`, levels `ℓ < ℓ'` and radii `ρ' < ρ < r`, write
`w = (u − ℓ)₊`, `w' = (u − ℓ')₊`. The Caccioppoli inequality with tail for `w'` on `B_ρ ⊂ B_r`, the
local Faber–Krahn inequality (`exists_faberKrahn`) on `B_{ρ'} ⊂ B_ρ` with `A = {u > ℓ'} ∩ B_ρ`, and
the Chebyshev bounds

  `|{u > ℓ'} ∩ B_r| ≤ (ℓ' − ℓ)^{−2} ∫_{B_r} w²`,  `∫_{B_r} w' ≤ (ℓ' − ℓ)^{−1} ∫_{B_r} w²`

give (`exists_lintegral_max_sub_sq_le_of_fractionalTail_le`), with `γ = 2s/d`, `∫_{B_r} w² ≤ y` and
`Tail(w'; x₀, r) ≤ t`,

  `∫_{B_{ρ'}} w'² ≤ C ((ℓ' − ℓ)^{−2} y)^γ (H (c₁ y + c₂ (ℓ' − ℓ)^{−1} y t) + (ρ − ρ')^{−2s} y)`,

`c₁ = r^{2(1−s)}/(r − ρ)²`, `c₂ = (r/(r − ρ))^{d+2s} r^{−2s}` the coefficients of the class.

## References

* A. Di Castro, T. Kuusi, G. Palatucci, *Local behavior of fractional p-minimizers*, Ann. Inst. H.
  Poincaré Anal. Non Linéaire 33 (2016).
-/

open MeasureTheory Metric

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The real Euclidean space of dimension `d`. -/
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Chebyshev**: `|{u > ℓ'} ∩ S| ≤ (ℓ' − ℓ)^{−2} ∫_S (u − ℓ)₊²` for `ℓ < ℓ'`. -/
theorem volume_lt_inter_le {u : E → ℝ} (hu : Measurable u) {ℓ ℓ' : ℝ} (hℓ : ℓ < ℓ') {S : Set E}
    (hS : MeasurableSet S) :
    volume ({x | ℓ' < u x} ∩ S) ≤
      ENNReal.ofReal (((ℓ' - ℓ) ^ 2)⁻¹) * ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) := by
  have he : 0 < ℓ' - ℓ := sub_pos.mpr hℓ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
  refine (setLIntegral_mono' ((measurableSet_lt measurable_const hu).inter hS) fun x hx ↦ ?_).trans
    (lintegral_mono_set Set.inter_subset_right)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, ← div_eq_inv_mul,
    one_le_div (by positivity)]
  exact pow_le_pow_left₀ he.le (le_max_of_le_left (by linarith [hx.1.out])) 2

/-- `∫_S (u − ℓ')₊ ≤ (ℓ' − ℓ)^{−1} ∫_S (u − ℓ)₊²` for `ℓ < ℓ'`. -/
theorem setLIntegral_pos_part_le {u : E → ℝ} {ℓ ℓ' : ℝ} (hℓ : ℓ < ℓ') (S : Set E) :
    ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ') 0) ≤
      ENNReal.ofReal ((ℓ' - ℓ)⁻¹) * ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) := by
  have he : 0 < ℓ' - ℓ := sub_pos.mpr hℓ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, le_div_iff₀ he]
  rcases le_or_gt (u x) ℓ' with h | h
  · rw [max_eq_right (by linarith), zero_mul]
    positivity
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith

/-- `∫_S (u − ℓ')₊² ≤ ∫_S (u − ℓ)₊²` for `ℓ ≤ ℓ'`. -/
theorem setLIntegral_sq_pos_part_anti {u : E → ℝ} {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ') (S : Set E) :
    ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ') 0 ^ 2) ≤
      ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) :=
  lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2)

/-- The tail of `(u − ℓ)₊` decreases with the level. -/
theorem fractionalTail_posPart_sub_anti {s : ℝ} (u : E → ℝ) {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ') (z : E)
    (r : ℝ) : fractionalTail d s (fun x ↦ max (u x - ℓ') 0) z r ≤
      fractionalTail d s (fun x ↦ max (u x - ℓ) 0) z r :=
  fractionalTail_mono (fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith) le_rfl) z r

/-- If `∫_S (u − k)₊² = 0`, then `u ≤ k` a.e. on `S`. -/
theorem ae_le_of_setLIntegral_sq_posPart_eq_zero {u : E → ℝ} (hu : Measurable u) {k : ℝ}
    {S : Set E} (h : ∫⁻ x in S, ENNReal.ofReal (max (u x - k) 0 ^ 2) = 0) :
    ∀ᵐ x ∂volume.restrict S, u x ≤ k := by
  filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h] with x hx
  by_contra! hk
  have h1 : 0 < max (u x - k) 0 := lt_max_of_lt_left (sub_pos.2 hk)
  exact (by positivity : 0 < max (u x - k) 0 ^ 2).not_ge (ENNReal.ofReal_eq_zero.1 hx)

/-- **Gain of integrability for truncations**: the local fractional Faber–Krahn inequality for
`(u − ℓ)₊`, where the measure of `{u > ℓ}` is controlled by the energy at a lower level `m`. -/
theorem exists_setLIntegral_sq_posPart_sub_le (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Measurable u → ∀ (x₀ : E) {ρ' ρ m ℓ Z : ℝ}, 0 < ρ' → ρ' < ρ →
      m < ℓ → 0 ≤ Z →
      ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u x - m) 0 ^ 2) ≤ ENNReal.ofReal Z →
      ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) ≤
        ENNReal.ofReal (C * (((ℓ - m) ^ 2)⁻¹ * Z) ^ (2 * s / d)) *
          ((∫⁻ x in ball x₀ ρ, ∫⁻ x' in ball x₀ ρ, ENNReal.ofReal
            ((max (u x - ℓ) 0 - max (u x' - ℓ) 0) ^ 2 * ‖x - x'‖ ^ (-((d : ℝ) + 2 * s)))) +
            ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) *
              ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2)) := by
  obtain ⟨C, hC, hFK⟩ := exists_faberKrahn hd hs
  refine ⟨C, hC, fun u hu x₀ ρ' ρ m ℓ Z hρ' hρ hm hZ h ↦ ?_⟩
  refine (hFK x₀ hρ' hρ (fun x ↦ max (u x - ℓ) 0) ({x | ℓ < u x} ∩ ball x₀ ρ)
    ((measurableSet_lt measurable_const hu).inter measurableSet_ball) Set.inter_subset_right
    fun x hx hxA ↦ max_eq_right ?_).trans ?_
  · by_contra! h
    exact hxA ⟨sub_pos.1 h, hx⟩
  · rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg (x := ((ℓ - m) ^ 2)⁻¹ * Z)
        (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := ((ℓ - m) ^ 2)⁻¹) (by positivity)]
    gcongr
    exact (volume_lt_inter_le hu hm measurableSet_ball).trans (by gcongr)

/-- **One De Giorgi step** for the fractional Caccioppoli inequality with tail. -/
theorem exists_lintegral_max_sub_sq_le_of_fractionalTail_le (hd : 0 < d) {s H : ℝ} (hs : 0 < s)
    (hH : 0 ≤ H) : ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), Measurable u → ∀ (x₀ : E) {ρ' ρ r ℓ ℓ' y t : ℝ},
      0 < ρ' → ρ' < ρ → ρ < r → ℓ < ℓ' → 0 ≤ y → 0 ≤ t →
      (∫⁻ x in ball x₀ ρ, ∫⁻ x' in ball x₀ ρ, ENNReal.ofReal
          ((max (u x - ℓ') 0 - max (u x' - ℓ') 0) ^ 2 * ‖x - x'‖ ^ (-((d : ℝ) + 2 * s)))) ≤
        ENNReal.ofReal H *
          (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) *
              (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - ℓ') 0 ^ 2)) +
            ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
              (∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - ℓ') 0)) *
                fractionalTail d s (fun x ↦ max (u x - ℓ') 0) x₀ r) →
      ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) ≤ ENNReal.ofReal y →
      fractionalTail d s (fun x ↦ max (u x - ℓ') 0) x₀ r ≤ ENNReal.ofReal t →
      ∫⁻ x in ball x₀ ρ', ENNReal.ofReal (max (u x - ℓ') 0 ^ 2) ≤
        ENNReal.ofReal (C * (((ℓ' - ℓ) ^ 2)⁻¹ * y) ^ (2 * s / d) *
          (H * (r ^ (2 * (1 - s)) / (r - ρ) ^ 2 * y +
              (r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s)) * ((ℓ' - ℓ)⁻¹ * y) * t) +
            (ρ - ρ') ^ (-(2 * s)) * y)) := by
  obtain ⟨C, hC, hFK⟩ := exists_setLIntegral_sq_posPart_sub_le hd hs
  refine ⟨C, hC, fun u hu x₀ ρ' ρ r ℓ ℓ' y t hρ' hρρ hρr hℓ hy ht hcacc hY hT ↦ ?_⟩
  have hr : 0 < r := by linarith
  have h1 : 0 < r - ρ := by linarith
  have h2 : 0 < ρ - ρ' := by linarith
  have h3 : 0 < ℓ' - ℓ := by linarith
  have hsub : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball hρr.le
  have hw2 := (setLIntegral_sq_pos_part_anti (u := u) hℓ.le (ball x₀ r)).trans hY
  have hw1 := (setLIntegral_pos_part_le (u := u) hℓ (ball x₀ r)).trans (mul_le_mul' le_rfl hY)
  rw [ENNReal.ofReal_mul (p := C * _) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := y) (by positivity)]
  refine (hFK u hu x₀ hρ' hρρ hℓ hy ((lintegral_mono_set hsub).trans hY)).trans
    (mul_le_mul' le_rfl (add_le_add (hcacc.trans ?_)
      (mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans hw2))))
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add]
  gcongr

/-- **De Giorgi's lemma with a level**: a sequence `Y_j ≥ 0` with
`Y_{j+1} ≤ A (k²)^{−γ} bʲ Y_j^{1+γ}` tends to zero if `k² ≥ A^{1/γ} b^{1/γ²} Y_0`. -/
theorem tendsto_zero_of_le_mul_inv_sq_rpow {A b γ k : ℝ} (hA : 0 < A) (hb : 1 < b) (hγ : 0 < γ)
    (hk : 0 < k) {Y : ℕ → ℝ} (hY : ∀ j, 0 ≤ Y j)
    (hrec : ∀ j, Y (j + 1) ≤ A * ((k ^ 2) ^ γ)⁻¹ * b ^ j * Y j ^ (1 + γ))
    (hinit : A ^ (1 / γ) * b ^ (1 / γ ^ 2) * Y 0 ≤ k ^ 2) :
    Filter.Tendsto Y Filter.atTop (nhds 0) := by
  have hb0 : 0 < b := one_pos.trans hb
  refine (DeGiorgi.tendsto_zero_of_le_mul_rpow (by positivity) hb hγ hY hrec ?_).2
  rw [Real.mul_rpow hA.le (by positivity), Real.inv_rpow (by positivity), neg_div, neg_div,
    Real.rpow_neg hA.le, Real.rpow_neg (by positivity), Real.rpow_neg hb0.le, inv_inv,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hγ.ne', Real.rpow_one, mul_right_comm,
    ← mul_inv, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  exact hinit

end EllipticRegularity

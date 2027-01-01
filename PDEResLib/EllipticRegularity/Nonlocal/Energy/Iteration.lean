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
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
  have : ℓ' - ℓ ≤ max (u x - ℓ) 0 := le_max_of_le_left (by linarith [hx.1.out])
  nlinarith

/-- `∫_S (u − ℓ')₊ ≤ (ℓ' − ℓ)^{−1} ∫_S (u − ℓ)₊²` for `ℓ < ℓ'`. -/
theorem setLIntegral_pos_part_le {u : E → ℝ} {ℓ ℓ' : ℝ} (hℓ : ℓ < ℓ') (S : Set E) :
    ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ') 0) ≤
      ENNReal.ofReal ((ℓ' - ℓ)⁻¹) * ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) := by
  have he : 0 < ℓ' - ℓ := sub_pos.mpr hℓ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt (u x) ℓ' with h | h
  · rw [max_eq_right (by linarith)]; positivity
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), ← div_eq_inv_mul,
      le_div_iff₀ he]
    nlinarith

/-- `∫_S (u − ℓ')₊² ≤ ∫_S (u − ℓ)₊²` for `ℓ ≤ ℓ'`. -/
theorem setLIntegral_sq_pos_part_anti {u : E → ℝ} {ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ') (S : Set E) :
    ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ') 0 ^ 2) ≤
      ∫⁻ x in S, ENNReal.ofReal (max (u x - ℓ) 0 ^ 2) :=
  lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2)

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
  obtain ⟨C, hC, hFK⟩ := exists_faberKrahn hd hs
  refine ⟨C, hC, fun u hu x₀ ρ' ρ r ℓ ℓ' y t hρ' hρρ hρr hℓ hy ht hcacc hY hT ↦ ?_⟩
  have he : 0 < ℓ' - ℓ := sub_pos.mpr hℓ
  have hr : 0 < r := by linarith
  set γ := 2 * s / d
  set A := {x | ℓ' < u x} ∩ ball x₀ ρ
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hu).inter measurableSet_ball
  have hFK' := hFK x₀ hρ' hρρ (fun x ↦ max (u x - ℓ') 0) A hA Set.inter_subset_right
    fun x _ hx ↦ by
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · exact max_eq_right (by linarith)
      · exact absurd ‹x ∈ ball x₀ ρ› hx
  have hsub : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball hρr.le
  -- the measure of the support
  have hvol : volume A ≤ ENNReal.ofReal (((ℓ' - ℓ) ^ 2)⁻¹ * y) := by
    calc volume A ≤ volume ({x | ℓ' < u x} ∩ ball x₀ r) :=
          measure_mono (Set.inter_subset_inter_right _ hsub)
      _ ≤ _ := volume_lt_inter_le hu hℓ measurableSet_ball
      _ ≤ ENNReal.ofReal (((ℓ' - ℓ) ^ 2)⁻¹) * ENNReal.ofReal y := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  -- the energy
  have hw2 : ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - ℓ') 0 ^ 2) ≤ ENNReal.ofReal y :=
    (setLIntegral_sq_pos_part_anti hℓ.le _).trans hY
  have hw1 : ∫⁻ x in ball x₀ r, ENNReal.ofReal (max (u x - ℓ') 0) ≤
      ENNReal.ofReal ((ℓ' - ℓ)⁻¹ * y) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (setLIntegral_pos_part_le hℓ _).trans (by gcongr)
  have hwρ : ∫⁻ x in ball x₀ ρ, ENNReal.ofReal (max (u x - ℓ') 0 ^ 2) ≤ ENNReal.ofReal y :=
    (lintegral_mono_set hsub).trans hw2
  refine hFK'.trans ?_
  calc _ ≤ ENNReal.ofReal C * ENNReal.ofReal (((ℓ' - ℓ) ^ 2)⁻¹ * y) ^ γ *
        (ENNReal.ofReal H * (ENNReal.ofReal (r ^ (2 * (1 - s)) / (r - ρ) ^ 2) * ENNReal.ofReal y +
            ENNReal.ofReal ((r / (r - ρ)) ^ ((d : ℝ) + 2 * s) * r ^ (-(2 * s))) *
              ENNReal.ofReal ((ℓ' - ℓ)⁻¹ * y) * ENNReal.ofReal t) +
          ENNReal.ofReal ((ρ - ρ') ^ (-(2 * s))) * ENNReal.ofReal y) := by
        gcongr
        exact hcacc.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hw2)
          (mul_le_mul' (mul_le_mul' le_rfl hw1) hT)))
    _ = _ := by
        have hρ0 : 0 < r - ρ := by linarith
        have hρ1 : 0 < ρ - ρ' := by linarith
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add]

end EllipticRegularity

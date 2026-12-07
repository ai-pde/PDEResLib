import PDEResearchLib.KineticTheory.Boltzmann.Basic
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.SmulAddNormSmul

/-!
# Collision geometry in the σ-representation

Algebraic identities for the post-collisional velocities `v' = postVel v v⋆ σ`,
`v⋆' = postVelStar v v⋆ σ`, and the change of variables `v ↦ v'` at fixed `v⋆, σ` used in the
cancellation lemma (Alexandre–Desvillettes–Villani–Wennberg, *Entropy dissipation and long-range
interactions*, ARMA 152 (2000), §3, Fig. 1, pp. 336–338).

Throughout, `u = v − v⋆` is the relative velocity and `σ` a unit vector. All the maps below are the
single map `u ↦ postVel u 0 σ = (u + |u|σ)/2` in the relative variable:

* `v − v⋆' = postVel (v − v⋆) 0 σ` (`sub_postVelStar`) and `v' − v⋆ = postVel (v − v⋆) 0 σ`
  (`postVel_sub`);
* Bobylev's frequencies are `ξ⁺ = postVel ξ 0 σ`, `ξ⁻ = postVelStar ξ 0 σ`.

## Main statements

* `postVel_sub_self`, `norm_postVel_sub_self_sq`: `v' − v = (|u|σ − u)/2` and
  `|v' − v|² = (|u|² − |u|⟪u, σ⟫)/2`;
* `norm_postVelStar_zero_sq_eq`, `norm_postVelStar_zero_le`: `|v' − v|² = |u|²(1 − cos θ)/2` and
  `|v' − v| ≤ |u|` with `cos θ = ⟪u, σ⟫/|u|` (`inner_div_norm_eq_inner_inv_smul`);
* `deviationAngle`, `lintegral_deviationAngle`: the deviation angle `θ = arccos ⟪ẑ, σ⟫` and the
  reduction of a sphere integral of a function of `θ` to the polar angle (any integrand);
* `norm_postVel_zero_sq`, `norm_postVelStar_zero_sq`, `inner_postVel_zero_postVelStar_zero`:
  `|ξ^±|² = |ξ|²(1 ± ⟪ξ̂, σ⟫)/2` and `ξ⁺ ⊥ ξ⁻`;
* `inner_postVel_zero_add_inner_postVelStar_zero`: the phase identity of Bobylev's formula;
* `det_fderiv_postVel_zero`: the Jacobian `2^{−d}(1 + ⟪û, σ⟫)` of `u ↦ (u + |u|σ)/2`;
* `image_postVel_zero`: it maps `{⟪u, σ⟫ > 0}` onto `{⟪ŵ, σ⟫ > 1/√2}`, with inverse
  `w ↦ 2w − (|w|²/⟪w, σ⟫)σ` (`two_smul_sub_postVel_zero`), `|u| = |w|/⟪ŵ, σ⟫` and
  `⟪û, σ⟫ = 2⟪ŵ, σ⟫² − 1`;
* `setLIntegral_comp_postVel_zero`, `setLIntegral_kernel_mul_comp_postVel_zero`: the change of
  variables in the relative variable;
* `setLIntegral_kernel_mul_comp_postVel`: the change `v ↦ v'` at fixed `v⋆, σ` (ADVW p. 337; the
  "regular change of variables" of Alexandre–Morimoto–Ukai–Xu–Yang);
* `setLIntegral_kernel_mul_comp_postVelStar`: the mirror change `v⋆ ↦ v⋆'` at fixed `v, σ`;
* `setIntegral_comp_postVel_zero`, `setIntegral_kernel_smul_comp_postVel_zero`,
  `setIntegral_kernel_smul_comp_postVel`: Bochner forms (no integrability needed).
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-! ### Algebraic identities -/

/-- `postVel ξ 0 σ = (ξ + |ξ|σ)/2` (Bobylev's `ξ⁺`). -/
theorem postVel_zero (ξ σ : Vel d) : postVel ξ 0 σ = (1 / 2 : ℝ) • (ξ + ‖ξ‖ • σ) := by
  simp only [postVel, add_zero, sub_zero]
  module

/-- `postVelStar ξ 0 σ = (ξ − |ξ|σ)/2` (Bobylev's `ξ⁻`). -/
theorem postVelStar_zero (ξ σ : Vel d) :
    postVelStar ξ 0 σ = (1 / 2 : ℝ) • (ξ - ‖ξ‖ • σ) := by
  simp only [postVelStar, add_zero, sub_zero]
  module

/-- `v' − v = (|v − v⋆|σ − (v − v⋆))/2`. -/
theorem postVel_sub_self (v vs σ : Vel d) :
    postVel v vs σ - v = (1 / 2 : ℝ) • (‖v - vs‖ • σ - (v - vs)) := by
  simp only [postVel]
  module

/-- `v' − v = −(v − v⋆)⁻`, in terms of Bobylev's `ξ⁻` at `ξ = v − v⋆`. -/
theorem postVel_sub_self_eq_neg (v vs σ : Vel d) :
    postVel v vs σ - v = -postVelStar (v - vs) 0 σ := by
  simp only [postVel, postVelStar, add_zero, sub_zero]
  module

/-- `v⋆' − v⋆ = −(v' − v)`. -/
theorem postVelStar_sub_self (v vs σ : Vel d) :
    postVelStar v vs σ - vs = -(postVel v vs σ - v) := by
  simp only [postVel, postVelStar]
  module

/-- `v − v⋆' = ((v − v⋆) + |v − v⋆|σ)/2`. -/
theorem sub_postVelStar (v vs σ : Vel d) : v - postVelStar v vs σ = postVel (v - vs) 0 σ := by
  simp only [postVel, postVelStar, add_zero, sub_zero]
  module

/-- `v' − v⋆ = ((v − v⋆) + |v − v⋆|σ)/2`. -/
theorem postVel_sub (v vs σ : Vel d) : postVel v vs σ - vs = postVel (v - vs) 0 σ := by
  simp only [postVel, add_zero, sub_zero]
  module

variable {σ : Vel d}

/-- `|ξ⁺|² = |ξ|(|ξ| + ⟪ξ, σ⟫)/2`, i.e. `|ξ⁺| = |ξ| cos(θ/2)`. -/
theorem norm_postVel_zero_sq (ξ : Vel d) (hσ : ‖σ‖ = 1) :
    ‖postVel ξ 0 σ‖ ^ 2 = ‖ξ‖ * (‖ξ‖ + ⟪ξ, σ⟫) / 2 := by
  rw [postVel_zero, norm_smul, mul_pow, norm_add_sq_real, norm_smul, real_inner_smul_right,
    norm_norm, hσ]
  norm_num
  ring

/-- On the forward hemisphere, the Bobylev plus vector has norm at least
half the input norm. -/
theorem half_norm_le_norm_postVel_zero {u σ : Vel d} (hσ : ‖σ‖ = 1)
    (hf : 0 ≤ ⟪u, σ⟫) : ‖u‖ / 2 ≤ ‖postVel u 0 σ‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_postVel_zero_sq u hσ]
  nlinarith [mul_nonneg (norm_nonneg u) hf, sq_nonneg ‖u‖]

/-- The plus vector has norm at most the input norm for any unit direction. -/
theorem norm_postVel_zero_le {u σ : Vel d} (hσ : ‖σ‖ = 1) :
    ‖postVel u 0 σ‖ ≤ ‖u‖ := by
  rw [postVel_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have h := norm_add_le u (‖u‖ • σ)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ, mul_one] at h
  linarith

/-- `|ξ⁻|² = |ξ|(|ξ| − ⟪ξ, σ⟫)/2`, i.e. `|ξ⁻| = |ξ| sin(θ/2)`. -/
theorem norm_postVelStar_zero_sq (ξ : Vel d) (hσ : ‖σ‖ = 1) :
    ‖postVelStar ξ 0 σ‖ ^ 2 = ‖ξ‖ * (‖ξ‖ - ⟪ξ, σ⟫) / 2 := by
  rw [postVelStar_zero, norm_smul, mul_pow, norm_sub_sq_real, norm_smul, real_inner_smul_right,
    norm_norm, hσ]
  norm_num
  ring

/-- `⟪ξ⁺, σ⟫ = (|ξ| + ⟪ξ, σ⟫)/2`. -/
theorem inner_postVel_zero_left (ξ : Vel d) (hσ : ‖σ‖ = 1) :
    ⟪postVel ξ 0 σ, σ⟫ = (‖ξ‖ + ⟪ξ, σ⟫) / 2 := by
  rw [postVel_zero, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hσ]
  ring

/-- `ξ⁺ ⊥ ξ⁻`. -/
theorem inner_postVel_zero_postVelStar_zero (ξ : Vel d) (hσ : ‖σ‖ = 1) :
    ⟪postVel ξ 0 σ, postVelStar ξ 0 σ⟫ = 0 := by
  rw [postVel_zero, postVelStar_zero, real_inner_smul_left, real_inner_smul_right,
    (real_inner_add_sub_eq_zero_iff _ _).2 (by rw [norm_smul, norm_norm, hσ, mul_one])]
  ring

/-- `|v' − v|² = (|u|² − |u|⟪u, σ⟫)/2` with `u = v − v⋆`, i.e. `|v' − v| = |u| sin(θ/2)`. -/
theorem norm_postVel_sub_self_sq (v vs : Vel d) (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ - v‖ ^ 2 = (‖v - vs‖ ^ 2 - ‖v - vs‖ * ⟪v - vs, σ⟫) / 2 := by
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq _ hσ]
  ring

/-- `⟪v', ξ⟫ = (⟪v + v⋆, ξ⟫ + |v − v⋆|⟪σ, ξ⟫)/2`. -/
theorem inner_postVel (v vs σ ξ : Vel d) :
    ⟪postVel v vs σ, ξ⟫ = (⟪v + vs, ξ⟫ + ‖v - vs‖ * ⟪σ, ξ⟫) / 2 := by
  rw [postVel, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- `⟪v⋆', ξ⟫ = (⟪v + v⋆, ξ⟫ − |v − v⋆|⟪σ, ξ⟫)/2`. -/
theorem inner_postVelStar (v vs σ ξ : Vel d) :
    ⟪postVelStar v vs σ, ξ⟫ = (⟪v + vs, ξ⟫ - ‖v - vs‖ * ⟪σ, ξ⟫) / 2 := by
  rw [postVelStar, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- The phase identity behind Bobylev's formula:
`⟪v, ξ⁺⟫ + ⟪v⋆, ξ⁻⟫ = (⟪v + v⋆, ξ⟫ + |ξ|⟪σ, v − v⋆⟫)/2`; compare `inner_postVel`, which is the
same expression with the roles of `ξ̂` and `(v − v⋆)/|v − v⋆|` exchanged. -/
theorem inner_postVel_zero_add_inner_postVelStar_zero (v vs ξ σ : Vel d) :
    ⟪v, postVel ξ 0 σ⟫ + ⟪vs, postVelStar ξ 0 σ⟫ =
      (⟪v + vs, ξ⟫ + ‖ξ‖ * ⟪σ, v - vs⟫) / 2 := by
  rw [postVel_zero, postVelStar_zero]
  simp only [real_inner_smul_right, inner_add_right, inner_sub_right, inner_add_left]
  rw [real_inner_comm σ v, real_inner_comm σ vs]
  ring

/-! ### The deviation angle `cos θ = ⟪ẑ, σ⟫` -/

/-- `cos θ = ⟪z, σ⟫/|z| = ⟪ẑ, σ⟫` (both `0` at `z = 0`). -/
theorem inner_div_norm_eq_inner_inv_smul (z w : Vel d) : ⟪z, w⟫ / ‖z‖ = ⟪‖z‖⁻¹ • z, w⟫ := by
  rw [real_inner_smul_left, div_eq_inv_mul]

/-- If `‖σ‖ = 1`, then `1 - ⟪z, σ⟫ / ‖z‖` is nonnegative. -/
theorem one_sub_inner_div_norm_nonneg (z : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) :
    0 ≤ 1 - ⟪z, σ⟫ / ‖z‖ := by
  linarith [(abs_le.1 (PDEResLib.abs_inner_div_norm_le_one z hσ)).2]

/-- `|v′ − v|² = |z⁻|² = |z|²(1 − cos θ)/2` for `z = v − v⋆`. -/
theorem norm_postVelStar_zero_sq_eq (z : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) :
    ‖postVelStar z 0 σ‖ ^ 2 = ‖z‖ ^ 2 * (1 - ⟪z, σ⟫ / ‖z‖) / 2 := by
  rw [norm_postVelStar_zero_sq z hσ]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  field_simp

/-- `|v′ − v| = |z⁻| ≤ |z|`. -/
theorem norm_postVelStar_zero_le (z : Vel d) {σ : Vel d} (hσ : ‖σ‖ = 1) :
    ‖postVelStar z 0 σ‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_postVelStar_zero_sq z hσ]
  nlinarith [abs_le.1 ((abs_real_inner_le_norm z σ).trans_eq (by rw [hσ, mul_one])),
    norm_nonneg z]

/-- The angle between the incoming relative velocity and the scattering direction. -/
def deviationAngle (z σ : Vel d) : ℝ := Real.arccos (⟪z, σ⟫ / ‖z‖)

section DeviationAngle

open Metric PDEResLib

/-- Integrating an angular function around a nonzero axis reduces to the polar angle. -/
theorem lintegral_deviationAngle (hd : 2 ≤ d) {z : Vel d} (hr : 0 < ‖z‖)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ σ : sphere (0 : Vel d) 1, F (deviationAngle z σ) ∂sphereMeasure d) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ (d - 2)) * F θ := by
  let e : Vel d := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have h (σ : sphere (0 : Vel d) 1) : deviationAngle z σ = Real.arccos ⟪e, σ⟫ := by
    unfold deviationAngle e
    rw [real_inner_smul_left, div_eq_mul_inv, mul_comm]
  simp_rw [h]
  have hd' : 2 ≤ Module.finrank ℝ (Vel d) := by simpa using hd
  change (∫⁻ σ : sphere (0 : Vel d) 1, (F ∘ Real.arccos) ⟪e, σ⟫
    ∂(volume : Measure (Vel d)).toSphere) = _
  rw [lintegral_toSphere_comp_inner hd' he (hF.comp Real.continuous_arccos.measurable),
    finrank_euclideanSpace_fin]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  simp only [Function.comp_apply, Real.arccos_cos hθ.1.le hθ.2.le]

end DeviationAngle

/-! ### The map `u ↦ (u + |u|σ)/2`: half-angle relations and inverse -/

/-- Half-angle formula: for `w = (u + |u|σ)/2`, `⟪ŵ, σ⟫² = (1 + ⟪û, σ⟫)/2`, i.e.
`⟪ŵ, σ⟫ = cos(θ/2)` where `cos θ = ⟪û, σ⟫` (ADVW p. 337). -/
theorem inner_div_norm_postVel_zero_sq {u : Vel d} (hσ : ‖σ‖ = 1) (hu : u ≠ 0) :
    (⟪postVel u 0 σ, σ⟫ / ‖postVel u 0 σ‖) ^ 2 = (1 + ⟪u, σ⟫ / ‖u‖) / 2 := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [div_pow, norm_postVel_zero_sq _ hσ, inner_postVel_zero_left _ hσ]
  rcases eq_or_ne (‖u‖ + ⟪u, σ⟫) 0 with h | h
  · rw [h, eq_neg_of_add_eq_zero_right h]
    field_simp
    ring
  · field_simp

/-- `cos θ = 2⟪ŵ, σ⟫² − 1` for `w = (u + |u|σ)/2` (ADVW p. 338). -/
theorem two_mul_inner_div_norm_postVel_zero_sq_sub_one {u : Vel d} (hσ : ‖σ‖ = 1)
    (hu : u ≠ 0) : 2 * (⟪postVel u 0 σ, σ⟫ / ‖postVel u 0 σ‖) ^ 2 - 1 = ⟪u, σ⟫ / ‖u‖ := by
  rw [inner_div_norm_postVel_zero_sq hσ hu]
  ring

/-- `|u| = |w|/⟪ŵ, σ⟫` for `w = (u + |u|σ)/2 ≠ 0` (ADVW p. 337). -/
theorem norm_postVel_zero_div_inner_div_norm {u : Vel d} (hσ : ‖σ‖ = 1)
    (hu : ‖u‖ + ⟪u, σ⟫ ≠ 0) :
    ‖postVel u 0 σ‖ / (⟪postVel u 0 σ, σ⟫ / ‖postVel u 0 σ‖) = ‖u‖ := by
  rw [div_div_eq_mul_div, ← sq, norm_postVel_zero_sq _ hσ, inner_postVel_zero_left _ hσ]
  field_simp

/-- The inverse of `u ↦ w = (u + |u|σ)/2`: `u = 2w − (|w|²/⟪w, σ⟫)σ`. -/
theorem two_smul_sub_postVel_zero {u : Vel d} (hσ : ‖σ‖ = 1) (hu : ‖u‖ + ⟪u, σ⟫ ≠ 0) :
    (2 : ℝ) • postVel u 0 σ - (‖postVel u 0 σ‖ ^ 2 / ⟪postVel u 0 σ, σ⟫) • σ = u := by
  have h : ‖postVel u 0 σ‖ ^ 2 / ⟪postVel u 0 σ, σ⟫ = ‖u‖ := by
    rw [norm_postVel_zero_sq _ hσ, inner_postVel_zero_left _ hσ]
    field_simp
  rw [h, postVel_zero]
  module

/-- `⟪ŵ, σ⟫ > 1/√2` iff `⟪w, σ⟫ > 0` and `|w|² < 2⟪w, σ⟫²`. -/
theorem one_div_sqrt_two_lt_inner_div_norm_iff {w : Vel d} :
    1 / √2 < ⟪w, σ⟫ / ‖w‖ ↔ 0 < ⟪w, σ⟫ ∧ ‖w‖ ^ 2 < 2 * ⟪w, σ⟫ ^ 2 := by
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt zero_le_two, one_pow]
  have hs : 0 < 1 / √2 := by positivity
  constructor
  · intro h
    have hw : 0 < ‖w‖ := by
      rcases (norm_nonneg w).eq_or_lt with h0 | h0
      · rw [← h0, div_zero] at h
        exact absurd h hs.le.not_gt
      · exact h0
    have hpos : 0 < ⟪w, σ⟫ := by
      have := (div_pos_iff_of_pos_right hw).1 (hs.trans h)
      exact this
    refine ⟨hpos, ?_⟩
    have hsq := pow_lt_pow_left₀ h hs.le two_ne_zero
    rw [h2, div_pow, lt_div_iff₀ (by positivity)] at hsq
    linarith
  · rintro ⟨hpos, hlt⟩
    have hw : 0 < ‖w‖ := norm_pos_iff.2 (by rintro rfl; simp at hpos)
    refine (pow_lt_pow_iff_left₀ hs.le (by positivity) two_ne_zero).1 ?_
    rw [h2, div_pow, lt_div_iff₀ (by positivity)]
    linarith

/-- The map `u ↦ (u + |u|σ)/2` sends `{⟪u, σ⟫ > 0}` onto `{⟪ŵ, σ⟫ > 1/√2}` (ADVW p. 337). -/
theorem image_postVel_zero (hσ : ‖σ‖ = 1) :
    (fun u => postVel u 0 σ) '' {u : Vel d | 0 < ⟪u, σ⟫} =
      {w : Vel d | 1 / √2 < ⟪w, σ⟫ / ‖w‖} := by
  ext w
  simp only [mem_image, mem_setOf_eq, one_div_sqrt_two_lt_inner_div_norm_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hn : ⟪u, σ⟫ ≤ ‖u‖ := real_inner_le_norm u σ |>.trans_eq (by rw [hσ, mul_one])
    rw [norm_postVel_zero_sq _ hσ, inner_postVel_zero_left _ hσ]
    constructor <;> nlinarith
  · rintro ⟨hpos, hlt⟩
    set r := ‖w‖ ^ 2 / ⟪w, σ⟫ with hr
    have hra : r * ⟪w, σ⟫ = ‖w‖ ^ 2 := div_mul_cancel₀ _ hpos.ne'
    have hσσ : ⟪σ, σ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hσ, one_pow]
    have hinner : ⟪(2 : ℝ) • w - r • σ, σ⟫ = 2 * ⟪w, σ⟫ - r := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hσσ, mul_one]
    have hr0 : 0 ≤ r := div_nonneg (sq_nonneg _) hpos.le
    have hnorm : ‖(2 : ℝ) • w - r • σ‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr0, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, hσ, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_two, abs_of_nonneg hr0]
      linear_combination (-4 : ℝ) * hra
    refine ⟨(2 : ℝ) • w - r • σ, ?_, ?_⟩
    · rw [hinner]
      have : r * ⟪w, σ⟫ < 2 * ⟪w, σ⟫ * ⟪w, σ⟫ := by nlinarith
      nlinarith
    · rw [postVel_zero, hnorm]
      module

/-- `u ↦ (u + |u|σ)/2` is injective on `{|u| + ⟪u, σ⟫ ≠ 0}` (the complement of the ray `−ℝ₊σ`). -/
theorem injOn_postVel_zero (hσ : ‖σ‖ = 1) :
    InjOn (fun u => postVel u 0 σ) {u : Vel d | ‖u‖ + ⟪u, σ⟫ ≠ 0} := by
  intro u hu u' hu' h
  rw [← two_smul_sub_postVel_zero hσ hu, ← two_smul_sub_postVel_zero hσ hu']
  simp only at h
  rw [h]

/-! ### The Jacobian -/

/-- The derivative of `u ↦ (u + |u|σ)/2` at `u ≠ 0` is `h ↦ (h + ⟪û, h⟫σ)/2`. -/
theorem hasFDerivAt_postVel_zero {u : Vel d} (σ : Vel d) (hu : u ≠ 0) :
    HasFDerivAt (fun x => postVel x 0 σ)
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Vel d) +
        (‖u‖⁻¹ • innerSL ℝ u).smulRight σ)) u := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnorm : HasFDerivAt (fun x : Vel d => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
    have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.sqrt (by positivity)
    simp only [sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext x
    simp
    field_simp
  have hf : (fun x => postVel x 0 σ) = fun x => (1 / 2 : ℝ) • (id x + ‖x‖ • σ) :=
    funext fun x => postVel_zero x σ
  rw [hf]
  exact ((hasFDerivAt_id u).add (hnorm.smul_const σ)).const_smul (1 / 2 : ℝ)

/-- The Jacobian determinant of `u ↦ (u + |u|σ)/2` is `2^{−d}(1 + ⟪û, σ⟫)`
(ADVW p. 337: `|dv'/dv| = |I/2 + k ⊗ σ/2| = 2^{−N}(1 + k · σ)`). -/
theorem det_fderiv_postVel_zero {u : Vel d} (σ : Vel d) (hu : u ≠ 0) :
    (fderiv ℝ (fun x => postVel x 0 σ) u).det = (1 / 2) ^ d * (1 + ⟪u, σ⟫ / ‖u‖) := by
  rw [(hasFDerivAt_postVel_zero σ hu).fderiv]
  have h : ((ContinuousLinearMap.id ℝ (Vel d) + (‖u‖⁻¹ • innerSL ℝ u).smulRight σ :
      Vel d →L[ℝ] Vel d) : Vel d →ₗ[ℝ] Vel d) =
      LinearMap.transvection ((‖u‖⁻¹ • innerSL ℝ u : Vel d →L[ℝ] ℝ) : Vel d →ₗ[ℝ] ℝ) σ := by
    ext x
    simp [LinearMap.transvection.apply]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, h,
    LinearMap.transvection.det, finrank_euclideanSpace_fin]
  simp [div_eq_inv_mul]

/-! ### The change of variables -/

/-- `{u : Vel d | 0 < ⟪u, σ⟫}` is measurable. -/
private theorem measurableSet_inner_pos (σ : Vel d) : MeasurableSet {u : Vel d | 0 < ⟪u, σ⟫} :=
  (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet

/-- **Change of variables** `w = (u + |u|σ)/2` on `{⟪u, σ⟫ > 0}`:
`∫_{⟪u,σ⟫>0} F((u + |u|σ)/2) du = ∫_{⟪ŵ,σ⟫>1/√2} 2^{d−1}⟪ŵ, σ⟫^{−2} F(w) dw`
(ADVW p. 337, Jacobian `(k' · σ)²/2^{N−1}`). No measurability is needed. -/
theorem setLIntegral_comp_postVel_zero (hσ : ‖σ‖ = 1) (F : Vel d → ℝ≥0∞) :
    ∫⁻ u in {u : Vel d | 0 < ⟪u, σ⟫}, F (postVel u 0 σ) =
      ∫⁻ w in {w : Vel d | 1 / √2 < ⟪w, σ⟫ / ‖w‖},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) * F w := by
  have hd : d ≠ 0 := by
    rintro rfl
    have : σ = 0 := Subsingleton.elim _ _
    simp [this] at hσ
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hne : ∀ u ∈ {u : Vel (n + 1) | 0 < ⟪u, σ⟫}, u ≠ 0 := by
    rintro u hu rfl
    simp at hu
  rw [← image_postVel_zero hσ, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_inner_pos σ)
    (fun u hu => (hasFDerivAt_postVel_zero σ (hne u hu)).differentiableAt.hasFDerivAt
      |>.hasFDerivWithinAt)
    ((injOn_postVel_zero hσ).mono fun u (hu : 0 < ⟪u, σ⟫) => by
      have := real_inner_le_norm u σ
      rw [hσ, mul_one] at this
      show ‖u‖ + ⟪u, σ⟫ ≠ 0
      linarith)]
  refine setLIntegral_congr_fun (measurableSet_inner_pos σ) fun u hu => ?_
  have hu0 := hne u hu
  have hc : 0 < ⟪u, σ⟫ / ‖u‖ := div_pos hu (norm_pos_iff.2 hu0)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), det_fderiv_postVel_zero σ hu0,
    inner_div_norm_postVel_zero_sq hσ hu0, abs_of_pos (by positivity)]
  convert (one_mul _).symm
  have hn : ‖u‖ + ⟪u, σ⟫ ≠ 0 := by
    have : 0 < ⟪u, σ⟫ := hu
    have := norm_nonneg u
    linarith
  rw [ENNReal.ofReal_eq_one, Nat.add_sub_cancel, pow_succ]
  field_simp
  rw [← mul_pow]
  norm_num

/-- **Change of variables with a kernel** `B(|u|, cos θ)`, `cos θ = ⟪û, σ⟫`: in the variable
`w = (u + |u|σ)/2`, `|u| = |w|/⟪ŵ, σ⟫` and `cos θ = 2⟪ŵ, σ⟫² − 1` (ADVW pp. 337–338). -/
theorem setLIntegral_kernel_mul_comp_postVel_zero (hσ : ‖σ‖ = 1) (B : ℝ → ℝ → ℝ≥0∞)
    (F : Vel d → ℝ≥0∞) :
    ∫⁻ u in {u : Vel d | 0 < ⟪u, σ⟫}, B ‖u‖ (⟪u, σ⟫ / ‖u‖) * F (postVel u 0 σ) =
      ∫⁻ w in {w : Vel d | 1 / √2 < ⟪w, σ⟫ / ‖w‖},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) *
          (B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) * F w) := by
  refine Eq.trans ?_ (setLIntegral_comp_postVel_zero hσ
    fun w => B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) * F w)
  refine setLIntegral_congr_fun (measurableSet_inner_pos σ) fun u (hu : 0 < ⟪u, σ⟫) => ?_
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hn : ‖u‖ + ⟪u, σ⟫ ≠ 0 := by
    have := norm_nonneg u
    linarith
  rw [norm_postVel_zero_div_inner_div_norm hσ hn,
    two_mul_inner_div_norm_postVel_zero_sq_sub_one hσ hu0]

/-- **The change of variables `v ↦ v'`** at fixed `v⋆, σ` (ADVW, proof of Lemma 1, p. 337; the
"regular change of variables" of AMUXY), on the forward hemisphere `cos θ > 0`:
`∫_{cos θ>0} B(|v − v⋆|, cos θ) F(v') dv =
  ∫_{k'·σ>1/√2} 2^{d−1}(k'·σ)^{−2} B(|v' − v⋆|/(k'·σ), 2(k'·σ)² − 1) F(v') dv'`,
with `k' = (v' − v⋆)/|v' − v⋆|`. -/
theorem setLIntegral_kernel_mul_comp_postVel (hσ : ‖σ‖ = 1) (vs : Vel d) (B : ℝ → ℝ → ℝ≥0∞)
    (F : Vel d → ℝ≥0∞) :
    ∫⁻ v in {v : Vel d | 0 < ⟪v - vs, σ⟫},
        B ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F (postVel v vs σ) =
      ∫⁻ v in {v : Vel d | 1 / √2 < ⟪v - vs, σ⟫ / ‖v - vs‖},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2) *
          (B (‖v - vs‖ / (⟪v - vs, σ⟫ / ‖v - vs‖)) (2 * (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2 - 1) *
            F v) := by
  have hmp := measurePreserving_sub_right (volume : Measure (Vel d)) vs
  have he := measurableEmbedding_subRight vs
  have h1 := hmp.setLIntegral_comp_preimage_emb he
    (fun u => B ‖u‖ (⟪u, σ⟫ / ‖u‖) * F (vs + postVel u 0 σ)) {u | 0 < ⟪u, σ⟫}
  have h2 := hmp.setLIntegral_comp_preimage_emb he
    (fun w => ENNReal.ofReal (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) *
      (B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) * F (vs + w)))
    {w | 1 / √2 < ⟪w, σ⟫ / ‖w‖}
  simp only [preimage_setOf_eq, add_sub_cancel] at h1 h2
  rw [h2, ← setLIntegral_kernel_mul_comp_postVel_zero hσ B (fun w => F (vs + w)), ← h1]
  refine lintegral_congr fun v => ?_
  rw [← postVel_sub, add_sub_cancel]

/-- **The mirror change of variables `v⋆ ↦ v⋆'`** at fixed `v, σ`, on `cos θ > 0`:
`∫_{cos θ>0} B(|v − v⋆|, cos θ) F(v⋆') dv⋆ =
  ∫_{k'·σ>1/√2} 2^{d−1}(k'·σ)^{−2} B(|v − v⋆'|/(k'·σ), 2(k'·σ)² − 1) F(v⋆') dv⋆'`,
with `k' = (v − v⋆')/|v − v⋆'|`. -/
theorem setLIntegral_kernel_mul_comp_postVelStar (hσ : ‖σ‖ = 1) (v : Vel d)
    (B : ℝ → ℝ → ℝ≥0∞) (F : Vel d → ℝ≥0∞) :
    ∫⁻ vs in {vs : Vel d | 0 < ⟪v - vs, σ⟫},
        B ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F (postVelStar v vs σ) =
      ∫⁻ vs in {vs : Vel d | 1 / √2 < ⟪v - vs, σ⟫ / ‖v - vs‖},
        ENNReal.ofReal (2 ^ (d - 1) / (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2) *
          (B (‖v - vs‖ / (⟪v - vs, σ⟫ / ‖v - vs‖)) (2 * (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2 - 1) *
            F vs) := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Vel d)) v
  have he := measurableEmbedding_subLeft v
  have h1 := hmp.setLIntegral_comp_preimage_emb he
    (fun u => B ‖u‖ (⟪u, σ⟫ / ‖u‖) * F (v - postVel u 0 σ)) {u | 0 < ⟪u, σ⟫}
  have h2 := hmp.setLIntegral_comp_preimage_emb he
    (fun w => ENNReal.ofReal (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) *
      (B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) * F (v - w)))
    {w | 1 / √2 < ⟪w, σ⟫ / ‖w‖}
  simp only [preimage_setOf_eq, sub_sub_cancel] at h1 h2
  rw [h2, ← setLIntegral_kernel_mul_comp_postVel_zero hσ B (fun w => F (v - w)), ← h1]
  refine lintegral_congr fun vs => ?_
  rw [← sub_postVelStar, sub_sub_cancel]

/-! ### Bochner forms of the change of variables -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Change of variables** `w = (u + |u|σ)/2` on `{⟪u, σ⟫ > 0}`, Bochner form of
`setLIntegral_comp_postVel_zero`: `∫_{⟪u,σ⟫>0} F((u + |u|σ)/2) du =
∫_{⟪ŵ,σ⟫>1/√2} 2^{d−1}⟪ŵ, σ⟫^{−2} F(w) dw`. No integrability is needed. -/
theorem setIntegral_comp_postVel_zero (hσ : ‖σ‖ = 1) (F : Vel d → G) :
    ∫ u in {u : Vel d | 0 < ⟪u, σ⟫}, F (postVel u 0 σ) =
      ∫ w in {w : Vel d | 1 / √2 < ⟪w, σ⟫ / ‖w‖}, (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) • F w := by
  have hd : d ≠ 0 := by
    rintro rfl
    have : σ = 0 := Subsingleton.elim _ _
    simp [this] at hσ
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hne : ∀ u ∈ {u : Vel (n + 1) | 0 < ⟪u, σ⟫}, u ≠ 0 := by
    rintro u hu rfl
    simp at hu
  rw [← image_postVel_zero hσ, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_inner_pos σ)
    (fun u hu => (hasFDerivAt_postVel_zero σ (hne u hu)).differentiableAt.hasFDerivAt
      |>.hasFDerivWithinAt)
    ((injOn_postVel_zero hσ).mono fun u (hu : 0 < ⟪u, σ⟫) => by
      have := real_inner_le_norm u σ
      rw [hσ, mul_one] at this
      show ‖u‖ + ⟪u, σ⟫ ≠ 0
      linarith)]
  refine setIntegral_congr_fun (measurableSet_inner_pos σ) fun u hu => ?_
  have hu0 := hne u hu
  have hc : 0 < ⟪u, σ⟫ / ‖u‖ := div_pos hu (norm_pos_iff.2 hu0)
  rw [smul_smul, det_fderiv_postVel_zero σ hu0, inner_div_norm_postVel_zero_sq hσ hu0,
    abs_of_pos (by positivity)]
  convert (one_smul ℝ _).symm
  have hn : ‖u‖ + ⟪u, σ⟫ ≠ 0 := by
    have : 0 < ⟪u, σ⟫ := hu
    have := norm_nonneg u
    linarith
  have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp
  linear_combination h2

/-- **Change of variables with a kernel**, Bochner form of
`setLIntegral_kernel_mul_comp_postVel_zero`. -/
theorem setIntegral_kernel_smul_comp_postVel_zero (hσ : ‖σ‖ = 1) (B : ℝ → ℝ → ℝ)
    (F : Vel d → G) :
    ∫ u in {u : Vel d | 0 < ⟪u, σ⟫}, B ‖u‖ (⟪u, σ⟫ / ‖u‖) • F (postVel u 0 σ) =
      ∫ w in {w : Vel d | 1 / √2 < ⟪w, σ⟫ / ‖w‖},
        (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) •
          (B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) • F w) := by
  refine Eq.trans ?_ (setIntegral_comp_postVel_zero hσ
    fun w => B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) • F w)
  refine setIntegral_congr_fun (measurableSet_inner_pos σ) fun u (hu : 0 < ⟪u, σ⟫) => ?_
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hn : ‖u‖ + ⟪u, σ⟫ ≠ 0 := by
    have := norm_nonneg u
    linarith
  rw [norm_postVel_zero_div_inner_div_norm hσ hn,
    two_mul_inner_div_norm_postVel_zero_sq_sub_one hσ hu0]

/-- **The change of variables `v ↦ v'`** at fixed `v⋆, σ`, Bochner form of
`setLIntegral_kernel_mul_comp_postVel` (ADVW, proof of Lemma 1, p. 337). -/
theorem setIntegral_kernel_smul_comp_postVel (hσ : ‖σ‖ = 1) (vs : Vel d) (B : ℝ → ℝ → ℝ)
    (F : Vel d → G) :
    ∫ v in {v : Vel d | 0 < ⟪v - vs, σ⟫},
        B ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) • F (postVel v vs σ) =
      ∫ v in {v : Vel d | 1 / √2 < ⟪v - vs, σ⟫ / ‖v - vs‖},
        (2 ^ (d - 1) / (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2) •
          (B (‖v - vs‖ / (⟪v - vs, σ⟫ / ‖v - vs‖)) (2 * (⟪v - vs, σ⟫ / ‖v - vs‖) ^ 2 - 1) •
            F v) := by
  have hmp := measurePreserving_sub_right (volume : Measure (Vel d)) vs
  have he := measurableEmbedding_subRight vs
  have h1 := hmp.setIntegral_preimage_emb he
    (fun u => B ‖u‖ (⟪u, σ⟫ / ‖u‖) • F (vs + postVel u 0 σ)) {u | 0 < ⟪u, σ⟫}
  have h2 := hmp.setIntegral_preimage_emb he
    (fun w => (2 ^ (d - 1) / (⟪w, σ⟫ / ‖w‖) ^ 2) •
      (B (‖w‖ / (⟪w, σ⟫ / ‖w‖)) (2 * (⟪w, σ⟫ / ‖w‖) ^ 2 - 1) • F (vs + w)))
    {w | 1 / √2 < ⟪w, σ⟫ / ‖w‖}
  simp only [preimage_setOf_eq, add_sub_cancel] at h1 h2
  rw [h2, ← setIntegral_kernel_smul_comp_postVel_zero hσ B (fun w => F (vs + w)), ← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← postVel_sub, add_sub_cancel]

end KineticTheory.Boltzmann

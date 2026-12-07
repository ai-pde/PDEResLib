import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.Geometry
import PDEResearchLib.KineticTheory.Boltzmann.CollisionGeometry.SmulAddNormSmul

/-!
# The segment between `v` and `v'`: changes of variables `v ↦ κ(v)`

Taylor expansion along the segment between a velocity `v` and its post-collisional velocity
`v' = postVel v v⋆ σ` (fixed `v⋆, σ`) produces the points
`κ(v) = v + κ(v′ − v) = lineMap v v' κ` (He, *Sharp bounds for Boltzmann and Landau collision
operators*, Ann. Sci. ÉNS 2018, (2.12)) and `κ(v) = v′ + κ(v − v′) = lineMap v' v κ` (He (2.6)),
`κ ∈ [0, 1]`; He then changes variables `v ↦ κ(v)` at fixed `v⋆, σ` (proof of Lemma 2.1,
Steps 1.1–1.2, and Lemma 2.2). In the relative variable `u = v − v⋆` every such point is
`a u + b|u|σ` with `a, b ≥ 0`, `a + b = 1` (`PDEResLib.smulAddNormSmul`):

* (2.12): `a = 1 − κ/2`, `b = κ/2` (`lineMap_postVel_sub`);
* (2.6): `a = (1 + κ)/2`, `b = (1 − κ)/2` (`lineMap_postVel_left_sub`).

## Main statements

* `det_fderiv_lineMap_postVel`: He's (2.8) in dimension `d`,
  `|∂κ(v)/∂v| = (1 − κ/2)^{d−1}((1 − κ/2) + (κ/2)⟪û, σ⟫)` for the parametrization (2.12);
  `det_fderiv_lineMap_postVel_left`: `((1 + κ)/2)^{d−1}((1 + κ)/2 + ((1 − κ)/2)⟪û, σ⟫)` for
  (2.6). (2.8) as printed is the formula for (2.12), although it is quoted for the
  parametrization (2.6) of Step 1.1; the two differ by `κ ↦ 1 − κ`;
* `half_pow_le_det_fderiv_lineMap_postVel(_left)`: the Jacobian is `≥ 2^{−d}` on the forward
  hemisphere `⟪u, σ⟫ ≥ 0`, uniformly in `κ ∈ [0, 1]`;
* comparisons for every point `w` of the segment `[v, v']`: `|v′ − v⋆| ≤ |w − v⋆| ≤ |v − v⋆|`,
  `|v − v⋆|² ≤ 2|w − v⋆|²` on the forward hemisphere, `|w − v| ≤ |v′ − v|`
  (`|v' − v| = |v − v⋆| sin(θ/2)` is `norm_postVel_sub_self_sq` in `Boltzmann/Geometry`);
* He's angle comparison behind (2.9), `θ/2 ≤ θ̃ ≤ θ` for `cos θ̃ = ⟪(w − v⋆)^, σ⟫`, every `σ`
  (`arccos_inner_div_norm_mem_Icc_of_mem_segment_postVel`), and the deviation in the new variable,
  `|w − v⋆| sin(θ̃/2) ≤ |v′ − v| ≤ 2√2 |w − v⋆| sin(θ̃/2)` (the second on the forward hemisphere;
  `norm_sub_sq_mul_one_sub_le_of_mem_segment_postVel`,
  `norm_postVel_sub_self_sq_le_of_mem_segment`);
* changes of variables at fixed `v⋆, σ`: `lintegral_jacobian_mul_lineMap_postVel_eq` (exact,
  integrand depending on `v` and `κ(v)`, `κ ∈ [0, 1)`), its Bochner form
  `integral_jacobian_smul_lineMap_postVel_eq`, and the inequalities He uses:
  `lintegral_comp_lineMap_postVel_le(_left)` (`κ ∈ [0, 1]`, open forward half-space),
  `lintegral_lineMap_postVel_le`, `lintegral_kernel_mul_comp_lineMap_postVel_le`;
* the `κ`-integrated forms `lintegral_Icc_lintegral_comp_lineMap_postVel_le`,
  `lintegral_Icc_lintegral_lineMap_postVel_le`, the swapped form
  `lintegral_lintegral_Icc_comp_lineMap_postVel_le`, and joint measurability in `(κ, v)`.

The changes of variables in the relative variable `u` are the generic statements of
`Toolkit/Calculus/Integration/SmulAddNormSmul` on `Vel d`.
-/

open MeasureTheory Set AffineMap PDEResLib Real
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ} {v vs σ : Vel d} {κ : ℝ}

/-! ### The two parametrizations in the relative variable -/

/-- `v′ − v⋆ = (u + |u|σ)/2` with `u = v − v⋆`. -/
theorem postVel_sub_eq_smulAddNormSmul (v vs σ : Vel d) :
    postVel v vs σ - vs = smulAddNormSmul (1 / 2) (1 / 2) σ (v - vs) := by
  simp only [postVel, smulAddNormSmul]
  module

/-- He (2.12): `κ(v) = v + κ(v′ − v)` satisfies `κ(v) − v⋆ = (1 − κ/2)u + (κ/2)|u|σ`. -/
theorem lineMap_postVel_sub (v vs σ : Vel d) (κ : ℝ) :
    lineMap v (postVel v vs σ) κ - vs = smulAddNormSmul (1 - κ / 2) (κ / 2) σ (v - vs) := by
  simp only [lineMap_apply_module', postVel, smulAddNormSmul]
  module

/-- He (2.6): `κ(v) = v′ + κ(v − v′)` satisfies
`κ(v) − v⋆ = ((1 + κ)/2)u + ((1 − κ)/2)|u|σ`. -/
theorem lineMap_postVel_left_sub (v vs σ : Vel d) (κ : ℝ) :
    lineMap (postVel v vs σ) v κ - vs =
      smulAddNormSmul ((1 + κ) / 2) ((1 - κ) / 2) σ (v - vs) := by
  rw [← lineMap_apply_one_sub, lineMap_postVel_sub]
  congr 1; ring

/-- The map `fun v => lineMap v (postVel v vs σ) κ` is given pointwise by `fun v => vs +
smulAddNormSmul (1 - κ / 2) (κ / 2) σ (v - vs)`. -/
private theorem lineMap_postVel_eq (vs σ : Vel d) (κ : ℝ) :
    (fun v => lineMap v (postVel v vs σ) κ) =
      fun v => vs + smulAddNormSmul (1 - κ / 2) (κ / 2) σ (v - vs) :=
  funext fun v => by rw [← lineMap_postVel_sub, add_sub_cancel]

/-- The map `fun v => lineMap (postVel v vs σ) v κ` is given pointwise by `fun v => vs +
smulAddNormSmul ((1 + κ) / 2) ((1 - κ) / 2) σ (v - vs)`. -/
private theorem lineMap_postVel_left_eq (vs σ : Vel d) (κ : ℝ) :
    (fun v => lineMap (postVel v vs σ) v κ) =
      fun v => vs + smulAddNormSmul ((1 + κ) / 2) ((1 - κ) / 2) σ (v - vs) :=
  funext fun v => by rw [← lineMap_postVel_left_sub, add_sub_cancel]

/-! ### The Jacobian (2.8) -/

/-- **He (2.8)** for the parametrization (2.12) `κ(v) = v + κ(v′ − v)`, in dimension `d`:
`det ∂κ(v)/∂v = (1 − κ/2)^{d−1}((1 − κ/2) + (κ/2)⟪(v − v⋆)/|v − v⋆|, σ⟫)` (He: `d = 3`). -/
theorem det_fderiv_lineMap_postVel (hκ : κ ≠ 2) (hv : v ≠ vs) :
    (fderiv ℝ (fun v => lineMap v (postVel v vs σ) κ) v).det =
      (1 - κ / 2) ^ (d - 1) * ((1 - κ / 2) + κ / 2 * (⟪v - vs, σ⟫ / ‖v - vs‖)) := by
  rw [lineMap_postVel_eq, fderiv_const_add, fderiv_comp_sub,
    det_fderiv_smulAddNormSmul (by contrapose! hκ; linarith) _ _ (sub_ne_zero.2 hv),
    finrank_euclideanSpace_fin]

/-- The Jacobian for He's parametrization (2.6) `κ(v) = v′ + κ(v − v′)`:
`((1 + κ)/2)^{d−1}((1 + κ)/2 + ((1 − κ)/2)⟪(v − v⋆)/|v − v⋆|, σ⟫)`. This is (2.8) with
`κ ↦ 1 − κ`; (2.8) as printed belongs to (2.12). -/
theorem det_fderiv_lineMap_postVel_left (hκ : κ ≠ -1) (hv : v ≠ vs) :
    (fderiv ℝ (fun v => lineMap (postVel v vs σ) v κ) v).det =
      ((1 + κ) / 2) ^ (d - 1) * ((1 + κ) / 2 + (1 - κ) / 2 * (⟪v - vs, σ⟫ / ‖v - vs‖)) := by
  rw [lineMap_postVel_left_eq, fderiv_const_add, fderiv_comp_sub,
    det_fderiv_smulAddNormSmul (by contrapose! hκ; linarith) _ _ (sub_ne_zero.2 hv),
    finrank_euclideanSpace_fin]

/-- **Uniform Jacobian lower bound** for (2.12): `2^{−d} ≤ det ∂κ(v)/∂v` on the forward
hemisphere `⟪v − v⋆, σ⟫ ≥ 0`, for every `κ ∈ [0, 1]`. -/
theorem half_pow_le_det_fderiv_lineMap_postVel (hκ : κ ∈ Icc (0 : ℝ) 1) (hv : v ≠ vs)
    (hfw : 0 ≤ ⟪v - vs, σ⟫) :
    (1 / 2 : ℝ) ^ d ≤ (fderiv ℝ (fun v => lineMap v (postVel v vs σ) κ) v).det := by
  rw [lineMap_postVel_eq, fderiv_const_add, fderiv_comp_sub]
  refine le_trans ?_ (pow_finrank_le_det_fderiv_smulAddNormSmul (by linarith [hκ.2])
    (by linarith [hκ.1]) (sub_ne_zero.2 hv) hfw)
  rw [finrank_euclideanSpace_fin]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [hκ.2]) d

/-- **Uniform Jacobian lower bound** for (2.6): `2^{−d} ≤ det ∂κ(v)/∂v` on the forward
hemisphere, for every `κ ∈ [0, 1]`. -/
theorem half_pow_le_det_fderiv_lineMap_postVel_left (hκ : κ ∈ Icc (0 : ℝ) 1) (hv : v ≠ vs)
    (hfw : 0 ≤ ⟪v - vs, σ⟫) :
    (1 / 2 : ℝ) ^ d ≤ (fderiv ℝ (fun v => lineMap (postVel v vs σ) v κ) v).det := by
  rw [lineMap_postVel_left_eq, fderiv_const_add, fderiv_comp_sub]
  refine le_trans ?_ (pow_finrank_le_det_fderiv_smulAddNormSmul (by linarith [hκ.1])
    (by linarith [hκ.2]) (sub_ne_zero.2 hv) hfw)
  rw [finrank_euclideanSpace_fin]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [hκ.1]) d

/-! ### Comparisons along the segment `[v, v']` -/

/-- If `w ∈ segment ℝ v (postVel v vs σ)`, then there exists `κ ∈ Icc (0 : ℝ) 1` such that `w`
equals `lineMap v (postVel v vs σ) κ`. -/
private theorem exists_of_mem_segment {w : Vel d} (hw : w ∈ segment ℝ v (postVel v vs σ)) :
    ∃ κ ∈ Icc (0 : ℝ) 1, w = lineMap v (postVel v vs σ) κ := by
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨κ, hκ, rfl⟩ := hw
  exact ⟨κ, hκ, rfl⟩

/-- `|v′ − v⋆| ≤ |w − v⋆|` for every point `w` of the segment `[v, v′]` (`v′` is the point of
the segment closest to `v⋆`). -/
theorem norm_postVel_sub_le_of_mem_segment (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) : ‖postVel v vs σ - vs‖ ≤ ‖w - vs‖ := by
  obtain ⟨κ, -, rfl⟩ := exists_of_mem_segment hw
  rw [postVel_sub_eq_smulAddNormSmul, lineMap_postVel_sub]
  exact norm_smulAddNormSmul_half_le hσ (by ring) _

/-- `|w − v⋆| ≤ |v − v⋆|` for every point `w` of the segment `[v, v′]`, any `|σ| ≤ 1`. -/
theorem norm_sub_le_of_mem_segment_postVel (hσ : ‖σ‖ ≤ 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) : ‖w - vs‖ ≤ ‖v - vs‖ := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [lineMap_postVel_sub]
  exact norm_smulAddNormSmul_le_norm (by linarith [hκ.2]) (by linarith [hκ.1]) (by ring) hσ _

/-- `|v − v⋆|² ≤ 2|w − v⋆|²` for every point `w` of the segment `[v, v′]`, on the forward
hemisphere `⟪v − v⋆, σ⟫ ≥ 0` (He: `|v − v⋆| ∼ |u₂ − v⋆|`). -/
theorem norm_sub_sq_le_two_mul_of_mem_segment_postVel (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) (hfw : 0 ≤ ⟪v - vs, σ⟫) :
    ‖v - vs‖ ^ 2 ≤ 2 * ‖w - vs‖ ^ 2 := by
  obtain ⟨κ, -, rfl⟩ := exists_of_mem_segment hw
  rw [lineMap_postVel_sub]
  exact norm_sq_le_two_mul_norm_smulAddNormSmul_sq hσ (by ring) hfw

/-- `|w − v| ≤ |v′ − v|` for every point `w` of the segment `[v, v′]`. -/
theorem norm_sub_self_le_of_mem_segment_postVel {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) : ‖w - v‖ ≤ ‖postVel v vs σ - v‖ := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [lineMap_apply_module', add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hκ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hκ.2

/-! ### Angle comparison along the segment `[v, v']` (He (2.9)) -/

/-- `|v′ − v|² = |u|²(1 − cos θ)/2`, `u = v − v⋆`, `cos θ = ⟪û, σ⟫`. -/
private theorem norm_postVel_sub_self_sq_eq (hσ : ‖σ‖ = 1) :
    ‖postVel v vs σ - v‖ ^ 2 = ‖v - vs‖ ^ 2 * (1 - ⟪v - vs, σ⟫ / ‖v - vs‖) / 2 := by
  rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ]

/-- **He (2.9), `θ̃ ≤ θ`**: for every point `w` of the segment `[v, v′]` (the Taylor points of
(2.6) and (2.12)), `cos θ ≤ cos θ̃` with `cos θ = ⟪(v − v⋆)^, σ⟫`, `cos θ̃ = ⟪(w − v⋆)^, σ⟫`. -/
theorem inner_div_norm_le_inner_div_norm_of_mem_segment_postVel (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) :
    ⟪v - vs, σ⟫ / ‖v - vs‖ ≤ ⟪w - vs, σ⟫ / ‖w - vs‖ := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [lineMap_postVel_sub]
  exact inner_div_norm_le_inner_smulAddNormSmul_div_norm (by linarith [hκ.2])
    (by linarith [hκ.1]) hσ _

/-- **He (2.9), `θ/2 ≤ θ̃`**: for every point `w` of `[v, v′]`,
`cos θ̃ ≤ √((1 + cos θ)/2) = cos(θ/2)`. -/
theorem inner_div_norm_le_sqrt_of_mem_segment_postVel (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) :
    ⟪w - vs, σ⟫ / ‖w - vs‖ ≤ √((1 + ⟪v - vs, σ⟫ / ‖v - vs‖) / 2) := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [lineMap_postVel_sub]
  exact inner_smulAddNormSmul_div_norm_le_sqrt (by linarith [hκ.2]) hσ _

/-- **He (2.9): `θ/2 ≤ θ̃ ≤ θ`** for every point `w` of the segment `[v, v′]`, every `σ` (no
forward hemisphere), with `θ = arccos ⟪(v − v⋆)^, σ⟫` and `θ̃ = arccos ⟪(w − v⋆)^, σ⟫`. -/
theorem arccos_inner_div_norm_mem_Icc_of_mem_segment_postVel (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) :
    arccos (⟪w - vs, σ⟫ / ‖w - vs‖) ∈
      Icc (arccos (⟪v - vs, σ⟫ / ‖v - vs‖) / 2) (arccos (⟪v - vs, σ⟫ / ‖v - vs‖)) := by
  refine ⟨?_, arccos_le_arccos (inner_div_norm_le_inner_div_norm_of_mem_segment_postVel hσ hw)⟩
  set t := ⟪v - vs, σ⟫ / ‖v - vs‖
  obtain ⟨ht1, ht2⟩ : -1 ≤ t ∧ t ≤ 1 := abs_le.1 (abs_inner_div_norm_le_one (v - vs) hσ)
  have h0 := arccos_nonneg t
  have hπ := arccos_le_pi t
  have hhalf : arccos t / 2 = arccos √((1 + t) / 2) := by
    rw [show 1 + t = 1 + cos (arccos t) by rw [cos_arccos ht1 ht2], ← cos_half (by linarith) hπ,
      arccos_cos (by linarith) (by linarith)]
  rw [hhalf]
  exact arccos_le_arccos (inner_div_norm_le_sqrt_of_mem_segment_postVel hσ hw)

/-- **He (2.9), the cutoff in the new variable**: for every point `w` of `[v, v′]`,
`|w − v⋆|² sin²(θ̃/2) ≤ |v′ − v|²` (`sin²(θ̃/2) = (1 − cos θ̃)/2`); so the small deviations
`|v′ − v| ≤ r` satisfy `|w − v⋆| sin(θ̃/2) ≤ r`. -/
theorem norm_sub_sq_mul_one_sub_le_of_mem_segment_postVel (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) :
    ‖w - vs‖ ^ 2 * (1 - ⟪w - vs, σ⟫ / ‖w - vs‖) / 2 ≤ ‖postVel v vs σ - v‖ ^ 2 := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [norm_postVel_sub_self_sq_eq hσ, lineMap_postVel_sub]
  have := norm_smulAddNormSmul_sq_mul_one_sub_le (a := 1 - κ / 2) (b := κ / 2)
    (by linarith [hκ.2]) (by linarith [hκ.1]) (by linarith) hσ (v - vs)
  linarith

/-- **He (2.9), the converse on the forward hemisphere** `⟪v − v⋆, σ⟫ ≥ 0`: for every point `w`
of `[v, v′]`, `|v′ − v|² ≤ 8|w − v⋆|² sin²(θ̃/2)`. -/
theorem norm_postVel_sub_self_sq_le_of_mem_segment (hσ : ‖σ‖ = 1) {w : Vel d}
    (hw : w ∈ segment ℝ v (postVel v vs σ)) (hfw : 0 ≤ ⟪v - vs, σ⟫) :
    ‖postVel v vs σ - v‖ ^ 2 ≤ 8 * (‖w - vs‖ ^ 2 * (1 - ⟪w - vs, σ⟫ / ‖w - vs‖) / 2) := by
  obtain ⟨κ, hκ, rfl⟩ := exists_of_mem_segment hw
  rw [norm_postVel_sub_self_sq_eq hσ, lineMap_postVel_sub]
  have := norm_sq_mul_one_sub_le_eight_mul (a := 1 - κ / 2) (b := κ / 2) (by linarith [hκ.2])
    (by ring) hσ hfw
  linarith

/-! ### Changes of variables at fixed `v⋆, σ` -/

/-- The inverse of `v ↦ κ(v) = v + κ(v′ − v)` at fixed `v⋆, σ`, `κ ∈ [0, 1)`. -/
theorem lineMap_postVel_inv (hσ : ‖σ‖ = 1) (hκ : κ ∈ Ico (0 : ℝ) 1) (vs w : Vel d) :
    lineMap (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs))
      (postVel (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) vs σ) κ = w := by
  have h := lineMap_postVel_sub (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) vs σ κ
  rw [add_sub_cancel_left,
    smulAddNormSmul_smulAddNormSmulInv (by linarith [hκ.1]) (by linarith [hκ.2]) hσ] at h
  exact sub_left_inj.1 h

/-- **He's change of variables `v ↦ κ(v) = v + κ(v′ − v)`** at fixed `v⋆, σ` (exact form,
`κ ∈ [0, 1)`), for an integrand depending on `v` and `κ(v)`:
`∫ J_κ(v) G(v, κ(v)) dv = ∫ G(κ⁻¹(w), w) dw` with `J_κ` the Jacobian (2.8). -/
theorem lintegral_jacobian_mul_lineMap_postVel_eq (hσ : ‖σ‖ = 1) (hκ : κ ∈ Ico (0 : ℝ) 1)
    (vs : Vel d) (G : Vel d → Vel d → ℝ≥0∞) :
    ∫⁻ v, ENNReal.ofReal ((1 - κ / 2) ^ (d - 1) *
        ((1 - κ / 2) + κ / 2 * (⟪v - vs, σ⟫ / ‖v - vs‖))) * G v (lineMap v (postVel v vs σ) κ) =
      ∫⁻ w, G (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) w := by
  have h := lintegral_jacobian_mul_smulAddNormSmul_eq (volume : Measure (Vel d))
    (a := 1 - κ / 2) (b := κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2]) hσ
    fun u w => G (u + vs) (w + vs)
  rw [finrank_euclideanSpace_fin] at h
  rw [← lintegral_add_right_eq_self _ vs,
    ← lintegral_add_right_eq_self (fun w => G (vs + _) w) vs]
  simp only [add_sub_cancel_right, add_comm vs]
  rw [← h]
  refine lintegral_congr fun u => ?_
  have e := lineMap_postVel_sub (u + vs) vs σ κ
  rw [add_sub_cancel_right] at e
  rw [← e, sub_add_cancel]

/-- Bochner form of `lintegral_jacobian_mul_lineMap_postVel_eq`. No integrability is needed. -/
theorem integral_jacobian_smul_lineMap_postVel_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hσ : ‖σ‖ = 1) (hκ : κ ∈ Ico (0 : ℝ) 1) (vs : Vel d)
    (G : Vel d → Vel d → F) :
    ∫ v, ((1 - κ / 2) ^ (d - 1) * ((1 - κ / 2) + κ / 2 * (⟪v - vs, σ⟫ / ‖v - vs‖))) •
        G v (lineMap v (postVel v vs σ) κ) =
      ∫ w, G (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) w := by
  have h := integral_jacobian_smul_smulAddNormSmul_eq (volume : Measure (Vel d))
    (a := 1 - κ / 2) (b := κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2]) hσ
    fun u w => G (u + vs) (w + vs)
  rw [finrank_euclideanSpace_fin] at h
  rw [← integral_add_right_eq_self _ vs,
    ← integral_add_right_eq_self (fun w => G (vs + _) w) vs]
  simp only [add_sub_cancel_right, add_comm vs]
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e := lineMap_postVel_sub (u + vs) vs σ κ
  rw [add_sub_cancel_right] at e
  simp only
  rw [← e, sub_add_cancel]

/-- If `1 / 2 ≤ a`, then `ENNReal.ofReal (a ^ d)⁻¹` is bounded above by `2 ^ d`. -/
private theorem ofReal_inv_pow_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    ENNReal.ofReal (a ^ d)⁻¹ ≤ 2 ^ d := by
  have h2 : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal (2 ^ d) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_pow, ← one_div_one_div (2 : ℝ), one_div (1 / 2 : ℝ)]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ha) d

/-- **He's change of variables as an inequality**, parametrization (2.12), uniformly in
`κ ∈ [0, 1]` (including the endpoint `κ = 1`, `κ(v) = v′`):
`∫_{⟪v−v⋆,σ⟫>0} F(κ(v)) dv ≤ 2^d ∫ F`. -/
theorem lintegral_comp_lineMap_postVel_le (hσ : ‖σ‖ = 1) (hκ : κ ∈ Icc (0 : ℝ) 1) (vs : Vel d)
    (F : Vel d → ℝ≥0∞) :
    ∫⁻ v in {v : Vel d | 0 < ⟪v - vs, σ⟫}, F (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ w, F w := by
  have h := lintegral_comp_smulAddNormSmul_le (volume : Measure (Vel d))
    (a := 1 - κ / 2) (b := κ / 2) (by linarith [hκ.2]) (by linarith [hκ.1])
    (by linarith [hκ.2]) hσ fun u => F (vs + u)
  rw [finrank_euclideanSpace_fin, lintegral_add_left_eq_self] at h
  have hmp := measurePreserving_sub_right (volume : Measure (Vel d)) vs
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight vs)] at h
  simp only [preimage_setOf_eq] at h
  refine le_trans (le_of_eq ?_) (h.trans (by gcongr; exact ofReal_inv_pow_le (by linarith [hκ.2])))
  refine lintegral_congr fun v => ?_
  rw [← lineMap_postVel_sub, add_sub_cancel]

/-- **He's change of variables as an inequality**, parametrization (2.6), uniformly in
`κ ∈ [0, 1]`: `∫_{⟪v−v⋆,σ⟫>0} F(v′ + κ(v − v′)) dv ≤ 2^d ∫ F`. -/
theorem lintegral_comp_lineMap_postVel_left_le (hσ : ‖σ‖ = 1) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (vs : Vel d) (F : Vel d → ℝ≥0∞) :
    ∫⁻ v in {v : Vel d | 0 < ⟪v - vs, σ⟫}, F (lineMap (postVel v vs σ) v κ) ≤
      2 ^ d * ∫⁻ w, F w := by
  have e : ∀ v : Vel d, lineMap (postVel v vs σ) v κ = lineMap v (postVel v vs σ) (1 - κ) :=
    fun v => (lineMap_apply_one_sub _ _ _).symm
  simp_rw [e]
  exact lintegral_comp_lineMap_postVel_le hσ ⟨by linarith [hκ.2], by linarith [hκ.1]⟩ vs F

/-- **He's change of variables as an inequality** for an integrand depending on `v` and `κ(v)`,
parametrization (2.12), `κ ∈ [0, 1)`: on the forward half-space,
`∫_{⟪v−v⋆,σ⟫≥0} G(v, κ(v)) dv ≤ 2^d ∫ G(κ⁻¹(w), w) dw`. -/
theorem lintegral_lineMap_postVel_le (hσ : ‖σ‖ = 1) (hκ : κ ∈ Ico (0 : ℝ) 1) (vs : Vel d)
    (G : Vel d → Vel d → ℝ≥0∞) :
    ∫⁻ v in {v : Vel d | 0 ≤ ⟪v - vs, σ⟫}, G v (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ w, G (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) w := by
  have h := lintegral_smulAddNormSmul_le (volume : Measure (Vel d))
    (a := 1 - κ / 2) (b := κ / 2) (by linarith [hκ.1]) (by linarith [hκ.2]) hσ
    fun u w => G (vs + u) (vs + w)
  rw [finrank_euclideanSpace_fin] at h
  have hmp := measurePreserving_sub_right (volume : Measure (Vel d)) vs
  rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight vs)] at h
  simp only [preimage_setOf_eq, add_sub_cancel] at h
  rw [← lintegral_add_left_eq_self
    (fun w => G (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) w) vs]
  simp only [add_sub_cancel_left]
  refine le_trans (le_of_eq ?_) (h.trans (by gcongr; exact ofReal_inv_pow_le (by linarith [hκ.2])))
  refine lintegral_congr fun v => ?_
  rw [← lineMap_postVel_sub, add_sub_cancel]

/-- **He's change of variables with a kernel factor**, parametrization (2.12), `κ ∈ [0, 1)`:
`∫_{cos θ≥0} B(|v − v⋆|, cos θ) F(κ(v)) dv ≤ 2^d ∫ B(|ũ|, ⟪ũ, σ⟫/|ũ|) F(w) dw`,
`ũ = κ⁻¹(w) − v⋆` (`|ũ| ≤ √2 |w − v⋆|`, `norm_sub_sq_le_two_mul_of_mem_segment_postVel`). -/
theorem lintegral_kernel_mul_comp_lineMap_postVel_le (hσ : ‖σ‖ = 1) (hκ : κ ∈ Ico (0 : ℝ) 1)
    (vs : Vel d) (B : ℝ → ℝ → ℝ≥0∞) (F : Vel d → ℝ≥0∞) :
    ∫⁻ v in {v : Vel d | 0 ≤ ⟪v - vs, σ⟫},
        B ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ w, B ‖smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)‖
        (⟪smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs), σ⟫ /
          ‖smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)‖) * F w := by
  have h := lintegral_lineMap_postVel_le hσ hκ vs
    fun v w => B ‖v - vs‖ (⟪v - vs, σ⟫ / ‖v - vs‖) * F w
  simpa only [add_sub_cancel_left] using h

/-! ### The `κ`-integrated forms -/

/-- `(κ, v) ↦ v + κ(v′ − v)` is jointly continuous. -/
theorem continuous_lineMap_postVel (vs σ : Vel d) :
    Continuous fun p : ℝ × Vel d => lineMap p.2 (postVel p.2 vs σ) p.1 := by
  simp only [lineMap_apply_module']
  fun_prop

/-- The inverse `(κ, w) ↦ κ⁻¹(w)` is jointly measurable. -/
theorem measurable_lineMap_postVel_inv (vs σ : Vel d) :
    Measurable fun p : ℝ × Vel d =>
      vs + smulAddNormSmulInv (1 - p.1 / 2) (p.1 / 2) σ (p.2 - vs) :=
  measurable_const.add (Measurable.smulAddNormSmulInv (by fun_prop) (by fun_prop)
    (by fun_prop) σ)

/-- **He's `κ`-integrated change of variables** (proof of Lemma 2.1, Step 1.1), parametrization
(2.12): `∫₀¹ ∫_{⟪v−v⋆,σ⟫>0} F(κ, κ(v)) dv dκ ≤ 2^d ∫₀¹ ∫ F(κ, w) dw dκ`. No measurability is
needed. -/
theorem lintegral_Icc_lintegral_comp_lineMap_postVel_le (hσ : ‖σ‖ = 1) (vs : Vel d)
    (F : ℝ → Vel d → ℝ≥0∞) :
    ∫⁻ κ in Icc (0 : ℝ) 1, ∫⁻ v in {v : Vel d | 0 < ⟪v - vs, σ⟫},
        F κ (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ κ in Icc (0 : ℝ) 1, ∫⁻ w, F κ w := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  exact setLIntegral_mono' measurableSet_Icc fun κ hκ =>
    lintegral_comp_lineMap_postVel_le hσ hκ vs (F κ)

/-- **He's `κ`-integrated change of variables** for an integrand depending on `κ`, `v` and
`κ(v)`, parametrization (2.12):
`∫₀¹ ∫_{⟪v−v⋆,σ⟫≥0} G(κ, v, κ(v)) dv dκ ≤ 2^d ∫₀¹ ∫ G(κ, κ⁻¹(w), w) dw dκ`. -/
theorem lintegral_Icc_lintegral_lineMap_postVel_le (hσ : ‖σ‖ = 1) (vs : Vel d)
    (G : ℝ → Vel d → Vel d → ℝ≥0∞) :
    ∫⁻ κ in Icc (0 : ℝ) 1, ∫⁻ v in {v : Vel d | 0 ≤ ⟪v - vs, σ⟫},
        G κ v (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ κ in Icc (0 : ℝ) 1,
        ∫⁻ w, G κ (vs + smulAddNormSmulInv (1 - κ / 2) (κ / 2) σ (w - vs)) w := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with κ hκ h1
  exact lintegral_lineMap_postVel_le hσ ⟨hκ.1, lt_of_le_of_ne hκ.2 h1⟩ vs (G κ)

/-- The `κ`-integrated change of variables with the `κ`-integral inside, as it appears after
Tonelli in He's Step 1.1: `∫_{⟪v−v⋆,σ⟫>0} ∫₀¹ F(κ, κ(v)) dκ dv ≤ 2^d ∫₀¹ ∫ F(κ, w) dw dκ` for
jointly measurable `F`. -/
theorem lintegral_lintegral_Icc_comp_lineMap_postVel_le (hσ : ‖σ‖ = 1) (vs : Vel d)
    {F : ℝ → Vel d → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ v in {v : Vel d | 0 < ⟪v - vs, σ⟫}, ∫⁻ κ in Icc (0 : ℝ) 1,
        F κ (lineMap v (postVel v vs σ) κ) ≤
      2 ^ d * ∫⁻ κ in Icc (0 : ℝ) 1, ∫⁻ w, F κ w := by
  rw [lintegral_lintegral_swap]
  · exact lintegral_Icc_lintegral_comp_lineMap_postVel_le hσ vs F
  · refine (hF.comp (f := fun p : Vel d × ℝ => (p.2, lineMap p.1 (postVel p.1 vs σ) p.2))
      ?_).aemeasurable
    refine Continuous.measurable ?_
    simp only [lineMap_apply_module']
    fun_prop

end KineticTheory.Boltzmann

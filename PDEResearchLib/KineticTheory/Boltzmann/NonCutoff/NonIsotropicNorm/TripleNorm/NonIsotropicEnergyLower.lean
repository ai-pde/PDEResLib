import PDEResearchLib.KineticTheory.Boltzmann.NonCutoff.NonIsotropicNorm.TripleNorm.NonIsotropicEnergyBounds

/-!
# Lower estimates for the Maxwellian-difference energy

The lower angular mass of a short band gives the contribution from
collisions that move a bounded incoming velocity by a fixed distance.
This is a direct route to the large-velocity regime of AMUXY JFA
(2012), Lemma 2.8.
-/

open MeasureTheory Metric Set PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace KineticTheory.Boltzmann

variable {d : ℕ}

/-- The lower angular power bound gives mass of order (a^{-2s}) to an
angular band ((a,2a)). The upper angular tail is irrelevant here. -/
theorem angularBand_lintegral_ge {K : CollisionKernel d} (hb : Measurable K.ang)
    (hd : 2 ≤ d) {s θ₀ c a : ℝ} (hs : 0 ≤ s) (ha : 0 < a)
    (hca : 0 ≤ c) (haθ : 2 * a ≤ θ₀) (hθπ : θ₀ ≤ Real.pi)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    {e : Vel d} (he : ‖e‖ = 1) :
    ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
      ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s)) ≤
      ∫⁻ σ : sphere (0 : Vel d) 1,
        (if Real.arccos ⟪e, (σ : Vel d)⟫ ∈ Ioo a (2 * a)
          then ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫) else 0) ∂sphereMeasure d := by
  let F (t : ℝ) := if Real.arccos t ∈ Ioo a (2 * a) then ENNReal.ofReal (K.ang t) else 0
  have hF : Measurable F := by
    exact Measurable.ite (Real.continuous_arccos.measurable measurableSet_Ioo)
      hb.ennreal_ofReal measurable_const
  have hdim : 2 ≤ Module.finrank ℝ (Vel d) := by simpa only [finrank_euclideanSpace_fin] using hd
  change _ ≤ ∫⁻ σ, F ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d
  rw [show (∫⁻ σ, F ⟪e, (σ : Vel d)⟫ ∂sphereMeasure d) =
      ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
        ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ (d - 2)) * F (Real.cos θ) by
    simpa only [sphereMeasure, finrank_euclideanSpace_fin] using
      PDEResLib.lintegral_toSphere_comp_inner hdim he hF]
  rw [mul_assoc]
  apply mul_le_mul_right
  have hsub : Ioo a (2 * a) ⊆ Ioo 0 Real.pi := fun θ hθ =>
    ⟨ha.trans hθ.1, hθ.2.trans_le (haθ.trans hθπ)⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hconst : (∫⁻ _ in Ioo a (2 * a), ENNReal.ofReal (c * (2 * a) ^ (-1 - 2 * s))) =
      ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s)) := by
    rw [setLIntegral_const, Real.volume_Ioo, show 2 * a - a = a by ring,
      ← ENNReal.ofReal_mul (mul_nonneg hca (Real.rpow_nonneg (by positivity) _)),
      ← ENNReal.ofReal_mul (mul_nonneg hca (Real.rpow_nonneg (by norm_num) _))]
    congr 1
    have hpow : a ^ (-1 - 2 * s) * a = a ^ (-2 * s) := by
      calc
        _ = a ^ (-1 - 2 * s) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ha]; congr 1; ring
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ha.le, ← mul_assoc c, mul_assoc _ _ a,
      hpow]
  rw [← hconst]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hθ' := hsub hθ
  have hcθ : Real.arccos (Real.cos θ) ∈ Ioo a (2 * a) := by
    rwa [Real.arccos_cos hθ'.1.le hθ'.2.le]
  simp only [F, if_pos hcθ]
  rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    hθ'.1.le hθ'.2.le) _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hθ'.1 hθ.2.le (by linarith)) hca).trans
      (hlo θ ⟨hθ'.1, hθ.2.le.trans haθ⟩))

/-- A shell with lower angle `π / ‖v-v⋆‖` moves the particle
by at least one unit of velocity. -/
theorem one_le_norm_postVel_sub_of_arccos_ge {v vs σ : Vel d} (hσ : ‖σ‖ = 1)
    (hz : 0 < ‖v - vs‖)
    (hθ : Real.pi / ‖v - vs‖ ≤ Real.arccos (⟪v - vs, σ⟫ / ‖v - vs‖)) :
    1 ≤ ‖postVel v vs σ - v‖ := by
  let r := ‖v - vs‖
  let t := ⟪v - vs, σ⟫ / r
  let θ := Real.arccos t
  have ht := abs_le.mp (abs_inner_div_norm_le_one (v - vs) hσ)
  have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hp : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have he := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    convert he using 1
    field_simp
  have hdist : ‖postVel v vs σ - v‖ ^ 2 = (r * Real.sin (θ / 2)) ^ 2 := by
    rw [postVel_sub_self_eq_neg, norm_neg, norm_postVelStar_zero_sq_eq _ hσ,
      mul_pow, Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring, hcos]
    change r ^ 2 * (1 - t) / 2 = _
    ring
  have he : ‖postVel v vs σ - v‖ = r * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hz.le hp)).mp hdist
  rw [he]
  have hθ' : Real.pi ≤ θ * r := (div_le_iff₀ hz).mp hθ
  have hθ'' : 1 ≤ r * (θ / Real.pi) := by
    rw [← mul_div_assoc, le_div_iff₀ Real.pi_pos, one_mul, mul_comm]
    exact hθ'
  exact hθ''.trans (mul_le_mul_of_nonneg_left hsin hz.le)

/-- Two fixed separated radial intervals give a uniform positive
difference of square-root Maxwellians. -/
theorem exists_sqrt_stdMaxwellian_sub_sq_ge_of_norm_le_lt {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : Vel d, ‖v‖ ≤ a → b ≤ ‖w‖ →
      c ≤ (Real.sqrt (stdMaxwellian d w) - Real.sqrt (stdMaxwellian d v)) ^ 2 := by
  let M := Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  let q (r : ℝ) := M * Real.exp (-(r ^ 2 / 4))
  have hq (v : Vel d) : Real.sqrt (stdMaxwellian d v) = q ‖v‖ := by
    rw [stdMaxwellian_def, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Real.exp _),
      ← Real.exp_mul]
    unfold q M
    congr 2
    ring
  have hgap : 0 < q a - q b := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ hM
    apply Real.exp_lt_exp.mpr
    nlinarith [sq_lt_sq₀ ha (ha.trans hab.le) |>.mpr hab]
  refine ⟨(q a - q b) ^ 2, by positivity, fun v w hv hw => ?_⟩
  have hv' : q a ≤ q ‖v‖ := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [sq_le_sq₀ (norm_nonneg v) ha |>.mpr hv])) hM.le
  have hw' : q ‖w‖ ≤ q b := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [sq_le_sq₀ (ha.trans hab.le) (norm_nonneg w) |>.mpr hw]))
    hM.le
  rw [hq, hq]
  have hh := pow_le_pow_left₀ hgap.le (sub_le_sub hv' hw') 2
  exact hh.trans_eq (by ring)

/-- A positive lower bound for the kinetic factor and angular mass on a band gives a lower bound
for the angular integral of the squared square-root Maxwellian difference. -/
private theorem maxwellianDifference_integral_ge_of_band_of_kinetic_le {K : CollisionKernel d}
    (hb : Measurable K.ang) (hd : 2 ≤ d) {s θ₀ c a D : ℝ} (hs : 0 ≤ s)
    (ha : 0 < a) (hband : 2 * a ≤ θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (v vs : Vel d) (hr : 0 < ‖v - vs‖) {Q : ℝ} (hQ : 0 ≤ Q)
    (hkin : Q ≤ K.kin ‖v - vs‖)
    (hdiff : ∀ σ : sphere (0 : Vel d) 1,
      Real.arccos (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) ∈ Ioo a (2 * a) →
        D ≤ (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2) :
    ENNReal.ofReal (D * Q) * (ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
      ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s))) ≤
      ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
        ∂sphereMeasure d := by
  let z := v - vs
  let r := ‖z‖
  let e := r⁻¹ • z
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hr)
  let W (σ : sphere (0 : Vel d) 1) : ℝ≥0∞ :=
    if Real.arccos ⟪e, (σ : Vel d)⟫ ∈ Ioo a (2 * a)
    then ENNReal.ofReal (K.ang ⟪e, (σ : Vel d)⟫) else 0
  have hW : Measurable W := by
    have hi : Measurable fun σ : sphere (0 : Vel d) 1 => ⟪e, (σ : Vel d)⟫ := by fun_prop
    exact Measurable.ite ((Real.continuous_arccos.measurable.comp hi) measurableSet_Ioo)
      (hb.comp hi).ennreal_ofReal measurable_const
  have hbnd := angularBand_lintegral_ge hb hd hs ha hc hband hθπ hlo he
  have hm (σ : sphere (0 : Vel d) 1) : ⟪e, (σ : Vel d)⟫ = ⟪z, (σ : Vel d)⟫ / r := by
    unfold e
    rw [real_inner_smul_left, div_eq_mul_inv, mul_comm]
  have hpt (σ : sphere (0 : Vel d) 1) : ENNReal.ofReal (D * Q) * W σ ≤
      ENNReal.ofReal (K.B z σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2) := by
    unfold W
    split_ifs with hθ
    · have he := hdiff σ (by simpa only [hm] using hθ)
      rw [← ENNReal.ofReal_mul (mul_nonneg hD hQ), hm, CollisionKernel.B]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (Q * K.ang (⟪z, (σ : Vel d)⟫ / r)) * D := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hkin (K.ang_nonneg _)) he hD
          (mul_nonneg (K.kin_nonneg _) (K.ang_nonneg _))
    · rw [mul_zero]
      exact bot_le
  refine le_trans ?_ (lintegral_mono hpt)
  rw [lintegral_const_mul _ hW]
  exact mul_le_mul_right hbnd _

/-- A positive lower bound for the kinetic factor and angular mass on a band gives a lower bound
for the angular integral of the squared square-root Maxwellian difference. -/
private theorem maxwellianDifference_integral_ge_of_band {K : CollisionKernel d}
    (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c a D : ℝ} (hs : 0 ≤ s)
    (ha : 0 < a) (hband : 2 * a ≤ θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ)
    (v vs : Vel d) (hr : 0 < ‖v - vs‖)
    (hdiff : ∀ σ : sphere (0 : Vel d) 1,
      Real.arccos (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) ∈ Ioo a (2 * a) →
        D ≤ (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2) :
    ENNReal.ofReal (D * ‖v - vs‖ ^ γ) * (ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
      ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s))) ≤
      ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
        ∂sphereMeasure d := by
  apply maxwellianDifference_integral_ge_of_band_of_kinetic_le hb hd hs ha hband hθπ hc hD
    hlo v vs hr (Real.rpow_nonneg hr.le _) _ hdiff
  exact (hkin _ hr.le).ge

/-- If `2 ≤ d`, then `UnitSphereArea.unitSphereArea (d - 1)` is positive. -/
private theorem unitSphereArea_sub_one_pos (hd : 2 ≤ d) :
    0 < UnitSphereArea.unitSphereArea (d - 1) := by
  have hd' : 1 ≤ d - 1 := by omega
  rw [UnitSphereArea.unitSphereArea_eq _ hd']
  have hp : 0 < ((d - 1 : ℕ) : ℝ) / 2 := by
    have hh : 0 < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    positivity
  exact div_pos (by positivity) (Real.Gamma_pos_of_pos hp)

/-- Pointwise-in-velocity lower bound for the angular integral entering
Lemma 2.8. This covers collisions of a bounded incoming particle with
a particle at sufficiently large relative speed. -/
theorem exists_lintegral_maxwellianDifference_ge_of_angleBand_of_kinetic_ge {K : CollisionKernel d}
    (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c δ : ℝ} (hs : 0 ≤ s)
    (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hδ : 0 < δ) (hkin : ∀ r ≥ 1, δ * r ^ γ ≤ K.kin r) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ v vs : Vel d,
      ‖v‖ ≤ 1 / 4 → 0 < ‖v - vs‖ → 2 * (Real.pi / ‖v - vs‖) ≤ θ₀ →
      A * ENNReal.ofReal (‖v - vs‖ ^ (γ + 2 * s)) ≤
        ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
          (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  obtain ⟨D, hD, hdiff⟩ := exists_sqrt_stdMaxwellian_sub_sq_ge_of_norm_le_lt
    (d := d) (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num)
  let D' := D * δ
  have hD' : 0 < D' := mul_pos hD hδ
  let S := UnitSphereArea.unitSphereArea (d - 1)
  have hS : 0 < S := unitSphereArea_sub_one_pos hd
  let A : ℝ := D' * S * (c * 2 ^ (-1 - 2 * s)) * Real.pi ^ (-2 * s)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨ENNReal.ofReal A, ENNReal.ofReal_pos.mpr hA, ENNReal.ofReal_ne_top,
    fun v vs hv hr hband => ?_⟩
  let z := v - vs
  let r := ‖z‖
  let a := Real.pi / r
  have ha : 0 < a := div_pos Real.pi_pos hr
  have hr₁ : 1 ≤ r := by
    have hh := (div_le_iff₀ hr).mp (show 2 * Real.pi / r ≤ θ₀ by
      simpa only [mul_div_assoc] using hband)
    have hh' := mul_le_mul_of_nonneg_right hθπ hr.le
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0 ≤ r by positivity)]
  have hbnd := maxwellianDifference_integral_ge_of_band_of_kinetic_le
    hb hd hs ha hband hθπ hc.le hD.le hlo v vs hr
    (mul_nonneg hδ.le (Real.rpow_nonneg hr.le _)) (hkin _ hr₁) (fun σ hθ => by
      have hh := one_le_norm_postVel_sub_of_arccos_ge (norm_eq_of_mem_sphere σ) hr hθ.1.le
      have hp : (3 / 4 : ℝ) ≤ ‖postVel v vs σ‖ := by
        linarith [norm_sub_le (postVel v vs σ) v]
      exact hdiff v _ hv hp)
  have heq : A * r ^ (γ + 2 * s) =
      (D' * r ^ γ) * (S * (c * (2 : ℝ) ^ (-1 - 2 * s)) * a ^ (-2 * s)) := by
    unfold A a
    rw [Real.div_rpow Real.pi_pos.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
      show -(-2 * s) = 2 * s by ring, Real.rpow_add hr]
    ring
  calc
    _ = ENNReal.ofReal (A * r ^ (γ + 2 * s)) := by rw [ENNReal.ofReal_mul hA.le]
    _ = ENNReal.ofReal (D' * r ^ γ) * (ENNReal.ofReal S *
        ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s))) := by
      rw [heq, ENNReal.ofReal_mul (mul_nonneg hD'.le (Real.rpow_nonneg hr.le _)),
        ENNReal.ofReal_mul (mul_nonneg hS.le (mul_nonneg hc.le (by positivity))),
        ENNReal.ofReal_mul hS.le]
    _ ≤ _ := by simpa only [D', mul_assoc] using hbnd

/-- A nontrivial scattering band yields a lower bound for the integrated Maxwellian difference. -/
theorem exists_lintegral_maxwellianDifference_ge_of_angleBand {K : CollisionKernel d}
    (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ v vs : Vel d,
      ‖v‖ ≤ 1 / 4 → 0 < ‖v - vs‖ → 2 * (Real.pi / ‖v - vs‖) ≤ θ₀ →
      A * ENNReal.ofReal (‖v - vs‖ ^ (γ + 2 * s)) ≤
        ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
          (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  apply exists_lintegral_maxwellianDifference_ge_of_angleBand_of_kinetic_ge
    (δ := 1) hb hd hs hθπ hc hlo one_pos
  · intro r hr
    rw [one_mul, hkin _ (zero_le_one.trans hr)]

/-- The relative speed has a uniform lower power bound when the first
particle is near zero and the second one is away from zero. -/
theorem relative_rpow_ge_bracket_of_small_norm (p : ℝ) {v vs : Vel d}
    (hv : ‖v‖ ≤ 1 / 4) (hvs : 1 ≤ ‖vs‖) :
    (4 : ℝ) ^ (-|p|) * bracket vs ^ p ≤ ‖v - vs‖ ^ p := by
  have hr := norm_sub_norm_le vs v
  rw [norm_sub_rev] at hr
  have hbr := bracket_le_one_add vs
  have hl : 0 < ‖v - vs‖ := by linarith
  have he₁ : bracket vs ≤ 4 * ‖v - vs‖ := by linarith
  have he₂ : ‖v - vs‖ ≤ 4 * bracket vs := by
    linarith [norm_sub_le v vs, norm_le_bracket vs]
  rcases le_or_gt 0 p with hp | hp
  · rw [abs_of_nonneg hp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    have hh := Real.rpow_le_rpow (bracket_pos vs).le he₁ hp
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hl.le] at hh
    rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) p)]
    exact hh.trans_eq (mul_comm _ _)
  · rw [abs_of_neg hp, neg_neg, ← Real.mul_rpow (by norm_num) (bracket_pos vs).le]
    exact Real.rpow_le_rpow_of_nonpos hl he₂ hp.le

/-- Large-velocity half of AMUXY JFA (2012), Lemma 2.8. The angular band
shrinks in inverse proportion to the relative speed and the incoming
velocity is integrated over a fixed ball. -/
theorem exists_lintegral_maxwellianDifference_ge_at_large_velocity_of_kinetic_ge [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c δ : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hδ : 0 < δ) (hkin : ∀ r ≥ 1, δ * r ^ γ ≤ K.kin r) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ vs : Vel d, 1 + 2 * Real.pi / θ₀ ≤ ‖vs‖ →
      A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤
      ∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  obtain ⟨B, hB, hBtop, hbnd⟩ :=
    exists_lintegral_maxwellianDifference_ge_of_angleBand_of_kinetic_ge hb hd hs hθπ hc hlo hδ hkin
  let S := ball (0 : Vel d) (1 / 4)
  let L := ENNReal.ofReal ((4 : ℝ) ^ (-|γ + 2 * s|))
  have hL : 0 < L := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hS : 0 < (volume : Measure (Vel d)) S := measure_ball_pos _ _ (by norm_num)
  refine ⟨B * L * volume S, ENNReal.mul_pos (ENNReal.mul_pos hB.ne' hL.ne').ne' hS.ne',
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hBtop ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne, fun vs hvs => ?_⟩
  let F (v : Vel d) := ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
    (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
      ∂sphereMeasure d
  have hvs₁ : 1 ≤ ‖vs‖ := (le_add_of_nonneg_right (div_nonneg (by positivity) hθ.le)).trans hvs
  have hpoint (v : Vel d) (hv : v ∈ S) :
      B * (L * ENNReal.ofReal (bracket vs ^ (γ + 2 * s))) ≤ F v := by
    have hv' : ‖v‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hv).le
    have htri := norm_sub_norm_le vs v
    rw [norm_sub_rev] at htri
    have hr : 0 < ‖v - vs‖ := by linarith
    have hangle : 2 * (Real.pi / ‖v - vs‖) ≤ θ₀ := by
      rw [← mul_div_assoc, div_le_iff₀ hr, mul_comm θ₀]
      exact (div_le_iff₀ hθ).mp (by linarith : 2 * Real.pi / θ₀ ≤ ‖v - vs‖)
    have hh := relative_rpow_ge_bracket_of_small_norm (γ + 2 * s) hv' hvs₁
    have he : L * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤
        ENNReal.ofReal (‖v - vs‖ ^ (γ + 2 * s)) := by
      unfold L
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      exact ENNReal.ofReal_le_ofReal hh
    exact (mul_le_mul_right he B).trans (hbnd v vs hv' hr hangle)
  change _ ≤ ∫⁻ v, F v
  calc
    _ = ∫⁻ _ in S, B * (L * ENNReal.ofReal (bracket vs ^ (γ + 2 * s))) := by
      rw [setLIntegral_const]
      ac_rfl
    _ ≤ ∫⁻ v in S, F v := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with v hv
      exact hpoint v hv)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The integrated Maxwellian difference has a positive lower bound with the prescribed velocity
weight at large speed. -/
theorem exists_lintegral_maxwellianDifference_ge_at_large_velocity [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ vs : Vel d, 1 + 2 * Real.pi / θ₀ ≤ ‖vs‖ →
      A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤
      ∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  apply exists_lintegral_maxwellianDifference_ge_at_large_velocity_of_kinetic_ge
    (δ := 1) hb hd hs hθ hθπ hc hlo one_pos
  · intro r hr
    rw [one_mul, hkin _ (zero_le_one.trans hr)]

set_option maxHeartbeats 900000 in
/-- On a bounded set of second velocities, a fixed incoming ball and
angular band give a uniform positive contribution to the Maxwellian difference. -/
theorem exists_lintegral_maxwellianDifference_ge_on_bounded_velocity_of_kinetic_ge [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c δ : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hδ : 0 < δ) (hkin : ∀ r ≥ 1, δ * r ^ γ ≤ K.kin r) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ vs : Vel d, ‖vs‖ ≤ R →
      A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤
      ∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  let a := θ₀ / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hband : 2 * a ≤ θ₀ := by dsimp [a]; linarith
  have haπ : a ≤ Real.pi := by dsimp [a]; linarith
  let k := Real.sqrt ((1 + Real.cos a) / 2)
  have hk₀ : 0 ≤ k := Real.sqrt_nonneg _
  have hk : k < 1 := by
    have hcos : Real.cos a < 1 := (Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha.le, haπ⟩ ha).trans_eq Real.cos_zero
    have hlt : (1 + Real.cos a) / 2 < 1 := by linarith
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by linarith [Real.neg_one_le_cos a]) hlt
  let N := (2 + 2 * R) / (1 - k)
  have hNk : N * (1 - k) = 2 + 2 * R := div_mul_cancel₀ _ (by linarith)
  have hN₀ : 0 ≤ N := div_nonneg (by linarith) (by linarith)
  have hN : R + 2 ≤ N := by nlinarith [mul_nonneg hN₀ hk₀]
  obtain ⟨u, hu⟩ := exists_norm_eq (Vel d) (c := N + 1) (by linarith)
  let S := ball u (1 / 2)
  have hS : 0 < (volume : Measure (Vel d)) S := measure_ball_pos _ _ (by norm_num)
  let U := N + 2 + R
  have hU : 1 ≤ U := by dsimp [U]; linarith
  obtain ⟨D, hD, hdiff⟩ := exists_sqrt_stdMaxwellian_sub_sq_ge_of_norm_le_lt
    (d := d) hN₀ (show N < N + 1 / 2 by linarith)
  let D' := D * δ
  have hD' : 0 < D' := mul_pos hD hδ
  let J := ENNReal.ofReal (UnitSphereArea.unitSphereArea (d - 1)) *
    ENNReal.ofReal (c * (2 : ℝ) ^ (-1 - 2 * s)) * ENNReal.ofReal (a ^ (-2 * s))
  let B := ENNReal.ofReal (D' * U ^ (-|γ|)) * J
  let M := (1 + R) ^ |γ + 2 * s|
  have hM : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  have hJ : 0 < J := by
    unfold J
    apply ENNReal.mul_pos
    · exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (unitSphereArea_sub_one_pos hd)).ne'
        (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))).ne').ne'
    · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
  have hB : 0 < B := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (mul_pos hD' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hU) _))).ne'
    hJ.ne'
  have hBtop : B ≠ ⊤ := by unfold B J; finiteness
  let A := (B * volume S) * (ENNReal.ofReal M)⁻¹
  have hMt : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  refine ⟨A, ENNReal.mul_pos (ENNReal.mul_pos hB.ne' hS.ne').ne'
    (ENNReal.inv_ne_zero.mpr hMt), ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hBtop measure_ball_lt_top.ne) (ENNReal.inv_ne_top.mpr hM0), ?_⟩
  intro vs hvs
  let F (v : Vel d) := ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
    (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
      ∂sphereMeasure d
  have hm : bracket vs ^ (γ + 2 * s) ≤ M := by
    have hb := bracket_rpow_mono (ξ := vs) (le_abs_self (γ + 2 * s))
    exact hb.trans (Real.rpow_le_rpow (bracket_pos vs).le
      ((bracket_le_one_add vs).trans (add_le_add_right hvs _)) (abs_nonneg _))
  have hpoint (v : Vel d) (hv : v ∈ S) : B ≤ F v := by
    have hv' : ‖v - u‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm, S] using hv
    have hvU : ‖v‖ ≤ N + 2 := by linarith [norm_sub_norm_le v u]
    have hvL : N + 1 / 2 ≤ ‖v‖ := by
      have he := norm_sub_norm_le u v
      rw [norm_sub_rev] at he
      linarith
    have hrL : 1 ≤ ‖v - vs‖ := by linarith [norm_sub_norm_le v vs]
    have hrU : ‖v - vs‖ ≤ U := by
      dsimp [U]
      linarith [norm_sub_le v vs]
    have hr : 0 < ‖v - vs‖ := zero_lt_one.trans_le hrL
    have hdiff' (σ : sphere (0 : Vel d) 1)
        (hσ : Real.arccos (⟪v - vs, (σ : Vel d)⟫ / ‖v - vs‖) ∈ Ioo a (2 * a)) :
        D ≤ (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2 := by
      let z := v - vs
      let t := ⟪z, (σ : Vel d)⟫ / ‖z‖
      let θ := Real.arccos t
      have hu := norm_eq_of_mem_sphere σ
      have ht := abs_le.mp (abs_inner_div_norm_le_one z hu)
      have ht' : t ≤ Real.cos a := by
        have he : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
        rw [← he]
        exact Real.antitoneOn_cos ⟨ha.le, haπ⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hσ.1.le
      have hpow : ‖postVel z 0 σ‖ ≤ k * ‖z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk₀ (norm_nonneg _)),
          norm_postVel_zero_sq _ hu, mul_pow, Real.sq_sqrt (by linarith [Real.neg_one_le_cos a])]
        have hi : ⟪z, (σ : Vel d)⟫ ≤ Real.cos a * ‖z‖ := (div_le_iff₀ hr).mp ht'
        nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg z)]
      have he : ‖postVel v vs σ‖ ≤ N := by
        have htri := norm_sub_norm_le (postVel v vs σ) vs
        rw [postVel_sub] at htri
        have hmul := mul_le_mul_of_nonneg_left hrU hk₀
        dsimp only [U] at hmul
        linarith [mul_le_mul_of_nonneg_right hk.le (show 0 ≤ (2 : ℝ) + R by linarith)]
      exact (hdiff (postVel v vs σ) v he hvL).trans_eq (by ring)
    have hkpow : U ^ (-|γ|) ≤ ‖v - vs‖ ^ γ := by
      rcases le_or_gt 0 γ with hγ | hγ
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hU (by linarith [abs_nonneg γ])).trans
          (Real.one_le_rpow hrL hγ)
      · rw [abs_of_neg hγ, neg_neg]
        exact Real.rpow_le_rpow_of_nonpos hr hrU hγ.le
    have hh := maxwellianDifference_integral_ge_of_band_of_kinetic_le
      hb hd hs ha hband hθπ hc.le hD.le hlo v vs hr
      (mul_nonneg hδ.le (Real.rpow_nonneg hr.le _)) (hkin _ hrL) hdiff'
    have hh' : ENNReal.ofReal (D' * ‖v - vs‖ ^ γ) * J ≤ F v := by
      simpa only [J, F, D', mul_assoc] using hh
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hkpow hD'.le)) J).trans hh'
  change _ ≤ ∫⁻ v, F v
  calc
    _ ≤ B * volume S := by
      unfold A
      rw [mul_assoc]
      have he : (ENNReal.ofReal M)⁻¹ *
          ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤ 1 :=
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal hm) _).trans_eq
          (ENNReal.inv_mul_cancel hM0 hMt)
      exact (mul_le_mul_right he _).trans_eq (mul_one _)
    _ = ∫⁻ _ in S, B := (setLIntegral_const S B).symm
    _ ≤ ∫⁻ v in S, F v := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with v hv
      exact hpoint v hv)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- On bounded velocity sets the integrated Maxwellian difference admits a uniform positive lower
bound under the angular-band hypotheses. -/
theorem exists_lintegral_maxwellianDifference_ge_on_bounded_velocity [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ vs : Vel d, ‖vs‖ ≤ R →
      A * ENNReal.ofReal (bracket vs ^ (γ + 2 * s)) ≤
      ∫⁻ v : Vel d, ∫⁻ σ : sphere (0 : Vel d) 1, ENNReal.ofReal (K.B (v - vs) σ *
        (Real.sqrt (stdMaxwellian d (postVel v vs σ)) - Real.sqrt (stdMaxwellian d v)) ^ 2)
          ∂sphereMeasure d := by
  refine exists_lintegral_maxwellianDifference_ge_on_bounded_velocity_of_kinetic_ge
    (δ := 1) hb hd hs hθ hθπ hc hlo one_pos ?_ R hR
  intro r hr
  rw [one_mul, hkin _ (zero_le_one.trans hr)]

set_option maxHeartbeats 1000000 in
/-- AMUXY JFA (2012), Lemma 2.8. The Maxwellian-difference component
controls the weighted squared (L^2) norm under the lower angular bound.
The proof uses angular bands in the original collision variables. -/
theorem exists_lintegral_maxwellianDifferenceEnergy_ge_of_kinetic_ge [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c δ : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hδ : 0 < δ) (hkin : ∀ r ≥ 1, δ * r ^ γ ≤ K.kin r)
    (hk : Measurable fun p : Vel d × Vel d => K.kin ‖p.1 - p.2‖) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      A * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≤
        ∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
          ENNReal.ofReal (g x.1.2 ^ 2 *
            (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
              Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure := by
  let R := 1 + 2 * Real.pi / θ₀
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨A₁, hA₁, hA₁top, hl⟩ :=
    exists_lintegral_maxwellianDifference_ge_at_large_velocity_of_kinetic_ge
      hb hd hs hθ hθπ hc hlo hδ hkin
  obtain ⟨A₂, hA₂, _, hbnd⟩ :=
    exists_lintegral_maxwellianDifference_ge_on_bounded_velocity_of_kinetic_ge
      hb hd hs hθ hθπ hc hlo hδ hkin R hR
  let A := min A₁ A₂
  refine ⟨A, lt_min hA₁ hA₂, ne_top_of_le_ne_top hA₁top (min_le_left _ _), fun g hg => ?_⟩
  rw [lintegral_maxwellianDifferenceEnergy_eq_of_measurable hb hk hg]
  have hm : Measurable fun v : Vel d => ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2) :=
    ((continuous_bracket_rpow _).measurable.mul (hg.pow_const _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro vs
  dsimp only
  rw [ENNReal.ofReal_mul (bracket_rpow_pos _ _).le, ← mul_assoc]
  apply mul_le_mul_left
  rcases le_total R ‖vs‖ with hR' | hR'
  · exact (mul_le_mul_left (min_le_left _ _) _).trans (hl vs hR')
  · exact (mul_le_mul_left (min_le_right _ _) _).trans (hbnd vs hR')

set_option maxHeartbeats 1000000 in
/-- The integrated Maxwellian difference energy controls the weighted velocity norm under the
kinetic and angular lower bounds. -/
theorem exists_lintegral_maxwellianDifferenceEnergy_ge [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      A * (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≤
        ∫⁻ x : (Vel d × Vel d) × sphere (0 : Vel d) 1,
          ENNReal.ofReal (g x.1.2 ^ 2 *
            (Real.sqrt (stdMaxwellian d (postVel x.1.1 x.1.2 x.2)) -
              Real.sqrt (stdMaxwellian d x.1.1)) ^ 2) ∂K.collisionMeasure := by
  apply exists_lintegral_maxwellianDifferenceEnergy_ge_of_kinetic_ge
    (δ := 1) hb hd hs hθ hθπ hc hlo one_pos
  · intro r hr
    rw [one_mul, hkin _ (zero_le_one.trans hr)]
  · simp_rw [hkin _ (norm_nonneg _)]
    fun_prop

/-- The full non-isotropic energy controls the weighted squared (L^2)
norm by its Maxwellian-difference component. -/
theorem exists_lintegral_weighted_sq_le_nonIsotropicEnergy [NeZero d]
    {K : CollisionKernel d} (hb : Measurable K.ang) (hd : 2 ≤ d) {s γ θ₀ c : ℝ} (hs : 0 ≤ s)
    (hθ : 0 < θ₀) (hθπ : θ₀ ≤ Real.pi) (hc : 0 < c)
    (hlo : ∀ θ ∈ Ioc 0 θ₀, c * θ ^ (-1 - 2 * s) ≤
      Real.sin θ ^ (d - 2) * K.ang (Real.cos θ))
    (hkin : ∀ r ≥ 0, K.kin r = r ^ γ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Vel d → ℝ, Measurable g →
      (∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) ≤
        B * nonIsotropicEnergy K g := by
  obtain ⟨A, hA, ht, hJ⟩ :=
    exists_lintegral_maxwellianDifferenceEnergy_ge hb hd hs hθ hθπ hc hlo hkin
  refine ⟨A⁻¹, ENNReal.inv_ne_top.mpr hA.ne', fun g hg => ?_⟩
  have h := (hJ g hg).trans (show _ ≤ nonIsotropicEnergy K g from le_add_self)
  calc
    _ = A⁻¹ * (A * ∫⁻ v : Vel d, ENNReal.ofReal (bracket v ^ (γ + 2 * s) * g v ^ 2)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hA.ne' ht, one_mul]
    _ ≤ _ := mul_le_mul_right h _

end KineticTheory.Boltzmann

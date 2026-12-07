import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.WeightedDissipation.TailIdentities

/-!
# AMSY Proposition 4.7, part 2: the angular constants and the `δ^γ` error terms

The terms of (4.27), (4.30) and (4.33) carry the tail kinetic factor
`Φ₂ ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}` (`tail_kin_le`). After the Cauchy–Schwarz steps of the paper
each is bounded by `δ^γ b₁(cos θ) (F(v) ρ(v⋆) + ρ(v) F(v⋆) + ρ(v) F(v′))`, with
`F = ⟨·⟩^{2k+γ} h²` and `ρ = ⟨·⟩^{-4}` (`tail_error_le`), whose integral is `δ^γ C_ε ‖F‖₁`
(`exists_lintegral_tail_error_le`); `C_ε` contains `‖b₁‖` and the singular-change constant
`∫ sin^{-3}(θ/2) b₁`, both finite at a positive angular cutoff.
-/

open MeasureTheory Set PDEResLib Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff

/-- Three-dimensional real velocity space. -/
local notation "V" => Vel 3
/-- The unit sphere centered at the origin of `Vel 3`. -/
local notation "S" => sphere (0 : Vel 3) 1
/-- Two incoming velocities together with a unit scattering direction. -/
local notation "Z" => (V × V) × S

/-! ### The angular constants -/

variable {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}

/-- `‖b₁‖ = 2π ∫ b₁ < ∞` at a positive angular cutoff (tail bound). -/
theorem angularIntegral_angularTruncation_ne_top (h : HasAngularTailBound K s C) {ε : ℝ}
    (hε : ε ∈ Ioc 0 Real.pi) :
    angularIntegral (fun t => ENNReal.ofReal ((K.angularTruncation ε).ang t)) ≠ ⊤ := by
  have hb := K.measurable_angularTruncation_ang h.measurable_ang ε
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : 0 ≤ (1 : ℝ))
  have h1 := lintegral_toSphere_comp_inner_eq_lintegral_Ioo (E := V) (by simp [Vel]) he
    hb.ennreal_ofReal
  have h2 := lintegral_sphere_eq_angularMass hb he
  unfold angularIntegral
  change ∫⁻ σ : S, ENNReal.ofReal ((K.angularTruncation ε).ang ⟪e, (σ : V)⟫)
    ∂(volume : Measure V).toSphere = _ at h2
  rw [← h1, h2]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
    (cutoffAngularMass_le h hε))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

/-- The singular-change constant `2π ∫ sin^{-γ-3}(θ/2) b₁ < ∞`: on the support of `b₁`,
`sin(θ/2) ≥ sin(ε/2)`. -/
theorem angularIntegral_partner_angularTruncation_ne_top (h : HasAngularTailBound K s C)
    {ε : ℝ} (hε : ε ∈ Ioc 0 Real.pi) {γ : ℝ} (hγ : 0 ≤ γ) :
    angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) *
      ENNReal.ofReal ((K.angularTruncation ε).ang t)) ≠ ⊤ := by
  have hpos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.1]) (by linarith [hε.2, Real.pi_pos])
  have hle : (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) *
      ENNReal.ofReal ((K.angularTruncation ε).ang t)) ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t => ENNReal.ofReal (Real.sin (ε / 2) ^ (-γ - 3)) *
        ENNReal.ofReal ((K.angularTruncation ε).ang t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases h0 : (K.angularTruncation ε).ang t = 0
    · simp [h0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hεt : ε < Real.arccos t := by
      by_contra hn
      apply h0
      change Boltzmann.angularTruncation (fun _ t => K.ang t) ε 0 t = 0
      unfold Boltzmann.angularTruncation
      rw [if_neg hn]
    have hst : Real.sin (ε / 2) ≤ sinHalf t := by
      rw [← sin_arccos_div_two ⟨ht.1.le, ht.2.le⟩]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hε.1, Real.pi_pos])
        (by linarith [Real.arccos_le_pi t]) (by linarith)
    exact Real.rpow_le_rpow_of_nonpos hpos hst (by linarith)
  unfold angularIntegral
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := angularIntegral_angularTruncation_ne_top h hε
  unfold angularIntegral at h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (fun ht => h (by rw [ht, ENNReal.mul_top (by simp [Real.pi_pos])]))

/-! ### The pointwise error bound -/

/-- `⟨y⟩^a ⟨y⟩^b = ⟨y⟩^{a+b}`. -/
theorem bracket_rpow_mul_rpow (y : V) (a b : ℝ) :
    bracket y ^ a * bracket y ^ b = bracket y ^ (a + b) :=
  (Real.rpow_add (bracket_pos y) a b).symm

/-- If `a ≤ b`, then `bracket y ^ a` is bounded above by `bracket y ^ b`. -/
theorem bracket_rpow_mono (y : V) {a b : ℝ} (hab : a ≤ b) : bracket y ^ a ≤ bracket y ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_bracket y) hab

/-- `|x| |y| ≤ ½ (x² + y²)`. -/
theorem abs_mul_abs_le_half_sq_add (x y : ℝ) : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

/-- **The `δ^γ` terms of Proposition 4.7, pointwise.** With `F = ⟨·⟩^{2k+γ} f²`,
`ρ = ⟨·⟩^{-4}`: the two error terms of `tail_integrand_le` are at most
`δ^γ b₁ c (F(v) ρ(v⋆) + ρ(v) F(v⋆) + ρ(v) F(v′))`. Inputs: `Φ₂ ≤ 4 δ^γ ⟨v⟩^{2γ} ⟨v⋆⟩^{2γ}`
(`hB₂`), the weight expansion (`hΔ`) and `µ ⟨·⟩^{2k+2γ} ≤ c_µ ρ`. -/
theorem tail_error_le {γ k δ C₄ C₅ cμ B₂ b s mv mw fv fw fp Δ : ℝ} {v w p : V}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hk : 4 ≤ k) (hδ : 0 < δ) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hb : 0 ≤ b) (hs1 : s ≤ 1) (hmv : 0 ≤ mv) (hmw : 0 ≤ mw)
    (hB₂0 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ 4 * δ ^ γ * ((bracket v ^ γ) ^ 2 * (bracket w ^ γ) ^ 2) * b)
    (hΔ : b ≠ 0 → Δ ≤ 2 ^ k * C₅ * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)))
    (hmuv : mv * bracket v ^ (2 * k + 2 * γ) ≤ cμ * bracket v ^ (-4 : ℝ))
    (hmuw : mw * bracket w ^ (2 * k + 2 * γ) ≤ cμ * bracket w ^ (-4 : ℝ)) :
    B₂ * mw * fv ^ 2 * Δ / 2 +
        B₂ * mv * |fw| * (C₄ * s * bracket v ^ k * bracket w * |bracket p ^ k * fp| +
          bracket v ^ k * (|bracket p ^ k * fp| + |bracket v ^ k * fv|)) ≤
      δ ^ γ * b * ((2 ^ (k + 1) * C₅ + 2 * C₄ + 4) * cμ) *
        (bracket v ^ (2 * k + γ) * fv ^ 2 * bracket w ^ (-4 : ℝ) +
          bracket v ^ (-4 : ℝ) * (bracket w ^ (2 * k + γ) * fw ^ 2) +
          bracket v ^ (-4 : ℝ) * (bracket p ^ (2 * k + γ) * fp ^ 2)) := by
  have hbv := bracket_pos v
  have hbw := bracket_pos w
  have hbp := bracket_pos p
  have hδγ : 0 < δ ^ γ := Real.rpow_pos_of_pos hδ γ
  have hcμ : 0 ≤ cμ := by
    have := hmuv
    have h1 : 0 ≤ mv * bracket v ^ (2 * k + 2 * γ) := by positivity
    have h2 : 0 < bracket v ^ (-4 : ℝ) := Real.rpow_pos_of_pos hbv _
    nlinarith
  have hsq (y : V) : (bracket y ^ γ) ^ 2 = bracket y ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos y).le]; ring_nf
  rw [hsq, hsq] at hB₂
  -- smaller µ-weights
  have hmuv' (q : ℝ) (hq : q ≤ 2 * k + 2 * γ) : mv * bracket v ^ q ≤ cμ * bracket v ^ (-4 : ℝ) :=
    (mul_le_mul_of_nonneg_left (bracket_rpow_mono v hq) hmv).trans hmuv
  have hρv : bracket v ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by norm_num)
  set Fv := bracket v ^ (2 * k + γ) * fv ^ 2
  set Fw := bracket w ^ (2 * k + γ) * fw ^ 2
  set Fp := bracket p ^ (2 * k + γ) * fp ^ 2
  set ρv := bracket v ^ (-4 : ℝ)
  set ρw := bracket w ^ (-4 : ℝ)
  have hFv : 0 ≤ Fv := by positivity
  have hFw : 0 ≤ Fw := by positivity
  have hFp : 0 ≤ Fp := by positivity
  have hρv0 : 0 ≤ ρv := by positivity
  have hρw0 : 0 ≤ ρw := by positivity
  -- term A
  have hA : B₂ * mw * fv ^ 2 * Δ / 2 ≤ δ ^ γ * b * (2 ^ (k + 1) * C₅ * cμ) * (Fv * ρw) := by
    by_cases hb0 : b = 0
    · have : B₂ = 0 := le_antisymm (by rw [hb0, mul_zero] at hB₂; exact hB₂) hB₂0
      rw [this, hb0]; simp
    rcases le_or_gt Δ 0 with hΔ0 | hΔ0
    · have : B₂ * mw * fv ^ 2 * Δ / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ0)
          (by norm_num)
      exact this.trans (by positivity)
    have hΔ' := hΔ hb0
    have e1 : bracket v ^ (2 * γ) * bracket v ^ (2 * k - 1) ≤ bracket v ^ (2 * k + γ) := by
      rw [bracket_rpow_mul_rpow]; exact bracket_rpow_mono v (by linarith)
    have e2 : mw * (bracket w ^ (2 * γ) * bracket w ^ (2 * k)) ≤ cμ * ρw := by
      rw [bracket_rpow_mul_rpow, show 2 * γ + 2 * k = 2 * k + 2 * γ by ring]; exact hmuw
    have hBΔ : B₂ * Δ ≤ (4 * δ ^ γ * (bracket v ^ (2 * γ) * bracket w ^ (2 * γ)) * b) *
        (2 ^ k * C₅ * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k))) :=
      mul_le_mul hB₂ hΔ' hΔ0.le (by positivity)
    have hfin : (bracket v ^ (2 * γ) * bracket v ^ (2 * k - 1) * fv ^ 2) *
        (mw * (bracket w ^ (2 * γ) * bracket w ^ (2 * k))) ≤ Fv * (cμ * ρw) :=
      mul_le_mul (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) e2 (by positivity) hFv
    calc B₂ * mw * fv ^ 2 * Δ / 2 = (B₂ * Δ) * (mw * fv ^ 2) / 2 := by ring
      _ ≤ ((4 * δ ^ γ * (bracket v ^ (2 * γ) * bracket w ^ (2 * γ)) * b) *
            (2 ^ k * C₅ * (bracket v ^ (2 * k - 1) * bracket w ^ (2 * k)))) * (mw * fv ^ 2) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBΔ (by positivity))
            (by norm_num)
      _ = δ ^ γ * b * (2 ^ k * 2 * C₅) * ((bracket v ^ (2 * γ) * bracket v ^ (2 * k - 1) *
            fv ^ 2) * (mw * (bracket w ^ (2 * γ) * bracket w ^ (2 * k)))) := by ring
      _ ≤ δ ^ γ * b * (2 ^ k * 2 * C₅) * (Fv * (cμ * ρw)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = δ ^ γ * b * (2 ^ (k + 1) * C₅ * cμ) * (Fv * ρw) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  -- term B
  set Hp := bracket p ^ k * fp
  set Hv := bracket v ^ k * fv
  have hHp : Hp ^ 2 ≤ Fp := by
    simp only [Hp, Fp, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbp.le]
    exact bracket_rpow_mono p (by push_cast; linarith)
  have hHv : Hv ^ 2 = bracket v ^ (2 * k) * fv ^ 2 := by
    simp only [Hv, mul_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbv.le]; push_cast; ring_nf
  have hE : C₄ * s * bracket v ^ k * bracket w * |Hp| + bracket v ^ k * (|Hp| + |Hv|) ≤
      (C₄ + 1) * bracket v ^ k * bracket w * |Hp| + bracket v ^ k * |Hv| := by
    have h1 : C₄ * s ≤ C₄ := mul_le_of_le_one_right hC₄ hs1
    have h2 : bracket v ^ k * |Hp| ≤ bracket v ^ k * bracket w * |Hp| := by
      have := one_le_bracket w
      have : 0 ≤ bracket v ^ k * |Hp| := by positivity
      nlinarith
    have h3 : C₄ * s * bracket v ^ k * bracket w * |Hp| ≤ C₄ * bracket v ^ k * bracket w * |Hp| :=
      by gcongr
    nlinarith
  have hB1 : B₂ * mv * |fw| * ((C₄ + 1) * bracket v ^ k * bracket w * |Hp|) ≤
      δ ^ γ * b * (2 * (C₄ + 1) * cμ) * (ρv * Fw + ρv * Fp) := by
    have hw1 : (|fw| * bracket w ^ (2 * γ + 1)) ^ 2 ≤ Fw := by
      have hsq2 : (bracket w ^ (2 * γ + 1)) ^ 2 = bracket w ^ (2 * (2 * γ + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbw.le]; push_cast; ring_nf
      rw [mul_pow, hsq2, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono w (by linarith)) (sq_nonneg _)
    have hmk : mv * (bracket v ^ (2 * γ) * bracket v ^ k) ≤ cμ * ρv := by
      rw [bracket_rpow_mul_rpow]; exact hmuv' _ (by linarith)
    have hamgm := abs_mul_abs_le_half_sq_add (|fw| * bracket w ^ (2 * γ + 1)) Hp
    rw [abs_of_nonneg (by positivity)] at hamgm
    have hw : bracket w ^ (2 * γ) * bracket w = bracket w ^ (2 * γ + 1) := by
      rw [Real.rpow_add hbw, Real.rpow_one]
    calc B₂ * mv * |fw| * ((C₄ + 1) * bracket v ^ k * bracket w * |Hp|)
        ≤ (4 * δ ^ γ * (bracket v ^ (2 * γ) * bracket w ^ (2 * γ)) * b) * mv * |fw| *
            ((C₄ + 1) * bracket v ^ k * bracket w * |Hp|) := by gcongr
      _ = 4 * δ ^ γ * b * (C₄ + 1) * (mv * (bracket v ^ (2 * γ) * bracket v ^ k)) *
            (|fw| * (bracket w ^ (2 * γ) * bracket w) * |Hp|) := by ring
      _ ≤ 4 * δ ^ γ * b * (C₄ + 1) * (cμ * ρv) * ((Fw + Fp) / 2) := by
          rw [hw]
          gcongr
          exact hamgm.trans (div_le_div_of_nonneg_right (add_le_add hw1 hHp) (by norm_num))
      _ = δ ^ γ * b * (2 * (C₄ + 1) * cμ) * (ρv * Fw + ρv * Fp) := by ring
  have hB2 : B₂ * mv * |fw| * (bracket v ^ k * |Hv|) ≤
      δ ^ γ * b * (2 * cμ) * (ρv * Fw + Fv * ρw) := by
    have hw1 : (|fw| * bracket w ^ (2 * γ + 2)) ^ 2 ≤ Fw := by
      have hsq2 : (bracket w ^ (2 * γ + 2)) ^ 2 = bracket w ^ (2 * (2 * γ + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbw.le]; push_cast; ring_nf
      rw [mul_pow, hsq2, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_mono w (by linarith)) (sq_nonneg _)
    have hmk : mv * (bracket v ^ (2 * γ) * bracket v ^ k) ≤ cμ * ρv := by
      rw [bracket_rpow_mul_rpow]; exact hmuv' _ (by linarith)
    have hmk' : mv * (bracket v ^ (2 * γ) * bracket v ^ k) * (Hv * bracket w ^ (-2 : ℝ)) ^ 2 ≤
        cμ * (Fv * ρw) := by
      have hw2 : (bracket w ^ (-2 : ℝ)) ^ 2 = ρw := by
        show _ = bracket w ^ (-4 : ℝ)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbw.le]; norm_num
      rw [mul_pow, hw2, hHv]
      have hq : mv * (bracket v ^ (2 * γ) * bracket v ^ k) * bracket v ^ (2 * k) =
          mv * bracket v ^ (k + γ) * bracket v ^ (2 * k + γ) := by
        rw [bracket_rpow_mul_rpow, mul_assoc, bracket_rpow_mul_rpow, mul_assoc,
          bracket_rpow_mul_rpow]; ring_nf
      have hm : mv * bracket v ^ (k + γ) ≤ cμ :=
        (hmuv' _ (by linarith)).trans (mul_le_of_le_one_right hcμ hρv)
      calc mv * (bracket v ^ (2 * γ) * bracket v ^ k) * (bracket v ^ (2 * k) * fv ^ 2 * ρw)
          = (mv * (bracket v ^ (2 * γ) * bracket v ^ k) * bracket v ^ (2 * k)) * fv ^ 2 * ρw := by
            ring
        _ = mv * bracket v ^ (k + γ) * (bracket v ^ (2 * k + γ) * fv ^ 2) * ρw := by rw [hq]; ring
        _ ≤ cμ * (bracket v ^ (2 * k + γ) * fv ^ 2) * ρw := by gcongr
        _ = cμ * (Fv * ρw) := by ring
    have hamgm := abs_mul_abs_le_half_sq_add (|fw| * bracket w ^ (2 * γ + 2))
      (Hv * bracket w ^ (-2 : ℝ))
    rw [abs_of_nonneg (by positivity), abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hbw.le _)] at hamgm
    have hw : bracket w ^ (2 * γ) = bracket w ^ (2 * γ + 2) * bracket w ^ (-2 : ℝ) := by
      rw [bracket_rpow_mul_rpow]; ring_nf
    have hmv0 : 0 ≤ mv * (bracket v ^ (2 * γ) * bracket v ^ k) := by positivity
    calc B₂ * mv * |fw| * (bracket v ^ k * |Hv|)
        ≤ (4 * δ ^ γ * (bracket v ^ (2 * γ) * bracket w ^ (2 * γ)) * b) * mv * |fw| *
            (bracket v ^ k * |Hv|) := by gcongr
      _ = 4 * δ ^ γ * b * (mv * (bracket v ^ (2 * γ) * bracket v ^ k)) *
            ((|fw| * bracket w ^ (2 * γ + 2)) * (|Hv| * bracket w ^ (-2 : ℝ))) := by
          rw [hw]; ring
      _ ≤ 4 * δ ^ γ * b * (mv * (bracket v ^ (2 * γ) * bracket v ^ k)) *
            ((Fw + (Hv * bracket w ^ (-2 : ℝ)) ^ 2) / 2) := by
          gcongr
          exact hamgm.trans (div_le_div_of_nonneg_right (add_le_add_left hw1 _) (by norm_num))
      _ = 2 * δ ^ γ * b * ((mv * (bracket v ^ (2 * γ) * bracket v ^ k)) * Fw +
            mv * (bracket v ^ (2 * γ) * bracket v ^ k) * (Hv * bracket w ^ (-2 : ℝ)) ^ 2) := by
          ring
      _ ≤ 2 * δ ^ γ * b * (cμ * ρv * Fw + cμ * (Fv * ρw)) := by
          gcongr
      _ = δ ^ γ * b * (2 * cμ) * (ρv * Fw + Fv * ρw) := by ring
  have hsplit : B₂ * mv * |fw| * (C₄ * s * bracket v ^ k * bracket w * |Hp| +
      bracket v ^ k * (|Hp| + |Hv|)) ≤
      B₂ * mv * |fw| * ((C₄ + 1) * bracket v ^ k * bracket w * |Hp|) +
        B₂ * mv * |fw| * (bracket v ^ k * |Hv|) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  calc _ ≤ δ ^ γ * b * (2 ^ (k + 1) * C₅ * cμ) * (Fv * ρw) +
        (δ ^ γ * b * (2 * (C₄ + 1) * cμ) * (ρv * Fw + ρv * Fp) +
          δ ^ γ * b * (2 * cμ) * (ρv * Fw + Fv * ρw)) :=
        add_le_add hA (hsplit.trans (add_le_add hB1 hB2))
    _ = δ ^ γ * b * ((2 ^ (k + 1) * C₅ * cμ + 2 * cμ) * (Fv * ρw) +
          (2 * (C₄ + 1) * cμ + 2 * cμ) * (ρv * Fw) + 2 * (C₄ + 1) * cμ * (ρv * Fp)) := by ring
    _ ≤ δ ^ γ * b * (((2 ^ (k + 1) * C₅ + 2 * C₄ + 4) * cμ) * (Fv * ρw) +
          ((2 ^ (k + 1) * C₅ + 2 * C₄ + 4) * cμ) * (ρv * Fw) +
          ((2 ^ (k + 1) * C₅ + 2 * C₄ + 4) * cμ) * (ρv * Fp)) := by
        have h2 : 0 ≤ 2 ^ (k + 1) * C₅ * cμ := by positivity
        have hC₄cμ : 0 ≤ C₄ * cμ := mul_nonneg hC₄ hcμ
        have e : (2 ^ (k + 1) * C₅ + 2 * C₄ + 4) * cμ =
            2 ^ (k + 1) * C₅ * cμ + 2 * (C₄ * cμ) + 4 * cμ := by ring
        have e2 : 2 * (C₄ + 1) * cμ = 2 * (C₄ * cμ) + 2 * cμ := by ring
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by rw [e]; linarith) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by rw [e, e2]; linarith) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by rw [e, e2]; linarith) (by positivity)
    _ = _ := by ring

/-! ### Finiteness of the collision integrals -/

section Finite

variable {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
include hγ hγ₁

/-- The nonnegative extended-real value of `‖v - w‖ ^ γ` is bounded above by `ENNReal.ofReal 2 *
(ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (bracket w ^ γ))`. -/
theorem ofReal_norm_sub_rpow_le (v w : V) :
    ENNReal.ofReal (‖v - w‖ ^ γ) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (bracket v ^ γ) * ENNReal.ofReal (bracket w ^ γ)) := by
  rw [← ENNReal.ofReal_mul (bracket_rpow_nonneg _ _), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_rpow_le_two_mul_bracket hγ hγ₁ v w)

/-- `∫∫ |v - w|^γ A(v) B(w) ≤ 2 ∫ ⟨·⟩^γ A ∫ ⟨·⟩^γ B`. -/
theorem lintegral_speed_mul_le {A B : V → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ y : V × V, ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * B y.2
        ∂((volume : Measure V).prod volume) ≤
      ENNReal.ofReal 2 * ((∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * A v) *
        ∫⁻ w, ENNReal.ofReal (bracket w ^ γ) * B w) := by
  have hF₁ : Measurable fun v : V => ENNReal.ofReal (bracket v ^ γ) * A v :=
    (continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul hA
  have hF₂ : Measurable fun v : V => ENNReal.ofReal (bracket v ^ γ) * B v :=
    (continuous_bracket_rpow γ).measurable.ennreal_ofReal.mul hB
  rw [← lintegral_prod_mul hF₁.aemeasurable hF₂.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  calc ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * B y.2
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (bracket y.1 ^ γ) *
          ENNReal.ofReal (bracket y.2 ^ γ)) * A y.1 * B y.2 := by
        gcongr; exact ofReal_norm_sub_rpow_le hγ hγ₁ _ _
    _ = _ := by ring

/-- Pair integrals `∫ |u|^γ b(cos θ) A(v) B(v⋆)` are finite when `‖b‖`, `∫ ⟨·⟩^γ A`,
`∫ ⟨·⟩^γ B` are. -/
theorem lintegral_speed_angular_pair_ne_top {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hbm : angularIntegral b ≠ ⊤) {A B : V → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * A v ≠ ⊤)
    (hB' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * B v ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) * A x.1.1 * B x.1.2
      ∂collisionBase ≠ ⊤ := by
  have hH : Measurable fun y : V × V => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * B y.2 :=
    ((by fun_prop : Measurable fun y : V × V => ‖y.1 - y.2‖ ^ γ).ennreal_ofReal.mul
      (hA.comp measurable_fst)).mul (hB.comp measurable_snd)
  have he : (fun x : Z => ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) *
      A x.1.1 * B x.1.2) = fun x => b (collisionCos x) *
        (fun y : V × V => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * B y.2) x.1 := by
    funext x; simp only [collisionSpeedPow]; ring
  rw [he, lintegral_angular_mul_pair hb hH]
  exact ENNReal.mul_ne_top hbm (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hA' hB')) (lintegral_speed_mul_le hγ hγ₁ hA hB))

/-- Integrals `∫ |u|^γ b(cos θ) A(v) G(v′)` (singular change) are finite. -/
theorem lintegral_speed_angular_partner_ne_top {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : b 1 = 0)
    (hbm : angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 - t) / 2)) ^ (-γ - 3)) *
      b t) ≠ ⊤) {A G : V → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * A v ≠ ⊤)
    (hG' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * G v ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) * A x.1.1 *
      G (postVel x.1.1 x.1.2 x.2) ∂collisionBase ≠ ⊤ := by
  rw [lintegral_angular_mul_postVel_partner hb hb₀ γ hA hG]
  refine ENNReal.mul_ne_top hbm (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 2)) (ENNReal.mul_ne_top hA' hG')) ?_)
  refine le_trans (le_of_eq ?_) (lintegral_speed_mul_le hγ hγ₁ hA hG)
  rw [lintegral_prod (fun y : V × V => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * G y.2)
    (((by fun_prop : Measurable fun y : V × V => ‖y.1 - y.2‖ ^ γ
    ).ennreal_ofReal.mul (hA.comp measurable_fst)).mul (hG.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_const_mul _ (f := fun w => ENNReal.ofReal (‖v - w‖ ^ γ) * G w)
    (((by fun_prop : Measurable fun w : V => ‖v - w‖ ^ γ)).ennreal_ofReal.mul hG)]
  refine lintegral_congr fun w => ?_
  simp only
  ring

/-- Integrals `∫ |u|^γ b(cos θ) A(v⋆) G(v′)` (regular change) are finite. -/
theorem lintegral_speed_angular_incoming_ne_top {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hb₀ : b (-1) = 0)
    (hbm : angularIntegral (fun t => ENNReal.ofReal ((Real.sqrt ((1 + t) / 2)) ^ (-γ - 3)) *
      b t) ≠ ⊤) {A G : V → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G)
    (hA' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * A v ≠ ⊤)
    (hG' : ∫⁻ v, ENNReal.ofReal (bracket v ^ γ) * G v ≠ ⊤) :
    ∫⁻ x, ENNReal.ofReal (collisionSpeedPow γ x) * b (collisionCos x) * A x.1.2 *
      G (postVel x.1.1 x.1.2 x.2) ∂collisionBase ≠ ⊤ := by
  rw [lintegral_angular_mul_postVel_incoming hb hb₀ γ hA hG]
  refine ENNReal.mul_ne_top hbm (ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 2)) (ENNReal.mul_ne_top hA' hG')) ?_)
  refine le_trans (le_of_eq ?_) (lintegral_speed_mul_le hγ hγ₁ hA hG)
  rw [lintegral_prod (fun y : V × V => ENNReal.ofReal (‖y.1 - y.2‖ ^ γ) * A y.1 * G y.2)
    (((by fun_prop : Measurable fun y : V × V => ‖y.1 - y.2‖ ^ γ
    ).ennreal_ofReal.mul (hA.comp measurable_fst)).mul (hG.comp measurable_snd)).aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_const_mul _ (f := fun v => ENNReal.ofReal (‖v - w‖ ^ γ) * G v)
    (((by fun_prop : Measurable fun v : V => ‖v - w‖ ^ γ)).ennreal_ofReal.mul hG)]
  refine lintegral_congr fun v => ?_
  simp only
  rw [norm_sub_rev v w]
  ring

end Finite

end KineticTheory.Boltzmann.AMSY

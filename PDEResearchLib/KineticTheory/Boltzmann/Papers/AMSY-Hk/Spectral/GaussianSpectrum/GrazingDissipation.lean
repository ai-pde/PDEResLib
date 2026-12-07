import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingMixedPairing

/-!
# Lemma 2.3 and Proposition 4.1 of AMSY: the grazing part `Λ₂ = -L(µ)_{Φ,b₂}`

AMSY, Lemma 2.3: for `h ∈ H^s`, `H = µ^{-1/2} h` and `b₂ = b 1_{θ ≤ ε}`,

  `∫ b₂ µ⋆ µ (H′ - H)² ≥ c Σ_{g = h^±} ‖ĝ |ξ|^s 1_{|ξ| ≥ 1/ε}‖² - C ‖θ² b₂‖ ‖h‖²`,

and Proposition 4.1: for the kinetic factor `Φ = |u|^γ`,

  `⟨L(µ)_{Φ,b₂} h, h⟩ ≤ -c κ₀ Σ_{g = h^±} ‖(⟨·⟩^{γ/2} g)^∧ |ξ|^s 1_{|ξ| ≥ 1/ε}‖²`
  `                    + C ‖θ² b₂‖ ‖⟨v⟩^{γ/2} h‖²`.

The proofs assemble the steps of the paper: (4.5)–(4.6) split `-⟨L_{Φ,b₂} h, h⟩` into the
single-particle form `P(h) = ½ ∫ B₂ µ⋆ µ (H′ - H)²` and the mixed term, which is (4.8)
(`exists_particleDirichletForm_grazing_le`); the positive/negative parts and the cancellation lemma
reduce `P` to the energies `N(g) = ∫ B₂ µ⋆ (g′ - g)²` (`GrazingCancellation`); the technique of
[9] passes from `|u|^γ` to the weight `⟨v⟩^{γ/2}` (`GrazingWeight`); and the Fourier lower bound
(`GrazingFourier`) gives the high frequencies.

## Deviations from the paper (recorded in the design note)

* The Fourier constant `c` depends on `ε` (the library's Fourier lower bound is existential in
  the constant); the error constant `C` is independent of `ε`, which is what Theorem 4.1 uses.
* Proposition 4.1 carries the additional error `λ ε^{-2s} ‖⟨v⟩^{γ/2} h‖²`: it comes from the
  removal of the near-diagonal velocities, which replaces the partition of unity of [9]. It is of
  the size of the low frequencies `|ξ| < 1/ε`, and Theorem 4.1 absorbs it with the `‖b₁‖` term,
  exactly as it absorbs the low frequencies.
* Inputs are measurable with `⟨v⟩^{γ/2} h ∈ L¹ ∩ L²` (the Fourier integral is used for
  `ĝ`); Theorem 4.1 applies them to Schwartz functions and passes to the operator domain.

## Main results

* `exists_lemma23`: Lemma 2.3.
* `exists_grazing_dissipation`: Proposition 4.1.
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff KineticTheory.AveragingLemma

/-- The high-frequency `Ḣ^s` energy `‖ĝ |ξ|^s 1_{|ξ| ≥ 1/ε}‖²` of a real function (Fourier
integral). -/
def highFrequencyEnergy (s ε : ℝ) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : Vel 3 in {ξ | ε⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
    ENNReal.ofReal (‖𝓕 (fun v => (g v : ℂ)) ξ‖ ^ 2)

/-- The full energy is the high-frequency energy plus at most `ε^{-2s} ‖G‖²` (Plancherel). -/
theorem velocityFrequencyEnergy_le_highFrequencyEnergy_add {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε)
    {G : Vel 3 → ℝ} (hGi : Integrable G) (hG : MemLp G 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hG) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      highFrequencyEnergy s ε G + ENNReal.ofReal (ε ^ (-2 * s)) *
        ∫⁻ v, ENNReal.ofReal (G v ^ 2) := by
  have hGc : Integrable fun v => (G v : ℂ) := hGi.ofReal
  have hae : ⇑(𝓕 (realL2 hG) : Lp ℂ 2 (volume : Measure (Vel 3))) =ᵐ[volume]
      𝓕 (fun v => (G v : ℂ)) := by
    have h := FourierL2.coeFn_fourier_ae_eq (realL2 hG) (hGc.congr (coeFn_realL2 hG).symm)
    exact h.trans (Filter.EventuallyEq.of_eq (funext fun ξ =>
      Real.fourier_congr_ae (coeFn_realL2 hG) ξ))
  have hsplit (ξ : Vel 3) : ‖ξ‖ₑ ^ (2 * s) * ‖𝓕 (fun v => (G v : ℂ)) ξ‖ₑ ^ 2 ≤
      {ξ : Vel 3 | ε⁻¹ ≤ ‖ξ‖}.indicator (fun ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
        ENNReal.ofReal (‖𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2)) ξ +
      ENNReal.ofReal (ε ^ (-2 * s)) * ‖𝓕 (fun v => (G v : ℂ)) ξ‖ₑ ^ 2 := by
    have he : ‖ξ‖ₑ ^ (2 * s) * ‖𝓕 (fun v => (G v : ℂ)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * ENNReal.ofReal (‖𝓕 (fun v => (G v : ℂ)) ξ‖ ^ 2) := by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by linarith), ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hξ : ε⁻¹ ≤ ‖ξ‖
    · rw [indicator_of_mem (show ξ ∈ {ξ : Vel 3 | ε⁻¹ ≤ ‖ξ‖} from hξ), he]
      exact le_self_add
    · rw [indicator_of_notMem (show ξ ∉ {ξ : Vel 3 | ε⁻¹ ≤ ‖ξ‖} from hξ), zero_add]
      refine mul_le_mul_left ?_ _
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      push Not at hξ
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      calc ‖ξ‖ ^ (2 * s) ≤ (ε⁻¹) ^ (2 * s) :=
            Real.rpow_le_rpow (norm_nonneg _) hξ.le (by linarith)
        _ = ε ^ (-2 * s) := by rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; ring_nf
  unfold velocityFrequencyEnergy highFrequencyEnergy
  rw [lintegral_congr_ae (hae.mono fun ξ hξ => by rw [hξ])]
  refine (lintegral_mono hsplit).trans ?_
  have hF : Measurable fun ξ => ‖𝓕 (fun v => (G v : ℂ)) ξ‖ₑ ^ 2 :=
    (FourierL2.continuous_fourier_of_integrable hGc).enorm.measurable.pow_const 2
  rw [lintegral_add_left ((Measurable.indicator (by
      have := (FourierL2.continuous_fourier_of_integrable hGc).norm.measurable; fun_prop)
      (measurableSet_le measurable_const continuous_norm.measurable))),
    lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable),
    lintegral_const_mul _ hF]
  refine add_le_add le_rfl (le_of_eq ?_)
  congr 1
  rw [FourierL2.lintegral_enorm_fourier_sq_eq_ofReal hGc (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hG.integrable_sq),
    ofReal_integral_eq_lintegral_ofReal (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hG.integrable_sq)
      (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Helpers on the positive and negative parts -/

/-- If `f` is measurable, then `weightedVelocityEnergy γ (fun v => max (f v) 0) +
weightedVelocityEnergy γ (fun v => max (-f v) 0)` equals `weightedVelocityEnergy γ f`. -/
theorem weightedVelocityEnergy_posPart_add_negPart (γ : ℝ) {f : Vel 3 → ℝ} (hf : Measurable f) :
    weightedVelocityEnergy γ (fun v => max (f v) 0) +
        weightedVelocityEnergy γ (fun v => max (-f v) 0) = weightedVelocityEnergy γ f := by
  unfold weightedVelocityEnergy
  have hbr := (continuous_bracket_rpow (E := Vel 3) γ).measurable
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun v => ?_
  have hb := bracket_rpow_nonneg v γ
  rw [← ENNReal.ofReal_add (mul_nonneg hb (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))]
  congr 1
  dsimp only
  rcases le_total 0 (f v) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h0, max_eq_left (by linarith)]; ring

/-- `∫⁻ v, ENNReal.ofReal ((bracket v ^ (γ / 2) * g v) ^ 2)` equals `weightedVelocityEnergy γ g`.
-/
theorem lintegral_sq_bracket_rpow_mul (γ : ℝ) (g : Vel 3 → ℝ) :
    ∫⁻ v, ENNReal.ofReal ((bracket v ^ (γ / 2) * g v) ^ 2) = weightedVelocityEnergy γ g := by
  unfold weightedVelocityEnergy
  refine lintegral_congr fun v => ?_
  congr 1
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (bracket_pos v).le]
  norm_num

/-- The grazing moment `‖θ² b₂‖` is finite. -/
theorem grazingMoment_ne_top {K : CollisionKernel 3} {s : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs : s < 1) {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    grazingMoment K ε ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness)
    (grazingMoment_le h hs ⟨hε, hεπ.trans (by linarith [Real.pi_pos])⟩)

/-- Absorption in `ℝ≥0∞`: `Y ≤ Z + Y/2` and `Y < ∞` give `Y ≤ 2 Z`. -/
private theorem le_two_mul_of_le_add_half {Y Z : ℝ≥0∞} (hY : Y ≠ ⊤) (h : Y ≤ Z + 2⁻¹ * Y) :
    Y ≤ 2 * Z := by
  have hne : 2⁻¹ * Y ≠ ⊤ := ENNReal.mul_ne_top (by simp) hY
  have h' : 2⁻¹ * Y + 2⁻¹ * Y ≤ Z + 2⁻¹ * Y := calc
    2⁻¹ * Y + 2⁻¹ * Y = Y := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ Z + 2⁻¹ * Y := h
  have h'' := (ENNReal.add_le_add_iff_right hne).1 h'
  calc Y = 2 * (2⁻¹ * Y) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * Z := by gcongr

/-! ### Lemma 2.3 -/

/-! ### Proposition 4.1 -/

/-- One sign part in the proof of Proposition 4.1: with `G = ⟨v⟩^{γ/2} g`, the Fourier lower bound
`high(G) ≤ D N_{narrow}(G)`, the passage to the kinetic factor (technique of [9]) and the
near-diagonal estimate with `D R_r ≤ 1/2` give
`E_s(G) ≤ 2 D ((2/κ_r) N_Φ(g) + 2 Comm(g)) + 2 ε^{-2s} ‖G‖²`. -/
theorem velocityFrequencyEnergy_bracket_mul_le {K J : CollisionKernel 3} {s γ ε r : ℝ}
    {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1) (hJk : ∀ t ≥ 0, J.kin t = t ^ γ) (hJa : J.ang = (grazingKernel K ε).ang)
    (hJkm : Measurable J.kin) (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1) {D : ℝ≥0∞}
    (hF : ∀ {G : Vel 3 → ℝ}, Measurable G → Integrable G → Integrable (fun v => G v ^ 2) →
      highFrequencyEnergy s ε G ≤
        D * collisionDifferenceEnergyWith (maxwellGrazingKernel K ε) narrowGaussian G)
    (hDr : D * (C * ENNReal.ofReal (4 * angularMomentConst 3 s * Real.pi ^ (2 * s) *
      r ^ (2 * s)) * volume (ball (0 : Vel 3) 1)) ≤ 2⁻¹)
    {g G : Vel 3 → ℝ} (hg : Measurable g) (hG : G = fun v => bracket v ^ (γ / 2) * g v)
    (hGi : Integrable G) (hG2 : MemLp G 2 volume)
    (hfin : velocityFrequencyEnergy s ⇑(𝓕 (realL2 hG2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠
      ⊤) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hG2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≤
      2 * (D * (ENNReal.ofReal (2 / (r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4)) *
          collisionDifferenceEnergyWith J (stdMaxwellian 3) g +
            2 * grazingCommutatorEnergy K ε γ g)) +
        2 * ENNReal.ofReal (ε ^ (-2 * s)) * weightedVelocityEnergy γ g := by
  subst hG
  have hGm : Measurable fun v => bracket v ^ (γ / 2) * g v :=
    (continuous_bracket_rpow (E := Vel 3) _).measurable.mul hg
  have h1 := velocityFrequencyEnergy_le_highFrequencyEnergy_add hs0.le hε hGi hG2
  have hWG : ∫⁻ v, ENNReal.ofReal ((fun v => bracket v ^ (γ / 2) * g v) v ^ 2) =
      weightedVelocityEnergy γ g := lintegral_sq_bracket_rpow_mul γ g
  rw [hWG] at h1
  have h2 := hF hGm hGi hG2.integrable_sq
  have h3 := collisionDifferenceEnergyWith_weight_le h.measurable_ang hγ hγ' hJk hJa hJkm hr hr1 hg
  have h4 := grazingDiagonalEnergy_le h hs0.le hs (ε := ε) hr hr1 hGm hG2
  set Y := velocityFrequencyEnergy s ⇑(𝓕 (realL2 hG2) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set Q := ENNReal.ofReal (2 / (r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4))
  set Cr := C * ENNReal.ofReal (4 * angularMomentConst 3 s * Real.pi ^ (2 * s) *
      r ^ (2 * s)) * volume (ball (0 : Vel 3) 1)
  set N := collisionDifferenceEnergyWith J (stdMaxwellian 3) g
  set Cm := grazingCommutatorEnergy K ε γ g
  set e := ENNReal.ofReal (ε ^ (-2 * s))
  set W := weightedVelocityEnergy γ g
  have key : Y ≤ (D * (Q * N + 2 * Cm) + e * W) + 2⁻¹ * Y := calc
    Y ≤ highFrequencyEnergy s ε (fun v => bracket v ^ (γ / 2) * g v) + e * W := h1
    _ ≤ D * (Q * N + 2 * Cm + Cr * Y) + e * W := by
        refine add_le_add (h2.trans (mul_le_mul_right (h3.trans ?_) _)) le_rfl
        exact add_le_add le_rfl h4
    _ = D * (Q * N + 2 * Cm) + (D * Cr) * Y + e * W := by ring
    _ ≤ D * (Q * N + 2 * Cm) + 2⁻¹ * Y + e * W := by gcongr
    _ = _ := by ring
  refine (le_two_mul_of_le_add_half hfin key).trans_eq ?_
  ring

/-- **AMSY, Proposition 4.1** (grazing part, `Φ = |u|^γ`, `b₂ = b 1_{θ ≤ ε}`): there are `C`,
independent of `ε`, and `λ₀ = λ₀(ε) > 0` such that, for `0 < λ ≤ λ₀` and real `h` with
`⟨v⟩^{γ/2} h ∈ L¹ ∩ H^s`,

  `λ Σ_{g = (⟨v⟩^{γ/2} h)^±} ‖g‖²_{Ḣ^s} ≤ -⟨L(µ)_{Φ,b₂} h, h⟩ + 2λ ε^{-2s} ‖⟨v⟩^{γ/2} h‖²
      + C ‖θ² b₂‖ ‖⟨v⟩^{γ/2} h‖²`,

where `-⟨L(µ)_{Φ,b₂} h, h⟩ = linearizedDirichletForm J h`. The full `Ḣ^s` energy replaces the
paper's high frequencies `|ξ| ≥ 1/ε`: the difference is the term `2λ ε^{-2s} ‖⟨v⟩^{γ/2} h‖²`. -/
theorem exists_grazing_dissipation {K : CollisionKernel 3} {s a c γ : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ C₁ : ℝ≥0∞, C₁ ≠ ⊤ ∧ ∀ {J : CollisionKernel 3} {ε : ℝ}, (∀ r ≥ 0, J.kin r = r ^ γ) →
      J.ang = (grazingKernel K ε).ang → Measurable J.kin → 0 < ε → ε ≤ a →
      ε ≤ Real.pi / 2 → ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ lam₀ →
      ∀ {f : Vel 3 → ℝ}, Measurable f →
      ∀ (_ : Integrable fun v => bracket v ^ (γ / 2) * f v)
        (hW2 : MemLp (fun v => bracket v ^ (γ / 2) * f v) 2 volume),
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠ ⊤ →
      ENNReal.ofReal lam * (velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hW2.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) +
        velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hW2.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3)))) ≤
        linearizedDirichletForm J f +
          ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * weightedVelocityEnergy γ f +
          C₁ * grazingMoment K ε * weightedVelocityEnergy γ f := by
  obtain ⟨A, hA, hred⟩ := exists_collisionDifferenceEnergyWith_posPart_add_negPart_le hγ hγ'
  obtain ⟨E, hE, hP⟩ := exists_particleDirichletForm_grazing_le hγ hγ'
  set Cc : ℝ≥0∞ := ENNReal.ofReal (4 * UnitSphereArea.unitSphereArea (3 - 1)) *
    ∫⁻ v : Vel 3, ENNReal.ofReal (narrowGaussian v * bracket v ^ 2)
  have hCc : Cc ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top lintegral_narrowGaussian_mul_bracket_sq_ne_top
  refine ⟨2 * E + A + 4 * Cc, by finiteness, fun {J ε} hJk hJa hJkm hε hεa hεπ => ?_⟩
  have hfinM := grazingMoment_ne_top h hs hε hεπ
  obtain ⟨D, hD, hF⟩ := exists_lintegral_fourier_high_le_maxwellGrazing h hs0 hs hc hlow hε hεa hεπ
  -- the radius `r` of the near-diagonal region: `D R_r ≤ 1/2`
  set c' : ℝ := 4 * angularMomentConst 3 s * Real.pi ^ (2 * s)
  have hc' : 0 ≤ c' := mul_nonneg (mul_nonneg (by norm_num) (angularMomentConst_nonneg hs))
    (by positivity)
  set M₀ : ℝ := (D * C * volume (ball (0 : Vel 3) 1)).toReal
  have hM₀ : 0 ≤ M₀ := ENNReal.toReal_nonneg
  set r : ℝ := min 1 ((2 * (M₀ * c' + 1))⁻¹ ^ (2 * s)⁻¹)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrs : r ^ (2 * s) ≤ (2 * (M₀ * c' + 1))⁻¹ := by
    calc r ^ (2 * s) ≤ ((2 * (M₀ * c' + 1))⁻¹ ^ (2 * s)⁻¹) ^ (2 * s) :=
          Real.rpow_le_rpow hr.le (min_le_right _ _) (by linarith)
      _ = _ := Real.rpow_inv_rpow (by positivity) (by positivity)
  have hDr : D * (C * ENNReal.ofReal (c' * r ^ (2 * s)) * volume (ball (0 : Vel 3) 1)) ≤ 2⁻¹ := by
    have hfin : D * C * volume (ball (0 : Vel 3) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hD ENNReal.coe_ne_top) measure_ball_lt_top.ne
    calc D * (C * ENNReal.ofReal (c' * r ^ (2 * s)) * volume (ball (0 : Vel 3) 1))
        = ENNReal.ofReal M₀ * ENNReal.ofReal (c' * r ^ (2 * s)) := by
          rw [ENNReal.ofReal_toReal hfin]; ring
      _ = ENNReal.ofReal (M₀ * (c' * r ^ (2 * s))) := (ENNReal.ofReal_mul hM₀).symm
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : M₀ * (c' * r ^ (2 * s)) ≤ M₀ * c' * (2 * (M₀ * c' + 1))⁻¹ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hrs (mul_nonneg hM₀ hc')
          refine h1.trans ?_
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hM₀ hc']
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  set κ : ℝ := r ^ γ * (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) / 4
  set Q : ℝ≥0∞ := ENNReal.ofReal (2 / κ)
  have hQ : Q ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the choice of `λ₀`
  set lam₀ : ℝ := (4 * (D * Q).toReal + D.toReal + 1)⁻¹
  refine ⟨lam₀, by positivity, fun {lam} hlam hlam₀ {f} hf hWi hW2 hfinE => ?_⟩
  have hl1 : ENNReal.ofReal lam * (4 * D * Q) ≤ 1 := by
    rw [mul_assoc, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hD hQ),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < 4 * (D * Q).toReal + D.toReal + 1 := by positivity
    calc lam * (4 * (D * Q).toReal) ≤ lam₀ * (4 * (D * Q).toReal + D.toReal + 1) := by
          gcongr; linarith [ENNReal.toReal_nonneg (a := D)]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hl2 : ENNReal.ofReal lam * D ≤ 1 := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < 4 * (D * Q).toReal + D.toReal + 1 := by positivity
    calc lam * D.toReal ≤ lam₀ * (4 * (D * Q).toReal + D.toReal + 1) := by
          gcongr; linarith [ENNReal.toReal_nonneg (a := D * Q)]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  -- the weighted energy is finite
  have hWfin : weightedVelocityEnergy γ f ≠ ⊤ := by
    rw [← lintegral_sq_bracket_rpow_mul]
    exact (lintegral_ofReal_ne_top_iff_integrable (hW2.integrable_sq.aestronglyMeasurable)
      (ae_of_all _ fun _ => sq_nonneg _)).2 hW2.integrable_sq
  -- the two sign parts
  have hbr (v : Vel 3) : 0 ≤ bracket v ^ (γ / 2) := Real.rpow_nonneg (bracket_pos v).le _
  have hpart := fun {g G : Vel 3 → ℝ} => velocityFrequencyEnergy_bracket_mul_le (g := g) (G := G)
    h hs0 hs hγ hγ' hJk hJa hJkm hε hr hr1 (D := D) (fun hGm hGi hG2 => hF hGm hGi hG2) hDr
  have hp := hpart (g := fun v => max (f v) 0) (by fun_prop)
    (funext fun v => by rw [mul_max_of_nonneg _ _ (hbr v), mul_zero])
    hWi.pos_part hW2.pos_part
    (ne_top_of_le_ne_top hfinE (velocityFrequencyEnergy_posPart_le ⟨hs0, hs⟩ hW2))
  have hn := hpart (g := fun v => max (-f v) 0) (by fun_prop)
    (funext fun v => by rw [mul_max_of_nonneg _ _ (hbr v), mul_zero, mul_neg])
    hWi.neg_part hW2.neg_part
    (ne_top_of_le_ne_top hfinE (velocityFrequencyEnergy_negPart_le ⟨hs0, hs⟩ hW2))
  -- the energies `N_Φ(f^±)`
  have hN := (hred h hJk hJa hJkm hεπ hfinM hf hWfin).trans
    (add_le_add (mul_le_mul_right (hP h hs hJk hJa hJkm hεπ hfinM hf hWfin) 2) le_rfl)
  -- the commutators
  have hcomm {g : Vel 3 → ℝ} (hg : Measurable g) :
      grazingCommutatorEnergy K ε γ g ≤ Cc * grazingMoment K ε * weightedVelocityEnergy γ g := by
    refine (grazingCommutatorEnergy_le h.measurable_ang hγ hγ' hεπ hg).trans_eq ?_
    ring
  have hcp := hcomm (g := fun v => max (f v) 0) (by fun_prop)
  have hcn := hcomm (g := fun v => max (-f v) 0) (by fun_prop)
  have hWs := weightedVelocityEnergy_posPart_add_negPart γ hf
  set M := grazingMoment K ε
  set W := weightedVelocityEnergy γ f
  set Wp := weightedVelocityEnergy γ (fun v => max (f v) 0)
  set Wn := weightedVelocityEnergy γ (fun v => max (-f v) 0)
  set Np := collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (f v) 0)
  set Nn := collisionDifferenceEnergyWith J (stdMaxwellian 3) (fun v => max (-f v) 0)
  set Cp := grazingCommutatorEnergy K ε γ (fun v => max (f v) 0)
  set Cn := grazingCommutatorEnergy K ε γ (fun v => max (-f v) 0)
  set DJ := linearizedDirichletForm J f
  set e := ENNReal.ofReal (ε ^ (-2 * s))
  set ℓ := ENNReal.ofReal lam
  have hsum : Cp + Cn ≤ Cc * M * W := by
    rw [← hWs, mul_add]; exact add_le_add hcp hcn
  calc ℓ * (_ + _)
      ≤ ℓ * ((2 * (D * (Q * Np + 2 * Cp)) + 2 * e * Wp) +
          (2 * (D * (Q * Nn + 2 * Cn)) + 2 * e * Wn)) := by gcongr
    _ = ℓ * (2 * (D * (Q * (Np + Nn) + 2 * (Cp + Cn))) + 2 * e * (Wp + Wn)) := by ring
    _ ≤ ℓ * (2 * (D * (Q * (2 * DJ + (2 * E + A) * M * W) + 2 * (Cc * M * W))) +
          2 * e * W) := by
        rw [hWs]
        refine mul_le_mul_right (add_le_add (mul_le_mul_right (mul_le_mul_right (add_le_add
          (mul_le_mul_right ?_ _) (mul_le_mul_right hsum _)) _) _) le_rfl) _
        refine hN.trans (le_of_eq ?_)
        ring
    _ = (ℓ * (4 * D * Q)) * DJ + (ℓ * (4 * D * Q)) * (2⁻¹ * ((2 * E + A) * M * W)) +
          4 * (ℓ * D) * (Cc * M * W) + ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W := by
        have h2 : ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) = 2 * ℓ * e := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp [ℓ, e]
        rw [h2]
        have h4 : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
        calc _ = ℓ * (4 * D * Q) * DJ + ℓ * D * Q * ((4 * 2⁻¹) * ((2 * E + A) * M * W)) +
              4 * (ℓ * D) * (Cc * M * W) + 2 * ℓ * e * W := by rw [h4]; ring
          _ = _ := by ring
    _ ≤ 1 * DJ + 1 * (2⁻¹ * ((2 * E + A) * M * W)) + 4 * 1 * (Cc * M * W) +
          ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W := by gcongr
    _ ≤ DJ + ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W + (2 * E + A + 4 * Cc) * M * W := by
        have : 2⁻¹ * ((2 * E + A) * M * W) ≤ (2 * E + A) * M * W :=
          mul_le_of_le_one_left (by positivity) (by norm_num)
        refine (add_le_add (add_le_add (add_le_add le_rfl
          ((one_mul _).le.trans this)) le_rfl) le_rfl).trans_eq ?_
        ring

end KineticTheory.Boltzmann.AMSY

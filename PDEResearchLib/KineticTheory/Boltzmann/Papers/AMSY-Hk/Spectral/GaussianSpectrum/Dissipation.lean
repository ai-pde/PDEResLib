import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.CutoffDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.FrequencyEnergy
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.DMS.CutoffStability

/-!
# Theorem 4.1 of AMSY: the dissipative estimate for `Λ_{δ,ε}`

AMSY, Theorem 4.1: there are `ε₀`, `c₀ > 0` such that for `ε ≤ ε₀` and `δ^γ < (c/2C) ε^{2γ}`,

  `⟨-Λ_{δ,ε} h, h⟩ ≤ -c₀ κ₀ ‖⟨v⟩^{γ/2} h‖²_{H^s}`.

The proof follows the paper: Propositions 4.1 and 4.2 give

  `-⟨-Λ h, h⟩ ≥ c κ₀ Σ_{g = (⟨·⟩^{γ/2} h)^±} ‖g‖²_{Ḣ^s} + c̃ ‖b₁‖ ‖⟨v⟩^{γ/2} h‖²`
  `             - C ‖θ² b₂‖ ‖⟨v⟩^{γ/2} h‖²`

(here with the full `Ḣ^s` energies of the parts and the errors `2λ ε^{-2s}`, `C m_π` of the
recorded deviations); since `‖b₁‖ ≳ ε^{-2s}` and `‖θ² b₂‖ ≲ ε^{2-2s}`, a small `ε` and then a small
`δ` absorb all errors, and Lemma 2.2 recombines the parts.

## Main results

* `cutoffAngularMass_ge`: `‖b₁‖ ≳ ε^{-2s}` under the lower bound on `b`.
* `exists_dissipation_form`: Theorem 4.1 in form for real `h` with `⟨v⟩^{γ/2} h ∈ L¹ ∩ H^s`, with
  the positive and negative parts as in the paper's proof.
* `exists_dissipation_weighted`: Theorem 4.1 in the paper's form,
  `c₀ ‖⟨v⟩^{γ/2} h‖²_{H^s} ≤ -⟨-Λ h, h⟩`.
* `exists_dissipation_unweighted`, `exists_dissipation_schwartz`: without the weight, and on
  complex Schwartz functions.
* `norm_sq_add_re_inner_gaussianBoundedPart`, `neg_re_inner_gaussianDissipativePart`: the form
  of `-Λ` on the form domain and on the operator domain.
* `exists_coercive_gaussianDissipativePart`: the interface corollary (`HΛ` of part PB) on the
  domain of `-Λ_{δ,ε}`, with `χ = 1_{[δ, δ⁻¹]}` (`windowCutoff`).
-/

open MeasureTheory Metric Set Filter PDEResLib
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate
  InnerProductSpace Topology

noncomputable section

namespace KineticTheory.Boltzmann.AMSY

open NonCutoff KineticTheory.AveragingLemma

/-! ### The size of `‖b₁‖` -/

/-- **`‖b₁‖ ≳ ε^{-2s}`** (AMSY, proof of Theorem 4.1): `c 2^{-1-2s} ε^{-2s} ≤ ‖b₁‖` for
`2ε ≤ a`. -/
theorem cutoffAngularMass_ge {K : CollisionKernel 3} {s a c ε : ℝ} (hs : 0 < s)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ))
    (hc : 0 < c) (haπ : a ≤ Real.pi) (hε : 0 < ε) (h2ε : 2 * ε ≤ a) :
    ENNReal.ofReal (c * 2 ^ (-1 - 2 * s) * ε ^ (-2 * s)) ≤ cutoffAngularMass K ε := by
  unfold cutoffAngularMass angularMass
  have hsub : Ioo ε (2 * ε) ⊆ Ioo 0 Real.pi := fun θ hθ => ⟨hε.trans hθ.1, by linarith [hθ.2]⟩
  calc ENNReal.ofReal (c * 2 ^ (-1 - 2 * s) * ε ^ (-2 * s))
      = ∫⁻ θ in Ioo ε (2 * ε), ENNReal.ofReal (c * (2 * ε) ^ (-1 - 2 * s)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
          show 2 * ε - ε = ε by ring, Real.mul_rpow (by norm_num) hε.le]
        congr 1
        have : ε ^ (-2 * s) = ε ^ (-1 - 2 * s) * ε := by
          rw [← Real.rpow_add_one hε.ne']; ring_nf
        rw [this]; ring
    _ ≤ ∫⁻ θ in Ioo ε (2 * ε), ENNReal.ofReal (Real.sin θ) *
          ENNReal.ofReal ((K.angularTruncation ε).ang (Real.cos θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
        have hθπ := hsub hθ
        rw [← ENNReal.ofReal_mul (Real.sin_nonneg_of_nonneg_of_le_pi hθπ.1.le hθπ.2.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [CollisionKernel.angularTruncation, Boltzmann.angularTruncation,
          Real.arccos_cos hθπ.1.le hθπ.2.le, if_pos hθ.1]
        calc c * (2 * ε) ^ (-1 - 2 * s) ≤ c * θ ^ (-1 - 2 * s) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθπ.1 hθ.2.le (by linarith))
                hc.le
          _ ≤ _ := hlow θ ⟨hθπ.1, by linarith [hθ.2]⟩
    _ ≤ _ := lintegral_mono_set hsub

/-! ### Theorem 4.1 -/

/-- The kernel `|r|^γ b`, equal to `K` off the velocity diagonal. -/
private def powerKernel (K : CollisionKernel 3) (γ : ℝ) : CollisionKernel 3 :=
  ⟨fun r => |r| ^ γ, K.ang, fun r => Real.rpow_nonneg (abs_nonneg r) γ, K.ang_nonneg⟩

/-- If `∀ r > 0, K.kin r = r ^ γ`, then `linearizedDirichletForm (grazingKernel K ε) f` equals
`linearizedDirichletForm (grazingKernel (powerKernel K γ) ε) f`. -/
private theorem linearizedDirichletForm_grazingKernel_powerKernel {K : CollisionKernel 3} {γ : ℝ}
    (hk : ∀ r > 0, K.kin r = r ^ γ) (ε : ℝ) (f : Vel 3 → ℝ) :
    linearizedDirichletForm (grazingKernel K ε) f =
      linearizedDirichletForm (grazingKernel (powerKernel K γ) ε) f := by
  unfold linearizedDirichletForm
  rw [collisionMeasure_congr_kin_of_pos (K := grazingKernel K ε)
    (J := grazingKernel (powerKernel K γ) ε) (fun r hr => by
    simp only [grazingKernel, powerKernel]; rw [hk r hr, abs_of_pos hr]) rfl]

/-- **AMSY, Theorem 4.1, in form** (with the paper's positive and negative parts): for
`0 < γ ≤ 1` there are `ε, δ` (any `χ = 1` on `[δ, δ⁻¹]`) and `λ, c₂ > 0` such that, for real `h`
with `⟨v⟩^{γ/2} h ∈ L¹ ∩ H^s`,

  `λ Σ_{g = (⟨v⟩^{γ/2} h)^±} ‖g‖²_{Ḣ^s} + c₂ ‖⟨v⟩^{γ/2} h‖² ≤ -⟨-Λ_{δ,ε} h, h⟩`,

where `-⟨-Λ h, h⟩ = ∫ µ⋆ h² dµ_{Φ₁b₁} + D_{Φ₂b₁}(h) + D_{Φb₂}(h)` (the Dirichlet forms of
`L(µ)_{Φ₂,b₁}` and `L(µ)_{Φ,b₂}`). -/
theorem exists_dissipation_form {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ ε δ lam c₂ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < lam ∧ 0 < c₂ ∧
      ∀ {χ : SpeedCutoff}, (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) →
      ∀ {f : Vel 3 → ℝ}, Measurable f →
      ∀ (_ : Integrable fun v => bracket v ^ (γ / 2) * f v)
        (hW2 : MemLp (fun v => bracket v ^ (γ / 2) * f v) 2 volume),
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠ ⊤ →
      ENNReal.ofReal lam * (velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hW2.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) +
        velocityFrequencyEnergy s
          ⇑(𝓕 (realL2 hW2.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3)))) +
        ENNReal.ofReal c₂ * weightedVelocityEnergy γ f ≤
      ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
          ∂(cutoffKernel K χ ε).collisionMeasure +
        linearizedDirichletForm (tailKernel K χ ε) f +
        linearizedDirichletForm (grazingKernel K ε) f := by
  obtain ⟨C₁g, hC₁g, hgraz⟩ := exists_grazing_dissipation h hs0 hs hc hlow hγ.le hγ'
  obtain ⟨c₁, C₁c, hc₁0, hc₁t, hC₁c, hcut⟩ := exists_cutoff_dissipation hγ.le hγ'
  have hb := h.measurable_ang
  set c₁r := c₁.toReal
  have hc₁r : 0 < c₁r := ENNReal.toReal_pos hc₁0 hc₁t
  set κ : ℝ := c * 2 ^ (-1 - 2 * s)
  have hκ : 0 < κ := by positivity
  set P : ℝ := (C₁g * C).toReal * (1 / 4 * (2 / (2 - 2 * s)))
  have hP : 0 ≤ P := mul_nonneg ENNReal.toReal_nonneg (by
    have : 0 < 2 - 2 * s := by linarith
    positivity)
  set R : ℝ := (C₁c * backwardAngularMass K).toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hmπ : backwardAngularMass K ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (backwardAngularMass_le h)
  -- the choice of `ε`
  set e₁ : ℝ := (c₁r * κ / (8 * (P + 1))) ^ (1 / 2 : ℝ)
  set e₂ : ℝ := (c₁r * κ / (8 * (R + 1))) ^ (1 / (2 * s))
  set ε : ℝ := min (min (a / 2) (Real.pi / 2)) (min e₁ e₂)
  have he₁ : 0 < e₁ := by positivity
  have he₂ : 0 < e₂ := by positivity
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by positivity)) (lt_min he₁ he₂)
  have hεa : 2 * ε ≤ a := by
    have := min_le_left (min (a / 2) (Real.pi / 2)) (min e₁ e₂)
    have := min_le_left (a / 2) (Real.pi / 2); linarith
  have hεπ : ε ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεe₁ : ε ≤ e₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hεe₂ : ε ≤ e₂ := (min_le_right _ _).trans (min_le_right _ _)
  set m := cutoffAngularMass K ε
  have hm : ENNReal.ofReal (κ * ε ^ (-2 * s)) ≤ m := by
    exact cutoffAngularMass_ge hs0 hlow hc haπ hε hεa
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top (by finiteness)
    (cutoffAngularMass_le h ⟨hε, by linarith [Real.pi_pos]⟩)
  have hεs : 0 < ε ^ (-2 * s) := Real.rpow_pos_of_pos hε _
  -- `C ‖θ² b₂‖ ≤ (c₁/8) ‖b₁‖`
  have hM₂ : C₁g * grazingMoment K ε ≤ c₁ * m * 8⁻¹ := by
    have h1 : C₁g * grazingMoment K ε ≤ ENNReal.ofReal (P * ε ^ (2 - 2 * s)) := by
      calc C₁g * grazingMoment K ε ≤ C₁g * (C * ENNReal.ofReal
            (1 / 4 * (2 / (2 - 2 * s) * ε ^ (2 - 2 * s)))) :=
            mul_le_mul_right (grazingMoment_le h hs ⟨hε, by linarith [Real.pi_pos]⟩) _
        _ = ENNReal.ofReal (P * ε ^ (2 - 2 * s)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_toReal (a := C₁g * C) (by finiteness),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            congr 1; ring
    have h2 : P * ε ^ (2 - 2 * s) ≤ c₁r * κ / 8 * ε ^ (-2 * s) := by
      have hε2 : ε ^ (2 - 2 * s) = ε ^ (2 : ℝ) * ε ^ (-2 * s) := by
        rw [← Real.rpow_add hε]; ring_nf
      have he1 : ε ^ (2 : ℝ) ≤ c₁r * κ / (8 * (P + 1)) := by
        calc ε ^ (2 : ℝ) ≤ e₁ ^ (2 : ℝ) := Real.rpow_le_rpow hε.le hεe₁ (by norm_num)
          _ = _ := by rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [hε2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hεs.le
      have hP1 : 0 < P + 1 := by linarith
      calc P * ε ^ (2 : ℝ) ≤ (P + 1) * ε ^ (2 : ℝ) := by
            gcongr; linarith
        _ ≤ (P + 1) * (c₁r * κ / (8 * (P + 1))) := by gcongr
        _ = c₁r * κ / 8 := by field_simp
    calc C₁g * grazingMoment K ε ≤ ENNReal.ofReal (c₁r * κ / 8 * ε ^ (-2 * s)) :=
          h1.trans (ENNReal.ofReal_le_ofReal h2)
      _ = c₁ * ENNReal.ofReal (κ * ε ^ (-2 * s)) * 8⁻¹ := by
          rw [show c₁r * κ / 8 * ε ^ (-2 * s) = c₁r * (κ * ε ^ (-2 * s)) * 8⁻¹ by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hc₁t, ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
      _ ≤ c₁ * m * 8⁻¹ := by gcongr
  -- `C m_π ≤ (c₁/8) ‖b₁‖`
  have hMπ : C₁c * backwardAngularMass K ≤ c₁ * m * 8⁻¹ := by
    have h2 : R ≤ c₁r * κ / 8 * ε ^ (-2 * s) := by
      have he2 : ε ^ (2 * s) ≤ c₁r * κ / (8 * (R + 1)) := by
        calc ε ^ (2 * s) ≤ e₂ ^ (2 * s) := Real.rpow_le_rpow hε.le hεe₂ (by positivity)
          _ = _ := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
                Real.rpow_one]
      have hR1 : 0 < R + 1 := by linarith
      have hprod : ε ^ (2 * s) * ε ^ (-2 * s) = 1 := by
        rw [← Real.rpow_add hε]; ring_nf; exact Real.rpow_zero ε
      calc R ≤ (R + 1) * (ε ^ (2 * s) * ε ^ (-2 * s)) := by rw [hprod]; linarith
        _ = (R + 1) * ε ^ (2 * s) * ε ^ (-2 * s) := by ring
        _ ≤ (R + 1) * (c₁r * κ / (8 * (R + 1))) * ε ^ (-2 * s) := by gcongr
        _ = _ := by field_simp
    calc C₁c * backwardAngularMass K = ENNReal.ofReal R := (ENNReal.ofReal_toReal
          (by finiteness)).symm
      _ ≤ ENNReal.ofReal (c₁r * κ / 8 * ε ^ (-2 * s)) := ENNReal.ofReal_le_ofReal h2
      _ = c₁ * ENNReal.ofReal (κ * ε ^ (-2 * s)) * 8⁻¹ := by
          rw [show c₁r * κ / 8 * ε ^ (-2 * s) = c₁r * (κ * ε ^ (-2 * s)) * 8⁻¹ by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hc₁t, ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
      _ ≤ c₁ * m * 8⁻¹ := by gcongr
  -- the choice of `δ`: `C δ^γ ε^{-2γ} ≤ c₁/8`
  set C₁cr := C₁c.toReal
  set δ : ℝ := min 1 ((c₁r * ε ^ (2 * γ) / (8 * (C₁cr + 1))) ^ (1 / γ))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set X := ENNReal.ofReal (δ ^ γ * ε ^ (-2 * γ))
  have hX : C₁c * X ≤ c₁ * 8⁻¹ := by
    have hδγ : δ ^ γ ≤ c₁r * ε ^ (2 * γ) / (8 * (C₁cr + 1)) := by
      calc δ ^ γ ≤ ((c₁r * ε ^ (2 * γ) / (8 * (C₁cr + 1))) ^ (1 / γ)) ^ γ :=
            Real.rpow_le_rpow hδ.le (min_le_right _ _) hγ.le
        _ = _ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hprod : ε ^ (2 * γ) * ε ^ (-2 * γ) = 1 := by
      rw [← Real.rpow_add hε]; ring_nf; exact Real.rpow_zero ε
    have hC1 : 0 < C₁cr + 1 := by have := ENNReal.toReal_nonneg (a := C₁c); linarith
    have hXr : δ ^ γ * ε ^ (-2 * γ) ≤ c₁r / (8 * (C₁cr + 1)) := by
      calc δ ^ γ * ε ^ (-2 * γ) ≤ c₁r * ε ^ (2 * γ) / (8 * (C₁cr + 1)) * ε ^ (-2 * γ) := by
            gcongr
        _ = c₁r / (8 * (C₁cr + 1)) * (ε ^ (2 * γ) * ε ^ (-2 * γ)) := by ring
        _ = _ := by rw [hprod, mul_one]
    calc C₁c * X ≤ ENNReal.ofReal C₁cr * ENNReal.ofReal (c₁r / (8 * (C₁cr + 1))) := by
          rw [ENNReal.ofReal_toReal hC₁c]; gcongr; exact ENNReal.ofReal_le_ofReal hXr
      _ = ENNReal.ofReal (C₁cr * (c₁r / (8 * (C₁cr + 1)))) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal (c₁r / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
      _ = c₁ * 8⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hc₁r.le, ENNReal.ofReal_toReal hc₁t,
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
  -- the choice of `λ`
  set K' := powerKernel K γ
  obtain ⟨lam₀, hlam₀, hgr⟩ := hgraz (J := grazingKernel K' ε) (ε := ε)
    (fun r hr => by simp only [grazingKernel, K', powerKernel]; rw [abs_of_nonneg hr]) rfl
    (continuous_abs.measurable.pow_const γ) hε (by linarith) hεπ
  set lam : ℝ := min lam₀ (c₁r * κ / 16)
  have hlam : 0 < lam := lt_min hlam₀ (by positivity)
  have hΛ : ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) ≤ c₁ * m * 8⁻¹ := by
    calc ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) ≤ ENNReal.ofReal (c₁r * κ / 8 * ε ^ (-2 * s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : lam ≤ c₁r * κ / 16 := min_le_right _ _
          have := hεs.le
          nlinarith
      _ = c₁ * ENNReal.ofReal (κ * ε ^ (-2 * s)) * 8⁻¹ := by
          rw [show c₁r * κ / 8 * ε ^ (-2 * s) = c₁r * (κ * ε ^ (-2 * s)) * 8⁻¹ by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hc₁t, ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
      _ ≤ c₁ * m * 8⁻¹ := by gcongr
  refine ⟨ε, δ, lam, c₁r * (κ * ε ^ (-2 * s)) / 2, hε, hεπ, hδ, hδ1, hlam, by positivity,
    fun {χ} hχ {f} hf hWi hW2 hfin => ?_⟩
  -- the two propositions
  have hW : weightedVelocityEnergy γ f ≠ ⊤ := by
    rw [← lintegral_sq_bracket_rpow_mul]
    exact (lintegral_ofReal_ne_top_iff_integrable hW2.integrable_sq.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).2 hW2.integrable_sq
  have hG := hgr (lam := lam) hlam.le (min_le_left _ _) hf hWi hW2 hfin
  rw [← linearizedDirichletForm_grazingKernel_powerKernel hk] at hG
  have hCt := hcut h hk hδ hχ hε hεπ hf hW
  have hL2 : ∫⁻ v, ENNReal.ofReal (f v ^ 2) ≤ weightedVelocityEnergy γ f :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (one_le_bracket v) hγ.le))
  set W := weightedVelocityEnergy γ f
  set Sg := velocityFrequencyEnergy s
      ⇑(𝓕 (realL2 hW2.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) +
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set Lc := ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
    ∂(cutoffKernel K χ ε).collisionMeasure
  set Dt := linearizedDirichletForm (tailKernel K χ ε) f
  set Dg := linearizedDirichletForm (grazingKernel K ε) f
  set Y := c₁ * m * W
  have hY : Y ≠ ⊤ := by finiteness
  -- the sum of the two estimates
  have hsum : ENNReal.ofReal lam * Sg + Y ≤ (Lc + Dt + Dg) + 2⁻¹ * Y := by
    have herr : ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W + C₁g * grazingMoment K ε * W +
        (C₁c * X * m * (∫⁻ v, ENNReal.ofReal (f v ^ 2)) + C₁c * backwardAngularMass K * W) ≤
          2⁻¹ * Y := by
      calc _ ≤ c₁ * m * 8⁻¹ * W + c₁ * m * 8⁻¹ * W + (c₁ * 8⁻¹ * m * W + c₁ * m * 8⁻¹ * W) := by
            gcongr
        _ = 2⁻¹ * Y := by
            rw [show (2 : ℝ≥0∞)⁻¹ = 4 * 8⁻¹ by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 8,
                ← ENNReal.ofReal_inv_of_pos (by norm_num),
                ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
              norm_num]
            ring
    calc ENNReal.ofReal lam * Sg + Y
        ≤ (Dg + ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W + C₁g * grazingMoment K ε * W) +
          (Lc + Dt + C₁c * X * m * (∫⁻ v, ENNReal.ofReal (f v ^ 2)) +
            C₁c * backwardAngularMass K * W) := add_le_add hG hCt
      _ = (Lc + Dt + Dg) + (ENNReal.ofReal (2 * lam * ε ^ (-2 * s)) * W +
          C₁g * grazingMoment K ε * W +
          (C₁c * X * m * (∫⁻ v, ENNReal.ofReal (f v ^ 2)) + C₁c * backwardAngularMass K * W)) := by
          ring
      _ ≤ _ := add_le_add le_rfl herr
  -- absorption of the errors
  have hne : 2⁻¹ * Y ≠ ⊤ := ENNReal.mul_ne_top (by simp) hY
  have h' : ENNReal.ofReal lam * Sg + 2⁻¹ * Y + 2⁻¹ * Y ≤ (Lc + Dt + Dg) + 2⁻¹ * Y := by
    calc _ = ENNReal.ofReal lam * Sg + Y := by
          rw [add_assoc, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      _ ≤ _ := hsum
  have h'' := (ENNReal.add_le_add_iff_right hne).1 h'
  refine le_trans (add_le_add le_rfl ?_) h''
  calc ENNReal.ofReal (c₁r * (κ * ε ^ (-2 * s)) / 2) * W
      = 2⁻¹ * c₁ * ENNReal.ofReal (κ * ε ^ (-2 * s)) * W := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hc₁r.le, ENNReal.ofReal_toReal hc₁t,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ 2⁻¹ * Y := by
        simp only [Y]
        rw [← mul_assoc, ← mul_assoc]
        gcongr

/-- **AMSY, Theorem 4.1** in the paper's form: `c₀ ‖⟨v⟩^{γ/2} h‖²_{H^s} ≤ -⟨-Λ_{δ,ε} h, h⟩`,
`‖·‖²_{H^s} = ‖·‖²_{L²} + E_s`, for real `h` with `⟨v⟩^{γ/2} h ∈ L¹ ∩ H^s`. Lemma 2.2
(`velocityFrequencyEnergy_le_two_mul_posPart_add_negPart`) recombines the parts. -/
theorem exists_dissipation_weighted {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ ε δ c₀ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {χ : SpeedCutoff}, (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) →
      ∀ {f : Vel 3 → ℝ}, Measurable f →
      ∀ (_ : Integrable fun v => bracket v ^ (γ / 2) * f v)
        (hW2 : MemLp (fun v => bracket v ^ (γ / 2) * f v) 2 volume),
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠ ⊤ →
      ENNReal.ofReal c₀ * (weightedVelocityEnergy γ f +
          velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3)))) ≤
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
            ∂(cutoffKernel K χ ε).collisionMeasure +
          linearizedDirichletForm (tailKernel K χ ε) f +
          linearizedDirichletForm (grazingKernel K ε) f := by
  obtain ⟨ε, δ, lam, c₂, hε, hεπ, hδ, hδ1, hlam, hc₂, hmain⟩ :=
    exists_dissipation_form h hs0 hs hγ hγ' ha haπ hc hk hlow
  refine ⟨ε, δ, min (lam / 2) c₂, hε, hεπ, hδ, hδ1, lt_min (by positivity) hc₂,
    fun {χ} hχ {f} hf hWi hW2 hfin => ?_⟩
  refine le_trans ?_ (hmain hχ hf hWi hW2 hfin)
  have hWm : Measurable fun v => bracket v ^ (γ / 2) * f v :=
    (continuous_bracket_rpow (E := Vel 3) _).measurable.mul hf
  have h22 := velocityFrequencyEnergy_le_two_mul_posPart_add_negPart ⟨hs0, hs⟩ hWm hW2
  rw [mul_add, add_comm]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
  calc _ ≤ ENNReal.ofReal (lam / 2) * (2 * (velocityFrequencyEnergy s
        ⇑(𝓕 (realL2 hW2.pos_part) : Lp ℂ 2 (volume : Measure (Vel 3))) +
          velocityFrequencyEnergy s
            ⇑(𝓕 (realL2 hW2.neg_part) : Lp ℂ 2 (volume : Measure (Vel 3))))) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (min_le_left _ _)) h22 bot_le bot_le
    _ = _ := by
        have h2 : ENNReal.ofReal (lam / 2) * 2 = ENNReal.ofReal lam := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [← mul_assoc, h2]

/-! ### Dropping the weight -/

/-- `x^{-a}` is `1`-Lipschitz on `[1, ∞)` for `0 ≤ a ≤ 1`. -/
private theorem abs_rpow_neg_sub_le {x y a : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : |x ^ (-a) - y ^ (-a)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : y ^ (-a) ≤ x ^ (-a) := Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hxa : x ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hb0 : 0 < x / y := div_pos hx0 hy0
  have hb1 : x / y ≤ 1 := (div_le_one hy0).2 hxy
  have h2 : x / y ≤ (x / y) ^ a :=
    (Real.rpow_one (x / y)).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hb0 hb1 ha1)
  have h3 : y ^ (-a) = x ^ (-a) * (x / y) ^ a := by
    rw [Real.div_rpow hx0.le hy0.le, Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
    have : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx0 a).ne'
    field_simp
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h3]
  have hxa0 : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx0.le _
  have h4 : x ^ (-a) * (x / y) ≤ x ^ (-a) * (x / y) ^ a := mul_le_mul_of_nonneg_left h2 hxa0
  have h5 : x ^ (-a) - x ^ (-a) * (x / y) ≤ y - x := by
    have : x ^ (-a) - x ^ (-a) * (x / y) = x ^ (-a) * ((y - x) / y) := by field_simp
    rw [this]
    have hyx : 0 ≤ (y - x) / y := div_nonneg (by linarith) hy0.le
    calc x ^ (-a) * ((y - x) / y) ≤ 1 * ((y - x) / y) := mul_le_mul_of_nonneg_right hxa hyx
      _ ≤ y - x := by rw [one_mul]; exact div_le_self (by linarith) hy
  linarith

/-- `⟨v⟩^{-a}` is `1`-Lipschitz for `0 ≤ a ≤ 1`. -/
private theorem lipschitzWith_bracket_rpow_neg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    LipschitzWith 1 fun v : Vel 3 => bracket v ^ (-a) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  refine (abs_rpow_neg_sub_le (one_le_bracket v) (one_le_bracket w) ha0 ha1).trans ?_
  rw [abs_le]
  constructor
  · have := bracket_le_add_norm_sub w v; rw [norm_sub_rev] at this; linarith
  · have := bracket_le_add_norm_sub v w; linarith

/-- Assume `f = g`, `f` belongs to $L^2$ with respect to `volume`, and `g` belongs to $L^2$ with
respect to `volume`. Then `velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure
(Vel 3)))` equals `velocityFrequencyEnergy s ⇑(𝓕 (realL2 hg) : Lp ℂ 2 (volume : Measure (Vel
3)))`. -/
private theorem velocityFrequencyEnergy_realL2_congr {s : ℝ} {f g : Vel 3 → ℝ} (h : f = g)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf) : Lp ℂ 2 (volume : Measure (Vel 3))) =
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hg) : Lp ℂ 2 (volume : Measure (Vel 3))) := by
  subst h; rfl

/-- **Theorem 4.1 without the weight**: `c₀ ‖h‖²_{H^s} ≤ -⟨-Λ_{δ,ε} h, h⟩`; the weight
`⟨v⟩^{-γ/2}` is a bounded `1`-Lipschitz multiplier on `H^s`. -/
theorem exists_dissipation_unweighted {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ ε δ c₀ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {χ : SpeedCutoff}, (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) →
      ∀ {f : Vel 3 → ℝ}, Measurable f →
      ∀ (_ : Integrable fun v => bracket v ^ (γ / 2) * f v)
        (hW2 : MemLp (fun v => bracket v ^ (γ / 2) * f v) 2 volume) (hf2 : MemLp f 2 volume),
      velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠ ⊤ →
      ENNReal.ofReal c₀ * ((∫⁻ v, ENNReal.ofReal (f v ^ 2)) +
          velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf2) : Lp ℂ 2 (volume : Measure (Vel 3)))) ≤
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * f x.1.1 ^ 2)
            ∂(cutoffKernel K χ ε).collisionMeasure +
          linearizedDirichletForm (tailKernel K χ ε) f +
          linearizedDirichletForm (grazingKernel K ε) f := by
  obtain ⟨ε, δ, c₀, hε, hεπ, hδ, hδ1, hc₀, hmain⟩ :=
    exists_dissipation_weighted h hs0 hs hγ hγ' ha haπ hc hk hlow
  obtain ⟨K₁, hK₁, hmul⟩ := exists_velocityFrequencyEnergy_mul_le ⟨hs0, hs⟩
  refine ⟨ε, δ, c₀ / (K₁.toReal + 3), hε, hεπ, hδ, hδ1, by positivity,
    fun {χ} hχ {f} hf hWi hW2 hf2 hfin => ?_⟩
  refine le_trans ?_ (hmain hχ hf hWi hW2 hfin)
  have heq : (fun v => bracket v ^ (-(γ / 2)) * (bracket v ^ (γ / 2) * f v)) = f := by
    funext v
    rw [← mul_assoc, ← Real.rpow_add (bracket_pos v), neg_add_cancel, Real.rpow_zero, one_mul]
  have hmF : MemLp (fun v => bracket v ^ (-(γ / 2)) * (bracket v ^ (γ / 2) * f v)) 2 volume :=
    heq.symm ▸ hf2
  have hm1 (v : Vel 3) : |bracket v ^ (-(γ / 2))| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos v).le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (by linarith)
  have hE := hmul (lipschitzWith_bracket_rpow_neg (by linarith) (by linarith)) hm1 hW2 hmF
  rw [velocityFrequencyEnergy_realL2_congr heq hmF hf2, lintegral_sq_bracket_rpow_mul] at hE
  have hL2 : ∫⁻ v, ENNReal.ofReal (f v ^ 2) ≤ weightedVelocityEnergy γ f :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (one_le_bracket v) hγ.le))
  set W := weightedVelocityEnergy γ f
  set E := velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3)))
  have hk3 : ENNReal.ofReal (c₀ / (K₁.toReal + 3)) * (K₁ + 3) = ENNReal.ofReal c₀ := by
    have hK3 : K₁ + 3 = ENNReal.ofReal (K₁.toReal + 3) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hK₁]
      simp
    have hpos : 0 < K₁.toReal + 3 := by have := ENNReal.toReal_nonneg (a := K₁); linarith
    rw [hK3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have h13 : (K₁ + 1) * W ≤ (K₁ + 3) * W :=
    mul_le_mul_left (add_le_add le_rfl (by norm_num)) W
  have h23 : 2 * E ≤ (K₁ + 3) * E :=
    mul_le_mul_left ((by norm_num : (2 : ℝ≥0∞) ≤ 3).trans le_add_self) E
  calc ENNReal.ofReal (c₀ / (K₁.toReal + 3)) * ((∫⁻ v, ENNReal.ofReal (f v ^ 2)) +
        velocityFrequencyEnergy s ⇑(𝓕 (realL2 hf2) : Lp ℂ 2 (volume : Measure (Vel 3))))
      ≤ ENNReal.ofReal (c₀ / (K₁.toReal + 3)) * (W + (2 * E + K₁ * W)) :=
        mul_le_mul_right (add_le_add hL2 hE) _
    _ ≤ ENNReal.ofReal (c₀ / (K₁.toReal + 3)) * ((K₁ + 3) * (W + E)) := by
        refine mul_le_mul_right ?_ _
        calc W + (2 * E + K₁ * W) = (K₁ + 1) * W + 2 * E := by ring
          _ ≤ (K₁ + 3) * W + (K₁ + 3) * E := add_le_add h13 h23
          _ = _ := by ring
    _ = ENNReal.ofReal c₀ * (W + E) := by rw [← mul_assoc, hk3]

/-! ### Complex Schwartz functions -/

/-- For a complex Schwartz function `ψ` and `p ∈ {Re, Im}` (real-linear, `|p z| ≤ |z|`),
`⟨v⟩^{γ/2} p(ψ) ∈ L¹ ∩ H^s`. -/
private theorem schwartz_weighted_part {γ s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ψ : 𝓢(Vel 3, ℂ))
    {p : ℂ → ℝ} (hpc : Continuous p) (hps : ∀ (r : ℝ) z, p ((r : ℂ) * z) = r * p z)
    (hpsub : ∀ z w, p (z - w) = p z - p w) (hp : ∀ z, |p z| ≤ ‖z‖) :
    Integrable (fun v => bracket v ^ (γ / 2) * p (ψ v)) ∧
      ∃ hW2 : MemLp (fun v => bracket v ^ (γ / 2) * p (ψ v)) 2 volume,
        velocityFrequencyEnergy s ⇑(𝓕 (realL2 hW2) : Lp ℂ 2 (volume : Measure (Vel 3))) ≠ ⊤ := by
  set Ψ := SchwartzMap.smulLeftCLM ℂ (bracketWeight (γ / 2)) ψ
  have hpt (v : Vel 3) : bracket v ^ (γ / 2) * p (ψ v) = p (Ψ v) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bracketWeight _), bracketWeight_eq,
      smul_eq_mul, hps]
  have hcont : Continuous fun v => bracket v ^ (γ / 2) * p (ψ v) :=
    (continuous_bracket_rpow (E := Vel 3) _).mul (hpc.comp ψ.continuous)
  have hle (v : Vel 3) : ‖bracket v ^ (γ / 2) * p (ψ v)‖ ≤ ‖Ψ v‖ := by
    rw [hpt, Real.norm_eq_abs]; exact hp _
  have hW2 : MemLp (fun v => bracket v ^ (γ / 2) * p (ψ v)) 2 volume :=
    (Ψ.memLp 2 volume).of_le hcont.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨(Ψ.integrable (μ := volume)).norm.mono' hcont.aestronglyMeasurable (ae_of_all _ hle),
    hW2, ?_⟩
  refine ne_top_of_le_ne_top (velocityFrequencyEnergy_schwartz_lt_top hs.1.le Ψ).ne ?_
  refine velocityFrequencyEnergy_le_of_norm_sub_le hs (hW2.ofReal (K := ℂ)) (Ψ.memLp 2 volume)
    fun x y => ?_
  rw [hpt, hpt]
  calc ‖((p (Ψ x) : ℝ) : ℂ) - (p (Ψ y) : ℂ)‖ = |p (Ψ x - Ψ y)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hpsub]
    _ ≤ _ := hp _

/-- `‖z‖ₑ ^ 2` equals `ENNReal.ofReal (z.re ^ 2) + ENNReal.ofReal (z.im ^ 2)`. -/
private theorem enorm_sq_eq_re_im (z : ℂ) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (z.re ^ 2) + ENNReal.ofReal (z.im ^ 2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- **Theorem 4.1 on complex Schwartz functions**, through the real and imaginary parts:
`c₀ (‖ψ‖² + E_s(ψ)) ≤ ∫ µ⋆ |ψ|² dµ_{Φ₁b₁} + D_{Φ₂b₁}(ψ) + D_{Φb₂}(ψ)`. -/
theorem exists_dissipation_schwartz {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ ε δ c₀ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {χ : SpeedCutoff}, (∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1) → ∀ ψ : 𝓢(Vel 3, ℂ),
      ENNReal.ofReal c₀ * ((∫⁻ v, ‖ψ v‖ₑ ^ 2) +
          velocityFrequencyEnergy s ⇑(𝓕 (ψ.toLp 2) : Lp ℂ 2 (volume : Measure (Vel 3)))) ≤
        ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖ψ x.1.1‖ₑ ^ 2
            ∂(cutoffKernel K χ ε).collisionMeasure +
          complexDirichletForm (tailKernel K χ ε) ψ +
          complexDirichletForm (grazingKernel K ε) ψ := by
  obtain ⟨ε, δ, c₀, hε, hεπ, hδ, hδ1, hc₀, hmain⟩ :=
    exists_dissipation_unweighted h hs0 hs hγ hγ' ha haπ hc hk hlow
  refine ⟨ε, δ, c₀, hε, hεπ, hδ, hδ1, hc₀, fun {χ} hχ ψ => ?_⟩
  have hψm : Measurable ψ := ψ.continuous.measurable
  obtain ⟨hreI, hreW2, hreE⟩ := schwartz_weighted_part (γ := γ) ⟨hs0, hs⟩ ψ (p := Complex.re)
    Complex.continuous_re (fun r z => by simp) (fun z w => Complex.sub_re z w)
    (fun z => Complex.abs_re_le_norm z)
  obtain ⟨himI, himW2, himE⟩ := schwartz_weighted_part (γ := γ) ⟨hs0, hs⟩ ψ (p := Complex.im)
    Complex.continuous_im (fun r z => by simp) (fun z w => Complex.sub_im z w)
    (fun z => Complex.abs_im_le_norm z)
  have hre2 : MemLp (fun v => (ψ v).re) 2 volume :=
    (ψ.memLp 2 volume).of_le (Complex.continuous_re.comp ψ.continuous).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  have him2 : MemLp (fun v => (ψ v).im) 2 volume :=
    (ψ.memLp 2 volume).of_le (Complex.continuous_im.comp ψ.continuous).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
  have h1 := hmain hχ (f := fun v => (ψ v).re) (Complex.measurable_re.comp hψm) hreI hreW2 hre2
    hreE
  have h2 := hmain hχ (f := fun v => (ψ v).im) (Complex.measurable_im.comp hψm) himI himW2 him2
    himE
  have hE := velocityFrequencyEnergy_eq_re_add_im ⟨hs0, hs⟩ (ψ.memLp 2 volume) hre2 him2
  have hL : ∫⁻ v, ‖ψ v‖ₑ ^ 2 =
      (∫⁻ v, ENNReal.ofReal ((ψ v).re ^ 2)) + ∫⁻ v, ENNReal.ofReal ((ψ v).im ^ 2) := by
    simp_rw [enorm_sq_eq_re_im]
    exact lintegral_add_left ((Complex.measurable_re.comp hψm).pow_const 2).ennreal_ofReal _
  have hψL : ψ.toLp 2 = (ψ.memLp 2 volume).toLp ψ := rfl
  rw [hψL, hE, hL]
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  have hLc : ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖ψ x.1.1‖ₑ ^ 2
      ∂(cutoffKernel K χ ε).collisionMeasure =
      (∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (ψ x.1.1).re ^ 2)
        ∂(cutoffKernel K χ ε).collisionMeasure) +
      ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (ψ x.1.1).im ^ 2)
        ∂(cutoffKernel K χ ε).collisionMeasure := by
    have hpt (x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1) :
        ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖ψ x.1.1‖ₑ ^ 2 =
          ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (ψ x.1.1).re ^ 2) +
            ENNReal.ofReal (stdMaxwellian 3 x.1.2 * (ψ x.1.1).im ^ 2) := by
      rw [enorm_sq_eq_re_im, mul_add, ← ENNReal.ofReal_mul (stdMaxwellian_pos _).le,
        ← ENNReal.ofReal_mul (stdMaxwellian_pos _).le]
    simp_rw [hpt]
    exact lintegral_add_left (((hμ.comp (measurable_snd.comp measurable_fst)).mul
      (((Complex.measurable_re.comp hψm).comp (measurable_fst.comp measurable_fst)).pow_const
        2)).ennreal_ofReal) _
  rw [hLc, complexDirichletForm_eq _ hψm, complexDirichletForm_eq _ hψm]
  set A₁ := ∫⁻ v, ENNReal.ofReal ((ψ v).re ^ 2)
  set A₂ := ∫⁻ v, ENNReal.ofReal ((ψ v).im ^ 2)
  set E₁ := velocityFrequencyEnergy s ⇑(𝓕 (realL2 hre2) : Lp ℂ 2 (volume : Measure (Vel 3)))
  set E₂ := velocityFrequencyEnergy s ⇑(𝓕 (realL2 him2) : Lp ℂ 2 (volume : Measure (Vel 3)))
  calc ENNReal.ofReal c₀ * (A₁ + A₂ + (E₁ + E₂))
      = ENNReal.ofReal c₀ * (A₁ + E₁) + ENNReal.ofReal c₀ * (A₂ + E₂) := by ring
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

/-! ### The operator domain -/

/-- The window cutoff `χ = 1_{[δ, δ⁻¹]}` (AMSY (4.2) uses a smooth version; only measurability
and `0 ≤ χ ≤ 1` are used). -/
def windowCutoff (δ : ℝ) : SpeedCutoff where
  toFun := (Icc δ δ⁻¹).indicator 1
  measurable_toFun := measurable_one.indicator measurableSet_Icc
  nonneg r := by unfold Set.indicator; split_ifs <;> norm_num
  le_one r := by unfold Set.indicator; split_ifs <;> norm_num

/-- `windowCutoff δ r` equals `(Icc δ δ⁻¹).indicator 1 r`. -/
theorem windowCutoff_apply (δ r : ℝ) : windowCutoff δ r = (Icc δ δ⁻¹).indicator 1 r := rfl

/-- **The quadratic form of `-Λ_{δ,ε}` on the form domain**: for `ψ ∈ D(T)`,
`‖T ψ‖² + Re⟨K_{δ,ε} ψ, ψ⟩ = ∫ µ⋆ |ψ|² dµ_{Φ₁b₁} + D_{Φ₂b₁}(ψ) + D_{Φb₂}(ψ)`. -/
theorem norm_sq_add_re_inner_gaussianBoundedPart {K : CollisionKernel 3} {χ : SpeedCutoff}
    {ε s γ R : ℝ} {C : ℝ≥0} (hkm : Measurable K.kin) (h : HasAngularTailBound K s C)
    (hγ : 0 ≤ γ) (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR : ∀ r, R < r → χ r = 0)
    (ψ : (coreCollisionDifferenceOp K).domain) :
    ‖coreCollisionDifferenceOp K ψ‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε (ψ : GaussianVelocitySpace 3),
          (ψ : GaussianVelocitySpace 3)⟫_ℂ =
      (∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) *
          ‖(ψ : GaussianVelocitySpace 3) x.1.1‖ₑ ^ 2
          ∂(cutoffKernel K χ ε).collisionMeasure).toReal +
        (complexDirichletForm (tailKernel K χ ε)
          ((ψ : GaussianVelocitySpace 3) : Vel 3 → ℂ)).toReal +
        (complexDirichletForm (grazingKernel K ε)
          ((ψ : GaussianVelocitySpace 3) : Vel 3 → ℂ)).toReal := by
  set g : GaussianVelocitySpace 3 := ψ.1
  set J := cutoffKernel K χ ε
  have hJ := isBoundedCutoff_cutoffKernel hkm h (by norm_num : 2 ≤ 3) hγ hk hε hR
  have hK := inner_boundedPartOp_sqrtMaxwellian hJ g g
  have hKb : ⟪gaussianBoundedPart K χ ε g, g⟫_ℂ =
      ⟪boundedPartOp J (FourierMultiplierL2.mulL2CLM (sqrtMaxwellianSymbol 3) g), g⟫_ℂ := rfl
  have hle := coreCollisionDifferenceOp_le K
  have hsplit := complexDirichletForm_eq_cutoffKernel_add χ ε hkm h.measurable_ang (g : Vel 3 → ℂ)
  have hfin : complexDirichletForm K (g : Vel 3 → ℂ) ≠ ⊤ :=
    complexDirichletForm_ne_top K ⟨g, hle.1 ψ.2⟩
  rw [hsplit] at hfin
  obtain ⟨hfin', h3⟩ := ENNReal.add_ne_top.1 hfin
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hfin'
  have hgm : Measurable (g : Vel 3 → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hμ : Measurable (stdMaxwellian 3) := continuous_maxwellian.measurable
  -- the loss term
  have hL : RCLike.re (∫ x, (stdMaxwellian 3 x.1.2 : ℂ) * (conj (g x.1.1) * g x.1.1)
      ∂J.collisionMeasure) = (∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) *
        ‖g x.1.1‖ₑ ^ 2 ∂J.collisionMeasure).toReal := by
    have hFm : AEStronglyMeasurable (fun x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1 =>
        stdMaxwellian 3 x.1.2 * ‖g x.1.1‖ ^ 2) J.collisionMeasure :=
      ((hμ.comp (measurable_snd.comp measurable_fst)).mul
        ((hgm.comp (measurable_fst.comp measurable_fst)).norm.pow_const 2)).aestronglyMeasurable
    have hpt (x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1) :
        (stdMaxwellian 3 x.1.2 : ℂ) * (conj (g x.1.1) * g x.1.1) =
          ((stdMaxwellian 3 x.1.2 * ‖g x.1.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [show (fun x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1 =>
        (stdMaxwellian 3 x.1.2 : ℂ) * (conj (g x.1.1) * g x.1.1)) = fun x =>
          ((stdMaxwellian 3 x.1.2 * ‖g x.1.1‖ ^ 2 : ℝ) : ℂ) from funext hpt,
      integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
        mul_nonneg (stdMaxwellian_pos _).le (sq_nonneg _)) hFm]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (stdMaxwellian_pos _).le, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  -- the Dirichlet form of `Φ₁ b₁`
  have hD : RCLike.re ((1 / 4 : ℂ) * ∫ x, conj (collisionDifference (g : Vel 3 → ℂ) x) *
      collisionDifference (g : Vel 3 → ℂ) x ∂J.collisionMeasure) =
      (complexDirichletForm J (g : Vel 3 → ℂ)).toReal := by
    have hΔm : Measurable (collisionDifference (g : Vel 3 → ℂ)) :=
      measurable_pairDifference measurable_sqrt_stdMaxwellian hgm
    have hpt (x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1) :
        conj (collisionDifference (g : Vel 3 → ℂ) x) * collisionDifference (g : Vel 3 → ℂ) x =
          ((‖collisionDifference (g : Vel 3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [show (fun x : (Vel 3 × Vel 3) × sphere (0 : Vel 3) 1 =>
        conj (collisionDifference (g : Vel 3 → ℂ) x) * collisionDifference (g : Vel 3 → ℂ) x) =
        fun x => ((‖collisionDifference (g : Vel 3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) from funext hpt,
      integral_complex_ofReal, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        (hΔm.norm.pow_const 2).aestronglyMeasurable]
    unfold complexDirichletForm
    rw [ENNReal.toReal_mul]
    congr 1
    · norm_num
    · congr 1
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hKb, hK, map_sub, hL, hD, norm_coreCollisionDifferenceOp_sq, hsplit,
    ENNReal.toReal_add hfin' h3, ENNReal.toReal_add h1 h2]
  ring

/-- The estimate of Theorem 4.1 on the Schwartz core, in operator form: if
`c₀ (‖φ‖² + E_s(φ)) ≤ ∫ µ⋆ |φ|² dµ_{Φ₁b₁} + D_{Φ₂b₁}(φ) + D_{Φb₂}(φ)` for Schwartz `φ`, then
`E_s(ψ) < ∞` and `c₀ (‖ψ‖² + E_s(ψ)) ≤ ‖T ψ‖² + Re⟨K_{δ,ε} ψ, ψ⟩` on the Schwartz core. -/
theorem dissipation_schwartzCore {K : CollisionKernel 3} {χ : SpeedCutoff} {ε s γ R c₀ : ℝ}
    {C : ℝ≥0} (hkm : Measurable K.kin) (h : HasAngularTailBound K s C) (hγ : 0 ≤ γ)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (hε : 0 < ε) (hR : ∀ r, R < r → χ r = 0) (hc₀ : 0 < c₀)
    (hS : ∀ φ : 𝓢(Vel 3, ℂ), ENNReal.ofReal c₀ * ((∫⁻ v, ‖φ v‖ₑ ^ 2) +
        velocityFrequencyEnergy s ⇑(𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure (Vel 3)))) ≤
      ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖φ x.1.1‖ₑ ^ 2
          ∂(cutoffKernel K χ ε).collisionMeasure +
        complexDirichletForm (tailKernel K χ ε) φ + complexDirichletForm (grazingKernel K ε) φ)
    (ψ : (coreCollisionDifferenceOp K).domain)
    (hψ : (ψ : GaussianVelocitySpace 3) ∈ schwartzCore 3) :
    velocityFrequencyEnergy s ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
      c₀ * (‖(ψ : GaussianVelocitySpace 3)‖ ^ 2 + (velocityFrequencyEnergy s
          ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
        ‖coreCollisionDifferenceOp K ψ‖ ^ 2 + RCLike.re ⟪gaussianBoundedPart K χ ε
          (ψ : GaussianVelocitySpace 3), (ψ : GaussianVelocitySpace 3)⟫_ℂ := by
  have hJ := isBoundedCutoff_cutoffKernel hkm h (by norm_num : 2 ≤ 3) hγ hk hε hR
  have hμle (v : Vel 3) : stdMaxwellian 3 v ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := by
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      have := sq_nonneg ‖v‖; linarith))
  obtain ⟨φ, hφ⟩ := mem_schwartzCore.1 hψ
  have hSφ := hS φ
  have hid := norm_sq_add_re_inner_gaussianBoundedPart hkm h hγ hk hε hR ψ
  have hae : ((ψ : GaussianVelocitySpace 3) : Vel 3 → ℂ) =ᵐ[volume] φ := by
    rw [← hφ]; exact φ.coeFn_toLp 2 volume
  have hQ1 : ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) *
      ‖(ψ : GaussianVelocitySpace 3) x.1.1‖ₑ ^ 2 ∂(cutoffKernel K χ ε).collisionMeasure =
      ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖φ x.1.1‖ₑ ^ 2
        ∂(cutoffKernel K χ ε).collisionMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_collisionMeasure_of_ae (cutoffKernel K χ ε) hae] with x hx
    rw [hx.1]
  rw [hQ1, complexDirichletForm_congr_ae _ hae, complexDirichletForm_congr_ae _ hae] at hid
  have hφm : Measurable φ := φ.continuous.measurable
  have hφ2 : eLpNorm (⇑φ) 2 volume ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (φ.memLp 2 volume).eLpNorm_ne_top
  have hA : ∫⁻ v, ‖φ v‖ₑ ^ 2 = ENNReal.ofReal (‖(ψ : GaussianVelocitySpace 3)‖ ^ 2) := by
    have hn : ‖(ψ : GaussianVelocitySpace 3)‖ = (eLpNorm (⇑φ) 2 volume).toReal := by
      rw [← hφ]; exact Lp.norm_toLp _ _
    rw [hn, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal hφ2, eLpNorm_two_sq]
  have hAt : ∫⁻ v, ‖φ v‖ₑ ^ 2 ≠ ⊤ := by rw [hA]; exact ENNReal.ofReal_ne_top
  have hLc : ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖φ x.1.1‖ₑ ^ 2
      ∂(cutoffKernel K χ ε).collisionMeasure ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2)) *
      (totalCrossSection (cutoffKernel K χ ε) * ∫⁻ v, ‖φ v‖ₑ ^ 2))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hJ.totalCrossSection_ne_top hAt)) ?_
    rw [← lintegral_collisionMeasure_comp_fst hJ.measurable_kin hJ.measurable_ang
      (hφm.enorm.pow_const 2), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hμle _)) _
  have hle := coreCollisionDifferenceOp_le K
  have hDK : complexDirichletForm K (φ : Vel 3 → ℂ) ≠ ⊤ := by
    rw [← complexDirichletForm_congr_ae K hae]
    exact complexDirichletForm_ne_top K ⟨ψ, hle.1 ψ.2⟩
  rw [complexDirichletForm_eq_cutoffKernel_add χ ε hkm h.measurable_ang] at hDK
  obtain ⟨hDK', hDg⟩ := ENNReal.add_ne_top.1 hDK
  obtain ⟨-, hDt⟩ := ENNReal.add_ne_top.1 hDK'
  have hEφ : velocityFrequencyEnergy s ⇑(𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure (Vel 3))) =
      velocityFrequencyEnergy s
        ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) := by rw [hφ]
  rw [hEφ] at hSφ
  set Lc := ∫⁻ x, ENNReal.ofReal (stdMaxwellian 3 x.1.2) * ‖φ x.1.1‖ₑ ^ 2
    ∂(cutoffKernel K χ ε).collisionMeasure
  set Dt := complexDirichletForm (tailKernel K χ ε) φ
  set Dg := complexDirichletForm (grazingKernel K ε) φ
  set E := velocityFrequencyEnergy s ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)
  have hQ : Lc + Dt + Dg ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hLc, hDt⟩, hDg⟩
  have hE : E ≠ ⊤ := by
    intro hE
    rw [hE, add_top, ENNReal.mul_top (by simpa using hc₀)] at hSφ
    exact hQ (top_le_iff.1 hSφ)
  refine ⟨hE, ?_⟩
  have h1 := ENNReal.toReal_mono hQ hSφ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le, ENNReal.toReal_add hAt hE, hA,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hLc, hDt⟩) hDg,
    ENNReal.toReal_add hLc hDt] at h1
  rw [hid]
  exact h1

end KineticTheory.Boltzmann.AMSY

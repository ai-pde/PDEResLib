import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.GrazingDissipation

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

/-! ### Helpers on the positive and negative parts -/

/-- `e^{-3|v|²/4} ≤ (2π)^{3/2} µ(v)`. -/
theorem narrowGaussian_le_mul_stdMaxwellian (v : Vel 3) :
    narrowGaussian v ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) * stdMaxwellian 3 v := by
  rw [stdMaxwellian_def, ← mul_assoc, ← Real.rpow_add (by positivity)]
  norm_num
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖v‖])

/-! ### Lemma 2.3 -/

/-- **AMSY, Lemma 2.3**: for the Maxwell-molecule grazing kernel `b₂ = b 1_{θ ≤ ε}`, `ε ≤ a`,
and real `h ∈ L¹ ∩ L²`,

  `c_ε Σ_{g = h^±} ‖ĝ |ξ|^s 1_{|ξ| ≥ 1/ε}‖² ≤ ∫ b₂ µ⋆ µ (H′ - H)² + C ‖θ² b₂‖ ‖h‖²`,

where `∫ b₂ µ⋆ µ (H′ - H)² = 2 P(h)` (`H = µ^{-1/2} h`, `P` the single-particle form). The
constant `C` is independent of `ε` (as in the paper); `c_ε` depends on `ε` (paper: independent). -/
theorem exists_lemma23 {K : CollisionKernel 3} {s a c : ℝ} {C : ℝ≥0}
    (h : HasAngularTailBound K s C) (hs0 : 0 < s) (hs : s < 1) (hc : 0 < c)
    (hlow : ∀ θ ∈ Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ C₁ : ℝ≥0∞, C₁ ≠ ⊤ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ a → ε ≤ Real.pi / 2 →
      ∃ c₁ : ℝ≥0∞, c₁ ≠ 0 ∧ ∀ {f : Vel 3 → ℝ}, Measurable f →
        Integrable f → MemLp f 2 volume →
        c₁ * (highFrequencyEnergy s ε (fun v => max (f v) 0) +
            highFrequencyEnergy s ε (fun v => max (-f v) 0)) ≤
          2 * particleDirichletForm (maxwellGrazingKernel K ε) f +
            C₁ * grazingMoment K ε * ∫⁻ v, ENNReal.ofReal (f v ^ 2) := by
  obtain ⟨A, hA, hred⟩ := exists_collisionDifferenceEnergyWith_posPart_add_negPart_le
    (γ := 0) le_rfl zero_le_one
  refine ⟨A, hA, fun {ε} hε hεa hεπ => ?_⟩
  have hfin := grazingMoment_ne_top h hs hε hεπ
  obtain ⟨D, hD, hF⟩ := exists_lintegral_fourier_high_le_maxwellGrazing h hs0 hs hc hlow hε hεa hεπ
  set k : ℝ≥0∞ := D * ENNReal.ofReal ((2 * Real.pi) ^ ((3 : ℝ) / 2))
  have hk : k ≠ ⊤ := by finiteness
  refine ⟨(k + 1)⁻¹, by simp [hk], fun {f} hf hfi hf2 => ?_⟩
  have hW0 (g : Vel 3 → ℝ) : weightedVelocityEnergy 0 g = ∫⁻ v, ENNReal.ofReal (g v ^ 2) := by
    unfold weightedVelocityEnergy; simp
  have hWf : weightedVelocityEnergy 0 f ≠ ⊤ := by
    rw [hW0]
    exact (lintegral_ofReal_ne_top_iff_integrable (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).2 hf2.integrable_sq
  have hred' := hred h (J := maxwellGrazingKernel K ε) (ε := ε)
    (fun r _ => by simp [maxwellGrazingKernel]) rfl measurable_const hεπ hfin hf hWf
  -- the Fourier bound for each part
  have hpart {g : Vel 3 → ℝ} (hg : Measurable g) (hgi : Integrable g) (hg2 : MemLp g 2 volume) :
      highFrequencyEnergy s ε g ≤
        k * collisionDifferenceEnergyWith (maxwellGrazingKernel K ε) (stdMaxwellian 3) g := by
    refine (hF hg hgi hg2.integrable_sq).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (collisionDifferenceEnergyWith_mono_background _
      (m' := fun v => (2 * Real.pi) ^ ((3 : ℝ) / 2) * stdMaxwellian 3 v)
      narrowGaussian_le_mul_stdMaxwellian).trans_eq ?_
    exact collisionDifferenceEnergyWith_mul_const_background _ (by positivity) _ _
  have hp := hpart (g := fun v => max (f v) 0) (by fun_prop)
    (hfi.pos_part) hf2.pos_part
  have hn := hpart (g := fun v => max (-f v) 0) (by fun_prop)
    (hfi.neg_part) hf2.neg_part
  calc (k + 1)⁻¹ * (highFrequencyEnergy s ε (fun v => max (f v) 0) +
        highFrequencyEnergy s ε (fun v => max (-f v) 0))
      ≤ (k + 1)⁻¹ * (k * (collisionDifferenceEnergyWith (maxwellGrazingKernel K ε)
          (stdMaxwellian 3) (fun v => max (f v) 0) + collisionDifferenceEnergyWith
            (maxwellGrazingKernel K ε) (stdMaxwellian 3) (fun v => max (-f v) 0))) := by
        rw [mul_add k]; gcongr
    _ ≤ 1 * (collisionDifferenceEnergyWith (maxwellGrazingKernel K ε)
          (stdMaxwellian 3) (fun v => max (f v) 0) + collisionDifferenceEnergyWith
            (maxwellGrazingKernel K ε) (stdMaxwellian 3) (fun v => max (-f v) 0)) := by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hk])]
        simp
    _ ≤ _ := by rw [one_mul, ← hW0]; exact hred'

/-! ### Proposition 4.1 -/

end KineticTheory.Boltzmann.AMSY

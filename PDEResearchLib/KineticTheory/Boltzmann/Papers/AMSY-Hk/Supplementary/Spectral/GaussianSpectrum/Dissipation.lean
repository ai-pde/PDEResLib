import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Spectral.GaussianSpectrum.Dissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.EnlargedOperator
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.CutoffIdentity
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.GaussianSpectrum.GrazingDissipation
import PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Supplementary.Spectral.LinearizedGap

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

/-! ### Theorem 4.1 -/

/-! ### Dropping the weight -/

/-! ### Complex Schwartz functions -/

/-! ### The operator domain -/

/-- `-Re⟨-Λ_{δ,ε} g, g⟩ = ‖T g‖² + Re⟨K_{δ,ε} g, g⟩` on the domain of
`-Λ_{δ,ε} = L(µ) - K_{δ,ε}`. -/
theorem neg_re_inner_gaussianDissipativePart {K : CollisionKernel 3} {χ : SpeedCutoff}
    {ε s γ : ℝ} {C : ℝ≥0} (h : HasAngularTailBound K s C) (hs : s < 1) (hγs : 0 ≤ γ + 2 * s)
    (hk : ∀ r > 0, K.kin r = r ^ γ) (g : (gaussianDissipativePart K χ ε).domain) :
    -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ =
      ‖coreCollisionDifferenceOp K ⟨g, linearizedOperator_domain_le K g.2⟩‖ ^ 2 +
        RCLike.re ⟪gaussianBoundedPart K χ ε (g : GaussianVelocitySpace 3),
          (g : GaussianVelocitySpace 3)⟫_ℂ := by
  set g₀ : (linearizedOperator K).domain := ⟨g, g.2⟩
  set gT : (coreCollisionDifferenceOp K).domain := ⟨g, linearizedOperator_domain_le K g.2⟩
  have hL := inner_linearizedOperator h (by norm_num) hs hγs hk g₀ gT
  change -RCLike.re ⟪linearizedOperator K g₀ + (-(gaussianBoundedPart K χ ε)) g, _⟫_ℂ = _
  rw [inner_add_left, hL, neg_apply, inner_neg_left,
    inner_self_eq_norm_sq_to_K]
  simp only [map_add, map_neg, neg_add_rev, neg_neg]
  norm_cast
  ring

/-- **The interface corollary of Theorem 4.1** (the premise `HΛ` of part PB, see the design note):
for `0 < γ ≤ 1` and `0 < s < 1` there are `χ = 1_{[δ, δ⁻¹]}`, `ε, δ > 0` and `c₀ > 0` such that
every `g` in the domain of `-Λ_{δ,ε}` has finite `Ḣ^s` energy and

  `c₀ (‖g‖² + ∫ |ξ|^{2s} |ĝ|²) ≤ -Re⟨-Λ_{δ,ε} g, g⟩`.

The estimate holds on Schwartz functions (`exists_dissipation_schwartz`, through the form
identity `norm_sq_add_re_inner_gaussianBoundedPart`) and passes to the domain by graph-norm
approximation, continuity of `‖T g‖² + Re⟨K_{δ,ε} g, g⟫ = -Re⟨-Λ g, g⟩` and lower semicontinuity
of the `Ḣ^s` energy. -/
theorem exists_coercive_gaussianDissipativePart {K : CollisionKernel 3} {s γ a c : ℝ} {C : ℝ≥0}
    (h : NonCutoff.HasAngularTailBound K s C) (hs : 0 < s) (hs' : s < 1) (hγ : 0 < γ)
    (hγ' : γ ≤ 1) (ha : 0 < a) (haπ : a ≤ Real.pi) (hc : 0 < c) (hkm : Measurable K.kin)
    (hk : ∀ r > 0, K.kin r = r ^ γ)
    (hlow : ∀ θ ∈ Set.Ioc 0 a, c * θ ^ (-1 - 2 * s) ≤ Real.sin θ * K.ang (Real.cos θ)) :
    ∃ (χ : SpeedCutoff) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ (∀ r, χ r ≠ 0 → δ ≤ r ∧ r ≤ δ⁻¹) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ g : (gaussianDissipativePart K χ ε).domain,
        velocityFrequencyEnergy s
            ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
        c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 +
            (velocityFrequencyEnergy s
              ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤
          -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ := by
  obtain ⟨ε, δ, c₀, hε, -, hδ, -, hc₀, hS⟩ :=
    exists_dissipation_schwartz h hs hs' hγ hγ' ha haπ hc hk hlow
  set χ := windowCutoff δ
  have hχ1 : ∀ r, δ ≤ r → r ≤ δ⁻¹ → χ r = 1 := fun r h1 h2 => by
    rw [windowCutoff_apply, Set.indicator_of_mem (show r ∈ Icc δ δ⁻¹ from ⟨h1, h2⟩)]; rfl
  have hχ0 : ∀ r, χ r ≠ 0 → δ ≤ r ∧ r ≤ δ⁻¹ := fun r hr => by
    by_contra hn
    exact hr (by
      rw [windowCutoff_apply, Set.indicator_of_notMem (show r ∉ Icc δ δ⁻¹ from fun hm => hn hm)])
  have hR : ∀ r, δ⁻¹ < r → χ r = 0 := fun r hr => by
    rw [windowCutoff_apply,
      Set.indicator_of_notMem (show r ∉ Icc δ δ⁻¹ from fun hm => absurd hm.2 (not_le.2 hr))]
  refine ⟨χ, ε, δ, hε, hδ, hχ0, c₀, hc₀, fun g => ?_⟩
  set T := coreCollisionDifferenceOp K
  set Kb := gaussianBoundedPart K χ ε
  set F : T.domain → ℝ := fun ψ =>
    ‖T ψ‖ ^ 2 + RCLike.re ⟪Kb (ψ : GaussianVelocitySpace 3), (ψ : GaussianVelocitySpace 3)⟫_ℂ
  have hJ := isBoundedCutoff_cutoffKernel hkm h (by norm_num : 2 ≤ 3) hγ.le hk hε hR
  have hμle (v : Vel 3) : stdMaxwellian 3 v ≤ (2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) := by
    rw [stdMaxwellian_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      have := sq_nonneg ‖v‖; linarith))
  have hFS : ∀ ψ : T.domain, (ψ : GaussianVelocitySpace 3) ∈ schwartzCore 3 →
      velocityFrequencyEnergy s
          ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≠ ⊤ ∧
      c₀ * (‖(ψ : GaussianVelocitySpace 3)‖ ^ 2 + (velocityFrequencyEnergy s
          ⇑(𝓕 (ψ : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal) ≤ F ψ :=
    fun ψ hψ => dissipation_schwartzCore hkm h hγ.le hk hε hR hc₀ (fun φ => hS hχ1 φ) ψ hψ
  -- the form of `-Λ` on its domain
  set gT : T.domain := ⟨g, linearizedOperator_domain_le K g.2⟩
  have hΛ : -RCLike.re ⟪gaussianDissipativePart K χ ε g, (g : GaussianVelocitySpace 3)⟫_ℂ =
      F gT := neg_re_inner_gaussianDissipativePart h hs' (by linarith) hk g
  -- graph-norm approximation by Schwartz functions
  obtain ⟨φ, hφS, hφ1, hφ2⟩ := exists_seq_schwartz_tendsto K gT
  have hFn := fun n => hFS (φ n) (hφS n)
  have hFlim : Tendsto (fun n => F (φ n)) atTop (𝓝 (F gT)) := by
    have h1 : Tendsto (fun n => ‖T (φ n)‖ ^ 2) atTop (𝓝 (‖T gT‖ ^ 2)) := hφ2.norm.pow 2
    have h2 : Tendsto (fun n => RCLike.re ⟪Kb (φ n : GaussianVelocitySpace 3),
        (φ n : GaussianVelocitySpace 3)⟫_ℂ) atTop
        (𝓝 (RCLike.re ⟪Kb (gT : GaussianVelocitySpace 3), (gT : GaussianVelocitySpace 3)⟫_ℂ)) :=
      (RCLike.continuous_re.tendsto _).comp (((Kb.continuous.tendsto _).comp hφ1).inner hφ1)
    exact h1.add h2
  have hnorm : Tendsto (fun n => ‖(φ n : GaussianVelocitySpace 3)‖ ^ 2) atTop
      (𝓝 (‖(g : GaussianVelocitySpace 3)‖ ^ 2)) := hφ1.norm.pow 2
  have hg2 : c₀ * ‖(g : GaussianVelocitySpace 3)‖ ^ 2 ≤ F gT :=
    le_of_tendsto_of_tendsto' (hnorm.const_mul c₀) hFlim fun n =>
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) hc₀.le).trans
        (hFn n).2
  set b := F gT / c₀ - ‖(g : GaussianVelocitySpace 3)‖ ^ 2
  have hb : 0 ≤ b := by
    simp only [b, sub_nonneg]; rw [le_div_iff₀ hc₀]; linarith
  have hB (n : ℕ) : velocityFrequencyEnergy s
      ⇑(𝓕 (φ n : GaussianVelocitySpace 3) : GaussianVelocitySpace 3) ≤
        ENNReal.ofReal (F (φ n) / c₀ - ‖(φ n : GaussianVelocitySpace 3)‖ ^ 2) := by
    rw [← ENNReal.ofReal_toReal (hFn n).1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hc₀]
    linarith [(hFn n).2]
  have hBlim : Tendsto (fun n => ENNReal.ofReal (F (φ n) / c₀ -
      ‖(φ n : GaussianVelocitySpace 3)‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal b)) :=
    ENNReal.tendsto_ofReal ((hFlim.div_const c₀).sub hnorm)
  have hEg := velocityFrequencyEnergy_le_of_tendsto hs.le hφ1 hB hBlim
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEg, ?_⟩
  have hEr := ENNReal.toReal_le_of_le_ofReal hb hEg
  rw [hΛ]
  calc c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 + (velocityFrequencyEnergy s
        ⇑(𝓕 (g : GaussianVelocitySpace 3) : GaussianVelocitySpace 3)).toReal)
      ≤ c₀ * (‖(g : GaussianVelocitySpace 3)‖ ^ 2 + b) := by gcongr
    _ = F gT := by simp only [b]; field_simp; ring

end KineticTheory.Boltzmann.AMSY

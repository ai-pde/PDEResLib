import PDEResLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoff.AnnularCutoffMultiplier
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.RadialSymmetryFourierInverse
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Symmetry

/-!
# Spherical means of the truncated quartic kernels `(Ψ_ε ω^I/Σωᵢ⁴)^∨`

Let `m_I(ω) = ω^I/Σᵢ ωᵢ⁴` (`QuarticSymbol.symbol I`, `|I| = 4`) and let `Ψ_ε` be the smooth radial
cutoff `AnnularCutoff.cutoff η ε`. With `σ = volume.toSphere` the surface measure on the unit sphere
`S` of `ℝⁿ`:

* `QuarticSymbol.symbol_smul` — `m_I` is homogeneous of degree `0`;
* `QuarticSymbol.symbol_coordReflection` — `m_I(R_i ω) = (−1)^{I_i} m_I(ω)` for the coordinate
  reflection `R_i : ω_i ↦ −ω_i`;
* `QuarticSymbol.integral_sphere_symbol_eq_zero_of_odd` — `∫_S m_I dσ = 0` when some `I_i` is
  odd (reflection invariance of `σ`);
* `QuarticSymbol.integral_sphere_symbol_pos_of_even` — `∫_S m_I dσ > 0` when all `I_i` are even
  (`m_I ≥ 0`, `m_I > 0` on a nonempty open subset of `S`, `σ` is positive on open sets);
* `AnnularCutoff.integral_sphere_fourierInv_cutoff_mul` — **radialisation commutes with `𝓕⁻`**
  for the truncated symbols: for `g` smooth off the origin and `0`-homogeneous,
  `|S| ∫_S (Ψ_ε g)^∨(rθ) dσ = (∫_S g dσ) ∫_S Ψ_ε^∨(rθ) dσ`;
* `AnnularCutoff.not_forall_integral_sphere_fourierInv_cutoff_eq_zero` — the spherical means of
  `Ψ_{1/2}^∨` do not all vanish (else `Ψ_{1/2}^∨ ≡ 0` by radiality, hence `Ψ_{1/2} = 0` by Fourier
  inversion, contradicting `Ψ_{1/2} = 1` on the unit sphere).
-/

open MeasureTheory Set Metric
open scoped FourierTransform ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace QuarticSymbol

variable {n : ℕ}

/-- `m_I` is homogeneous of degree `0` (for `|I| = 4`). -/
theorem symbol_smul {I : Fin n → ℕ} (hI : ∑ i, I i = 4) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin n)) : symbol I (ρ • w) = symbol I w := by
  unfold symbol
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hI, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (pow_ne_zero 4 hρ.ne')]

/-- `m_I(R_i ω) = (−1)^{I_i} m_I(ω)` for the coordinate reflection `R_i`. -/
theorem symbol_coordReflection (I : Fin n → ℕ) (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    symbol I (PDEResLib.Laplace.coordReflection i w) = (-1) ^ I i * symbol I w := by
  classical
  unfold symbol
  have hnum : ∏ j, (PDEResLib.Laplace.coordReflection i w) j ^ I j =
      (-1) ^ I i * ∏ j, w j ^ I j := by
    have : ∀ j, (PDEResLib.Laplace.coordReflection i w) j ^ I j =
        (if j = i then (-1) ^ I i else 1) * w j ^ I j := by
      intro j
      by_cases h : j = i
      · subst h; rw [PDEResLib.Laplace.coordReflection_apply_same, ite_eq_left rfl, neg_pow]
      · rw [PDEResLib.Laplace.coordReflection_apply_of_ne h, ite_eq_right h, one_mul]
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ ↦ ((-1 : ℝ)) ^ I i),
      ite_eq_left (Finset.mem_univ i)]
  have hden : ∑ j, (PDEResLib.Laplace.coordReflection i w) j ^ 4 = ∑ j, w j ^ 4 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · subst h; rw [PDEResLib.Laplace.coordReflection_apply_same, Even.neg_pow (by decide)]
    · rw [PDEResLib.Laplace.coordReflection_apply_of_ne h]
  rw [hnum, hden, mul_div_assoc]

/-- A symbol with even exponents is nonnegative. -/
theorem symbol_nonneg_of_even {I : Fin n → ℕ} (hI : ∀ i, Even (I i))
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ symbol I w := by
  unfold symbol
  exact div_nonneg (Finset.prod_nonneg fun i _ ↦ (hI i).pow_nonneg _) (sum_pow_four_nonneg w)

/-- `m_I` is continuous on the unit sphere. -/
theorem continuous_symbol_sphere (I : Fin n → ℕ) :
    Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ symbol I θ := by
  rw [continuous_iff_continuousAt]
  intro θ
  exact (contDiffAt_symbol I (ne_zero_of_mem_sphere one_ne_zero θ)).continuousAt.comp
    continuous_subtypeVal.continuousAt

/-- The symbol is integrable on the unit sphere. -/
theorem integrable_symbol_sphere (I : Fin n → ℕ) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ symbol I θ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  integrableOn_univ.1
    ((continuous_symbol_sphere I).continuousOn.integrableOn_compact isCompact_univ)

/-- `∫_S m_I dσ = 0` when some component of `I` is odd. -/
theorem integral_sphere_symbol_eq_zero_of_odd {I : Fin n → ℕ} {i : Fin n} (hi : Odd (I i)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, symbol I θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have h := PDEResLib.integral_toSphere_comp_linearIsometryEquiv
    (PDEResLib.Laplace.coordReflection i) (symbol I)
  simp only [symbol_coordReflection, hi.neg_one_pow,
    neg_one_mul, integral_neg] at h
  linarith

/-- A point of the unit sphere with all coordinates nonzero (`n ≥ 1`). -/
theorem exists_symbol_pos {I : Fin n → ℕ} (hI : ∑ i, I i = 4) (heven : ∀ i, Even (I i)) :
    ∃ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < symbol I θ := by
  have hn : n ≠ 0 := by rintro rfl; simp at hI
  set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ) with hw
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_ne_zero hn⟩) h
    simp [hw] at this
  have hwpos : 0 < symbol I w := by
    unfold symbol
    refine div_pos (Finset.prod_pos fun i _ ↦ (heven i).pow_pos ?_) (sum_pow_four_pos hw0)
    simp [hw]
  refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · change 0 < symbol I (‖w‖⁻¹ • w)
    rwa [symbol_smul hI (inv_pos.2 (norm_pos_iff.2 hw0))]

/-- `∫_S m_I dσ > 0` when all components of `I` are even (`|I| = 4`). -/
theorem integral_sphere_symbol_pos_of_even {I : Fin n → ℕ} (hI : ∑ i, I i = 4)
    (heven : ∀ i, Even (I i)) :
    0 < ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, symbol I θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [integral_pos_iff_support_of_nonneg (fun θ ↦ symbol_nonneg_of_even heven _)
    (integrable_symbol_sphere I)]
  obtain ⟨θ₀, hθ₀⟩ := exists_symbol_pos hI heven
  have hU : IsOpen {θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | 0 < symbol I θ} :=
    isOpen_lt continuous_const (continuous_symbol_sphere I)
  refine lt_of_lt_of_le (hU.measure_pos _ ⟨θ₀, hθ₀⟩) (measure_mono ?_)
  intro θ hθ
  exact (hθ : 0 < symbol I θ).ne'

end QuarticSymbol

namespace AnnularCutoff

variable {n : ℕ} {η : ℝ → ℝ}

/-- The radial profile of the cutoff: `Ψ_ε(w) = cutoffProfile η ε ‖w‖`. -/
def cutoffProfile (η : ℝ → ℝ) (ε t : ℝ) : ℂ := ((η (t / ε) * η (1 / (ε * t)) : ℝ) : ℂ)

/-- `(fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ))` is given pointwise by `fun w
↦ cutoffProfile η ε ‖w‖`. -/
theorem ofReal_cutoff_eq (ε : ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ)) =
      fun w ↦ cutoffProfile η ε ‖w‖ := rfl

/-- `(fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w * g w : ℝ) : ℂ))` is given pointwise by
`fun w ↦ cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ)`. -/
theorem ofReal_cutoff_mul_eq (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w * g w : ℝ) : ℂ)) =
      fun w ↦ cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ) := by
  funext w; rw [Complex.ofReal_mul]; rfl

/-- Assume `IsProfile η`, `0 < ε`, and `∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w`. Then `fun w :
EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w * g w : ℝ) : ℂ)` is integrable. -/
theorem integrable_ofReal_cutoff_mul (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    Integrable fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w * g w : ℝ) : ℂ) :=
  (((contDiff_cutoff_mul hη hε hg).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_cutoff_mul hη hε g))).ofReal

/-- If `IsProfile η` and `0 < ε`, then `fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) :
ℂ)` is integrable. -/
theorem integrable_ofReal_cutoff (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ) :=
  ((contDiff_cutoff hη hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_cutoff hη hε)).ofReal

/-- **Radialisation commutes with `𝓕⁻`** for the truncated symbols `Ψ_ε g`, `g` smooth off the
origin and homogeneous of degree `0`:
`|S| ∫_S (Ψ_ε g)^∨(rθ) dσ = (∫_S g dσ) · ∫_S Ψ_ε^∨(rθ) dσ`. -/
theorem integral_sphere_fourierInv_cutoff_mul [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w)
    (hhom : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (ρ : ℝ), 0 < ρ →
      g (ρ • (u : EuclideanSpace ℝ (Fin n))) = g u) (r : ℝ) :
    ((((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal : ℝ) : ℂ) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          𝓕⁻ (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w * g w : ℝ) : ℂ))
            (r • (θ : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere : ℝ) : ℂ) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          𝓕⁻ (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η ε w : ℝ) : ℂ))
            (r • (θ : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have h1 := integrable_ofReal_cutoff_mul hη hε hg
  have h2 := integrable_ofReal_cutoff (n := n) hη hε
  rw [ofReal_cutoff_mul_eq] at h1 ⊢
  rw [ofReal_cutoff_eq] at h2 ⊢
  have hc : ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere : ℝ) : ℂ) =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ((g θ : ℝ) : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := (integral_ofReal).symm
  rw [hc]
  exact RadialFourier.integral_sphere_fourierInv_radial_mul (cutoffProfile η ε)
    (fun w ↦ ((g w : ℝ) : ℂ)) (fun u ρ hρ ↦ by rw [hhom u ρ hρ]) h1 h2 r

/-- The spherical means of `Ψ_{1/2}^∨` do not all vanish. -/
theorem not_forall_integral_sphere_fourierInv_cutoff_eq_zero
    [Nontrivial (EuclideanSpace ℝ (Fin n))] (hη : IsProfile η) :
    ¬ ∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        𝓕⁻ (fun w : EuclideanSpace ℝ (Fin n) ↦ ((cutoff η (1 / 2) w : ℝ) : ℂ))
          (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  intro hall
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  set Ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun w ↦ ((cutoff η (1 / 2) w : ℝ) : ℂ) with hΨ
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n))).2 zero_le_one).to_subtype
  have hσ : (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  -- `𝓕⁻Ψ` vanishes on the ray `r u₀`, hence everywhere off the origin
  have hray : ∀ r : ℝ, 0 < r → 𝓕⁻ Ψ (r • (u₀ : EuclideanSpace ℝ (Fin n))) = 0 := by
    intro r hr
    have h := hall r hr
    rw [hΨ, ofReal_cutoff_eq, RadialFourier.integral_sphere_fourierInv_radial _ r u₀] at h
    exact (mul_eq_zero.1 h).resolve_left hσ
  have hoff : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 𝓕⁻ Ψ x = 0 := by
    intro x hx
    rw [hΨ, ofReal_cutoff_eq, RadialFourier.fourierInv_radial_eq_norm_smul _ u₀ x,
      ← ofReal_cutoff_eq (η := η)]
    exact hray _ (norm_pos_iff.2 hx)
  have hae : 𝓕⁻ Ψ =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) → ℂ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
    by_contra h0
    exact hx (hoff x h0)
  -- Fourier inversion: `Ψ = 𝓕(𝓕⁻Ψ) = 𝓕 0 = 0`
  have hsmooth : ContDiff ℝ ∞ Ψ := Complex.ofRealCLM.contDiff.comp (contDiff_cutoff hη hε)
  have hcs : HasCompactSupport Ψ :=
    (hasCompactSupport_cutoff hη hε).comp_left Complex.ofReal_zero
  set Ψs : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := hcs.toSchwartzMap hsmooth with hΨs
  have hint' : Integrable (𝓕 Ψ) := by
    have h := (𝓕 Ψs).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at h
  have hinv : 𝓕 (𝓕⁻ Ψ) = Ψ :=
    hsmooth.continuous.fourier_fourierInv_eq (integrable_ofReal_cutoff hη hε) hint'
  have h0 : 𝓕 (𝓕⁻ Ψ) u₀ = 0 := by
    rw [Real.fourier_congr_ae hae]; simp [Real.fourier_eq]
  rw [hinv] at h0
  have h1 : Ψ u₀ = 1 := by
    simp only [hΨ]
    rw [cutoff_eq_one hη hε (by rw [mem_sphere_zero_iff_norm.1 u₀.property]; norm_num)
      (by rw [mem_sphere_zero_iff_norm.1 u₀.property]; norm_num), Complex.ofReal_one]
  rw [h1] at h0
  exact one_ne_zero h0

end AnnularCutoff

end

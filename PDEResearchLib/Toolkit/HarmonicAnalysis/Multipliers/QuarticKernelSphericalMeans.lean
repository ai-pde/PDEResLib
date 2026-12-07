import PDEResearchLib.Toolkit.HarmonicAnalysis.Multipliers.AnnularCutoffMultiplier
import PDEResearchLib.Toolkit.HarmonicAnalysis.Fourier.RadialSymmetryFourierInverse
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MaximumPrinciple.Symmetry
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.CalderonZygmundQuartic
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef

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
      · subst h; rw [PDEResLib.Laplace.coordReflection_apply_same, if_pos rfl, neg_pow]
      · rw [PDEResLib.Laplace.coordReflection_apply_of_ne h, if_neg h, one_mul]
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun _ => ((-1 : ℝ)) ^ I i),
      if_pos (Finset.mem_univ i)]
  have hden : ∑ j, (PDEResLib.Laplace.coordReflection i w) j ^ 4 = ∑ j, w j ^ 4 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; rw [PDEResLib.Laplace.coordReflection_apply_same, Even.neg_pow (by decide)]
    · rw [PDEResLib.Laplace.coordReflection_apply_of_ne h]
  rw [hnum, hden, mul_div_assoc]

/-- `∫_S m_I dσ = 0` when some component of `I` is odd. -/
theorem integral_sphere_symbol_eq_zero_of_odd {I : Fin n → ℕ} {i : Fin n} (hi : Odd (I i)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, symbol I θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  have h := PDEResLib.integral_toSphere_comp_linearIsometryEquiv
    (PDEResLib.Laplace.coordReflection i) (symbol I)
  simp only [symbol_coordReflection, hi.neg_one_pow,
    neg_one_mul, integral_neg] at h
  linarith

end QuarticSymbol

namespace AnnularCutoff

variable {n : ℕ} {η : ℝ → ℝ}

/-- The radial profile of the cutoff: `Ψ_ε(w) = cutoffProfile η ε ‖w‖`. -/
def cutoffProfile (η : ℝ → ℝ) (ε t : ℝ) : ℂ :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.AnnularCutoff.cutoffProfile η ε t)

/-- `(fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ))` is given pointwise by `fun w
=> cutoffProfile η ε ‖w‖`. -/
theorem ofReal_cutoff_eq (ε : ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ)) =
      fun w => cutoffProfile η ε ‖w‖ :=
  _root_.GraduateBatchB273.Library.AnnularCutoff.ofReal_cutoff_eq ε

/-- `(fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ))` is given pointwise by
`fun w => cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ)`. -/
theorem ofReal_cutoff_mul_eq (ε : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ)) =
      fun w => cutoffProfile η ε ‖w‖ * ((g w : ℝ) : ℂ) :=
  _root_.GraduateBatchB273.Library.AnnularCutoff.ofReal_cutoff_mul_eq ε g

/-- Assume `IsProfile η`, `0 < ε`, and `∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w`. Then `fun w :
EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ)` is integrable. -/
theorem integrable_ofReal_cutoff_mul (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ g w) :
    Integrable fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ) :=
  (((contDiff_cutoff_mul hη hε hg).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_cutoff_mul hη hε g))).ofReal

/-- If `IsProfile η` and `0 < ε`, then `fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) :
ℂ)` is integrable. -/
theorem integrable_ofReal_cutoff (hη : IsProfile η) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ) :=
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
          𝓕⁻ (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w * g w : ℝ) : ℂ))
            (r • (θ : EuclideanSpace ℝ (Fin n)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere : ℝ) : ℂ) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          𝓕⁻ (fun w : EuclideanSpace ℝ (Fin n) => ((cutoff η ε w : ℝ) : ℂ))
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
    (fun w => ((g w : ℝ) : ℂ)) (fun u ρ hρ => by rw [hhom u ρ hρ]) h1 h2 r

end AnnularCutoff

end

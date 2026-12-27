import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Homogeneous.Basic
import PDEResLib.Toolkit.HarmonicAnalysis.Fourier.PolynomialFourierSupport

/-!
# The homogeneous seminorms `‖·‖_{Ḣˢ}` and polynomials

The homogeneous seminorm `‖u‖_{Ḣˢ}` (`PDEResLib.homogeneousSobolevENorm`) is finite only for
tempered distributions `u` whose Fourier transform is a locally integrable function. This file
records how this realization of `Ḣˢ` interacts with polynomials, and which functions are Fourier
transforms of tempered distributions.

## Main results

* `PDEResLib.eq_zero_of_homogeneousSobolevENorm_eq_zero`: the seminorm is definite on this
  realization: `‖u‖_{Ḣˢ} = 0` forces `u = 0` (`E ≠ 0`, every `s`).
* `PDEResLib.eq_of_isVanishingOn_fourier_sub`: if `‖u‖_{Ḣˢ} < ∞`, `‖v‖_{Ḣᵗ} < ∞` and
  `𝓕(u − v)` vanishes away from the origin, then `u = v` (`E ≠ 0`).
* `PDEResLib.eq_of_sub_eq_polyDist`: on `ℝᵈ` (`d ≥ 1`), two tempered distributions with finite
  homogeneous seminorms which differ by a polynomial are equal: the realization by distributions
  with locally integrable Fourier transform contains at most one element of each class modulo
  polynomials. Consequently `PDEResLib.homogeneousSobolevENorm_add_polyDist_eq_top`:
  `‖u + P‖_{Ḣᵗ} = ∞` whenever `‖u‖_{Ḣˢ} < ∞` and `P ≠ 0` is a polynomial.
* `PDEResLib.exists_fourier_eq_integral_of_memLp`: every `g ∈ Lᵖ(E; F)` (`1 ≤ p ≤ ∞`) is the
  Fourier transform of a tempered distribution (`u = 𝓕⁻ g`), and
  `PDEResLib.exists_fourier_eq_integral_of_memLp_add`: the same for `g₁ + g₂` with `g₁ ∈ Lᵖ`,
  `g₂ ∈ Lᵠ` (e.g. `L¹ + L²`).

## Implementation notes

* In keeping with the seminorm-only treatment of homogeneous spaces
  (`Sobolev/Basic/Homogeneous.lean`, `Sobolev/Bessel/Homogeneous/Basic.lean`), there is no quotient
  by polynomials and no completeness statement here. The results above say that no quotient is
  needed in this realization: the seminorm `‖·‖_{Ḣˢ}` vanishes only at `0` on
  `{u | ‖u‖_{Ḣˢ} < ∞}`, and polynomials leave it.
-/

open MeasureTheory Filter TemperedDistribution FourierTransform Distribution
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-! ### Fourier transforms of `Lᵖ` functions -/

omit [CompleteSpace F] in
/-- `φ • g` is integrable for a Schwartz function `φ` and `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`. -/
theorem integrable_schwartz_smul_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F}
    (hg : MemLp g p volume) (φ : 𝓢(E, ℂ)) : Integrable (fun ξ => φ ξ • g ξ) := by
  haveI := ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ p)
  have : MemLp (fun ξ => φ ξ • g ξ) 1 volume := 
    (φ.memLp (1 - p⁻¹)⁻¹ (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
      volume).smul hg
  exact memLp_one_iff_integrable.1 this

/-- **`Lᵖ` functions are Fourier transforms**: for `g ∈ Lᵖ(E; F)`, `1 ≤ p ≤ ∞`, there is a
tempered distribution `u` (namely `u = 𝓕⁻ g`) with `𝓕u(φ) = ∫ φ • g` for all Schwartz `φ`. -/
theorem exists_fourier_eq_integral_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E → F}
    (hg : MemLp g p volume) :
    ∃ u : 𝓢'(E, F), ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ := by
  refine ⟨𝓕⁻ (Lp.toTemperedDistribution (hg.toLp g)), fun φ => ?_⟩
  rw [fourier_fourierInv_eq, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- **`Lᵖ + Lᵠ` functions are Fourier transforms** (e.g. `L¹ + L²`): for `g₁ ∈ Lᵖ`, `g₂ ∈ Lᵠ`
(`1 ≤ p, q ≤ ∞`) there is a tempered distribution `u` whose Fourier transform is represented by
the locally integrable function `g₁ + g₂`. -/
theorem exists_fourier_eq_integral_of_memLp_add {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {g₁ g₂ : E → F} (h₁ : MemLp g₁ p volume) (h₂ : MemLp g₂ q volume) :
    ∃ u : 𝓢'(E, F), LocallyIntegrable (g₁ + g₂) volume ∧ ∀ φ : 𝓢(E, ℂ),
      Integrable (fun ξ => φ ξ • (g₁ + g₂) ξ) ∧ 𝓕 u φ = ∫ ξ, φ ξ • (g₁ + g₂) ξ := by
  obtain ⟨u₁, hu₁⟩ := exists_fourier_eq_integral_of_memLp h₁
  obtain ⟨u₂, hu₂⟩ := exists_fourier_eq_integral_of_memLp h₂
  have hi₁ := integrable_schwartz_smul_of_memLp h₁
  have hi₂ := integrable_schwartz_smul_of_memLp h₂
  refine ⟨u₁ + u₂, (h₁.locallyIntegrable Fact.out).add (h₂.locallyIntegrable Fact.out),
    fun φ => ⟨((hi₁ φ).add (hi₂ φ)).congr (Eventually.of_forall fun ξ => by
      simp only [Pi.add_apply, smul_add]), ?_⟩⟩
  rw [FourierAdd.fourier_add, add_apply, hu₁, hu₂,
    ← integral_add (hi₁ φ) (hi₂ φ)]
  simp only [Pi.add_apply, smul_add]

/-! ### Distributions differing by a polynomial -/

omit [CompleteSpace F] in
/-- A tempered distribution whose Fourier transform is represented by a function vanishing a.e.
on `E ∖ {0}` is zero (`E ≠ 0`). -/
theorem eq_zero_of_fourier_rep_ae_eq_zero [Nontrivial E] {u : 𝓢'(E, F)} {g : E → F}
    (H : ∀ φ : 𝓢(E, ℂ), 𝓕 u φ = ∫ ξ, φ ξ • g ξ)
    (hae : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → g ξ = 0) : u = 0 := by
  have h0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hF : 𝓕 u = 0 := by
    ext φ
    rw [H φ]
    refine (integral_eq_zero_of_ae ?_).trans (by simp)
    filter_upwards [hae, h0] with ξ hξ hξ0
    simp [hξ hξ0]
  calc u = 𝓕⁻ (𝓕 u) := (fourierInv_fourier_eq u).symm
    _ = 0 := by rw [hF]; exact map_zero (fourierInvCLM ℂ 𝓢'(E, F))

/-- **Definiteness in the realization**: `‖u‖_{Ḣˢ} = 0` forces `u = 0` (`E ≠ 0`, any `s`). -/
theorem eq_zero_of_homogeneousSobolevENorm_eq_zero [Nontrivial E] {s : ℝ} {u : 𝓢'(E, F)}
    (hu : homogeneousSobolevENorm s u = 0) : u = 0 := by
  obtain ⟨g, hg, Hg⟩ :=
    exists_fourier_rep_of_homogeneousSobolevENorm_ne_top (hu ▸ ENNReal.zero_ne_top)
  have h2 := homogeneousSobolevENorm_sq_eq (s := s) hg (fun φ => (Hg φ).1) (fun φ => (Hg φ).2)
  rw [hu, zero_pow two_ne_zero, eq_comm] at h2
  have hm : AEMeasurable (fun ξ : E => ‖ξ‖ₑ ^ (2 * s) * ‖g ξ‖ₑ ^ 2) volume :=
    ((measurable_enorm_rpow s).aemeasurable).mul (hg.aestronglyMeasurable.enorm.pow_const 2)
  rw [lintegral_eq_zero_iff' hm] at h2
  refine eq_zero_of_fourier_rep_ae_eq_zero (fun φ => (Hg φ).2) ?_
  filter_upwards [h2] with ξ hξ hξ0
  have hw : ‖ξ‖ₑ ^ (2 * s) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hξ0]
  simpa [hw] using hξ

/-- If `‖u‖_{Ḣˢ} < ∞`, `‖v‖_{Ḣᵗ} < ∞` and the Fourier transform of `u − v` vanishes on `E ∖ {0}`
(e.g. `u − v` is a polynomial), then `u = v`. -/
theorem eq_of_isVanishingOn_fourier_sub [Nontrivial E] {s t : ℝ} {u v : 𝓢'(E, F)}
    (hu : homogeneousSobolevENorm s u ≠ ⊤) (hv : homogeneousSobolevENorm t v ≠ ⊤)
    (h : IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) ({0}ᶜ : Set E)) : u = v := by
  obtain ⟨g, hg, Hg⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top hu
  obtain ⟨k, hk, Hk⟩ := exists_fourier_rep_of_homogeneousSobolevENorm_ne_top hv
  have Hsub : ∀ φ : 𝓢(E, ℂ), 𝓕 (u - v) φ = ∫ ξ, φ ξ • (g - k) ξ := fun φ => by
    have e : 𝓕 (u - v) = 𝓕 u - 𝓕 v := map_sub (fourierCLM ℂ 𝓢'(E, F)) u v
    rw [e, sub_apply, (Hg φ).2, (Hk φ).2, ← integral_sub (Hg φ).1 (Hk φ).1]
    simp only [Pi.sub_apply, smul_sub]
  have hae : ∀ᵐ ξ ∂(volume : Measure E), ξ ∈ ({0}ᶜ : Set E) → (g - k) ξ = 0 :=
    isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hg.sub hk).locallyIntegrableOn _) fun ρ hρ hρc hρs => by
        have hρC : HasCompactSupport (fun x => (ρ x : ℂ)) :=
          hρc.comp_left (map_zero Complex.ofRealCLM)
        have hρD : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ρ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
        have hsupp : tsupport (fun x => (ρ x : ℂ)) ⊆ ({0}ᶜ : Set E) :=
          (tsupport_comp_subset Complex.ofReal_zero ρ).trans hρs
        have := (Hsub (hρC.toSchwartzMap hρD)).symm.trans (h _ hsupp)
        simpa [Complex.coe_smul] using this
  exact sub_eq_zero.1 (eq_zero_of_fourier_rep_ae_eq_zero Hsub (hae.mono fun ξ h hξ => h hξ))

section Euclidean

open PolynomialFourierSupport

variable {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]

/-- **No two elements of the realization differ by a polynomial**: on `ℝᵈ` (`d ≥ 1`), if
`‖u‖_{Ḣˢ} < ∞`, `‖v‖_{Ḣᵗ} < ∞` and `u − v` is a polynomial, then `u = v`. -/
theorem eq_of_sub_eq_polyDist {s t : ℝ} {u v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hu : homogeneousSobolevENorm s u ≠ ⊤) (hv : homogeneousSobolevENorm t v ≠ ⊤)
    (P : MvPolynomial (Fin d) ℂ) (hP : u - v = polyDist P) : u = v :=
  eq_of_isVanishingOn_fourier_sub hu hv (hP ▸ isVanishingOn_fourier_polyDist P)

/-- **Polynomials leave the realization**: if `‖u‖_{Ḣˢ} < ∞` and `P` is a polynomial with
`polyDist P ≠ 0`, then `‖u + P‖_{Ḣᵗ} = ∞` for every `t`. In particular no nonzero polynomial has
a finite homogeneous seminorm (`u = 0`). -/
theorem homogeneousSobolevENorm_add_polyDist_eq_top {s t : ℝ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hu : homogeneousSobolevENorm s u ≠ ⊤)
    {P : MvPolynomial (Fin d) ℂ} (hP : polyDist P ≠ 0) :
    homogeneousSobolevENorm t (u + polyDist P) = ⊤ := by
  by_contra h
  have := eq_of_sub_eq_polyDist hu h (-P) (by
    rw [sub_add_cancel_left]
    ext φ
    simp [polyDist_apply, polyFun, integral_neg])
  exact hP (by simpa using this)

end Euclidean

end PDEResLib

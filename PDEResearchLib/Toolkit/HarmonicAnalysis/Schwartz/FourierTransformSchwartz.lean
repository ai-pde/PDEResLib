import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Library.SmoothDomains
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B273.Ref.FourierRef
import PDEResearchLib.Toolkit.HarmonicAnalysis.Contrib.B50.Ref.Background.HarmonicAnalysis.FourierTransformSchwartz
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.FourierTransform
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.LittlewoodPaleyProjections
import PDEResearchLib.Toolkit.HarmonicAnalysis.Library.SchwartzParametricFamilies
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Hyperbolic.Wave.AnisotropicWaveReduction

/-!
# The Fourier transform on Schwartz space: conventions and calculus rules

This module collects, on top of Mathlib's Fourier transform `𝓕` on `𝓢(V, E)` (for a
finite-dimensional real inner product space `V`), the standard "PDE textbook" rules in a form
directly usable in problem formalizations.

## Conventions

Mathlib's transform is `𝓕 f ξ = ∫ e^{-2πi⟪x,ξ⟫} f(x) dx`. PDE sources frequently use instead

* the **unitary** convention `f̂(ξ) = (2π)^{-d/2} ∫ e^{-i x·ξ} f(x) dx` (`unitaryFT`), or
* the **unnormalized** convention `f̂(ξ) = ∫ e^{-i x·ξ} f(x) dx` (`unnormalizedFT`).

Both are expressed through `𝓕` by a frequency rescaling:
`unnormalizedFT f ξ = 𝓕 f ((2π)⁻¹ • ξ)` and `unitaryFT f ξ = (2π)^{-d/2} • 𝓕 f ((2π)⁻¹ • ξ)`
(`unnormalizedFT_eq`, `unitaryFT_eq`). The unitary transform of a Schwartz function is again a
Schwartz function (`unitaryS`).

## Main results

* Differentiation: `fourier_lineDerivOp_apply` (`𝓕(∂_m f)(ξ) = 2πi⟪ξ,m⟫ 𝓕f(ξ)`) and
  `lineDerivOp_fourier_apply` (`∂_m(𝓕 f)(ξ) = 𝓕(-2πi⟪x,m⟫ f)(ξ)`); iterated versions along a
  list of directions (`listDeriv`, `fourier_listDeriv_apply`, `listDeriv_fourier`) and for
  multi-indices `α : Fin d → ℕ` on `EuclideanSpace ℝ (Fin d)` (`monomialDeriv`,
  `fourier_monomialDeriv_apply`, `monomialDeriv_fourier_apply`), also in the unitary convention
  (`unitaryFT_listDeriv`, `unitaryFT_monomialDeriv`, `monomialDeriv_unitaryS_apply`).
* Inversion in the unitary convention: `unitaryFTInv`, `unitaryFTInv_unitaryFT`.
* Gaussians: `fourier_gaussian_diag` computes `𝓕 exp(-Σ aⱼ xⱼ²)` for positive `aⱼ`
  (the Fourier transform of `e^{-⟪Ax,x⟫}` for a positive diagonal matrix `A`);
  `integrable_gaussian_diag`; the 1D integral `integral_exp_neg_mul_sq_add_mul_I`
  (`∫ e^{-tξ² + ixξ} dξ = √(π/t) e^{-x²/(4t)}`).
* Plancherel/Parseval: `integral_fourier_mul_conj`, `integral_norm_sq_fourier'`,
  `integral_norm_sq_unitaryFT`, `integral_norm_sub_sq_mul_norm_sq_unitaryFT`.
* Translation, modulation, scaling, linearity, convolution: `fourier_comp_add_apply`,
  `fourier_modulation_apply`, `fourier_comp_smul_apply`, `fourierInv_comp_smul_apply`,
  `fourier_const_smul_apply`, `unitaryFT_convolution` (`ℱ(f⋆g) = (2π)^{d/2} ℱf ℱg`).
* The Heisenberg uncertainty inequality on `EuclideanSpace ℝ (Fin d)` for complex-valued
  Schwartz functions: `heisenberg_uncertainty` (Mathlib's convention) and
  `heisenberg_uncertainty_unitary` (unitary convention).
-/

open Real MeasureTheory SchwartzMap
open scoped FourierTransform RealInnerProductSpace LineDeriv ComplexConjugate

noncomputable section

namespace FourierSchwartz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Iterated directional derivatives and polynomial multipliers -/

/-- Iterated directional derivative along a list of directions:
`listDeriv [v₁, …, vₙ] f = ∂_{v₁} ⋯ ∂_{vₙ} f`. -/
def listDeriv : List V → 𝓢(V, E) → 𝓢(V, E)
  | [], f => toolkit_formula% (_root_.Library.FourierSchwartz.listDeriv ([] : List V) f) presenting f
  | v :: L, f => toolkit_formula% (_root_.Library.FourierSchwartz.listDeriv [v] (listDeriv L f))
      presenting (∂_{v} (listDeriv L f))

/-- The original recursion equations agree with the migrated iterated derivative. -/
private theorem listDeriv_eq_migrated (L : List V) (f : 𝓢(V, E)) :
    listDeriv L f = _root_.Library.FourierSchwartz.listDeriv L f := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    change ∂_{v} (listDeriv L f) = ∂_{v} (_root_.Library.FourierSchwartz.listDeriv L f)
    rw [ih]

/-- `listDeriv ([] : List V) f` equals `f`. -/
@[simp] lemma listDeriv_nil (f : 𝓢(V, E)) : listDeriv ([] : List V) f = f :=
  _root_.Library.FourierSchwartz.listDeriv_nil f

/-- `listDeriv (v :: L) f` equals `∂_{v} (listDeriv L f)`. -/
@[simp] lemma listDeriv_cons (v : V) (L : List V) (f : 𝓢(V, E)) :
    listDeriv (v :: L) f = ∂_{v} (listDeriv L f) := by
  simpa only [listDeriv_eq_migrated] using _root_.Library.FourierSchwartz.listDeriv_cons v L f

/-- Bridge to the elementary definition of partial derivatives: as a plain function,
`listDeriv [v₁, …, vₙ] f` is `g ↦ (x ↦ fderiv ℝ g x v)` folded over the list, i.e.
`x ↦ fderiv ℝ (fderiv ℝ (⋯) · v₂) x v₁`. -/
theorem listDeriv_coe (L : List V) (f : 𝓢(V, E)) :
    ⇑(listDeriv L f) = L.foldr (fun v (h : V → E) x => fderiv ℝ h x v) ⇑f := by
  simpa only [listDeriv_eq_migrated] using _root_.Library.FourierSchwartz.listDeriv_coe L f

/-- Iterated multiplication by the linear forms `-2πi⟪x, v⟫`, `v ∈ L`. -/
def listMul : List V → 𝓢(V, E) → 𝓢(V, E)
  | [], f => f
  | v :: L, f => -(2 * π * Complex.I) • smulLeftCLM E (inner ℝ · v) (listMul L f)

/-- `listMul ([] : List V) f` equals `f`. -/
@[simp] lemma listMul_nil (f : 𝓢(V, E)) : listMul ([] : List V) f = f := rfl

/-- `listMul (v :: L) f` equals `-(2 * π * Complex.I) • smulLeftCLM E (inner ℝ · v) (listMul L
f)`. -/
@[simp] lemma listMul_cons (v : V) (L : List V) (f : 𝓢(V, E)) :
    listMul (v :: L) f = -(2 * π * Complex.I) • smulLeftCLM E (inner ℝ · v) (listMul L f) := rfl

/-! ### Conventions -/

/-- The normalisation constant `(2π)^{-d/2}` of the unitary Fourier transform on `V`,
`d = dim V`. -/
def unitaryConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  toolkit_unfold% (_root_.GraduateBatchB50.Library.FourierSchwartz.unitaryConst V)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The unnormalized Fourier transform `f̂(ξ) = ∫ e^{-i⟪x,ξ⟫} f(x) dx`. -/
def unnormalizedFT (f : V → E) (ξ : V) : E :=
  toolkit_unfold% (_root_.GraduateBatchB273.Library.FourierSchwartz.unnormalizedFT f ξ)

/-- The unitary Fourier transform `f̂(ξ) = (2π)^{-d/2} ∫ e^{-i⟪x,ξ⟫} f(x) dx`. -/
def unitaryFT (f : V → E) (ξ : V) : E :=
  unitaryConst V • unnormalizedFT f ξ

/-! ### Differentiation rules (Mathlib's convention) -/

/-- `𝓕(∂_m f)(ξ) = 2πi ⟪ξ, m⟫ 𝓕f(ξ)`. -/
theorem fourier_lineDerivOp_apply (f : 𝓢(V, E)) (m ξ : V) :
    𝓕 (∂_{m} f) ξ = (2 * π * Complex.I * (⟪ξ, m⟫ : ℝ)) • 𝓕 f ξ :=
  _root_.Library.FourierSchwartz.fourier_lineDerivOp_apply f m ξ

/-- `𝓕(∂_{v₁}⋯∂_{vₙ} f)(ξ) = ∏ⱼ (2πi⟪ξ, vⱼ⟫) · 𝓕f(ξ)`. -/
theorem fourier_listDeriv_apply (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    𝓕 (listDeriv L f) ξ = (L.map fun v => 2 * π * Complex.I * (⟪ξ, v⟫ : ℝ)).prod • 𝓕 f ξ := by
  simpa only [listDeriv_eq_migrated] using _root_.Library.FourierSchwartz.fourier_listDeriv_apply L f ξ

/-! ### Multi-indices on `ℝᵈ` -/

section EuclideanSpace

variable {d : ℕ}

/-- The `j`-th standard basis vector of `ℝᵈ`. -/
abbrev stdBasis (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  toolkit_unfold% (_root_.Wave.stdVec j)

/-- `⟪ξ, stdBasis j⟫` equals `ξ j`. -/
lemma inner_stdBasis (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ⟪ξ, stdBasis j⟫ = ξ j :=
  _root_.Library.FourierSchwartz.inner_stdBasis ξ j

end EuclideanSpace

/-! ### The unitary transform of a Schwartz function -/

section Unitary

/-- Scaling `x ↦ c • x`, `c ≠ 0`, as a continuous linear equivalence of `V`. -/
def scaleEquiv (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V :=
  toolkit_unfold% (_root_.Library.FourierSchwartz.scaleEquiv c hc)

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `c ≠ 0`, then `scaleEquiv c hc x` equals `c • x`. -/
@[simp] lemma scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : V) : scaleEquiv c hc x = c • x :=
  _root_.Library.FourierSchwartz.scaleEquiv_apply c hc x

variable {d : ℕ}

end Unitary

/-! ### Gaussians -/

section Gaussian

variable {d : ℕ}

end Gaussian

/-! ### Plancherel / Parseval -/

section Plancherel

end Plancherel

/-! ### Translation, modulation, scaling -/

section Symmetries

/-- Scaling: `𝓕 (f(c ·)) (ξ) = |c|^{-d} 𝓕f(ξ/c)` for `c ≠ 0`. -/
theorem fourier_comp_smul_apply (f : V → E) {c : ℝ} (hc : c ≠ 0) (ξ : V) :
    𝓕 (fun x => f (c • x)) ξ = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • ξ) :=
  _root_.Library.FourierSchwartz.fourier_comp_smul_apply f hc ξ

/-- Linearity: `𝓕 (c • f) (ξ) = c • 𝓕 f ξ` for a complex constant `c`. -/
theorem fourier_const_smul_apply (c : ℂ) (f : V → E) (ξ : V) :
    𝓕 (fun x => c • f x) ξ = c • 𝓕 f ξ :=
  _root_.Library.FourierSchwartz.fourier_const_smul_apply c f ξ

/-- Scaling for the inverse transform: `𝓕⁻ (g(c ·)) (x) = |c|^{-d} 𝓕⁻ g (x/c)` for `c ≠ 0`. -/
theorem fourierInv_comp_smul_apply (g : V → E) {c : ℝ} (hc : c ≠ 0) (x : V) :
    𝓕⁻ (fun ξ => g (c • ξ)) x = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕⁻ g (c⁻¹ • x) :=
  _root_.GraduateBatchB50.Library.FourierSchwartz.fourierInv_comp_smul_apply g hc x

end Symmetries

/-! ### The Heisenberg uncertainty principle -/

section Heisenberg

/-- `(z, w) ↦ conj z * w` as a real-bilinear map. -/
def conjMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- `conjMulCLM z w` equals `conj z * w`. -/
@[simp] lemma conjMulCLM_apply (z w : ℂ) : conjMulCLM z w = conj z * w := rfl

/-- `fun x => conj (g x) * h x` is integrable. -/
lemma integrable_conj_mul (g h : 𝓢(V, ℂ)) : Integrable (fun x => conj (g x) * h x) := by
  have := (bilinLeftCLM conjMulCLM h.hasTemperateGrowth g).integrable (μ := volume)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  rw [bilinLeftCLM_apply]
  show conjMulCLM (g x) (h x) = conj (g x) * h x
  rfl

variable {d : ℕ}

/-- The multiplier `x ↦ xⱼ - aⱼ` has temperate growth. -/
lemma hasTemperateGrowth_coord_sub (j : Fin d) (a : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) => x j - a j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const (a j))

/-- Multiplication of a Schwartz function on `ℝᵈ` by the coordinate `xⱼ - aⱼ`. -/
def coordMul (j : Fin d) (a : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => x j - a j) f

/-- `coordMul j a f x` equals `((x j - a j : ℝ) : ℂ) * f x`. -/
lemma coordMul_apply (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    coordMul j a f x = ((x j - a j : ℝ) : ℂ) * f x := by
  rw [coordMul, smulLeftCLM_apply_apply (hasTemperateGrowth_coord_sub j a), Complex.real_smul]

end Heisenberg

/-! ### The Laplacian -/

section Laplacian

open scoped Laplacian

variable [CompleteSpace E]

end Laplacian

/-! ### The indicator of an interval on `ℝ` -/

section IntervalIndicator

end IntervalIndicator

end FourierSchwartz

end

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  FourierSchwartz.scaleEquiv.congr_simp
  FourierSchwartz.scaleEquiv.eq_1

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.FourierMultiplier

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
  | [], f => f
  | v :: L, f => ∂_{v} (listDeriv L f)

/-- `listDeriv ([] : List V) f` equals `f`. -/
@[simp] lemma listDeriv_nil (f : 𝓢(V, E)) : listDeriv ([] : List V) f = f := rfl

/-- `listDeriv (v :: L) f` equals `∂_{v} (listDeriv L f)`. -/
@[simp] lemma listDeriv_cons (v : V) (L : List V) (f : 𝓢(V, E)) :
    listDeriv (v :: L) f = ∂_{v} (listDeriv L f) := rfl

/-- Bridge to the elementary definition of partial derivatives: as a plain function,
`listDeriv [v₁, …, vₙ] f` is `g ↦ (x ↦ fderiv ℝ g x v)` folded over the list, i.e.
`x ↦ fderiv ℝ (fderiv ℝ (⋯) · v₂) x v₁`. -/
theorem listDeriv_coe (L : List V) (f : 𝓢(V, E)) :
    ⇑(listDeriv L f) = L.foldr (fun v (h : V → E) x ↦ fderiv ℝ h x v) ⇑f := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [listDeriv_cons, List.foldr_cons, ← ih]
    funext x
    exact lineDerivOp_apply_eq_fderiv v (listDeriv L f) x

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

/-- Multiplication by the symbols of a list of directional derivatives. -/
theorem listMul_apply (L : List V) (f : 𝓢(V, E)) (x : V) :
    listMul L f x = (L.map fun v ↦ -(2 * π * Complex.I) * (⟪x, v⟫ : ℝ)).prod • f x := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [listMul_cons, smul_apply,
      smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left v), ih, List.map_cons,
      List.prod_cons, ← Complex.coe_smul, smul_smul, smul_smul]

/-! ### Conventions -/

/-- The normalisation constant `(2π)^{-d/2}` of the unitary Fourier transform on `V`,
`d = dim V`. -/
def unitaryConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  (2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)

/-- The constant of the unitary Fourier transform is positive. -/
lemma unitaryConst_pos : 0 < unitaryConst V := by
  unfold unitaryConst; positivity

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The unnormalized Fourier transform `f̂(ξ) = ∫ e^{-i⟪x,ξ⟫} f(x) dx`. -/
def unnormalizedFT (f : V → E) (ξ : V) : E :=
  ∫ x, Complex.exp (-(⟪x, ξ⟫ : ℝ) * Complex.I) • f x

/-- The unitary Fourier transform `f̂(ξ) = (2π)^{-d/2} ∫ e^{-i⟪x,ξ⟫} f(x) dx`. -/
def unitaryFT (f : V → E) (ξ : V) : E :=
  unitaryConst V • unnormalizedFT f ξ

/-- Conversion to Mathlib's convention: `∫ e^{-i⟪x,ξ⟫} f = 𝓕 f (ξ/(2π))`. -/
theorem unnormalizedFT_eq (f : V → E) (ξ : V) :
    unnormalizedFT f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  unfold unnormalizedFT
  refine congrArg (fun g : V → E ↦ ∫ x, g x) ?_
  funext x
  congr 2
  rw [real_inner_smul_right]
  push_cast
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-- Conversion to Mathlib's convention: `(2π)^{-d/2} ∫ e^{-i⟪x,ξ⟫} f = (2π)^{-d/2} 𝓕 f (ξ/(2π))`. -/
theorem unitaryFT_eq (f : V → E) (ξ : V) :
    unitaryFT f ξ = unitaryConst V • 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [unitaryFT, unnormalizedFT_eq]

/-- The inverse unitary Fourier transform `(2π)^{-d/2} ∫ e^{i⟪ξ,x⟫} g(ξ) dξ`. -/
def unitaryFTInv (g : V → E) (x : V) : E :=
  unitaryConst V • ∫ ξ, Complex.exp ((⟪ξ, x⟫ : ℝ) * Complex.I) • g ξ

/-- Conversion to Mathlib's convention: `unitaryFTInv g x = (2π)^{-d/2} 𝓕⁻ g (x/(2π))`. -/
theorem unitaryFTInv_eq (g : V → E) (x : V) :
    unitaryFTInv g x = unitaryConst V • 𝓕⁻ g ((2 * π)⁻¹ • x) := by
  rw [Real.fourierInv_eq']
  unfold unitaryFTInv
  refine congrArg (unitaryConst V • ·) ?_
  refine congrArg (fun h : V → E ↦ ∫ ξ, h ξ) ?_
  funext ξ
  congr 2
  rw [real_inner_smul_right]
  push_cast
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-! ### Differentiation rules (Mathlib's convention) -/

/-- `𝓕(∂_m f)(ξ) = 2πi ⟪ξ, m⟫ 𝓕f(ξ)`. -/
theorem fourier_lineDerivOp_apply (f : 𝓢(V, E)) (m ξ : V) :
    𝓕 (∂_{m} f) ξ = (2 * π * Complex.I * (⟪ξ, m⟫ : ℝ)) • 𝓕 f ξ := by
  have h := congrFun (congrArg (fun g : 𝓢(V, E) ↦ (g : V → E)) (fourier_lineDerivOp_eq f m)) ξ
  simp only [smul_apply] at h
  rw [h, smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left m), ← Complex.coe_smul,
    smul_smul]

/-- `∂_m(𝓕 f)(ξ) = 𝓕(x ↦ -2πi ⟪x, m⟫ f(x))(ξ)`. -/
theorem lineDerivOp_fourier_apply (f : 𝓢(V, E)) (m ξ : V) :
    ∂_{m} (𝓕 f) ξ = 𝓕 (fun x ↦ (-(2 * π * Complex.I) * (⟪x, m⟫ : ℝ)) • f x) ξ := by
  have h := congrFun (congrArg (fun g : 𝓢(V, E) ↦ (g : V → E)) (lineDerivOp_fourier_eq f m)) ξ
  rw [h, fourier_coe]
  refine congrArg (fun g : V → E ↦ 𝓕 g ξ) ?_
  funext x
  rw [smul_apply, smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left m),
    ← Complex.coe_smul, smul_smul]

/-- `𝓕(∂_{v₁}⋯∂_{vₙ} f)(ξ) = ∏ⱼ (2πi⟪ξ, vⱼ⟫) · 𝓕f(ξ)`. -/
theorem fourier_listDeriv_apply (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    𝓕 (listDeriv L f) ξ = (L.map fun v ↦ 2 * π * Complex.I * (⟪ξ, v⟫ : ℝ)).prod • 𝓕 f ξ := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [listDeriv_cons, fourier_lineDerivOp_apply, ih, List.map_cons, List.prod_cons, smul_smul]

/-- `∂_{v₁}⋯∂_{vₙ} (𝓕 f) = 𝓕 (∏ⱼ (-2πi⟪x, vⱼ⟫) f)`, as Schwartz functions. -/
theorem listDeriv_fourier (L : List V) (f : 𝓢(V, E)) :
    listDeriv L (𝓕 f) = 𝓕 (listMul L f) := by
  induction L with
  | nil => simp
  | cons v L ih => rw [listDeriv_cons, ih, lineDerivOp_fourier_eq, listMul_cons]

/-- Pointwise form of `listDeriv_fourier`. -/
theorem listDeriv_fourier_apply (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    listDeriv L (𝓕 f) ξ =
      𝓕 (fun x ↦ (L.map fun v ↦ -(2 * π * Complex.I) * (⟪x, v⟫ : ℝ)).prod • f x) ξ := by
  rw [listDeriv_fourier, fourier_coe]
  refine congrArg (fun g : V → E ↦ 𝓕 g ξ) ?_
  funext x
  exact listMul_apply L f x

/-! ### Multi-indices on `ℝᵈ` -/

section EuclideanSpace

variable {d : ℕ}

/-- The `j`-th standard basis vector of `ℝᵈ`. -/
abbrev stdBasis (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)

/-- `⟪ξ, stdBasis j⟫` equals `ξ j`. -/
lemma inner_stdBasis (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ⟪ξ, stdBasis j⟫ = ξ j := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

/-- The list of coordinate directions encoding the multi-index `α`: `e₀` repeated `α 0` times,
then `e₁` repeated `α 1` times, and so on. -/
def multiIndexList (α : Fin d → ℕ) : List (EuclideanSpace ℝ (Fin d)) :=
  (List.ofFn fun j ↦ List.replicate (α j) (stdBasis j)).flatten

/-- The derivative `D^α f = ∂₀^{α₀} ⋯ ∂_{d-1}^{α_{d-1}} f` of a Schwartz function on `ℝᵈ`
along the multi-index `α`. -/
def monomialDeriv (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E)) :
    𝓢(EuclideanSpace ℝ (Fin d), E) :=
  listDeriv (multiIndexList α) f

/-- Bridge to the elementary definition: as a plain function, `D^α f` is the fold of the
coordinate partial derivatives `g ↦ (x ↦ fderiv ℝ g x eⱼ)` over the list
`e₀^{α₀}, …, e_{d-1}^{α_{d-1}}` of standard basis vectors (`eⱼ = EuclideanSpace.single j 1`). -/
theorem monomialDeriv_coe (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E)) :
    ⇑(monomialDeriv α f) =
      ((List.ofFn fun j ↦ List.replicate (α j) (EuclideanSpace.single j (1 : ℝ))).flatten).foldr
        (fun v (h : EuclideanSpace ℝ (Fin d) → E) x ↦ fderiv ℝ h x v) ⇑f :=
  listDeriv_coe _ f

/-- A product over the list of a multi-index is the product of the powers of its entries. -/
theorem prod_map_multiIndexList {M : Type*} [CommMonoid M] (α : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → M) :
    ((multiIndexList α).map g).prod = ∏ j, g (stdBasis j) ^ α j := by
  unfold multiIndexList
  rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  congr 1
  ext j
  simp [List.map_replicate, List.prod_replicate]

/-- `𝓕(D^α f)(ξ) = (2πi ξ)^α 𝓕f(ξ)`, where `(2πi ξ)^α = ∏ⱼ (2πi ξⱼ)^{αⱼ}`. -/
theorem fourier_monomialDeriv_apply (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (monomialDeriv α f) ξ = (∏ j, (2 * π * Complex.I * (ξ j : ℝ)) ^ α j) • 𝓕 f ξ := by
  rw [monomialDeriv, fourier_listDeriv_apply, prod_map_multiIndexList]
  simp only [inner_stdBasis]

/-- `D^α (𝓕 f)(ξ) = 𝓕((-2πi x)^α f)(ξ)`. -/
theorem monomialDeriv_fourier_apply (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    monomialDeriv α (𝓕 f) ξ =
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j, (-(2 * π * Complex.I) * (x j : ℝ)) ^ α j) • f x) ξ := by
  rw [monomialDeriv, listDeriv_fourier_apply]
  refine congrArg (fun g : EuclideanSpace ℝ (Fin d) → E ↦ 𝓕 g ξ) ?_
  funext x
  rw [prod_map_multiIndexList]
  simp only [inner_stdBasis]

end EuclideanSpace

/-! ### The unitary transform of a Schwartz function -/

section Unitary

/-- Scaling `x ↦ c • x`, `c ≠ 0`, as a continuous linear equivalence of `V`. -/
def scaleEquiv (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V c hc).toContinuousLinearEquiv

omit [MeasurableSpace V] [BorelSpace V] in
/-- If `c ≠ 0`, then `scaleEquiv c hc x` equals `c • x`. -/
@[simp] lemma scaleEquiv_apply (c : ℝ) (hc : c ≠ 0) (x : V) : scaleEquiv c hc x = c • x := by
  simp [scaleEquiv]

/-- The number `(2π)⁻¹` is nonzero. -/
lemma two_pi_inv_ne_zero : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)

/-- The unitary Fourier transform of a Schwartz function, as a Schwartz function:
`(2π)^{-d/2} • (𝓕 f) ∘ ((2π)⁻¹ • ·)`. Its values are `unitaryFT f` (`unitaryS_apply`). -/
def unitaryS (f : 𝓢(V, E)) : 𝓢(V, E) :=
  (unitaryConst V : ℂ) •
    compCLMOfContinuousLinearEquiv ℂ (scaleEquiv (2 * π)⁻¹ two_pi_inv_ne_zero) (𝓕 f)

/-- The unitary Fourier transform on Schwartz functions has the values of `unitaryFT`. -/
theorem unitaryS_apply (f : 𝓢(V, E)) (ξ : V) : unitaryS f ξ = unitaryFT f ξ := by
  rw [unitaryFT_eq, unitaryS, smul_apply, compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, scaleEquiv_apply, Complex.coe_smul, fourier_coe]

/-- Function-level form of `unitaryS_apply`: `⇑(unitaryS f) = unitaryFT ⇑f`. -/
theorem unitaryS_coe (f : 𝓢(V, E)) : ⇑(unitaryS f) = unitaryFT ⇑f :=
  funext (unitaryS_apply f)

/-- The derivatives of the unitary Fourier transform, in terms of the usual Fourier transform. -/
theorem listDeriv_unitaryS (L : List V) (f : 𝓢(V, E)) :
    listDeriv L (unitaryS f) = (unitaryConst V : ℂ) •
      compCLMOfContinuousLinearEquiv ℂ (scaleEquiv (2 * π)⁻¹ two_pi_inv_ne_zero)
        (listDeriv (L.map fun v ↦ (2 * π)⁻¹ • v) (𝓕 f)) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [listDeriv_cons, ih, LineDerivSMul.lineDerivOp_smul,
      lineDerivOp_compCLMOfContinuousLinearEquiv, List.map_cons, listDeriv_cons, scaleEquiv_apply]

/-- `∂_{v₁}⋯∂_{vₙ} f̂ = (∏ⱼ (-i⟪x, vⱼ⟫) f)^` in the unitary convention. -/
theorem listDeriv_unitaryS_apply (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    listDeriv L (unitaryS f) ξ =
      unitaryFT (fun x ↦ (L.map fun v ↦ -Complex.I * (⟪x, v⟫ : ℝ)).prod • f x) ξ := by
  rw [listDeriv_unitaryS, smul_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleEquiv_apply, listDeriv_fourier_apply, unitaryFT_eq, Complex.coe_smul]
  refine congrArg (fun g : V → E ↦ unitaryConst V • 𝓕 g ((2 * π)⁻¹ • ξ)) ?_
  funext x
  rw [List.map_map]
  refine congrArg (fun h : V → ℂ ↦ (List.map h L).prod • f x) (funext fun v ↦ ?_)
  simp only [Function.comp_apply, real_inner_smul_right]
  push_cast
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-- `(∂_{v₁}⋯∂_{vₙ} f)^(ξ) = ∏ⱼ (i⟪ξ, vⱼ⟫) f̂(ξ)` in the unitary convention. -/
theorem unitaryFT_listDeriv (L : List V) (f : 𝓢(V, E)) (ξ : V) :
    unitaryFT (listDeriv L f) ξ =
      (L.map fun v ↦ Complex.I * (⟪ξ, v⟫ : ℝ)).prod • unitaryFT f ξ := by
  rw [unitaryFT_eq, unitaryFT_eq, ← fourier_coe, fourier_listDeriv_apply, fourier_coe, smul_comm]
  refine congrArg (fun h : V → ℂ ↦ (List.map h L).prod • unitaryConst V • 𝓕 (f : V → E)
    ((2 * π)⁻¹ • ξ)) (funext fun v ↦ ?_)
  rw [real_inner_smul_left]
  push_cast
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-- The unitary Fourier transform at the origin is `(2π)^{-d/2} ∫ f`
(distributionally: `ℱ δ₀ = (2π)^{-d/2}`). -/
theorem unitaryFT_zero (f : V → E) : unitaryFT f 0 = unitaryConst V • ∫ x, f x := by
  unfold unitaryFT unnormalizedFT
  simp only [inner_zero_right, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]

variable {d : ℕ}

/-- The unitary transform on `ℝᵈ` written out with its explicit constant:
`f̂(ξ) = (2π)^{-d/2} ∫ e^{-i x·ξ} f(x) dx`. -/
theorem unitaryFT_apply_euclidean (f : EuclideanSpace ℝ (Fin d) → E)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    unitaryFT f ξ = ((2 * π) ^ (-(d : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(⟪x, ξ⟫ : ℝ) * Complex.I) • f x := by
  rw [unitaryFT, unnormalizedFT, unitaryConst, finrank_euclideanSpace_fin]

/-- Complex-valued form of `unitaryFT_apply_euclidean` (scalar action written as `*`). -/
theorem unitaryFT_apply_euclidean_complex (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    unitaryFT f ξ = (((2 * π) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x, Complex.exp (-(⟪x, ξ⟫ : ℝ) * Complex.I) * f x := by
  rw [unitaryFT_apply_euclidean, Complex.real_smul]
  simp only [smul_eq_mul]

/-- `(D^α f)^(ξ) = (iξ)^α f̂(ξ)` in the unitary convention, `(iξ)^α = ∏ⱼ (i ξⱼ)^{αⱼ}`. -/
theorem unitaryFT_monomialDeriv (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    unitaryFT (monomialDeriv α f) ξ = (∏ j, (Complex.I * (ξ j : ℝ)) ^ α j) • unitaryFT f ξ := by
  rw [unitaryFT_eq, unitaryFT_eq, ← fourier_coe, fourier_monomialDeriv_apply, smul_comm]
  congr 2
  funext j
  congr 1
  rw [PiLp.smul_apply, smul_eq_mul]
  push_cast
  have h2π : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp

/-- `D^α f̂(ξ) = ((-ix)^α f)^(ξ)` in the unitary convention, `(-ix)^α = ∏ⱼ (-i xⱼ)^{αⱼ}`. -/
theorem monomialDeriv_unitaryS_apply (α : Fin d → ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), E))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    monomialDeriv α (unitaryS f) ξ =
      unitaryFT (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j, (-Complex.I * (x j : ℝ)) ^ α j) • f x) ξ := by
  rw [monomialDeriv, listDeriv_unitaryS_apply]
  refine congrArg (fun g : EuclideanSpace ℝ (Fin d) → E ↦ unitaryFT g ξ) ?_
  funext x
  rw [prod_map_multiIndexList]
  simp only [inner_stdBasis]

end Unitary

/-! ### Gaussians -/

section Gaussian

variable {d : ℕ}

/-- The Fourier transform of the anisotropic Gaussian `exp(-Σⱼ aⱼ xⱼ²) = e^{-⟪Ax,x⟫}`,
`A = diag(a₁,…,a_d)` with all `aⱼ > 0`:
`𝓕 (e^{-⟪Ax,x⟫}) (ξ) = ∏ⱼ √(π/aⱼ) exp(-π² ξⱼ²/aⱼ)`. -/
theorem fourier_gaussian_diag {a : Fin d → ℝ} (ha : ∀ j, 0 < a j) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-∑ j, (a j : ℂ) * (x j : ℂ) ^ 2)) ξ =
      ∏ j, ((Real.sqrt (π / a j) * Real.exp (-(π ^ 2) * ξ j ^ 2 / a j) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hb : ∀ j, 0 < ((a j : ℂ)).re := fun j ↦ by simpa using ha j
  have h := GaussianFourier.integral_cexp_neg_sum_mul_add hb
    (fun j ↦ -(2 * π * Complex.I) * (ξ j : ℂ))
  have hint : ∀ v : Fin d → ℝ,
      Complex.exp (((-2 * π * ⟪(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)), ξ⟫ : ℝ) : ℂ) *
          Complex.I) •
        Complex.exp (-∑ j, (a j : ℂ) *
          (((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) j : ℝ) : ℂ) ^ 2)
      = Complex.exp (-∑ j, (a j : ℂ) * (v j : ℂ) ^ 2 +
          ∑ j, (-(2 * π * Complex.I) * (ξ j : ℂ)) * (v j : ℂ)) := by
    intro v
    rw [smul_eq_mul, ← Complex.exp_add, add_comm]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hint), h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have haj : (a j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha j).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow, Complex.ofReal_cpow
    (div_pos pi_pos (ha j)).le]
  push_cast
  congr 2
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Integrability of the anisotropic Gaussian `exp(-Σⱼ aⱼ xⱼ²)` on `ℝᵈ` for positive `aⱼ`. -/
theorem integrable_gaussian_diag {a : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-∑ j, (a j : ℂ) * (x j : ℂ) ^ 2)) := by
  have hb : ∀ j, 0 < ((a j : ℂ)).re := fun j ↦ by simpa using ha j
  have h := GaussianFourier.integrable_cexp_neg_sum_mul_add hb (fun _ ↦ (0 : ℂ))
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- The one-dimensional Gaussian Fourier integral `∫ e^{-tξ² + ixξ} dξ = √(π/t) e^{-x²/(4t)}`,
`t > 0`. -/
theorem integral_exp_neg_mul_sq_add_mul_I {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ ξ : ℝ, Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * x * ξ) =
      ((Real.sqrt (π / t) * Real.exp (-x ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) (x : ℂ)
  have hint : ∀ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2) =
      Complex.exp (-(t : ℂ) * (ξ : ℂ) ^ 2 + Complex.I * x * ξ) := by
    intro ξ
    rw [← Complex.exp_add, add_comm]
  simp_rw [hint] at h
  rw [h, Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (div_pos pi_pos ht).le]
  push_cast
  congr 2

end Gaussian

/-! ### Plancherel / Parseval -/

section Plancherel

/-- Parseval's identity for complex-valued Schwartz functions:
`∫ 𝓕f · conj(𝓕g) = ∫ f · conj g`. -/
theorem integral_fourier_mul_conj (f g : 𝓢(V, ℂ)) :
    ∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ) = ∫ x, f x * conj (g x) := by
  have h := integral_inner_fourier_fourier g f
  simpa only [RCLike.inner_apply] using h

/-- Plancherel's identity for complex-valued Schwartz functions: `∫ |𝓕f|² = ∫ |f|²`. -/
theorem integral_norm_sq_fourier' (f : 𝓢(V, ℂ)) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  integral_norm_sq_fourier f

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The normalization `c² (2π)^d = 1` of the unitary constant. -/
lemma unitaryConst_sq_mul_two_pi_pow :
    unitaryConst V ^ 2 * (2 * π) ^ Module.finrank ℝ V = 1 := by
  unfold unitaryConst
  rw [← Real.rpow_natCast (2 * π) _, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  norm_num

/-- Plancherel's identity in the unitary convention: `∫ |f̂|² = ∫ |f|²`. -/
theorem integral_norm_sq_unitaryFT {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : 𝓢(V, H)) :
    ∫ ξ, ‖unitaryFT f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  simp_rw [unitaryFT_eq, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_pos (unitaryConst_pos (V := V))]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun ξ ↦ ‖𝓕 (f : V → H) ξ‖ ^ 2) (by positivity : (0 : ℝ) ≤ 2 * π), smul_eq_mul, ← mul_assoc,
    unitaryConst_sq_mul_two_pi_pow, one_mul, ← fourier_coe, integral_norm_sq_fourier]

/-- Weighted Plancherel identity in the unitary convention:
`∫ |ξ - ξ₀|² |f̂(ξ)|² dξ = 4π² ∫ |η - ξ₀/(2π)|² |𝓕f(η)|² dη`. -/
theorem integral_norm_sub_sq_mul_norm_sq_unitaryFT {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (f : V → H) (ξ₀ : V) :
    ∫ ξ, ‖ξ - ξ₀‖ ^ 2 * ‖unitaryFT f ξ‖ ^ 2 =
      4 * π ^ 2 * ∫ η, ‖η - (2 * π)⁻¹ • ξ₀‖ ^ 2 * ‖𝓕 f η‖ ^ 2 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hpt : ∀ ξ : V, ‖ξ - ξ₀‖ ^ 2 * ‖unitaryFT f ξ‖ ^ 2 =
      unitaryConst V ^ 2 * ((fun η ↦ ‖(2 * π) • η - ξ₀‖ ^ 2 * ‖𝓕 f η‖ ^ 2) ((2 * π)⁻¹ • ξ)) := by
    intro ξ
    simp only [unitaryFT_eq, norm_smul, mul_pow, Real.norm_eq_abs,
      abs_of_pos (unitaryConst_pos (V := V)), smul_inv_smul₀ h2π.ne']
    ring
  simp_rw [hpt]
  have hcomp := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun η ↦ ‖(2 * π) • η - ξ₀‖ ^ 2 * ‖𝓕 f η‖ ^ 2) h2π.le
  rw [integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc, unitaryConst_sq_mul_two_pi_pow, one_mul,
    ← integral_const_mul]
  congr 1
  funext η
  have : (2 * π) • η - ξ₀ = (2 * π) • (η - (2 * π)⁻¹ • ξ₀) := by
    rw [smul_sub, smul_inv_smul₀ h2π.ne']
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos h2π]
  ring

end Plancherel

/-! ### Translation, modulation, scaling -/

section Symmetries

/-- Translation: `𝓕 (f(· + a)) (ξ) = e^{2πi⟪a,ξ⟫} 𝓕f(ξ)`. -/
theorem fourier_comp_add_apply (f : V → E) (a ξ : V) :
    𝓕 (fun x ↦ f (x + a)) ξ = 𝐞 ⟪a, ξ⟫ • 𝓕 f ξ :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 (volume : Measure V) (innerₗ V) f a) ξ

/-- Modulation: `𝓕 (e^{2πi⟪x,b⟫} f) (ξ) = 𝓕f(ξ - b)`. -/
theorem fourier_modulation_apply (f : V → E) (b ξ : V) :
    𝓕 (fun x ↦ 𝐞 ⟪x, b⟫ • f x) ξ = 𝓕 f (ξ - b) := by
  simp only [Real.fourier_eq]
  refine congrArg (fun g : V → E ↦ ∫ x, g x) ?_
  funext x
  rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right]
  congr 2
  ring

/-- Scaling: `𝓕 (f(c ·)) (ξ) = |c|^{-d} 𝓕f(ξ/c)` for `c ≠ 0`. -/
theorem fourier_comp_smul_apply (f : V → E) {c : ℝ} (hc : c ≠ 0) (ξ : V) :
    𝓕 (fun x ↦ f (c • x)) ξ = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕 f (c⁻¹ • ξ) := by
  simp only [Real.fourier_eq]
  rw [← Measure.integral_comp_smul volume (fun y ↦ 𝐞 (-⟪y, c⁻¹ • ξ⟫) • f y) c]
  refine congrArg (fun g : V → E ↦ ∫ x, g x) ?_
  funext x
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Linearity: `𝓕 (c • f) (ξ) = c • 𝓕 f ξ` for a complex constant `c`. -/
theorem fourier_const_smul_apply (c : ℂ) (f : V → E) (ξ : V) :
    𝓕 (fun x ↦ c • f x) ξ = c • 𝓕 f ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_smul]
  refine congrArg (fun g : V → E ↦ ∫ x, g x) ?_
  funext x
  rw [smul_comm]

/-- Scaling for the inverse transform: `𝓕⁻ (g(c ·)) (x) = |c|^{-d} 𝓕⁻ g (x/c)` for `c ≠ 0`. -/
theorem fourierInv_comp_smul_apply (g : V → E) {c : ℝ} (hc : c ≠ 0) (x : V) :
    𝓕⁻ (fun ξ ↦ g (c • ξ)) x = |(c ^ Module.finrank ℝ V)⁻¹| • 𝓕⁻ g (c⁻¹ • x) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_comp_smul_apply g hc,
    smul_neg]

/-- **Fourier inversion** in the unitary convention: `ℱ⁻¹ (ℱ f) = f` for Schwartz `f`. -/
theorem unitaryFTInv_unitaryFT (f : 𝓢(V, E)) [CompleteSpace E] (x : V) :
    unitaryFTInv (unitaryFT f) x = f x := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hfun : unitaryFT (f : V → E) = fun ξ ↦ unitaryConst V • (𝓕 (f : V → E)) ((2 * π)⁻¹ • ξ) :=
    funext (unitaryFT_eq f)
  rw [unitaryFTInv_eq, hfun]
  have hsm : (fun ξ ↦ unitaryConst V • (𝓕 (f : V → E)) ((2 * π)⁻¹ • ξ)) =
      fun ξ ↦ (unitaryConst V : ℂ) • (𝓕 (f : V → E)) ((2 * π)⁻¹ • ξ) := by
    funext ξ
    rw [Complex.coe_smul]
  rw [hsm]
  have hlin : 𝓕⁻ (fun ξ : V ↦ ((unitaryConst V : ℂ) • (𝓕 (f : V → E)) ((2 * π)⁻¹ • ξ) : E))
        ((2 * π)⁻¹ • x)
      = (unitaryConst V : ℂ) •
        𝓕⁻ (fun ξ : V ↦ ((𝓕 (f : V → E)) ((2 * π)⁻¹ • ξ) : E)) ((2 * π)⁻¹ • x) := by
    simp only [Real.fourierInv_eq]
    rw [← integral_smul]
    refine congrArg (fun g : V → E ↦ ∫ ξ, g ξ) ?_
    funext ξ
    rw [smul_comm]
  rw [hlin, fourierInv_comp_smul_apply _ (inv_ne_zero h2π.ne'), inv_inv, smul_inv_smul₀ h2π.ne',
    ← fourier_coe, ← fourierInv_coe, FourierTransform.fourierInv_fourier_eq, inv_pow, inv_inv,
    abs_of_pos (pow_pos h2π _), Complex.coe_smul, smul_smul, smul_smul, ← sq,
    unitaryConst_sq_mul_two_pi_pow, one_smul]

open scoped Convolution in
/-- **Convolution theorem** in the unitary convention:
`ℱ(f ⋆ g)(ξ) = (2π)^{d/2} ℱf(ξ) ℱg(ξ)` for integrable `f, g : V → ℂ`. -/
theorem unitaryFT_convolution {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    unitaryFT (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ =
      ((2 * π) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) * (unitaryFT f ξ * unitaryFT g ξ) := by
  simp only [unitaryFT_eq, Real.fourier_mul_convolution_eq hf hg, Complex.real_smul]
  have hc : ((2 * π) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) * unitaryConst V = 1 := by
    unfold unitaryConst
    rw [← Real.rpow_add (by positivity),
      show (Module.finrank ℝ V : ℝ) / 2 + -(Module.finrank ℝ V : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc (unitaryConst V : ℂ) * (𝓕 f ((2 * π)⁻¹ • ξ) * 𝓕 g ((2 * π)⁻¹ • ξ))
      = (((2 * π) ^ ((Module.finrank ℝ V : ℝ) / 2) * unitaryConst V : ℝ) : ℂ) *
        ((unitaryConst V : ℂ) * (𝓕 f ((2 * π)⁻¹ • ξ) * 𝓕 g ((2 * π)⁻¹ • ξ))) := by
        rw [hc]; push_cast; ring
    _ = _ := by push_cast; ring

end Symmetries

/-! ### The Heisenberg uncertainty principle -/

section Heisenberg

/-- `(z, w) ↦ conj z * w` as a real-bilinear map. -/
def conjMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- `conjMulCLM z w` equals `conj z * w`. -/
@[simp] lemma conjMulCLM_apply (z w : ℂ) : conjMulCLM z w = conj z * w := rfl

/-- `fun x ↦ conj (g x) * h x` is integrable. -/
lemma integrable_conj_mul (g h : 𝓢(V, ℂ)) : Integrable (fun x ↦ conj (g x) * h x) := by
  have := (bilinLeftCLM conjMulCLM h.hasTemperateGrowth g).integrable (μ := volume)
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [bilinLeftCLM_apply]
  change conjMulCLM (g x) (h x) = conj (g x) * h x
  rfl

/-- The square of a Schwartz function is integrable. -/
lemma integrable_norm_sq (g : 𝓢(V, ℂ)) : Integrable (fun x ↦ ‖g x‖ ^ 2) :=
  (g.memLp 2 two_ne_zero).integrable_norm_pow (p := 2) two_ne_zero

/-- The integral of `conj f * f` is the squared `L²` norm. -/
lemma integral_conj_mul_self (f : 𝓢(V, ℂ)) :
    ∫ x, conj (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  rw [Complex.conj_mul']
  push_cast
  rfl

variable {d : ℕ}

/-- The multiplier `x ↦ xⱼ - aⱼ` has temperate growth. -/
lemma hasTemperateGrowth_coord_sub (j : Fin d) (a : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ x j - a j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const (a j))

/-- Multiplication of a Schwartz function on `ℝᵈ` by the coordinate `xⱼ - aⱼ`. -/
def coordMul (j : Fin d) (a : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ x j - a j) f

/-- `coordMul j a f x` equals `((x j - a j : ℝ) : ℂ) * f x`. -/
lemma coordMul_apply (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    coordMul j a f x = ((x j - a j : ℝ) : ℂ) * f x := by
  rw [coordMul, smulLeftCLM_apply_apply (hasTemperateGrowth_coord_sub j a), Complex.real_smul]

/-- The squared modulus of `(x_j - a_j) f`. -/
lemma norm_coordMul_sq (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordMul j a f x‖ ^ 2 = (x j - a j) ^ 2 * ‖f x‖ ^ 2 := by
  rw [coordMul_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `∫ ‖x - a‖² ‖f x‖² = Σⱼ ∫ ‖(xⱼ - aⱼ) f x‖²`. -/
lemma integral_norm_sub_sq_mul_norm_sq (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, ‖x - a‖ ^ 2 * ‖f x‖ ^ 2 = ∑ j, ∫ x, ‖coordMul j a f x‖ ^ 2 := by
  rw [← integral_finsetSum _ (fun j _ ↦ integrable_norm_sq (coordMul j a f))]
  congr 1
  funext x
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_coordMul_sq, PiLp.sub_apply]

/-- Leibniz rule: `∂ⱼ ((xⱼ - aⱼ) f) = f + (xⱼ - aⱼ) ∂ⱼ f`. -/
lemma lineDerivOp_coordMul_apply (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∂_{stdBasis j} (coordMul j a f) x = f x + ((x j - a j : ℝ) : ℂ) * ∂_{stdBasis j} f x := by
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv, coordMul,
    smulLeftCLM_apply (hasTemperateGrowth_coord_sub j a)]
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x j - a j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (a j)
  have hf := f.hasFDerivAt x
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j - a j) • f x)
      ((x j - a j) • fderiv ℝ f x + (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (f x)) x :=
    hc.smul hf
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  have : EuclideanSpace.proj (𝕜 := ℝ) j (stdBasis j) = 1 := by simp [stdBasis]
  rw [this]
  push_cast
  ring

/-- Integration by parts for `(x_j - a_j) f` against `∂_j f`. -/
lemma integral_conj_coordMul_mul_lineDerivOp (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, conj (coordMul j a f x) * ∂_{stdBasis j} f x =
      -∫ x, conj (∂_{stdBasis j} (coordMul j a f) x) * f x :=
  integral_bilinear_lineDerivOp_right_eq_neg_left (coordMul j a f) f conjMulCLM (stdBasis j)

/-- The key integration-by-parts identity: `Re ∫ (xⱼ - aⱼ) conj(f) ∂ⱼf = -(1/2) ∫ |f|²`. -/
lemma re_integral_conj_coordMul_mul_lineDerivOp (j : Fin d) (a : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫ x, conj (coordMul j a f x) * ∂_{stdBasis j} f x).re = -(1 / 2) * ∫ x, ‖f x‖ ^ 2 := by
  set I := ∫ x, conj (coordMul j a f x) * ∂_{stdBasis j} f x with hI
  set R : ℝ := ∫ x, ‖f x‖ ^ 2 with hR
  have h1 : I = -∫ x, conj (∂_{stdBasis j} (coordMul j a f) x) * f x :=
    integral_conj_coordMul_mul_lineDerivOp j a f
  have h2 : ∫ x, conj (∂_{stdBasis j} (coordMul j a f) x) * f x = (R : ℂ) + conj I := by
    have hint : ∀ x, conj (∂_{stdBasis j} (coordMul j a f) x) * f x =
        conj (f x) * f x + conj (∂_{stdBasis j} f x) * coordMul j a f x := by
      intro x
      rw [lineDerivOp_coordMul_apply, coordMul_apply]
      simp only [map_add, map_mul, Complex.conj_ofReal]
      ring
    have hconj : conj I = ∫ x, conj (∂_{stdBasis j} f x) * coordMul j a f x := by
      rw [hI, ← integral_conj]
      congr 1
      funext x
      rw [map_mul, Complex.conj_conj, mul_comm]
    simp_rw [hint]
    rw [integral_add (integrable_conj_mul f f) (integrable_conj_mul _ _), integral_conj_mul_self,
      hconj]
  have h3 : I + conj I = -(R : ℂ) := by
    have : I = -((R : ℂ) + conj I) := by
      calc I = -∫ x, conj (∂_{stdBasis j} (coordMul j a f) x) * f x := h1
        _ = -((R : ℂ) + conj I) := by rw [h2]
    linear_combination this
  rw [Complex.add_conj] at h3
  have h5 : (2 * I.re : ℝ) = -R := by exact_mod_cast h3
  linarith

/-- `∂ⱼ f - 2πi bⱼ f`; its Fourier transform is `2πi (ξⱼ - bⱼ) 𝓕 f`. -/
def shiftDeriv (j : Fin d) (b : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∂_{stdBasis j} f - (2 * π * Complex.I * (b j : ℝ)) • f

/-- Formula for the shifted derivative `∂_j - 2π i b_j`. -/
lemma shiftDeriv_apply (j : Fin d) (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    shiftDeriv j b f x = ∂_{stdBasis j} f x - (2 * π * Complex.I * (b j : ℝ)) * f x := by
  rw [shiftDeriv, sub_apply, smul_apply, smul_eq_mul]

/-- On the Fourier side the shifted derivative is multiplication by `2π i (ξ_j - b_j)`. -/
lemma fourier_shiftDeriv_apply (j : Fin d) (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (shiftDeriv j b f) ξ = (2 * π * Complex.I * ((ξ j - b j : ℝ) : ℂ)) * 𝓕 f ξ := by
  have h : 𝓕 (shiftDeriv j b f) = 𝓕 (∂_{stdBasis j} f) - (2 * π * Complex.I * (b j : ℝ)) • 𝓕 f := by
    rw [shiftDeriv, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      FourierTransform.fourier_smul, ← sub_eq_add_neg]
  rw [h, sub_apply, smul_apply, fourier_lineDerivOp_apply, inner_stdBasis, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Plancherel's theorem for the shifted derivative. -/
lemma integral_norm_sq_shiftDeriv (j : Fin d) (b : EuclideanSpace ℝ (Fin d))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, ‖shiftDeriv j b f x‖ ^ 2 = 4 * π ^ 2 * ∫ ξ, ‖coordMul j b (𝓕 f) ξ‖ ^ 2 := by
  rw [← integral_norm_sq_fourier (shiftDeriv j b f), ← integral_const_mul]
  congr 1
  funext ξ
  rw [fourier_shiftDeriv_apply, norm_mul, mul_pow, norm_coordMul_sq]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos pi_pos,
    Complex.norm_ofNat]
  rw [mul_pow, sq_abs]
  ring

/-- **Heisenberg uncertainty principle** (Mathlib's convention `𝓕 f ξ = ∫ e^{-2πi⟪x,ξ⟫} f`):
for complex-valued `f ∈ 𝓢(ℝᵈ)` and any `x₀, η₀ ∈ ℝᵈ`,
`(d²/4) (∫|f|²)² ≤ (∫ |x - x₀|² |f(x)|² dx) · (4π² ∫ |ξ - η₀|² |𝓕f(ξ)|² dξ)`. -/
theorem heisenberg_uncertainty (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x₀ η₀ : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) ^ 2 / 4 * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) * (4 * π ^ 2 * ∫ ξ, ‖ξ - η₀‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set R : ℝ := ∫ x, ‖f x‖ ^ 2 with hR
  set A : ℝ := ∑ j, ∫ x, ‖coordMul j x₀ f x‖ ^ 2 with hA
  set B : ℝ := ∑ j, ∫ x, ‖shiftDeriv j η₀ f x‖ ^ 2 with hB
  have hA' : ∫ x, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2 = A := integral_norm_sub_sq_mul_norm_sq x₀ f
  have hB' : 4 * π ^ 2 * ∫ ξ, ‖ξ - η₀‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 = B := by
    rw [hB]
    simp_rw [integral_norm_sq_shiftDeriv]
    rw [← Finset.mul_sum, integral_norm_sub_sq_mul_norm_sq η₀ (𝓕 f)]
  rw [hA', hB']
  have hJ : ∀ j, (∫ x, conj (coordMul j x₀ f x) * shiftDeriv j η₀ f x).re = -(1 / 2) * R := by
    intro j
    have hsplit : ∫ x, conj (coordMul j x₀ f x) * shiftDeriv j η₀ f x =
        (∫ x, conj (coordMul j x₀ f x) * ∂_{stdBasis j} f x) -
          (2 * π * Complex.I * (η₀ j : ℝ)) * ∫ x, conj (coordMul j x₀ f x) * f x := by
      rw [← integral_const_mul, ← integral_sub (integrable_conj_mul _ _)
        ((integrable_conj_mul _ _).const_mul _)]
      congr 1
      funext x
      rw [shiftDeriv_apply]
      ring
    have hreal : ∫ x, conj (coordMul j x₀ f x) * f x =
        ((∫ x, (x j - x₀ j) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1
      funext x
      rw [coordMul_apply, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
      push_cast
      ring
    rw [hsplit, Complex.sub_re, re_integral_conj_coordMul_mul_lineDerivOp, hreal]
    have : (2 * π * Complex.I * (η₀ j : ℝ) * ((∫ x, (x j - x₀ j) * ‖f x‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [this, sub_zero]
  have hbound : ∀ l : ℝ, 0 < l → l * (d * R) ≤ l ^ 2 * A + B := by
    intro l hl
    have h1 : ∀ j, l * R ≤ l ^ 2 * (∫ x, ‖coordMul j x₀ f x‖ ^ 2) +
        ∫ x, ‖shiftDeriv j η₀ f x‖ ^ 2 := by
      intro j
      set J := ∫ x, conj (coordMul j x₀ f x) * shiftDeriv j η₀ f x with hJdef
      have hre : J.re = -(1 / 2) * R := hJ j
      have h2 : ‖J‖ ≤ ∫ x, ‖coordMul j x₀ f x‖ * ‖shiftDeriv j η₀ f x‖ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1
        funext x
        rw [norm_mul, Complex.norm_conj]
      have h3 : ∫ x, 2 * l * (‖coordMul j x₀ f x‖ * ‖shiftDeriv j η₀ f x‖) ≤
          ∫ x, l ^ 2 * ‖coordMul j x₀ f x‖ ^ 2 + ‖shiftDeriv j η₀ f x‖ ^ 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ by positivity)
          (((integrable_norm_sq _).const_mul _).add (integrable_norm_sq _))
          (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only
        nlinarith [sq_nonneg (l * ‖coordMul j x₀ f x‖ - ‖shiftDeriv j η₀ f x‖)]
      rw [integral_const_mul, integral_add ((integrable_norm_sq _).const_mul _)
        (integrable_norm_sq _), integral_const_mul] at h3
      have h4 : -J.re ≤ ‖J‖ := by
        have := Complex.abs_re_le_norm J
        rw [abs_le] at this
        linarith
      have h5 : l * R = 2 * l * (-J.re) := by rw [hre]; ring
      rw [h5]
      calc 2 * l * (-J.re) ≤ 2 * l * ‖J‖ := by gcongr
        _ ≤ 2 * l * ∫ x, ‖coordMul j x₀ f x‖ * ‖shiftDeriv j η₀ f x‖ := by gcongr
        _ ≤ _ := h3
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ h1 j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hsum
    rw [hA, hB]
    linarith [hsum]
  have hR0 : 0 ≤ R := integral_nonneg fun x ↦ by positivity
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ by positivity
  have hdisc : discrim A (-(d * R)) B ≤ 0 := by
    apply discrim_le_zero
    intro l
    rcases lt_or_ge 0 l with hl | hl
    · have := hbound l hl
      nlinarith
    · have h1 : 0 ≤ A * (l * l) := mul_nonneg hA0 (mul_self_nonneg l)
      have h2 : 0 ≤ -(d * R) * l := by
        have : 0 ≤ (d : ℝ) * R := by positivity
        nlinarith
      linarith
  rw [discrim] at hdisc
  nlinarith [hdisc]

/-- **Heisenberg uncertainty principle** in the unitary convention
`f̂(ξ) = (2π)^{-d/2} ∫ e^{-ix·ξ} f(x) dx`: for complex-valued `f ∈ 𝓢(ℝᵈ)` and `x₀, ξ₀ ∈ ℝᵈ`,
`(∫ |x - x₀|² |f(x)|² dx) (∫ |ξ - ξ₀|² |f̂(ξ)|² dξ) ≥ (d²/4) (∫ |f|²)²`. -/
theorem heisenberg_uncertainty_unitary (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) ^ 2 / 4 * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤
      (∫ x, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - ξ₀‖ ^ 2 * ‖unitaryFT f ξ‖ ^ 2) := by
  rw [integral_norm_sub_sq_mul_norm_sq_unitaryFT (f : EuclideanSpace ℝ (Fin d) → ℂ) ξ₀,
    ← fourier_coe]
  exact heisenberg_uncertainty f x₀ ((2 * π)⁻¹ • ξ₀)

end Heisenberg

/-! ### The Laplacian -/

section Laplacian

open scoped Laplacian

variable [CompleteSpace E]

/-- `𝓕(Δf)(ξ) = -4π²|ξ|² 𝓕f(ξ)` for Schwartz `f`. -/
theorem fourier_laplacian_apply (f : 𝓢(V, E)) (ξ : V) :
    𝓕 (Δ f) ξ = ((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) • 𝓕 f ξ := by
  have h : (𝓕 (Δ f) : 𝓢(V, E)) =
      (-(2 * π) ^ 2 : ℝ) • smulLeftCLM E (fun w : V ↦ (‖w‖ ^ 2 : ℝ)) (𝓕 f) := by
    rw [laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
      fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  have h1 := DFunLike.congr_fun h ξ
  rw [smul_apply, smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq _), smul_smul] at h1
  rw [h1, ← Complex.coe_smul]
  congr 1
  ring_nf

/-- `𝓕(-Δf + c f)(ξ) = (c + 4π²|ξ|²) 𝓕f(ξ)` for Schwartz `f : 𝓢(V, ℂ)` and a real constant `c`
(the Fourier symbol of the Helmholtz-type operator `-Δ + c`). -/
theorem fourier_neg_laplacian_add_const_apply (c : ℝ) (f : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (-Δ f + (c : ℂ) • f) ξ = ((c + 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [FourierTransform.fourier_add, FourierTransform.fourier_neg, FourierTransform.fourier_smul,
    add_apply, neg_apply, smul_apply, fourier_laplacian_apply]
  simp only [smul_eq_mul]
  push_cast
  ring

end Laplacian

/-! ### The indicator of an interval on `ℝ` -/

section IntervalIndicator

/-- **Fourier transform of the indicator of `[-a, a]`** (`a ≥ 0`):
`𝓕 𝟙_{[-a,a]}(ξ) = ∫_{-a}^{a} e^{-2πixξ} dx = sin(2πaξ)/(πξ)` for `ξ ≠ 0`, and `2a` at `ξ = 0`. -/
theorem fourier_indicator_Icc {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℂ)) x) ξ =
      if ξ = 0 then (2 * a : ℂ) else ((Real.sin (2 * π * a * ξ) / (π * ξ) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have h1 : (fun x : ℝ ↦ Complex.exp (((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) •
      (Set.Icc (-a) a).indicator (fun _ ↦ (1 : ℂ)) x) =
      (Set.Icc (-a) a).indicator
        (fun x : ℝ ↦ Complex.exp (((-2 * π * ξ : ℝ) : ℂ) * Complex.I * (x : ℂ))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [h1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, ite_true, sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [ite_eq_right hξ]
    have hc : (((-2 * π * ξ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have : (-2 * π * ξ : ℝ) ≠ 0 := by
        have hπ : π ≠ 0 := pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) hξ
      exact_mod_cast this
    rw [integral_exp_mul_complex hc]
    set θ : ℝ := 2 * π * a * ξ with hθ
    have e1 : ((-2 * π * ξ : ℝ) : ℂ) * Complex.I * (a : ℂ) = -(θ : ℂ) * Complex.I := by
      rw [hθ]; push_cast; ring
    have e2 : ((-2 * π * ξ : ℝ) : ℂ) * Complex.I * ((-a : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      rw [hθ]; push_cast; ring
    rw [e1, e2]
    have h2 := Complex.two_sin (θ : ℂ)
    have h3 : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
        -2 * Complex.I * Complex.sin θ := by
      linear_combination Complex.I * h2 +
        (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_sq
    rw [h3, ← Complex.ofReal_sin]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    push_cast
    field_simp

end IntervalIndicator

end FourierSchwartz

end

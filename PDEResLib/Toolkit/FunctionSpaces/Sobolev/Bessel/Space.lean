import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Basic.Distribution.Tempered
import Mathlib.Analysis.Distribution.Sobolev

/-!
# The Bessel potential spaces `H^{s,p}` as Banach spaces

Mathlib defines the Sobolev (Bessel potential) spaces of real order `s` by a predicate on tempered
distributions: `TemperedDistribution.MemSobolev s p u` says that the Bessel potential
`J^s u = 𝓕⁻ ((1 + ‖ξ‖²)^{s/2} 𝓕 u)` (`TemperedDistribution.besselPotential`) is an `Lᵖ` function.
This file bundles that predicate into a normed space, with the norm `‖u‖ = ‖J^s u‖_{Lᵖ}`. There is
no second definition of `H^{s,p}`: the bundled space consists of exactly the tempered distributions
satisfying Mathlib's `MemSobolev`.

Throughout, `E` is a finite-dimensional real inner-product space with Lebesgue measure `volume`,
`F` a complex Banach space, `s : ℝ` and `1 ≤ p ≤ ∞`.

## Main definitions

* `PDEResLib.memSobolevSubmodule E F s p`: the subspace `{u | MemSobolev s p u}` of `𝓢'(E, F)`.
* `PDEResLib.BesselPotentialSpace E F s p`: a type synonym (a one-field structure, as `WithLp`) for
  that subspace, carrying the norm `‖u‖ = ‖J^s u‖_{Lᵖ}`. Elements are built with
  `toBesselPotentialSpace` (or `ofMemSobolev`) and unpacked with `ofBesselPotentialSpace` (or
  `toDistribution`).
* `BesselPotentialSpace.besselLp u`: the `Lᵖ` function `J^s u`.
* `BesselPotentialSpace.besselLpₗᵢ`: `u ↦ J^s u` as a linear isometric equivalence
  `H^{s,p}(E; F) ≃ₗᵢ[ℂ] Lᵖ(E; F)`, with inverse `g ↦ J^{-s} g` (`BesselPotentialSpace.ofLp`).
* `BesselPotentialSpace.ofSchwartz`: Schwartz functions as elements of every `H^{s,p}`.

## Main results

* `BesselPotentialSpace.instCompleteSpace`: `H^{s,p}(E; F)` is a Banach space.
* `BesselPotentialSpace.instInnerProductSpace`: for a complex Hilbert space `F`,
  `H^s = H^{s,2}(E; F)` is a Hilbert space with `⟪u, v⟫ = ⟪J^s u, J^s v⟫_{L²}`.
* `BesselPotentialSpace.besselPotential_toDistribution`: `J^s u = besselLp u` as distributions.
* `BesselPotentialSpace.toDistribution_eq_besselLp_of_zero`, `toDistribution_ofLp_zero`:
  `H^{0,p} = Lᵖ`; `BesselPotentialSpace.continuous_toDistribution`: `H^{s,p} → 𝓢'` is continuous.

General facts on functions as tempered distributions (uniqueness of function and Fourier
representatives, `Lᵖ` functions and multipliers as tempered distributions) are in
`Sobolev/Basic/Distribution/Tempered.lean`; new files should use them (and the `hsMeasure` and
Fourier-representative API in `Sobolev/Bessel/Fourier.lean`) rather than reprove them
locally. This file adds `PDEResLib.rpow_mul_sq_interpolate`: interpolation of weighted squares.
(Squared `L²` norms as lower integrals, `PDEResLib.eLpNorm_two_sq`, are in `Sobolev/Basic/Lp.lean`.)

The Fourier description of `H^s` (`‖u‖² = ∫ (1 + ‖ξ‖²)^s ‖𝓕u(ξ)‖² dξ`) is proved in
`Sobolev/Bessel/Fourier.lean`.

## Implementation notes

* Mathlib's Bessel potential has the symbol `(1 + ‖ξ‖²)^{s/2}` for its Fourier transform
  `𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, i.e. `J^s = (1 - (2π)^{-2} Δ)^{s/2}`. The resulting spaces are
  the usual `H^{s,p}`; only the norm is normalized by this convention.
* The norm is induced by the injective linear map `besselLpₗ` (`NormedAddCommGroup.induced`).
  Injectivity uses `J^{-s} J^s = id` and the injectivity of `Lᵖ → 𝓢'`; surjectivity onto `Lᵖ`
  uses `J^s J^{-s} = id`. Completeness and the Hilbert structure are then those of `Lᵖ`.
* The type synonym is needed because `𝓢'(E, F)` carries its own (weak) topology, which the
  subspace would otherwise inherit.
-/

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap

noncomputable section

namespace PDEResLib

/-! ### Multiplication on Schwartz functions -/

/-- On Schwartz functions, multiplication by a function of temperate growth (for instance the
weight `⟨v⟩^ℓ`) is the Schwartz-space multiplication. -/
theorem smulLeftCLM_coe_schwartz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : g.HasTemperateGrowth) (f : 𝓢(E, F)) :
    smulLeftCLM F g (f : 𝓢'(E, F)) = ((SchwartzMap.smulLeftCLM F g f : 𝓢(E, F)) : 𝓢'(E, F)) := by
  ext u
  rw [smulLeftCLM_apply_apply, SchwartzMap.coe_apply, SchwartzMap.coe_apply]
  congr 1 with x
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hg, smul_smul,
    smul_eq_mul, mul_comm]

/-! ### Comparison and interpolation of squares -/

/-- `x ≤ K^{1/2} y` from `x² ≤ K y²` in `ℝ≥0∞`. -/
theorem le_rpow_inv_two_mul_of_sq_le {x y K : ℝ≥0∞} (h : x ^ 2 ≤ K * y ^ 2) :
    x ≤ K ^ (2⁻¹ : ℝ) * y := by
  have e : ∀ t : ℝ≥0∞, (t ^ 2) ^ (2⁻¹ : ℝ) = t := fun t ↦ by
    simpa using ENNReal.pow_rpow_inv_natCast (n := 2) two_ne_zero t
  calc x = (x ^ 2) ^ (2⁻¹ : ℝ) := (e x).symm
    _ ≤ (K * y ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = K ^ (2⁻¹ : ℝ) * y := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e]

/-- Interpolation of weighted squares: `b^{θa + (1-θ)c} N² = (b^a N²)^θ (b^c N²)^{1-θ}` for
`0 < b < ∞` and `0 ≤ θ ≤ 1` (the pointwise step of interpolating weighted `L²` norms). -/
theorem rpow_mul_sq_interpolate {b : ℝ≥0∞} (hb0 : b ≠ 0) (hbT : b ≠ ⊤) (a c : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (N : ℝ≥0∞) :
    b ^ (θ * a + (1 - θ) * c) * N ^ 2 = (b ^ a * N ^ 2) ^ θ * (b ^ c * N ^ 2) ^ (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ h1θ, mul_mul_mul_comm,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hb0 hbT,
    ← ENNReal.rpow_add_of_nonneg _ _ hθ0 h1θ, add_sub_cancel, ENNReal.rpow_one, mul_comm a,
    mul_comm c]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (E F) in
/-- The **Bessel potential space** `H^{s,p}(E; F)` as a subspace of the tempered distributions:
Mathlib's predicate `MemSobolev s p`. -/
def memSobolevSubmodule (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℂ 𝓢'(E, F) where
  carrier := {u | MemSobolev s p u}
  add_mem' := MemSobolev.add
  zero_mem' := memSobolev_fun_zero E F s p
  smul_mem' c _ h := h.smul c

/-- A tempered distribution lies in `memSobolevSubmodule` exactly when it satisfies `MemSobolev`. -/
theorem mem_memSobolevSubmodule_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)} :
    u ∈ memSobolevSubmodule E F s p ↔ MemSobolev s p u :=
  Iff.rfl

/-- The **Bessel potential space** `H^{s,p}(E; F)` (Sobolev space of real order `s`), with the
norm `‖u‖ = ‖J^s u‖_{Lᵖ}`: a type synonym (a one-field structure, as `WithLp`) for
`memSobolevSubmodule E F s p`. It is a Banach space, and a Hilbert space for `p = 2` and a complex
Hilbert space `F`. -/
structure BesselPotentialSpace (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- View an element of `memSobolevSubmodule E F s p` as an element of `H^{s,p}`. -/
  toBesselPotentialSpace ::
  /-- The element of `memSobolevSubmodule E F s p` underlying an element of `H^{s,p}`. -/
  ofBesselPotentialSpace : memSobolevSubmodule E F s p

namespace BesselPotentialSpace

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Algebraic

variable (E F s p) in
/-- `ofBesselPotentialSpace` and `toBesselPotentialSpace` as an equivalence. -/
@[simps]
protected def equiv : BesselPotentialSpace E F s p ≃ memSobolevSubmodule E F s p where
  toFun := ofBesselPotentialSpace
  invFun := toBesselPotentialSpace
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive commutative group structure on `BesselPotentialSpace E F s p`. -/
instance instAddCommGroup : AddCommGroup (BesselPotentialSpace E F s p) :=
  (BesselPotentialSpace.equiv E F s p).addCommGroup

/-- The module structure over `ℂ` on `BesselPotentialSpace E F s p`. -/
instance instModule : Module ℂ (BesselPotentialSpace E F s p) :=
  fast_instance%
    ({ BesselPotentialSpace.equiv E F s p with map_add' := fun _ _ ↦ rfl } : _ ≃+ _).module ℂ

/-- The tempered distribution underlying an element of `H^{s,p}`. -/
def toDistribution (u : BesselPotentialSpace E F s p) : 𝓢'(E, F) :=
  u.ofBesselPotentialSpace

/-- `(toDistribution : BesselPotentialSpace E F s p → 𝓢'(E, F))` is injective. -/
theorem toDistribution_injective :
    Function.Injective (toDistribution : BesselPotentialSpace E F s p → 𝓢'(E, F)) :=
  fun u v h ↦ by
    exact congrArg toBesselPotentialSpace (Subtype.ext h)

/-- If `u.toDistribution = v.toDistribution`, then `u` equals `v`. -/
@[ext]
theorem ext {u v : BesselPotentialSpace E F s p} (h : u.toDistribution = v.toDistribution) :
    u = v :=
  toDistribution_injective h

/-- An element of `H^{s,p}` satisfies Mathlib's `MemSobolev s p`. -/
theorem memSobolev (u : BesselPotentialSpace E F s p) : MemSobolev s p u.toDistribution :=
  u.ofBesselPotentialSpace.property

/-- The element of `H^{s,p}` defined by a tempered distribution in `H^{s,p}`. -/
def ofMemSobolev {u : 𝓢'(E, F)} (h : MemSobolev s p u) : BesselPotentialSpace E F s p :=
  toBesselPotentialSpace ⟨u, h⟩

/-- If `MemSobolev s p u`, then `(ofMemSobolev h).toDistribution` equals `u`. -/
@[simp]
theorem toDistribution_ofMemSobolev {u : 𝓢'(E, F)} (h : MemSobolev s p u) :
    (ofMemSobolev h).toDistribution = u :=
  rfl

/-- `(0 : BesselPotentialSpace E F s p).toDistribution` vanishes. -/
@[simp] theorem toDistribution_zero : (0 : BesselPotentialSpace E F s p).toDistribution = 0 := rfl

/-- `(u + v).toDistribution` equals `u.toDistribution + v.toDistribution`. -/
@[simp]
theorem toDistribution_add (u v : BesselPotentialSpace E F s p) :
    (u + v).toDistribution = u.toDistribution + v.toDistribution := rfl

/-- `(c • u).toDistribution` equals `c • u.toDistribution`. -/
@[simp]
theorem toDistribution_smul (c : ℂ) (u : BesselPotentialSpace E F s p) :
    (c • u).toDistribution = c • u.toDistribution := rfl

variable (E F s p) in
/-- `toDistribution` as a linear map. -/
@[simps]
def toDistributionₗ : BesselPotentialSpace E F s p →ₗ[ℂ] 𝓢'(E, F) where
  toFun := toDistribution
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Schwartz functions as elements of `H^{s,p}` (they lie in every `H^{s,p}`). -/
def ofSchwartz (f : 𝓢(E, F)) : BesselPotentialSpace E F s p :=
  ofMemSobolev (f.memSobolev (s := s) (p := p))

/-- `(ofSchwartz f : BesselPotentialSpace E F s p).toDistribution` equals `(f : 𝓢'(E, F))`. -/
@[simp]
theorem toDistribution_ofSchwartz (f : 𝓢(E, F)) :
    (ofSchwartz f : BesselPotentialSpace E F s p).toDistribution = (f : 𝓢'(E, F)) :=
  rfl

end Algebraic

/-! ### The Bessel potential `J^s u ∈ Lᵖ` -/

section BesselLp

/-- The **Bessel potential** `J^s u` of `u ∈ H^{s,p}`, as an element of `Lᵖ(E; F)`. -/
def besselLp (u : BesselPotentialSpace E F s p) : Lp F p (volume : Measure E) :=
  Classical.choose u.memSobolev

/-- `J^s u = besselLp u` as tempered distributions. -/
theorem besselPotential_toDistribution (u : BesselPotentialSpace E F s p) :
    besselPotential E F s u.toDistribution = (besselLp u : 𝓢'(E, F)) :=
  Classical.choose_spec u.memSobolev

/-- `besselLp u` is the unique `Lᵖ` function representing `J^s u`. -/
theorem besselLp_eq_iff {u : BesselPotentialSpace E F s p} {g : Lp F p (volume : Measure E)} :
    besselLp u = g ↔ besselPotential E F s u.toDistribution = (g : 𝓢'(E, F)) := by
  refine ⟨fun h ↦ h ▸ besselPotential_toDistribution u, fun h ↦ ?_⟩
  exact injective_lp_toTemperedDistribution ((besselPotential_toDistribution u).symm.trans h)

/-- `besselLp` preserves addition. -/
theorem besselLp_add (u v : BesselPotentialSpace E F s p) :
    besselLp (u + v) = besselLp u + besselLp v := by
  rw [besselLp_eq_iff, coe_lp_add, toDistribution_add, map_add, besselPotential_toDistribution,
    besselPotential_toDistribution]

/-- `besselLp` preserves scalar multiplication. -/
theorem besselLp_smul (c : ℂ) (u : BesselPotentialSpace E F s p) :
    besselLp (c • u) = c • besselLp u := by
  rw [besselLp_eq_iff, coe_lp_smul, toDistribution_smul, map_smul, besselPotential_toDistribution]

/-- `besselLp (0 : BesselPotentialSpace E F s p)` vanishes. -/
@[simp]
theorem besselLp_zero : besselLp (0 : BesselPotentialSpace E F s p) = 0 := by
  simpa using besselLp_smul (0 : ℂ) (0 : BesselPotentialSpace E F s p)

variable (E F s p) in
/-- `besselLp` as a linear map. -/
@[simps]
def besselLpₗ : BesselPotentialSpace E F s p →ₗ[ℂ] Lp F p (volume : Measure E) where
  toFun := besselLp
  map_add' := besselLp_add
  map_smul' := besselLp_smul

/-- `J^{-s} J^s u = u`. -/
theorem besselPotential_neg_besselLp (u : BesselPotentialSpace E F s p) :
    besselPotential E F (-s) (besselLp u : 𝓢'(E, F)) = u.toDistribution := by
  rw [← besselPotential_toDistribution, besselPotential_besselPotential_apply, add_neg_cancel,
    besselPotential_zero, ContinuousLinearMap.id_apply]

/-- `u ↦ J^s u` is injective on `H^{s,p}`. -/
theorem besselLp_injective : Function.Injective (besselLp : BesselPotentialSpace E F s p → _) :=
  fun u v h ↦ ext <| by rw [← besselPotential_neg_besselLp u, h, besselPotential_neg_besselLp]

/-- The element `J^{-s} g` of `H^{s,p}` defined by `g ∈ Lᵖ`: the inverse of `besselLp`. -/
def ofLp (g : Lp F p (volume : Measure E)) : BesselPotentialSpace E F s p :=
  ofMemSobolev (u := besselPotential E F (-s) (g : 𝓢'(E, F))) <|
    memSobolev_besselPotential_iff.2 <| by simpa using memSobolev_zero_iff.2 ⟨g, rfl⟩

/-- `(ofLp g : BesselPotentialSpace E F s p).toDistribution` equals `besselPotential E F (-s) (g :
𝓢'(E, F))`. -/
@[simp]
theorem toDistribution_ofLp (g : Lp F p (volume : Measure E)) :
    (ofLp g : BesselPotentialSpace E F s p).toDistribution =
      besselPotential E F (-s) (g : 𝓢'(E, F)) :=
  rfl

/-- `besselLp (ofLp g : BesselPotentialSpace E F s p)` equals `g`. -/
@[simp]
theorem besselLp_ofLp (g : Lp F p (volume : Measure E)) :
    besselLp (ofLp g : BesselPotentialSpace E F s p) = g := by
  rw [besselLp_eq_iff, toDistribution_ofLp, besselPotential_besselPotential_apply,
    neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- `ofLp (besselLp u)` equals `u`. -/
@[simp]
theorem ofLp_besselLp (u : BesselPotentialSpace E F s p) : ofLp (besselLp u) = u :=
  besselLp_injective (besselLp_ofLp _)

/-- **`H^{0,p} = Lᵖ`**: an element `u` of `H^{0,p}` is the `Lᵖ` function `besselLp u`. -/
theorem toDistribution_eq_besselLp_of_zero (u : BesselPotentialSpace E F 0 p) :
    u.toDistribution = (besselLp u : 𝓢'(E, F)) := by
  rw [← besselPotential_toDistribution, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- **`H^{0,p} = Lᵖ`**: the element `ofLp g` of `H^{0,p}` is the `Lᵖ` function `g`. -/
theorem toDistribution_ofLp_zero (g : Lp F p (volume : Measure E)) :
    (ofLp g : BesselPotentialSpace E F 0 p).toDistribution = (g : 𝓢'(E, F)) := by
  rw [toDistribution_ofLp, neg_zero, besselPotential_zero, ContinuousLinearMap.id_apply]

end BesselLp

/-! ### The norm -/

section Normed

/-- The **norm** of `H^{s,p}`: `‖u‖ = ‖J^s u‖_{Lᵖ}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BesselPotentialSpace E F s p) :=
  NormedAddCommGroup.induced _ _ (besselLpₗ E F s p) besselLp_injective

/-- The normed vector space structure over `ℂ` on `BesselPotentialSpace E F s p`. -/
instance instNormedSpace : NormedSpace ℂ (BesselPotentialSpace E F s p) :=
  NormedSpace.induced ℂ _ _ (besselLpₗ E F s p)

/-- The norm of `H^{s,p}` is the `Lᵖ` norm of the Bessel potential `J^s u`. -/
theorem norm_def (u : BesselPotentialSpace E F s p) : ‖u‖ = ‖besselLp u‖ := rfl

/-- The extended norm of `u` equals the extended norm of `besselLp u`. -/
theorem enorm_def (u : BesselPotentialSpace E F s p) : ‖u‖ₑ = ‖besselLp u‖ₑ := rfl

variable (E F s p) in
/-- **`H^{s,p}(E; F) ≃ Lᵖ(E; F)`**: the Bessel potential `u ↦ J^s u` is a linear isometric
equivalence, with inverse `g ↦ J^{-s} g`. -/
def besselLpₗᵢ : BesselPotentialSpace E F s p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) where
  toLinearEquiv :=
    { besselLpₗ E F s p with
      invFun := ofLp
      left_inv := ofLp_besselLp
      right_inv := besselLp_ofLp }
  norm_map' _ := rfl

/-- `besselLpₗᵢ E F s p u` equals `besselLp u`. -/
@[simp]
theorem besselLpₗᵢ_apply (u : BesselPotentialSpace E F s p) : besselLpₗᵢ E F s p u = besselLp u :=
  rfl

/-- `(besselLpₗᵢ E F s p).symm g` equals `ofLp g`. -/
@[simp]
theorem besselLpₗᵢ_symm_apply (g : Lp F p (volume : Measure E)) :
    (besselLpₗᵢ E F s p).symm g = ofLp g :=
  rfl

/-- The underlying tempered distribution depends continuously on `u ∈ H^{s,p}`:
`u = J^{-s} (J^s u)`. -/
theorem continuous_toDistribution :
    Continuous (toDistribution : BesselPotentialSpace E F s p → 𝓢'(E, F)) := by
  have h : (toDistribution : BesselPotentialSpace E F s p → 𝓢'(E, F)) =
      besselPotential E F (-s) ∘ Lp.toTemperedDistributionCLM F volume p ∘ besselLpₗᵢ E F s p :=
    funext fun u ↦ (besselPotential_neg_besselLp u).symm
  rw [h]
  fun_prop

/-- **Completeness**: `H^{s,p}(E; F)` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (BesselPotentialSpace E F s p) :=
  (completeSpace_congr (e := (besselLpₗᵢ E F s p).toLinearEquiv.toEquiv)
    (besselLpₗᵢ E F s p).isometry.isUniformEmbedding).2 inferInstance

end Normed

/-! ### `H^s = H^{s,2}` is a Hilbert space -/

section InnerProduct

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- For a complex Hilbert space `F'`, `H^s(E; F') = H^{s,2}(E; F')` is a Hilbert space with
`⟪u, v⟫ = ⟪J^s u, J^s v⟫_{L²}`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (BesselPotentialSpace E F' s 2) where
  inner u v := inner ℂ (besselLp u) (besselLp v)
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℂ) (besselLp u)
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℂ) (besselLp u) (besselLp v)
  add_left u v w := by simp only [besselLp_add, inner_add_left]
  smul_left u v c := by simp only [besselLp_smul, inner_smul_left]

/-- `inner ℂ u v` equals `inner ℂ (besselLp u) (besselLp v)`. -/
theorem inner_def (u v : BesselPotentialSpace E F' s 2) :
    inner ℂ u v = inner ℂ (besselLp u) (besselLp v) :=
  rfl

end InnerProduct

end BesselPotentialSpace

end PDEResLib

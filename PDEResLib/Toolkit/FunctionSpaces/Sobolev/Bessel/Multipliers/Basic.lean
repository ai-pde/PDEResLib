import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Inclusion

/-!
# Fourier multipliers on the Bessel potential spaces `H^s`

Let `F` be a complex Hilbert space and `H^s = H^{s,2}(E; F)` (`PDEResLib.BesselPotentialSpace`,
built on Mathlib's `MemSobolev`), described on the Fourier side by the linear isometric equivalence
`BesselPotentialSpace.fourierRepₗᵢ : H^s ≃ₗᵢ L²((1 + ‖ξ‖²)^s dξ; F)` (Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`). A symbol `m : E → ℂ` with `‖m(ξ)‖ ⟨ξ⟩ᵗ ≤ C ⟨ξ⟩ˢ`
(`BesselPotentialSpace.IsMultiplier m s t C`, `⟨ξ⟩ = PDEResLib.bracket ξ`) defines a bounded
operator `H^s → H^t`, `𝓕(mult m u) = m 𝓕u`, of norm `≤ C`. No smoothness of `m` is needed; when `m`
has temperate growth, the operator is Mathlib's `TemperedDistribution.fourierMultiplierCLM`.

## Main definitions

* `BesselPotentialSpace.IsMultiplier m s t C`: the symbol bound.
* `BesselPotentialSpace.multLp F m hm : L²((1 + ‖ξ‖²)^s dξ; F) →L[ℂ] L²((1 + ‖ξ‖²)^t dξ; F)`:
  `G ↦ m G` on the Fourier side, and `BesselPotentialSpace.mult F m hm : H^s →L[ℂ] H^t`.
* `BesselPotentialSpace.bessel F r : H^s →L[ℂ] H^{s−r}`: the Bessel potential `J^r`
  (symbol `⟨ξ⟩ʳ`, Mathlib's `TemperedDistribution.besselPotential`), and
  `BesselPotentialSpace.besselₗᵢ F r : H^s ≃ₗᵢ[ℂ] H^{s−r}`.
* `BesselPotentialSpace.lineDerivCLM F v : H^s →L[ℂ] H^{s−1}`: the derivative `∂_v` (symbol
  `2πi⟪ξ, v⟫`).
* `BesselPotentialSpace.proj F R : H^s →L[ℂ] H^s`: the Fourier truncation `P_R` to `‖ξ‖ ≤ R`
  (symbol `projSymbol R`), and `BesselPotentialSpace.projSmooth F R h : H^s →L[ℂ] H^t`, `s ≤ t`.

## Main results

* `fourierRep_mult` (`𝓕(mult m u) = m 𝓕u` a.e.), `norm_mult_le` (`‖mult m u‖_{H^t} ≤ C ‖u‖_{H^s}`),
  `mult_mult` (composition), `inner_mult_left` (adjoint), `toDistribution_mult` (Mathlib's
  `fourierMultiplierCLM` for symbols of temperate growth) and its corollary
  `TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_isMultiplier`.
* `mult_one`: the symbol `1` is the inclusion `BesselPotentialSpace.inclusion`.
* `toDistribution_bessel`, `norm_bessel`; `toDistribution_lineDerivCLM` (`∂_v` of distributions),
  `norm_lineDerivCLM_le` (`‖∂_v u‖_{H^{s−1}} ≤ 2π‖v‖ ‖u‖_{H^s}`).
* `proj_proj`, `inner_proj_left` (self-adjoint), `norm_proj_le`, `tendsto_proj` (`P_R u → u` as
  `R → ∞`), `proj_mult_comm`, `norm_projSmooth_le` (`‖P_R u‖_{H^t} ≤ (1 + R²)^{(t−s)/2} ‖u‖_{H^s}`).
* Fourier-side calculus of `fourierRep`: `eq_of_fourierRep_ae_eq`, `fourierRep_add`,
  `fourierRep_smul`, `fourierRep_sub`, `fourierRep_fourierRepₗᵢ_symm`.

## Implementation notes

`multLp` is defined on `Lp F 2 (hsMeasure E s)` (the measure `(1 + ‖ξ‖²)^s dξ`) and transported by
`fourierRepₗᵢ`; the symbol bound is the pointwise inequality
`(1 + ‖ξ‖²)^t ‖m(ξ)‖² ≤ C² (1 + ‖ξ‖²)^s` (`IsMultiplier.one_add_norm_sq_rpow_mul_norm_sq_le`).
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap ComplexConjugate InnerProductSpace RealInnerProductSpace

noncomputable section

namespace PDEResLib

namespace BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {s t r C : ℝ}

/-! ### The Fourier representative -/

section FourierRep

/-- Two elements of `H^s` with the same Fourier transform are equal. -/
theorem eq_of_fourierRep_ae_eq {u v : BesselPotentialSpace E F s 2}
    (h : (fourierRep u : E → F) =ᵐ[volume] fourierRep v) : u = v :=
  (fourierRepₗᵢ E F s).injective (Lp.ext ((hsMeasure_absolutelyContinuous s).ae_le h))

/-- `fourierRep ((fourierRepₗᵢ E F s).symm G)` equals `G`. -/
@[simp]
theorem fourierRep_fourierRepₗᵢ_symm (G : Lp F 2 (hsMeasure E s)) :
    fourierRep ((fourierRepₗᵢ E F s).symm G) = G := by
  rw [← fourierRepₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

/-- `𝓕((fourierRepₗᵢ E F s).symm G) = G` almost everywhere, for an `L²((1 + ‖ξ‖²)^s dξ)` function
written as `toLp` of a function `G`. -/
theorem coeFn_fourierRep_fourierRepₗᵢ_symm_toLp {G : E → F} (hG : MemLp G 2 (hsMeasure E s)) :
    (fourierRep ((fourierRepₗᵢ E F s).symm (hG.toLp G)) : E → F) =ᵐ[volume] G := by
  rw [fourierRep_fourierRepₗᵢ_symm]
  exact (absolutelyContinuous_hsMeasure s).ae_le hG.coeFn_toLp

/-- `(fourierRep (u + v) : E → F)` agrees with the map `fun ξ ↦ fourierRep u ξ + fourierRep v ξ`
almost everywhere with respect to `volume`. -/
theorem fourierRep_add (u v : BesselPotentialSpace E F s 2) :
    (fourierRep (u + v) : E → F) =ᵐ[volume] fun ξ ↦ fourierRep u ξ + fourierRep v ξ := by
  rw [← fourierRepₗᵢ_apply, map_add]
  exact (absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_add _ _)

/-- `(fourierRep (c • u) : E → F)` agrees with the map `fun ξ ↦ c • fourierRep u ξ` almost
everywhere with respect to `volume`. -/
theorem fourierRep_smul (c : ℂ) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (c • u) : E → F) =ᵐ[volume] fun ξ ↦ c • fourierRep u ξ := by
  rw [← fourierRepₗᵢ_apply, map_smul]
  exact (absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_smul _ _)

/-- `(fourierRep (u - v) : E → F)` agrees with the map `fun ξ ↦ fourierRep u ξ - fourierRep v ξ`
almost everywhere with respect to `volume`. -/
theorem fourierRep_sub (u v : BesselPotentialSpace E F s 2) :
    (fourierRep (u - v) : E → F) =ᵐ[volume] fun ξ ↦ fourierRep u ξ - fourierRep v ξ := by
  rw [← fourierRepₗᵢ_apply, map_sub]
  exact (absolutelyContinuous_hsMeasure s).ae_le (Lp.coeFn_sub _ _)

end FourierRep

/-! ### Symbols -/

/-- `m` is a **Fourier multiplier** `H^s → H^t` with bound `C`: `m` is a.e. strongly measurable,
`0 ≤ C` and `‖m(ξ)‖ ⟨ξ⟩ᵗ ≤ C ⟨ξ⟩ˢ` for all `ξ`. -/
structure IsMultiplier (m : E → ℂ) (s t C : ℝ) : Prop where
  /-- The multiplier is a.e. strongly measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable m volume
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ C
  /-- The multiplier satisfies `‖m(ξ)‖ ⟨ξ⟩ᵗ ≤ C ⟨ξ⟩ˢ`. -/
  bound : ∀ ξ, ‖m ξ‖ * bracket ξ ^ t ≤ C * bracket ξ ^ s

namespace IsMultiplier

variable {m m₁ m₂ : E → ℂ}

/-- A multiplier bound can be weakened to a larger constant. -/
theorem mono_const (h : IsMultiplier m s t C) {C' : ℝ} (hC : C ≤ C') : IsMultiplier m s t C' :=
  ⟨h.aestronglyMeasurable, h.nonneg.trans hC, fun ξ ↦
    (h.bound ξ).trans (mul_le_mul_of_nonneg_right hC (bracket_rpow_nonneg ξ s))⟩

/-- Composition: symbols `H^t → H^r` and `H^s → H^t` multiply to a symbol `H^s → H^r`. -/
theorem mul {C₁ C₂ : ℝ} (h₁ : IsMultiplier m₁ t r C₁) (h₂ : IsMultiplier m₂ s t C₂) :
    IsMultiplier (fun ξ ↦ m₁ ξ * m₂ ξ) s r (C₁ * C₂) := by
  refine ⟨h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable, mul_nonneg h₁.nonneg h₂.nonneg,
    fun ξ ↦ ?_⟩
  calc ‖m₁ ξ * m₂ ξ‖ * bracket ξ ^ r = ‖m₂ ξ‖ * (‖m₁ ξ‖ * bracket ξ ^ r) := by
        rw [norm_mul]; ring
    _ ≤ ‖m₂ ξ‖ * (C₁ * bracket ξ ^ t) := mul_le_mul_of_nonneg_left (h₁.bound ξ) (norm_nonneg _)
    _ = C₁ * (‖m₂ ξ‖ * bracket ξ ^ t) := by ring
    _ ≤ C₁ * (C₂ * bracket ξ ^ s) := mul_le_mul_of_nonneg_left (h₂.bound ξ) h₁.nonneg
    _ = C₁ * C₂ * bracket ξ ^ s := by ring

/-- The conjugate symbol (the adjoint, for `s = t`). -/
theorem star (h : IsMultiplier m s t C) : IsMultiplier (fun ξ ↦ conj (m ξ)) s t C :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable, h.nonneg,
    fun ξ ↦ by simpa only [RCLike.norm_conj] using h.bound ξ⟩

/-- A bounded symbol is a multiplier `H^s → H^s`. -/
theorem of_bounded (hm : AEStronglyMeasurable m volume) (hC : 0 ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C)
    (s : ℝ) : IsMultiplier m s s C :=
  ⟨hm, hC, fun ξ ↦ mul_le_mul_of_nonneg_right (hb ξ) (bracket_rpow_nonneg ξ s)⟩

/-- The symbol bound, squared: `(1 + ‖ξ‖²)^t ‖m(ξ)‖² ≤ C² (1 + ‖ξ‖²)^s`. -/
theorem one_add_norm_sq_rpow_mul_norm_sq_le (h : IsMultiplier m s t C) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ t * ‖m ξ‖ ^ 2 ≤ C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s := by
  have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (bracket_rpow_nonneg ξ t)) (h.bound ξ) 2
  have e : ∀ a : ℝ, (bracket ξ ^ a) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ a := fun a ↦ by
    rw [← Real.rpow_mul_natCast (bracket_pos ξ).le, ← rpow_bracket_two_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, e, e] at hb
  linarith

/-- The symbol bound in `ℝ≥0∞`, for the weights of `hsMeasure`. -/
theorem ofReal_mul_enorm_sq_le (h : IsMultiplier m s t C) (ξ : E) (a : ℝ≥0∞) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * (‖m ξ‖ₑ * a) ^ 2 ≤
      ENNReal.ofReal C ^ 2 * (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * a ^ 2) := by
  have h1 : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖m ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal C ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow h.nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.one_add_norm_sq_rpow_mul_norm_sq_le ξ)
  calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * (‖m ξ‖ₑ * a) ^ 2
      = (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖m ξ‖ₑ ^ 2) * a ^ 2 := by ring
    _ ≤ (ENNReal.ofReal C ^ 2 * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s)) * a ^ 2 := by gcongr
    _ = _ := by ring

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- **The multiplier estimate on the Fourier side**: `‖m G‖_{L²((1 + ‖ξ‖²)^t)} ≤
C ‖G‖_{L²((1 + ‖ξ‖²)^s)}` for an a.e. strongly measurable `G`. -/
theorem eLpNorm_smul_le [NormedSpace ℂ F] (h : IsMultiplier m s t C) {G : E → F}
    (hG : AEStronglyMeasurable G volume) :
    eLpNorm (fun ξ ↦ m ξ • G ξ) 2 (hsMeasure E t) ≤
      ENNReal.ofReal C * eLpNorm G 2 (hsMeasure E s) := by
  rw [eLpNorm_two_hsMeasure _ (h.aestronglyMeasurable.fun_smul hG), eLpNorm_two_hsMeasure _ hG]
  calc (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) * ‖m ξ • G ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ξ, ENNReal.ofReal C ^ 2 *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖G ξ‖ₑ ^ 2)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ?_) (by norm_num)
        rw [eNorm_smul]
        exact h.ofReal_mul_enorm_sq_le ξ _
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
/-- If `IsMultiplier m s t C`, then the map `fun ξ ↦ m ξ • G ξ` belongs to $L^2$ with respect to
`hsMeasure E t`. -/
theorem memLp_smul [NormedSpace ℂ F] (h : IsMultiplier m s t C) (G : Lp F 2 (hsMeasure E s)) :
    MemLp (fun ξ ↦ m ξ • G ξ) 2 (hsMeasure E t) := by
  have hm : AEStronglyMeasurable (fun ξ ↦ m ξ • G ξ) (hsMeasure E t) :=
    (h.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable G).mono_ac
      (absolutelyContinuous_hsMeasure s))).mono_ac (hsMeasure_absolutelyContinuous t)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  refine (h.eLpNorm_smul_le
    ((Lp.aestronglyMeasurable G).mono_ac (absolutelyContinuous_hsMeasure s))).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top G)

end IsMultiplier

/-! ### The multiplier on the Fourier side -/

section MultLp

omit [CompleteSpace F]

variable {m : E → ℂ}

/-- An `ae` statement for `hsMeasure E s` holds for `hsMeasure E t`. -/
private theorem ae_hsMeasure_transfer {P : E → Prop} (h : ∀ᵐ ξ ∂hsMeasure E s, P ξ) :
    ∀ᵐ ξ ∂hsMeasure E t, P ξ :=
  (ae_hsMeasure_iff t).2 ((ae_hsMeasure_iff s).1 h)

variable (F) in
/-- The multiplier as a linear map on the Fourier side. -/
private def multLpₗ (m : E → ℂ) (hm : IsMultiplier m s t C) :
    Lp F 2 (hsMeasure E s) →ₗ[ℂ] Lp F 2 (hsMeasure E t) where
  toFun G := (hm.memLp_smul G).toLp _
  map_add' G G' := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_hsMeasure_transfer (Lp.coeFn_add G G')] with ξ h
    simp only [Pi.add_apply] at h ⊢
    rw [h, smul_add]
  map_smul' c G := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_hsMeasure_transfer (Lp.coeFn_smul c G)] with ξ h
    simp only [h, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]

/-- If `IsMultiplier m s t C`, then the norm of `multLpₗ F m hm G` is bounded above by `C * ‖G‖`.
-/
private theorem norm_multLpₗ_le (m : E → ℂ) (hm : IsMultiplier m s t C)
    (G : Lp F 2 (hsMeasure E s)) : ‖multLpₗ F m hm G‖ ≤ C * ‖G‖ := by
  change ‖(hm.memLp_smul G).toLp _‖ ≤ C * ‖G‖
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hm.nonneg, ← ENNReal.toReal_mul]
  have hmul := hm.eLpNorm_smul_le
    ((Lp.aestronglyMeasurable G).mono_ac (absolutelyContinuous_hsMeasure s))
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top G))
    hmul

variable (F) in
/-- The Fourier multiplier on the Fourier side: `G ↦ m G`,
`L²((1 + ‖ξ‖²)^s dξ; F) →L[ℂ] L²((1 + ‖ξ‖²)^t dξ; F)`, of norm at most `C`. -/
def multLp (m : E → ℂ) (hm : IsMultiplier m s t C) :
    Lp F 2 (hsMeasure E s) →L[ℂ] Lp F 2 (hsMeasure E t) :=
  (multLpₗ F m hm).mkContinuous C (norm_multLpₗ_le m hm)

/-- If `IsMultiplier m s t C`, then `(multLp F m hm G : E → F)` agrees with the map `fun ξ ↦ m ξ
• G ξ` almost everywhere with respect to `hsMeasure E t`. -/
theorem coeFn_multLp (m : E → ℂ) (hm : IsMultiplier m s t C) (G : Lp F 2 (hsMeasure E s)) :
    (multLp F m hm G : E → F) =ᵐ[hsMeasure E t] fun ξ ↦ m ξ • G ξ :=
  MemLp.coeFn_toLp (hm.memLp_smul G)

/-- If `IsMultiplier m s t C`, then the norm of `multLp F m hm G` is bounded above by `C * ‖G‖`.
-/
theorem norm_multLp_le (m : E → ℂ) (hm : IsMultiplier m s t C) (G : Lp F 2 (hsMeasure E s)) :
    ‖multLp F m hm G‖ ≤ C * ‖G‖ :=
  norm_multLpₗ_le m hm G

/-- The multiplication operator by `m` on the Fourier side has norm at most `C`. -/
theorem opNorm_multLp_le (m : E → ℂ) (hm : IsMultiplier m s t C) : ‖multLp F m hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hm.nonneg _

end MultLp

/-! ### Fourier multipliers `H^s → H^t` -/

section Mult

variable {m : E → ℂ}

variable (F) in
/-- The **Fourier multiplier** `H^s(E; F) →L[ℂ] H^t(E; F)` with symbol `m`:
`𝓕(mult F m hm u) = m 𝓕u` (`fourierRep_mult`), of norm at most `C` (`norm_mult_le`). -/
def mult (m : E → ℂ) (hm : IsMultiplier m s t C) :
    BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F t 2 :=
  ((fourierRepₗᵢ E F t).symm.toContinuousLinearEquiv : Lp F 2 (hsMeasure E t) →L[ℂ] _) ∘L
    multLp F m hm ∘L
      ((fourierRepₗᵢ E F s).toContinuousLinearEquiv : _ →L[ℂ] Lp F 2 (hsMeasure E s))

/-- If `IsMultiplier m s t C`, then `mult F m hm u` equals `(fourierRepₗᵢ E F t).symm (multLp F m
hm (fourierRep u))`. -/
theorem mult_apply (m : E → ℂ) (hm : IsMultiplier m s t C) (u : BesselPotentialSpace E F s 2) :
    mult F m hm u = (fourierRepₗᵢ E F t).symm (multLp F m hm (fourierRep u)) :=
  rfl

/-- If `IsMultiplier m s t C`, then `fourierRep (mult F m hm u)` equals `multLp F m hm (fourierRep
u)`. -/
theorem fourierRep_mult_eq (m : E → ℂ) (hm : IsMultiplier m s t C)
    (u : BesselPotentialSpace E F s 2) :
    fourierRep (mult F m hm u) = multLp F m hm (fourierRep u) := by
  rw [mult_apply, fourierRep_fourierRepₗᵢ_symm]

/-- **Fourier multipliers**: `𝓕(mult m u) = m 𝓕u` almost everywhere. -/
theorem fourierRep_mult (m : E → ℂ) (hm : IsMultiplier m s t C)
    (u : BesselPotentialSpace E F s 2) :
    (fourierRep (mult F m hm u) : E → F) =ᵐ[volume] fun ξ ↦ m ξ • fourierRep u ξ := by
  rw [fourierRep_mult_eq]
  exact (absolutelyContinuous_hsMeasure t).ae_le (coeFn_multLp m hm _)

/-- `‖mult m u‖_{H^t} ≤ C ‖u‖_{H^s}`. -/
theorem norm_mult_le (m : E → ℂ) (hm : IsMultiplier m s t C) (u : BesselPotentialSpace E F s 2) :
    ‖mult F m hm u‖ ≤ C * ‖u‖ := by
  rw [← norm_fourierRep, fourierRep_mult_eq, ← norm_fourierRep u]
  exact norm_multLp_le m hm _

/-- The Fourier multiplier with symbol `m` has norm at most `C`. -/
theorem opNorm_mult_le (m : E → ℂ) (hm : IsMultiplier m s t C) : ‖mult F (E := E) m hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hm.nonneg (norm_mult_le m hm)

/-- Uniqueness: the multiplier is determined by `𝓕v = m 𝓕u`. -/
theorem mult_eq_iff (m : E → ℂ) (hm : IsMultiplier m s t C) {u : BesselPotentialSpace E F s 2}
    {v : BesselPotentialSpace E F t 2} :
    mult F m hm u = v ↔ (fourierRep v : E → F) =ᵐ[volume] fun ξ ↦ m ξ • fourierRep u ξ :=
  ⟨fun h ↦ h ▸ fourierRep_mult m hm u,
    fun h ↦ eq_of_fourierRep_ae_eq ((fourierRep_mult m hm u).trans h.symm)⟩

/-- The multiplier depends only on the a.e. class of the symbol. -/
theorem mult_congr {m' : E → ℂ} {C' : ℝ} (hm : IsMultiplier m s t C)
    (hm' : IsMultiplier m' s t C') (h : m =ᵐ[volume] m') (u : BesselPotentialSpace E F s 2) :
    mult F m hm u = mult F m' hm' u := by
  refine (mult_eq_iff m hm).2 ?_
  filter_upwards [fourierRep_mult m' hm' u, h] with ξ h₁ h₂
  rw [h₁, h₂]

/-- **Multipliers compose** by multiplying symbols. -/
theorem mult_mult {m₁ m₂ : E → ℂ} {C₁ C₂ C₃ : ℝ} (h₁ : IsMultiplier m₁ t r C₁)
    (h₂ : IsMultiplier m₂ s t C₂) (h : IsMultiplier m s r C₃) (hm : ∀ ξ, m ξ = m₁ ξ * m₂ ξ)
    (u : BesselPotentialSpace E F s 2) : mult F m₁ h₁ (mult F m₂ h₂ u) = mult F m h u := by
  refine ((mult_eq_iff m h).2 ?_).symm
  filter_upwards [fourierRep_mult m₁ h₁ (mult F m₂ h₂ u), fourierRep_mult m₂ h₂ u] with ξ h1 h2
  rw [h1, h2, hm, smul_smul]

/-- The **adjoint** of a multiplier `H^s → H^s` is the multiplier with the conjugate symbol. -/
theorem inner_mult_left (m : E → ℂ) (hm : IsMultiplier m s s C)
    (u v : BesselPotentialSpace E F s 2) :
    ⟪mult F m hm u, v⟫_ℂ = ⟪u, mult F (fun ξ ↦ conj (m ξ)) hm.star v⟫_ℂ := by
  rw [← inner_fourierRep, ← inner_fourierRep, fourierRep_mult_eq, fourierRep_mult_eq,
    L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multLp m hm (fourierRep u),
    coeFn_multLp (fun ξ ↦ conj (m ξ)) hm.star (fourierRep v)] with ξ h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right]

/-- For a symbol of temperate growth, the multiplier is Mathlib's Fourier multiplier
`TemperedDistribution.fourierMultiplierCLM` of tempered distributions. -/
theorem toDistribution_mult (m : E → ℂ) (hm : IsMultiplier m s t C)
    (hm' : m.HasTemperateGrowth) (u : BesselPotentialSpace E F s 2) :
    (mult F m hm u).toDistribution = fourierMultiplierCLM F m u.toDistribution := by
  rw [mult_apply]
  refine toDistribution_fourierRepₗᵢ_symm fun φ ↦ ?_
  rw [fourierMultiplierCLM_apply, fourier_fourierInv_eq, smulLeftCLM_apply_apply,
    fourier_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(absolutelyContinuous_hsMeasure t).ae_le (coeFn_multLp m hm (fourierRep u))]
    with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hm', smul_smul, smul_eq_mul, mul_comm]

/-- **Fourier multipliers on Mathlib's Sobolev spaces**: a symbol of temperate growth with
`‖m(ξ)‖ ⟨ξ⟩ᵗ ≤ C ⟨ξ⟩ˢ` maps `H^s` into `H^t` (generalizing
`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded`, the case `s = t`). -/
theorem _root_.TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_isMultiplier
    {m : E → ℂ} (hm : IsMultiplier m s t C) (hm' : m.HasTemperateGrowth) {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) : MemSobolev t 2 (fourierMultiplierCLM F m u) := by
  rw [← toDistribution_ofMemSobolev hu, ← toDistribution_mult m hm hm']
  exact memSobolev _

end Mult

/-! ### Inclusions -/

section Inclusion

/-- The symbol `1` maps `H^s` to `H^t` for `t ≤ s`, with bound `1`. -/
theorem isMultiplier_one (h : t ≤ s) : IsMultiplier (E := E) (fun _ ↦ 1) s t 1 :=
  ⟨aestronglyMeasurable_const, zero_le_one, fun ξ ↦ by
    simpa only [norm_one, one_mul] using bracket_rpow_mono h⟩

/-- The multiplier with symbol `1` is the inclusion `H^s ⊂ H^t`. -/
theorem mult_one (h : t ≤ s) (u : BesselPotentialSpace E F s 2) :
    mult F (fun _ ↦ 1) (isMultiplier_one h) u = inclusion F h u := by
  refine (mult_eq_iff _ _).2 ?_
  filter_upwards [fourierRep_inclusion h u] with ξ hξ
  rw [hξ, one_smul]

end Inclusion

/-! ### Bessel potentials `J^r` -/

section Bessel

/-- The symbol `⟨ξ⟩ʳ` maps `H^s` to `H^{s−r}`, with bound `1`. -/
theorem isMultiplier_bessel (r : ℝ) :
    IsMultiplier (E := E) (fun ξ ↦ ((bracket ξ ^ r : ℝ) : ℂ)) s (s - r) 1 := by
  refine ⟨(Complex.continuous_ofReal.comp (continuous_bracket_rpow r)).aestronglyMeasurable,
    zero_le_one, fun ξ ↦ le_of_eq ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (bracket_rpow_nonneg ξ r), one_mul,
    ← Real.rpow_add (bracket_pos ξ)]
  ring_nf

/-- The symbol `⟨ξ⟩^{-r}` maps `H^{s−r}` to `H^s` (the inverse of `J^r`). -/
theorem isMultiplier_bessel_neg (r : ℝ) :
    IsMultiplier (E := E) (fun ξ ↦ ((bracket ξ ^ (-r) : ℝ) : ℂ)) (s - r) s 1 := by
  simpa using isMultiplier_bessel (E := E) (s := s - r) (-r)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Powers of the velocity bracket have temperate growth. -/
theorem hasTemperateGrowth_bracket_rpow (r : ℝ) :
    (fun ξ : E ↦ ((bracket ξ ^ r : ℝ) : ℂ)).HasTemperateGrowth := by
  simp_rw [bracket_rpow_eq]
  fun_prop

variable (F) in
/-- The **Bessel potential** `J^r = (1 - (2π)⁻² Δ)^{r/2} : H^s →L[ℂ] H^{s−r}` (symbol `⟨ξ⟩ʳ`): the
restriction of Mathlib's `TemperedDistribution.besselPotential` (`toDistribution_bessel`), an
isometry (`norm_bessel`). -/
def bessel (r : ℝ) : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F (s - r) 2 :=
  mult F _ (isMultiplier_bessel r)

/-- `(fourierRep (bessel F r u) : E → F)` agrees with the map `fun ξ ↦ ((bracket ξ ^ r : ℝ) : ℂ)
• fourierRep u ξ` almost everywhere with respect to `volume`. -/
theorem fourierRep_bessel (r : ℝ) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (bessel F r u) : E → F) =ᵐ[volume]
      fun ξ ↦ ((bracket ξ ^ r : ℝ) : ℂ) • fourierRep u ξ :=
  fourierRep_mult _ _ u

/-- `bessel r` is Mathlib's Bessel potential `J^r` of tempered distributions. -/
@[simp]
theorem toDistribution_bessel (r : ℝ) (u : BesselPotentialSpace E F s 2) :
    (bessel F r u).toDistribution = besselPotential E F r u.toDistribution := by
  rw [bessel, toDistribution_mult _ _ (hasTemperateGrowth_bracket_rpow r), besselPotential]
  congr 2
  funext ξ
  rw [bracket_rpow_eq]

/-- `J^r` is an isometry `H^s → H^{s−r}`. -/
theorem norm_bessel (r : ℝ) (u : BesselPotentialSpace E F s 2) : ‖bessel F r u‖ = ‖u‖ := by
  have h : ‖bessel F r u‖ₑ ^ 2 = ‖u‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral_of_ae_eq _ (fourierRep_bessel r u), enorm_sq_eq_lintegral]
    refine lintegral_congr fun ξ ↦ ?_
    rw [eNorm_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (bracket_rpow_nonneg ξ r), mul_pow, ← mul_assoc,
      ← ENNReal.ofReal_pow (bracket_rpow_nonneg ξ r), ← ENNReal.ofReal_mul (by positivity),
      ← rpow_bracket_two_mul, ← rpow_bracket_two_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (bracket_pos ξ).le, ← Real.rpow_add (bracket_pos ξ)]
    congr 3
    push_cast
    ring
  have h' : ‖bessel F r u‖ₑ = ‖u‖ₑ :=
    le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h.le)
      ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h.ge)
  rw [← toReal_eNorm, h', toReal_eNorm]

variable (F) in
/-- `J^r : H^s ≃ₗᵢ[ℂ] H^{s−r}` as a linear isometric equivalence; its inverse has symbol
`⟨ξ⟩^{-r}` (`besselₗᵢ_symm_apply`). -/
def besselₗᵢ (r : ℝ) : BesselPotentialSpace E F s 2 ≃ₗᵢ[ℂ] BesselPotentialSpace E F (s - r) 2 where
  toFun := bessel F r
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := mult F _ (isMultiplier_bessel_neg r)
  left_inv u := by
    refine eq_of_fourierRep_ae_eq ?_
    filter_upwards [fourierRep_mult _ (isMultiplier_bessel_neg r) (bessel F r u),
      fourierRep_bessel r u] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos ξ),
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]
  right_inv v := by
    refine eq_of_fourierRep_ae_eq ?_
    filter_upwards [fourierRep_bessel r (mult F _ (isMultiplier_bessel_neg r) v),
      fourierRep_mult _ (isMultiplier_bessel_neg r) v] with ξ h1 h2
    rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (bracket_pos ξ),
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]
  norm_map' := norm_bessel r

/-- `besselₗᵢ F r u` equals `bessel F r u`. -/
@[simp]
theorem besselₗᵢ_apply (r : ℝ) (u : BesselPotentialSpace E F s 2) :
    besselₗᵢ F r u = bessel F r u :=
  rfl

/-- The inverse of the Bessel potential isometry is the multiplier of the opposite order. -/
theorem besselₗᵢ_symm_apply (r : ℝ) (v : BesselPotentialSpace E F (s - r) 2) :
    (besselₗᵢ F r).symm v = mult F _ (isMultiplier_bessel_neg r) v :=
  rfl

end Bessel

/-! ### Derivatives -/

section LineDeriv

open Real in
/-- The symbol `2πi⟪ξ, v⟫` of `∂_v` maps `H^s` to `H^{s−1}`, with bound `2π‖v‖`. -/
theorem isMultiplier_lineDerivCLM (v : E) :
    IsMultiplier (fun ξ : E ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ)) s (s - 1) (2 * π * ‖v‖) := by
  refine ⟨(by fun_prop : Continuous fun ξ : E ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ))
    |>.aestronglyMeasurable, by positivity, fun ξ ↦ ?_⟩
  have hn : ‖(2 * π * Complex.I * ⟪ξ, v⟫ : ℂ)‖ = 2 * π * |⟪ξ, v⟫| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs, mul_one, Complex.norm_ofNat]
  rw [hn]
  conv_rhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add (bracket_pos ξ), Real.rpow_one]
  have h1 : |⟪ξ, v⟫| ≤ ‖v‖ * bracket ξ :=
    (abs_real_inner_le_norm ξ v).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_bracket ξ) (norm_nonneg v))
  have h2 := bracket_rpow_nonneg ξ (s - 1)
  calc 2 * π * |⟪ξ, v⟫| * bracket ξ ^ (s - 1)
      ≤ 2 * π * (‖v‖ * bracket ξ) * bracket ξ ^ (s - 1) := by gcongr
    _ = _ := by ring

variable (F) in
/-- The **directional derivative** `∂_v : H^s →L[ℂ] H^{s−1}` (symbol `2πi⟪ξ, v⟫`), the restriction
of Mathlib's derivative of tempered distributions (`toDistribution_lineDerivCLM`). -/
def lineDerivCLM (v : E) : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F (s - 1) 2 :=
  mult F _ (isMultiplier_lineDerivCLM v)

open Real in
/-- `(fourierRep (lineDerivCLM F v u) : E → F)` agrees with the map `fun ξ ↦ (2 * π * Complex.I *
⟪ξ, v⟫ : ℂ) • fourierRep u ξ` almost everywhere with respect to `volume`. -/
theorem fourierRep_lineDerivCLM (v : E) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (lineDerivCLM F v u) : E → F) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫ : ℂ) • fourierRep u ξ :=
  fourierRep_mult _ _ u

open Real LineDeriv in
/-- `lineDerivCLM v` is Mathlib's derivative `∂_v` of tempered distributions. -/
@[simp]
theorem toDistribution_lineDerivCLM (v : E) (u : BesselPotentialSpace E F s 2) :
    (lineDerivCLM F v u).toDistribution = ∂_{v} u.toDistribution := by
  have hg : (fun ξ : E ↦ ((⟪ξ, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDerivCLM, toDistribution_mult _ _ (by fun_prop), lineDeriv_eq_fourierMultiplierCLM,
    ← smul_apply, ← fourierMultiplierCLM_smul hg]
  rfl

/-- `‖∂_v u‖_{H^{s−1}} ≤ 2π‖v‖ ‖u‖_{H^s}`. -/
theorem norm_lineDerivCLM_le (v : E) (u : BesselPotentialSpace E F s 2) :
    ‖lineDerivCLM F v u‖ ≤ 2 * Real.pi * ‖v‖ * ‖u‖ :=
  norm_mult_le _ _ u

end LineDeriv

/-! ### Fourier truncation -/

section Proj

/-- The symbol of the Fourier truncation `P_R`: the indicator of the ball `‖ξ‖ ≤ R`. -/
def projSymbol (R : ℝ) : E → ℂ := (Metric.closedBall (0 : E) R).indicator 1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] in
omit [InnerProductSpace ℂ F] in
/-- `projSymbol R ξ • G ξ` equals `(Metric.closedBall 0 R).indicator G ξ`. -/
theorem projSymbol_smul [NormedSpace ℂ F] (R : ℝ) (G : E → F) (ξ : E) :
    projSymbol R ξ • G ξ = (Metric.closedBall 0 R).indicator G ξ := by
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [projSymbol, hξ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `projSymbol (E := E) R` is measurable. -/
theorem measurable_projSymbol (R : ℝ) : Measurable (projSymbol (E := E) R) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of `projSymbol R ξ` is bounded above by `1`. -/
theorem norm_projSymbol_le_one (R : ℝ) (ξ : E) : ‖projSymbol R ξ‖ ≤ 1 := by
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [projSymbol, hξ]

/-- The Fourier projection symbol is a multiplier of norm at most one at each Sobolev order. -/
theorem isMultiplier_proj (R : ℝ) : IsMultiplier (E := E) (projSymbol R) s s 1 :=
  IsMultiplier.of_bounded (measurable_projSymbol R).aestronglyMeasurable zero_le_one
    (norm_projSymbol_le_one R) s

variable (F) in
/-- The **Fourier truncation** `P_R : H^s →L[ℂ] H^s` to the ball `‖ξ‖ ≤ R`. -/
def proj (R : ℝ) : BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F s 2 :=
  mult F _ (isMultiplier_proj R)

/-- `(fourierRep (proj F R u) : E → F)` agrees with `(Metric.closedBall 0 R).indicator (fourierRep
u)` almost everywhere with respect to `volume`. -/
theorem fourierRep_proj (R : ℝ) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (proj F R u) : E → F) =ᵐ[volume]
      (Metric.closedBall 0 R).indicator (fourierRep u) := by
  filter_upwards [fourierRep_mult _ (isMultiplier_proj R) u] with ξ h1
  rw [proj, h1, projSymbol_smul]

/-- The frequency projection is idempotent. -/
theorem proj_proj (R : ℝ) (u : BesselPotentialSpace E F s 2) :
    proj F R (proj F R u) = proj F R u := by
  refine eq_of_fourierRep_ae_eq ?_
  filter_upwards [fourierRep_proj R (proj F R u), fourierRep_proj R u] with ξ h1 h2
  rw [h1]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [hξ, h2]

/-- `P_R` is self-adjoint. -/
theorem inner_proj_left (R : ℝ) (u v : BesselPotentialSpace E F s 2) :
    ⟪proj F R u, v⟫_ℂ = ⟪u, proj F R v⟫_ℂ := by
  rw [proj, inner_mult_left]
  refine congrArg (fun w ↦ ⟪u, w⟫_ℂ) (mult_congr _ _ (ae_of_all _ fun ξ ↦ ?_) v)
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [projSymbol, hξ]

/-- The frequency projection does not increase the norm. -/
theorem norm_proj_le (R : ℝ) (u : BesselPotentialSpace E F s 2) : ‖proj F R u‖ ≤ ‖u‖ :=
  (norm_mult_le _ _ u).trans_eq (one_mul _)

/-- **`P_R u → u` in `H^s`** as `R → ∞`. -/
theorem tendsto_proj (u : BesselPotentialSpace E F s 2) :
    Tendsto (fun R : ℝ ↦ proj F R u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set G : Lp F 2 (hsMeasure E s) := fourierRep u
  have hG : StronglyMeasurable (G : E → F) := Lp.stronglyMeasurable G
  have key : ∀ R : ℝ, ‖proj F R u - u‖ =
      (eLpNorm (fun ξ ↦ (Metric.closedBall 0 R).indicator G ξ - G ξ) 2
        (hsMeasure E s)).toReal := fun R ↦ by
    rw [← norm_fourierRep, ← fourierRepₗᵢ_apply, map_sub, fourierRepₗᵢ_apply,
      fourierRepₗᵢ_apply, proj, fourierRep_mult_eq, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (multLp F _ (isMultiplier_proj R) G) G,
      coeFn_multLp _ (isMultiplier_proj R) G] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2, projSymbol_smul]
  simp_rw [key]
  rw [← ENNReal.toReal_zero]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ?_
  have hlim : Tendsto (fun R : ℝ ↦ ∫⁻ ξ,
      ‖(Metric.closedBall 0 R).indicator G ξ - G ξ‖ₑ ^ (2 : ℝ) ∂hsMeasure E s) atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := hsMeasure E s)
      (l := atTop) (f := fun _ ↦ 0) (fun ξ ↦ ‖G ξ‖ₑ ^ (2 : ℝ))
      (F := fun (R : ℝ) ξ ↦ ‖(Metric.closedBall 0 R).indicator G ξ - G ξ‖ₑ ^ (2 : ℝ))
      ?_ ?_ ?_ ?_
    · simpa using h
    · exact Eventually.of_forall fun R ↦ (((hG.indicator
        Metric.isClosed_closedBall.measurableSet).sub hG).eNorm).pow_const _
    · refine Eventually.of_forall fun R ↦ ae_of_all _ fun ξ ↦ ?_
      gcongr
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [hξ]
    · have h2 := Lp.eLpNorm_lt_top G
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hG.aestronglyMeasurable] at h2
      simp only [ENNReal.toReal_ofNat] at h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h2 |>.ne
    · refine ae_of_all _ fun ξ ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖ξ‖] with R hR
      have hξ : ξ ∈ Metric.closedBall (0 : E) R := by simpa using hR
      simp [hξ]
  have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  refine h.congr fun R ↦ ?_
  have hm : AEStronglyMeasurable (fun ξ ↦ (Metric.closedBall 0 R).indicator G ξ - G ξ)
      (hsMeasure E s) :=
      ((hG.indicator Metric.isClosed_closedBall.measurableSet).sub hG).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, Function.comp_apply, one_div]

/-- `P_R` commutes with every multiplier. -/
theorem proj_mult_comm {m : E → ℂ} (hm : IsMultiplier m s t C) (R : ℝ)
    (u : BesselPotentialSpace E F s 2) :
    proj F R (mult F m hm u) = mult F m hm (proj F R u) := by
  refine eq_of_fourierRep_ae_eq ?_
  filter_upwards [fourierRep_proj R (mult F m hm u), fourierRep_mult m hm u,
    fourierRep_mult m hm (proj F R u), fourierRep_proj R u] with ξ h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R <;> simp [hξ, h2]

/-- The truncation symbol maps `H^s` to `H^t` for `s ≤ t`, with bound `(1 + R²)^{(t−s)/2}`. -/
theorem isMultiplier_projSmooth (R : ℝ) (h : s ≤ t) :
    IsMultiplier (E := E) (projSymbol R) s t ((1 + R ^ 2) ^ ((t - s) / 2)) := by
  refine ⟨(measurable_projSymbol R).aestronglyMeasurable, by positivity, fun ξ ↦ ?_⟩
  have hs := bracket_rpow_nonneg ξ s
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) R
  · have hR : ‖ξ‖ ≤ R := by simpa using hξ
    have e1 : bracket ξ ^ t = (1 + ‖ξ‖ ^ 2) ^ ((t - s) / 2) * bracket ξ ^ s := by
      rw [← rpow_bracket_two_mul, ← Real.rpow_add (bracket_pos ξ)]
      ring_nf
    simp only [projSymbol, Set.indicator_of_mem hξ, Pi.one_apply, norm_one, one_mul, e1]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hs
    have := norm_nonneg ξ
    nlinarith
  · simp only [projSymbol, Set.indicator_of_notMem hξ, norm_zero, zero_mul]
    positivity

variable (F) in
/-- The Fourier truncation as a smoothing map `P_R : H^s →L[ℂ] H^t`, `s ≤ t`. -/
def projSmooth (R : ℝ) (h : s ≤ t) :
    BesselPotentialSpace E F s 2 →L[ℂ] BesselPotentialSpace E F t 2 :=
  mult F _ (isMultiplier_projSmooth R h)

/-- If `s ≤ t`, then `(fourierRep (projSmooth F R h u) : E → F)` agrees with `(Metric.closedBall 0
R).indicator (fourierRep u)` almost everywhere with respect to `volume`. -/
theorem fourierRep_projSmooth (R : ℝ) (h : s ≤ t) (u : BesselPotentialSpace E F s 2) :
    (fourierRep (projSmooth F R h u) : E → F) =ᵐ[volume]
      (Metric.closedBall 0 R).indicator (fourierRep u) := by
  filter_upwards [fourierRep_mult _ (isMultiplier_projSmooth R h) u] with ξ h1
  rw [projSmooth, h1, projSymbol_smul]

/-- `‖P_R u‖_{H^t} ≤ (1 + R²)^{(t−s)/2} ‖u‖_{H^s}` for `s ≤ t`. -/
theorem norm_projSmooth_le (R : ℝ) (h : s ≤ t) (u : BesselPotentialSpace E F s 2) :
    ‖projSmooth F R h u‖ ≤ (1 + R ^ 2) ^ ((t - s) / 2) * ‖u‖ :=
  norm_mult_le _ _ u

/-- The smoothing truncation followed by the inclusion back is the truncation. -/
theorem inclusion_projSmooth (R : ℝ) (h : s ≤ t) (u : BesselPotentialSpace E F s 2) :
    inclusion F h (projSmooth F R h u) = proj F R u := by
  refine eq_of_fourierRep_ae_eq ?_
  filter_upwards [fourierRep_inclusion h (projSmooth F R h u), fourierRep_projSmooth R h u,
    fourierRep_proj R u] with ξ h1 h2 h3
  rw [h1, h2, h3]

end Proj

end BesselPotentialSpace

end PDEResLib

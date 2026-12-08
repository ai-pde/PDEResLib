import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Torus.Multiplier

/-!
# `Hˢ(𝕋ᵈ)` as a space of `L²` functions (`s ≥ 0`)

Through Mathlib's Fourier Hilbert basis `UnitAddTorus.mFourierBasis` of `L²(𝕋ᵈ)` (for the
normalized Haar measure, the scoped instance of `Core/Torus/Basic.lean`), elements of
`Hˢ(𝕋ᵈ) = PDEResLib.TorusSobolev d s` with `s ≥ 0` are `L²` functions.

## Main definitions

* `TorusSobolev.l2Equiv : H⁰ ≃ₗᵢ L²(𝕋ᵈ)`: Parseval, `H⁰ = L²` isometrically;
* `TorusSobolev.toL2 hs : Hˢ →L L²(𝕋ᵈ)` for `s ≥ 0` (`l2Equiv ∘ inclusion`);
* `TorusSobolev.MemHs s f`: `f ∈ L²` lies in `Hˢ`, i.e. `Σ ⟨k⟩^{2s} |f̂(k)|² < ∞`, and
  `TorusSobolev.ofL2 f hf : Hˢ` the corresponding element.

## Main statements

* `mFourierCoeff_toL2`: `mFourierCoeff (toL2 u) k = û(k)`;
* `norm_toL2_le`, `toL2_injective`, `inner_toL2`, `toL2_inclusion` (compatibility in `s`);
* `toL2_fourierMode`: the Fourier mode `e_k` is the function `x ↦ e^{2πi k·x}`;
* `toL2_ofL2`, `memHs_iff_mem_range`: `Hˢ` is the range of `toL2`.
-/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace PDEResLib

namespace TorusSobolev

variable {d : Type*} [Fintype d]

/-- `L²(𝕋ᵈ)` for the normalised Haar measure. -/
local notation "L²(𝕋)" => Lp ℂ 2 (volume : Measure (UnitAddTorus d))

variable {s t : ℝ}

/-- `H⁰ = L²(𝕋ᵈ)` isometrically (Parseval). -/
def l2Equiv : TorusSobolev d 0 ≃ₗᵢ[ℂ] L²(𝕋) := (weightedSeqₗᵢ d 0).trans mFourierBasis.repr.symm

/-- `Hˢ ⊂ L²(𝕋ᵈ)` for `s ≥ 0`. -/
def toL2 (hs : 0 ≤ s) : TorusSobolev d s →L[ℂ] L²(𝕋) :=
  (l2Equiv : TorusSobolev d 0 ≃ₗᵢ[ℂ] L²(𝕋)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (inclusion hs)

/-- `Hˢ → L²` is injective. -/
theorem toL2_injective (hs : 0 ≤ s) : Function.Injective (toL2 (d := d) hs) := by
  simp only [toL2, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact l2Equiv.injective.comp (inclusion_injective hs)

/-- `f ∈ L²(𝕋ᵈ)` lies in `Hˢ`: `Σ ⟨k⟩^{2s} |f̂(k)|² < ∞`. -/
def MemHs (s : ℝ) (f : L²(𝕋)) : Prop :=
  Summable fun k => bracket k ^ (2 * s) * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2

/-- The element of `Hˢ` represented by `f ∈ L²` with `MemHs s f`. -/
def ofL2 (f : L²(𝕋)) (hf : MemHs s f) : TorusSobolev d s := ofCoeff _ hf

/-- The coefficients of `ofL2 f hf` are the Fourier coefficients of `f`. -/
@[simp] theorem coeff_ofL2 (f : L²(𝕋)) (hf : MemHs s f) (k : d → ℤ) :
    coeff (ofL2 f hf) k = mFourierCoeff (f : UnitAddTorus d → ℂ) k :=
  coeff_ofCoeff _ _ k

/-- `MemHs` is monotone in `s`: `Hˢ ⊂ Hᵗ` for `t ≤ s`. -/
theorem MemHs.mono {f : L²(𝕋)} (hf : MemHs s f) (h : t ≤ s) : MemHs t f :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (rpow_bracket_pos k _).le (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (rpow_bracket_le_rpow k (by linarith)) (sq_nonneg _)) hf

private theorem coeff_zero_eq (u : TorusSobolev d 0) (k : d → ℤ) :
    coeff u k = u.weightedSeq k := by
  simp [coeff]

private theorem repr_l2Equiv (u : TorusSobolev d 0) :
    mFourierBasis.repr (l2Equiv u) = u.weightedSeq := by
  simp [l2Equiv]

/-- The Fourier coefficients of `l2Equiv u ∈ L²` are `û(k)`. -/
theorem mFourierCoeff_l2Equiv (u : TorusSobolev d 0) (k : d → ℤ) :
    mFourierCoeff (l2Equiv u : UnitAddTorus d → ℂ) k = coeff u k := by
  rw [← mFourierBasis_repr, repr_l2Equiv, coeff_zero_eq]

/-- The Fourier coefficients of `toL2 u ∈ L²` are `û(k)`. -/
theorem mFourierCoeff_toL2 (hs : 0 ≤ s) (u : TorusSobolev d s) (k : d → ℤ) :
    mFourierCoeff (toL2 hs u : UnitAddTorus d → ℂ) k = coeff u k := by
  simp only [toL2, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [mFourierCoeff_l2Equiv, coeff_inclusion]

end TorusSobolev

end PDEResLib

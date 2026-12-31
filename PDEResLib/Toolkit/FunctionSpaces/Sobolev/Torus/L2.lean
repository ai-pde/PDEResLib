import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Torus.Multiplier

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

/-- At order `0` the Fourier coefficients are the weighted sequence. -/
private theorem coeff_zero_eq (u : TorusSobolev d 0) (k : d → ℤ) :
    coeff u k = u.weightedSeq k := by
  simp [coeff]

/-- The Fourier coefficients of the `L²` function are the weighted sequence. -/
private theorem repr_l2Equiv (u : TorusSobolev d 0) :
    mFourierBasis.repr (l2Equiv u) = u.weightedSeq := by
  simp [l2Equiv]

/-- The Fourier coefficients of `l2Equiv u ∈ L²` are `û(k)`. -/
theorem mFourierCoeff_l2Equiv (u : TorusSobolev d 0) (k : d → ℤ) :
    mFourierCoeff (l2Equiv u : UnitAddTorus d → ℂ) k = coeff u k := by
  rw [← mFourierBasis_repr, repr_l2Equiv, coeff_zero_eq]

/-- The coefficients of `l2Equiv.symm f ∈ H⁰` are the Fourier coefficients of `f`. -/
theorem coeff_l2Equiv_symm (f : L²(𝕋)) (k : d → ℤ) :
    coeff (l2Equiv.symm f) k = mFourierCoeff (f : UnitAddTorus d → ℂ) k := by
  conv_rhs => rw [← l2Equiv.apply_symm_apply f]
  rw [mFourierCoeff_l2Equiv]

/-- `Hˢ ⊂ L²(𝕋ᵈ)` for `s ≥ 0`. -/
def toL2 (hs : 0 ≤ s) : TorusSobolev d s →L[ℂ] L²(𝕋) :=
  (l2Equiv : TorusSobolev d 0 ≃ₗᵢ[ℂ] L²(𝕋)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (inclusion hs)

/-- The Fourier coefficients of `toL2 u ∈ L²` are `û(k)`. -/
theorem mFourierCoeff_toL2 (hs : 0 ≤ s) (u : TorusSobolev d s) (k : d → ℤ) :
    mFourierCoeff (toL2 hs u : UnitAddTorus d → ℂ) k = coeff u k := by
  simp only [toL2, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [mFourierCoeff_l2Equiv, coeff_inclusion]

/-- `‖u‖_{L²} ≤ ‖u‖_{Hˢ}` for `s ≥ 0`. -/
theorem norm_toL2_le (hs : 0 ≤ s) (u : TorusSobolev d s) : ‖toL2 hs u‖ ≤ ‖u‖ := by
  simp only [toL2, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]
  exact norm_inclusion_le hs u

/-- `Hˢ → L²` is injective. -/
theorem toL2_injective (hs : 0 ≤ s) : Function.Injective (toL2 (d := d) hs) := by
  simp only [toL2, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact l2Equiv.injective.comp (inclusion_injective hs)

/-- `⟪u, v⟫_{L²} = Σₖ conj(û(k)) v̂(k)`. -/
theorem inner_toL2 (hs : 0 ≤ s) (u v : TorusSobolev d s) :
    ⟪toL2 hs u, toL2 hs v⟫_ℂ = ∑' k, conj (coeff u k) * coeff v k := by
  simp only [toL2, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.inner_map_map, inner_eq, coeff_inclusion]
  simp

/-- The Fourier mode `e_k ∈ Hˢ` is the function `x ↦ e^{2πi k·x}`. -/
theorem toL2_fourierMode (hs : 0 ≤ s) (k : d → ℤ) :
    toL2 hs (fourierMode k : TorusSobolev d s) = mFourierLp 2 k := by
  rw [← coe_mFourierBasis]
  apply mFourierBasis.repr.injective
  ext j
  rw [HilbertBasis.repr_self, mFourierBasis_repr, mFourierCoeff_toL2, coeff_fourierMode]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- `f ∈ L²(𝕋ᵈ)` lies in `Hˢ`: `Σ ⟨k⟩^{2s} |f̂(k)|² < ∞`. -/
def MemHs (s : ℝ) (f : L²(𝕋)) : Prop :=
  Summable fun k ↦ bracket k ^ (2 * s) * ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2

/-- The element of `Hˢ` represented by `f ∈ L²` with `MemHs s f`. -/
def ofL2 (f : L²(𝕋)) (hf : MemHs s f) : TorusSobolev d s := ofCoeff _ hf

/-- The coefficients of `ofL2 f hf` are the Fourier coefficients of `f`. -/
@[simp] theorem coeff_ofL2 (f : L²(𝕋)) (hf : MemHs s f) (k : d → ℤ) :
    coeff (ofL2 f hf) k = mFourierCoeff (f : UnitAddTorus d → ℂ) k :=
  coeff_ofCoeff _ _ k

/-- `ofL2 f hf ∈ Hˢ` is the function `f`. -/
theorem toL2_ofL2 (hs : 0 ≤ s) (f : L²(𝕋)) (hf : MemHs s f) : toL2 hs (ofL2 f hf) = f := by
  apply mFourierBasis.repr.injective
  ext j
  rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toL2, coeff_ofL2]

/-- Every element of `Hˢ` (`s ≥ 0`) is an `L²` function in `Hˢ`. -/
theorem memHs_toL2 (hs : 0 ≤ s) (u : TorusSobolev d s) : MemHs s (toL2 hs u) := by
  unfold MemHs
  simp_rw [mFourierCoeff_toL2]
  exact summable_norm_sq u

/-- `f ∈ L²` lies in `Hˢ` iff it is in the range of `toL2`. -/
theorem memHs_iff_mem_range (hs : 0 ≤ s) (f : L²(𝕋)) :
    MemHs s f ↔ f ∈ Set.range (toL2 (d := d) hs) :=
  ⟨fun hf ↦ ⟨ofL2 f hf, toL2_ofL2 hs f hf⟩, fun ⟨u, hu⟩ ↦ hu ▸ memHs_toL2 hs u⟩

/-- Every `f ∈ L²` lies in `H⁰`. -/
theorem memHs_zero (f : L²(𝕋)) : MemHs 0 f := by
  unfold MemHs
  simpa using (hasSum_sq_mFourierCoeff f).summable

/-- `MemHs` is monotone in `s`: `Hˢ ⊂ Hᵗ` for `t ≤ s`. -/
theorem MemHs.mono {f : L²(𝕋)} (hf : MemHs s f) (h : t ≤ s) : MemHs t f :=
  Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (rpow_bracket_pos k _).le (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (rpow_bracket_le_rpow k (by linarith)) (sq_nonneg _)) hf

/-- `toL2` on `H⁰` is the Parseval isometry `l2Equiv`. -/
theorem toL2_zero (u : TorusSobolev d 0) : toL2 le_rfl u = l2Equiv u :=
  mFourierBasis.repr.injective <| lp.ext <| funext fun j ↦ by
    rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toL2, mFourierCoeff_l2Equiv]

/-- Compatibility of `toL2` with the inclusions: the `L²` function of `u ∈ Hˢ` does not depend on
the space `Hᵗ ⊃ Hˢ` it is viewed in. -/
theorem toL2_inclusion (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ≤ s) (u : TorusSobolev d s) :
    toL2 ht (inclusion h u) = toL2 hs u :=
  mFourierBasis.repr.injective <| lp.ext <| funext fun j ↦ by
    rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toL2, mFourierCoeff_toL2,
      coeff_inclusion]

/-- Compatibility of `toL2` with the identification `ofEq` of equal exponents. -/
theorem toL2_ofEq (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s = t) (u : TorusSobolev d s) :
    toL2 ht (ofEq h u) = toL2 hs u :=
  mFourierBasis.repr.injective <| lp.ext <| funext fun j ↦ by
    rw [mFourierBasis_repr, mFourierBasis_repr, mFourierCoeff_toL2, mFourierCoeff_toL2,
      coeff_ofEq]

end TorusSobolev

end PDEResLib

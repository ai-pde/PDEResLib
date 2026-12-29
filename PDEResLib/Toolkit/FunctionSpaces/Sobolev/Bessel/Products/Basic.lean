import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Multipliers.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Products.Multiplication
import PDEResLib.Toolkit.MeasureTheory.Convolution.YoungBilinear
import Mathlib.Analysis.Fourier.Convolution

/-!
# Products in the Bessel potential spaces `H^s`

On the Fourier side a product is a convolution: for a continuous `ℂ`-bilinear map
`B : F₁ →L[ℂ] F₂ →L[ℂ] F₃` and integrable `G₁ = 𝓕u`, `G₂ = 𝓕v`,
`𝓕⁻(G₁ ⋆[B] G₂)(x) = B (𝓕⁻G₁(x)) (𝓕⁻G₂(x))` (`PDEResLib.fourierInv_convolution`, from Mathlib's
`Real.fourier_bilin_convolution_eq`), where `(G₁ ⋆[B] G₂)(ξ) = ∫ B (G₁ η) (G₂ (ξ − η)) dη` is
Mathlib's convolution. The spaces are `H^s = H^{s,2}(E; Fᵢ)` (`PDEResLib.BesselPotentialSpace`,
built on Mathlib's `MemSobolev`) for complex Hilbert spaces `Fᵢ`, described on the Fourier side by
`BesselPotentialSpace.fourierRepₗᵢ : H^s ≃ₗᵢ L²((1 + ‖ξ‖²)^s dξ)`; Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx` is used throughout. Scalar products are the case
`B = ContinuousLinearMap.mul ℂ ℂ` (or `lsmul ℂ ℂ` for `ℂ × F → F`), with `‖B‖ ≤ 1`.

## Main definitions

* `BesselPotentialSpace.bilinMul B hs u v hu hv : H^s(E; F₃)`: the product `B(u, v)` of `u ∈ H^s`,
  `v ∈ H^s` with integrable Fourier transforms, `s ≥ 0`.
* `BesselPotentialSpace.bilinMulCLM B hs : H^s →L[ℂ] H^s →L[ℂ] H^s` for `s > d/2`.
* `BesselPotentialSpace.bilinMulL2 B u hu : L² →L[ℂ] L²` (on `H⁰ = L²`): multiplication by
  `u ∈ H^t` with integrable Fourier transform.

## Main results

Fourier side, for arbitrary (a.e. strongly measurable) functions:

* `PDEResLib.rpow_bracket_le_mul` (Peetre): `⟨ξ⟩ˢ ≤ 2^{|s|/2} ⟨η⟩ˢ ⟨ξ − η⟩^{|s|}`.
* `ℝ≥0∞`-valued convolutions `ξ ↦ ∫ K(η) L(ξ − η) dη`: `PDEResLib.lintegral_mul_sub_comm`,
  `PDEResLib.measurable_lintegral_mul_sub` and Young's inequality
  `PDEResLib.eLpNorm_two_lintegral_mul_sub_le` (`‖∫ K(η) L(· − η) dη‖_{L²} ≤ (∫ K) ‖L‖_{L²}`);
  `PDEResLib.eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul`
  (`‖H‖_{L²(⟨ξ⟩^{2s})} = ‖⟨ξ⟩ˢ ‖H(ξ)‖‖_{L²}`).
* `PDEResLib.eLpNorm_convolution_le` (Young `L¹ ⋆ L² ⊂ L²`):
  `‖G₁ ⋆[B] G₂‖_{L²} ≤ ‖B‖ ‖G₁‖_{L¹} ‖G₂‖_{L²}`.
* `PDEResLib.eLpNorm_convolution_hsMeasure_le` (the **tame estimate**, `s ≥ 0`):
  `‖G₁ ⋆[B] G₂‖_{L²(⟨ξ⟩^{2s})} ≤ 2ˢ ‖B‖ (‖G₁‖_{L²(⟨ξ⟩^{2s})} ‖G₂‖_{L¹} +
  ‖G₁‖_{L¹} ‖G₂‖_{L²(⟨ξ⟩^{2s})})`.
* `PDEResLib.fourierInv_convolution`: the product–convolution formula.

On `H^s`:

* `fourierRep_bilinMul` (`𝓕 B(u, v) = 𝓕u ⋆[B] 𝓕v`), `toDistribution_bilinMul` and
  `coeFn_toL2_bilinMul` (`B(u, v)` is the pointwise product of the continuous representatives
  `𝓕⁻𝓕u`, `𝓕⁻𝓕v`, and of the `L²` functions), bilinearity, and the **tame product estimate**
  `norm_bilinMul_le`: `‖B(u, v)‖_{H^s} ≤ 2ˢ ‖B‖ (‖u‖_{H^s} ‖𝓕v‖_{L¹} + ‖𝓕u‖_{L¹} ‖v‖_{H^s})`.
* **`H^s` is an algebra for `s > d/2`**: `norm_bilinMulCLM_apply_le`,
  `‖B(u, v)‖_{H^s} ≤ 2^{s+1} ‖B‖ C_{E,s} ‖u‖_{H^s} ‖v‖_{H^s}` with the Sobolev embedding constant
  `C_{E,s} = (sobolevEmbeddingConst E s).toReal`; `toZeroAtInfty_bilinMulCLM` (the product of the
  continuous representatives) and `bilinMulCLM_flip`.
* `norm_bilinMulL2_apply_le`: `‖B(u, v)‖_{L²} ≤ ‖B‖ ‖𝓕u‖_{L¹} ‖v‖_{L²}`, linear in `u`
  (`bilinMulL2_add_left`, `bilinMulL2_smul_left`); for scalar `u`,
  `bilinMulL2_lsmul_eq_smulLeftFourierInv` identifies it with
  `BesselPotentialSpace.smulLeftFourierInv` (`Sobolev/Bessel/Products/Multiplication.lean`), hence
  `coeFn_toL2_bilinMulL2_lsmul` (pointwise multiplication of `L²` functions).
* Wiener norms: `integral_norm_fourierRep_le` (`‖𝓕u‖_{L¹} ≤ C_{E,s} ‖u‖_{H^s}`, `s > d/2`) and
  `coeFn_toL2_ae_eq_fourierInv` (an element of `H^s`, `s ≥ 0`, with integrable Fourier transform is
  the continuous function `𝓕⁻𝓕u`).

## Implementation notes

The weighted estimates are proved for `ℝ≥0∞`-valued functions with Mathlib's `eLpNorm`, by the
pointwise inequality `rpow_bracket_le_add` and Young's inequality
`PDEResLib.eLpNorm_two_lintegral_mul_sub_le` (the case `p = q = 2`, `r = 1` of
`PDEResLib.eLpNorm_lintegral_mul_sub_le`, `Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`);
`Sobolev/Bessel/Products/Commutator.lean` uses the same tools.
-/

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped ENNReal SchwartzMap Convolution
open FourierL2 (continuous_fourierInv_of_integrable)

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Peetre's inequality for the bracket -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Peetre's inequality**: `⟨ξ⟩ˢ ≤ 2^{|s|/2} ⟨η⟩ˢ ⟨ξ − η⟩^{|s|}` (a restatement of
`one_add_norm_sq_rpow_le_mul`). -/
theorem rpow_bracket_le_mul (ξ η : E) (s : ℝ) :
    bracket ξ ^ s ≤ 2 ^ (|s| / 2) * bracket η ^ s * bracket (ξ - η) ^ |s| := by
  have h := one_add_norm_sq_rpow_le_mul ξ η (s / 2)
  rw [abs_div, abs_two, ← bracket_rpow_eq ξ s, ← bracket_rpow_eq (ξ - η) |s|,
    ← bracket_rpow_eq η s] at h
  exact h.trans_eq (by ring)

/-! ### `ℝ≥0∞`-valued convolutions and weighted `L²` norms -/

/-- Commutativity of the `ℝ≥0∞`-valued convolution:
`∫ A(η) C(ξ − η) dη = ∫ C(η) A(ξ − η) dη`. -/
theorem lintegral_mul_sub_comm (A C : E → ℝ≥0∞) (ξ : E) :
    ∫⁻ η, A η * C (ξ - η) = ∫⁻ η, C η * A (ξ - η) := by
  have h := lintegral_sub_left_eq_self (μ := (volume : Measure E)) (fun η ↦ C η * A (ξ - η)) ξ
  simp only [sub_sub_cancel] at h
  rw [← h]
  exact lintegral_congr fun η ↦ mul_comm _ _

/-- The `ℝ≥0∞`-valued convolution `ξ ↦ ∫ K(η) L(ξ − η) dη` of measurable functions is
measurable. -/
theorem measurable_lintegral_mul_sub {K L : E → ℝ≥0∞} (hK : Measurable K) (hL : Measurable L) :
    Measurable fun ξ ↦ ∫⁻ η, K η * L (ξ - η) :=
  Measurable.lintegral_prod_right' (f := fun p : E × E ↦ K p.2 * L (p.1 - p.2))
    ((hK.comp measurable_snd).mul (hL.comp measurable_sub))

/-- **Young's inequality `L¹ ⋆ L² ⊂ L²`** for `ℝ≥0∞`-valued functions:
`‖∫ K(η) L(· − η) dη‖_{L²} ≤ (∫ K) ‖L‖_{L²}` (the case `p = q = 2`, `r = 1` of
`PDEResLib.eLpNorm_lintegral_mul_sub_le`, `Toolkit/MeasureTheory/Convolution/YoungENNReal.lean`). -/
theorem eLpNorm_two_lintegral_mul_sub_le {K L : E → ℝ≥0∞} (hK : AEMeasurable K)
    (hL : AEMeasurable L) :
    eLpNorm (fun ξ ↦ ∫⁻ η, K η * L (ξ - η)) 2 volume ≤ (∫⁻ η, K η) * eLpNorm L 2 volume := by
  have h := eLpNorm_lintegral_mul_sub_le hK hL (p := 2) (r := 1) (q := 2)
    one_le_two le_rfl two_pos (by norm_num)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable] at h
  simpa only [eNorm_eq_self] using h

/-- The norm of `L²((1 + ‖ξ‖²)^s dξ)` as a weighted `L²` norm:
`‖H‖_{L²(⟨ξ⟩^{2s})} = ‖ξ ↦ ⟨ξ⟩ˢ ‖H(ξ)‖‖_{L²}`. -/
theorem eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul
    {G : Type*} [NormedAddCommGroup G] (s : ℝ) {H : E → G} (hH : AEStronglyMeasurable H volume) :
    eLpNorm H 2 (hsMeasure E s) =
      eLpNorm (fun ξ ↦ ENNReal.ofReal (bracket ξ ^ s) * ‖H ξ‖ₑ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ ↦ ENNReal.ofReal (bracket ξ ^ s) * ‖H ξ‖ₑ) volume :=
    ((measurable_ofReal_bracket s).aemeasurable.mul hH.eNorm).aestronglyMeasurable
  rw [eLpNorm_two_hsMeasure _ hH, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top hm]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div]
  congr 1
  refine lintegral_congr fun ξ ↦ ?_
  have h : ENNReal.ofReal (bracket ξ ^ s) ^ 2 = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) := by
    rw [← ENNReal.ofReal_pow (bracket_rpow_nonneg ξ s), ← Real.rpow_mul_natCast (bracket_pos ξ).le,
      Nat.cast_ofNat, mul_comm, rpow_bracket_two_mul]
  rw [mul_pow, h]

/-! ### Convolution on the Fourier side -/

section Convolution

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
  (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)

/-- `‖(G₁ ⋆[B] G₂)(ξ)‖ ≤ ‖B‖ ∫ ‖G₁(η)‖ ‖G₂(ξ − η)‖ dη`. -/
theorem enorm_convolution_le (G₁ : E → F₁) (G₂ : E → F₂) (ξ : E) :
    ‖(G₁ ⋆[B] G₂) ξ‖ₑ ≤ ‖B‖ₑ * ∫⁻ η, ‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ := by
  rw [convolution_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun η ↦ (B.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _))

/-- Reduce statements about `G₁ ⋆[B] G₂` to strongly measurable representatives. -/
private theorem convolution_mk {G₁ : E → F₁} {G₂ : E → F₂} (hG₁ : AEStronglyMeasurable G₁ volume)
    (hG₂ : AEStronglyMeasurable G₂ volume) : G₁ ⋆[B] G₂ = hG₁.mk G₁ ⋆[B] hG₂.mk G₂ :=
  convolution_congr B hG₁.ae_eq_mk hG₂.ae_eq_mk

/-- **Young's inequality `L¹ ⋆ L² ⊂ L²`** on the Fourier side:
`‖G₁ ⋆[B] G₂‖_{L²} ≤ ‖B‖ ‖G₁‖_{L¹} ‖G₂‖_{L²}` (the `ℂ`-bilinear case `p = q = 2`, `r = 1` of
`YoungConvolution.eLpNorm_convolution_le_bilin`, applied to `B` viewed as `ℝ`-bilinear). -/
theorem eLpNorm_convolution_le {G₁ : E → F₁} {G₂ : E → F₂} (hG₁ : AEStronglyMeasurable G₁ volume)
    (hG₂ : AEStronglyMeasurable G₂ volume) :
    eLpNorm (G₁ ⋆[B] G₂) 2 volume ≤ ‖B‖ₑ * (∫⁻ η, ‖G₁ η‖ₑ) * eLpNorm G₂ 2 volume := by
  set Bℝ : F₁ →L[ℝ] F₂ →L[ℝ] F₃ :=
    (ContinuousLinearMap.restrictScalarsL ℂ F₂ F₃ ℝ ℝ).comp (B.restrictScalars ℝ)
  have hB : ‖Bℝ‖ₑ ≤ ‖B‖ₑ := eNorm_le_iff_norm_le.2
    (Bℝ.opNorm_le_bound₂ (norm_nonneg B) fun x y ↦ B.le_opNorm₂ x y)
  have h := YoungConvolution.eLpNorm_convolution_le_bilin volume Bℝ hG₁ hG₂ (p := 2) (r := 1)
    (q := 2) one_le_two le_rfl (by rw [inv_one, add_comm])
  rw [eLpNorm_one_eq_lintegral_eNorm hG₁, ← mul_assoc] at h
  exact h.trans (by gcongr)

/-- Pointwise form of the tame estimate. -/
private theorem enorm_convolution_weight_le {s : ℝ} (hs : 0 ≤ s) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : StronglyMeasurable G₁) (hG₂ : StronglyMeasurable G₂) (ξ : E) :
    ENNReal.ofReal (bracket ξ ^ s) * ‖(G₁ ⋆[B] G₂) ξ‖ₑ ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ *
      ((∫⁻ η, ‖G₂ η‖ₑ * (ENNReal.ofReal (bracket (ξ - η) ^ s) * ‖G₁ (ξ - η)‖ₑ)) +
        ∫⁻ η, ‖G₁ η‖ₑ * (ENNReal.ofReal (bracket (ξ - η) ^ s) * ‖G₂ (ξ - η)‖ₑ)) := by
  set w₁ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖G₁ η‖ₑ
  set w₂ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖G₂ η‖ₑ
  have hm : Measurable fun η ↦ w₁ η * ‖G₂ (ξ - η)‖ₑ :=
    ((measurable_ofReal_bracket s).mul hG₁.eNorm).mul
      (hG₂.eNorm.comp (measurable_const.sub measurable_id))
  calc ENNReal.ofReal (bracket ξ ^ s) * ‖(G₁ ⋆[B] G₂) ξ‖ₑ
      ≤ ENNReal.ofReal (bracket ξ ^ s) * (‖B‖ₑ * ∫⁻ η, ‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ) := by
        gcongr; exact enorm_convolution_le B G₁ G₂ ξ
    _ = ‖B‖ₑ * ∫⁻ η, ENNReal.ofReal (bracket ξ ^ s) * (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    _ ≤ ‖B‖ₑ * ∫⁻ η, ENNReal.ofReal (2 ^ s) *
          (w₁ η * ‖G₂ (ξ - η)‖ₑ + ‖G₁ η‖ₑ * w₂ (ξ - η)) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun η ↦ ?_)
        have h := rpow_bracket_le_add ξ η hs
        have h' : ENNReal.ofReal (bracket ξ ^ s) ≤ ENNReal.ofReal (2 ^ s) *
            (ENNReal.ofReal (bracket η ^ s) + ENNReal.ofReal (bracket (ξ - η) ^ s)) := by
          rw [← ENNReal.ofReal_add (bracket_rpow_nonneg _ _) (bracket_rpow_nonneg _ _),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h
        calc ENNReal.ofReal (bracket ξ ^ s) * (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ)
            ≤ ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal (bracket η ^ s)
                + ENNReal.ofReal (bracket (ξ - η) ^ s)) * (‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ) := by
              gcongr
          _ = ENNReal.ofReal (2 ^ s) *
              (w₁ η * ‖G₂ (ξ - η)‖ₑ + ‖G₁ η‖ₑ * w₂ (ξ - η)) := by
              simp only [w₁, w₂]; ring
    _ = ENNReal.ofReal (2 ^ s) * ‖B‖ₑ * ((∫⁻ η, w₁ η * ‖G₂ (ξ - η)‖ₑ) +
          ∫⁻ η, ‖G₁ η‖ₑ * w₂ (ξ - η)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]; ring
    _ = _ := by
        rw [lintegral_mul_sub_comm w₁ (fun η ↦ ‖G₂ η‖ₑ) ξ]

/-- **The tame estimate on the Fourier side**, `s ≥ 0`:
`‖G₁ ⋆[B] G₂‖_{L²(⟨ξ⟩^{2s})} ≤ 2ˢ ‖B‖ (‖G₁‖_{L²(⟨ξ⟩^{2s})} ‖G₂‖_{L¹} +
‖G₁‖_{L¹} ‖G₂‖_{L²(⟨ξ⟩^{2s})})`. -/
theorem eLpNorm_convolution_hsMeasure_le {s : ℝ} (hs : 0 ≤ s) {G₁ : E → F₁} {G₂ : E → F₂}
    (hG₁ : AEStronglyMeasurable G₁ volume) (hG₂ : AEStronglyMeasurable G₂ volume) :
    eLpNorm (G₁ ⋆[B] G₂) 2 (hsMeasure E s) ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ *
      (eLpNorm G₁ 2 (hsMeasure E s) * (∫⁻ η, ‖G₂ η‖ₑ) +
        (∫⁻ η, ‖G₁ η‖ₑ) * eLpNorm G₂ 2 (hsMeasure E s)) := by
  have i₁ : ∫⁻ η, ‖G₁ η‖ₑ = ∫⁻ η, ‖hG₁.mk G₁ η‖ₑ :=
    lintegral_congr_ae (hG₁.ae_eq_mk.mono fun η h ↦ by simp only [h])
  have i₂ : ∫⁻ η, ‖G₂ η‖ₑ = ∫⁻ η, ‖hG₂.mk G₂ η‖ₑ :=
    lintegral_congr_ae (hG₂.ae_eq_mk.mono fun η h ↦ by simp only [h])
  rw [convolution_mk B hG₁ hG₂, i₁, i₂,
    eLpNorm_congr_ae ((hsMeasure_absolutelyContinuous s).ae_le hG₁.ae_eq_mk),
    eLpNorm_congr_ae ((hsMeasure_absolutelyContinuous s).ae_le hG₂.ae_eq_mk)]
  set g₁ := hG₁.mk G₁
  set g₂ := hG₂.mk G₂
  have s₁ : StronglyMeasurable g₁ := hG₁.stronglyMeasurable_mk
  have s₂ : StronglyMeasurable g₂ := hG₂.stronglyMeasurable_mk
  have hc : AEStronglyMeasurable (g₁ ⋆[B] g₂) volume :=
    s₁.aestronglyMeasurable.convolution B s₂.aestronglyMeasurable
  rw [eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul s hc,
    eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul s s₁.aestronglyMeasurable,
    eLpNorm_hsMeasure_eq_eLpNorm_bracket_mul s s₂.aestronglyMeasurable]
  set w₁ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖g₁ η‖ₑ
  set w₂ : E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (bracket η ^ s) * ‖g₂ η‖ₑ
  have m₁ : Measurable w₁ := (measurable_ofReal_bracket s).mul s₁.eNorm
  have m₂ : Measurable w₂ := (measurable_ofReal_bracket s).mul s₂.eNorm
  calc eLpNorm (fun ξ ↦ ENNReal.ofReal (bracket ξ ^ s) * ‖(g₁ ⋆[B] g₂) ξ‖ₑ) 2 volume
      ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ * eLpNorm (fun ξ ↦ (∫⁻ η, ‖g₂ η‖ₑ * w₁ (ξ - η)) +
          ∫⁻ η, ‖g₁ η‖ₑ * w₂ (ξ - η)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _
          ((measurable_ofReal_bracket s).aemeasurable.mul hc.eNorm).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ by
            simpa only [eNorm_eq_self] using enorm_convolution_weight_le B hs s₁ s₂ ξ)
    _ ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ *
          (eLpNorm (fun ξ ↦ ∫⁻ η, ‖g₂ η‖ₑ * w₁ (ξ - η)) 2 volume +
            eLpNorm (fun ξ ↦ ∫⁻ η, ‖g₁ η‖ₑ * w₂ (ξ - η)) 2 volume) := by
        gcongr
        exact eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ * ((∫⁻ η, ‖g₂ η‖ₑ) * eLpNorm w₁ 2 volume +
          (∫⁻ η, ‖g₁ η‖ₑ) * eLpNorm w₂ 2 volume) := by
        gcongr
        · exact eLpNorm_two_lintegral_mul_sub_le s₂.eNorm.aemeasurable m₁.aemeasurable
        · exact eLpNorm_two_lintegral_mul_sub_le s₁.eNorm.aemeasurable m₂.aemeasurable
    _ = _ := by rw [mul_comm (∫⁻ η, ‖g₂ η‖ₑ)]

/-- The convolution of an integrable function with an `L²` function exists almost everywhere. -/
theorem ae_convolutionExistsAt_of_memLp {G₁ : E → F₁} {G₂ : E → F₂} (hG₁ : Integrable G₁)
    (hG₂ : MemLp G₂ 2 volume) : ∀ᵐ ξ, ConvolutionExistsAt G₁ G₂ ξ B volume := by
  set K : E → ℝ≥0∞ := fun η ↦ ‖hG₁.1.mk G₁ η‖ₑ
  set L : E → ℝ≥0∞ := fun η ↦ ‖hG₂.aestronglyMeasurable.mk G₂ η‖ₑ
  have hK : Measurable K := hG₁.1.stronglyMeasurable_mk.eNorm
  have hL : Measurable L := hG₂.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
  have hKi : ∫⁻ η, K η = ∫⁻ η, ‖G₁ η‖ₑ :=
    lintegral_congr_ae (hG₁.1.ae_eq_mk.mono fun η h ↦ by simp only [K, h])
  have hLi : ∫⁻ η, L η ^ 2 = eLpNorm G₂ 2 volume ^ 2 := by
    rw [eLpNorm_two_sq hG₂.aestronglyMeasurable]
    exact lintegral_congr_ae (hG₂.aestronglyMeasurable.ae_eq_mk.mono fun η h ↦ by simp only [L, h])
  have hfin : ∫⁻ ξ, (∫⁻ η, K η * L (ξ - η)) ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_convolution_sq_le hK.aemeasurable hL)
    rw [hKi, hLi]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hG₁.hasFiniteIntegral.ne)
      (ENNReal.pow_ne_top hG₂.eLpNorm_ne_top)
  filter_upwards [ae_lt_top ((measurable_lintegral_mul_sub hK hL).pow_const 2) hfin] with ξ hξ
  refine ⟨hG₁.1.convolution_integrand_snd B hG₂.aestronglyMeasurable ξ, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun η ↦
    (B.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _)) ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top]
  refine ENNReal.mul_lt_top eNorm_lt_top ?_
  have he : ∫⁻ η, ‖G₁ η‖ₑ * ‖G₂ (ξ - η)‖ₑ = ∫⁻ η, K η * L (ξ - η) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hG₁.1.ae_eq_mk, (quasiMeasurePreserving_sub_left_of_right_invariant volume
      ξ).ae_eq_comp hG₂.aestronglyMeasurable.ae_eq_mk] with η h₁ h₂
    simp only [Function.comp_apply] at h₂
    simp only [K, L, h₁, h₂]
  rw [he]
  exact (ENNReal.pow_lt_top_iff.1 hξ).resolve_right two_ne_zero

variable [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃]

/-- **The product–convolution formula**: for integrable `G₁, G₂`,
`𝓕⁻(G₁ ⋆[B] G₂)(x) = B (𝓕⁻G₁(x)) (𝓕⁻G₂(x))`. -/
theorem fourierInv_convolution {G₁ : E → F₁} {G₂ : E → F₂} (hG₁ : Integrable G₁)
    (hG₂ : Integrable G₂) (x : E) :
    𝓕⁻ (G₁ ⋆[B] G₂) x = B (𝓕⁻ G₁ x) (𝓕⁻ G₂ x) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, Real.fourier_bilin_convolution_eq B hG₁ hG₂]

end Convolution

namespace BesselPotentialSpace

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace ℂ F₃] [CompleteSpace F₃]
  (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {s t : ℝ}

/-! ### Wiener norms and continuous representatives -/

section Wiener

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `∫ ‖𝓕u‖ = ∫⁻ ‖𝓕u‖ₑ` for an integrable Fourier transform. -/
theorem ofReal_integral_norm_fourierRep {u : BesselPotentialSpace E F s 2}
    (hu : Integrable (fourierRep u : E → F)) :
    ENNReal.ofReal (∫ ξ, ‖fourierRep u ξ‖) = ∫⁻ ξ, ‖fourierRep u ξ‖ₑ :=
  ofReal_integral_norm_eq_lintegral_eNorm hu

/-- **The Wiener norm**: `‖𝓕u‖_{L¹} ≤ C_{E,s} ‖u‖_{H^s}` for `s > d/2`. -/
theorem integral_norm_fourierRep_le (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : BesselPotentialSpace E F s 2) :
    ∫ ξ, ‖fourierRep u ξ‖ ≤ (sobolevEmbeddingConst E s).toReal * ‖u‖ := by
  have h := lintegral_enorm_fourierRep_le u
  rw [← ofReal_integral_norm_fourierRep (integrable_fourierRep hs u), ← ofReal_norm,
    ← ENNReal.ofReal_toReal (sobolevEmbeddingConst_lt_top hs).ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- For `s ≥ 0`, an element of `H^s` with integrable Fourier transform is the continuous function
`𝓕⁻ (fourierRep u)`: the `L²` function `toL2 u` agrees with it almost everywhere. -/
theorem coeFn_toL2_ae_eq_fourierInv (hs : 0 ≤ s) (u : BesselPotentialSpace E F s 2)
    (hu : Integrable (fourierRep u : E → F)) :
    (toL2 F hs u : E → F) =ᵐ[volume] 𝓕⁻ (fourierRep u : E → F) :=
  ae_eq_of_lp_toTemperedDistribution_eq _ (continuous_fourierInv_of_integrable hu).locallyIntegrable
    fun φ ↦ by rw [coe_toL2, toDistribution_apply_eq_integral u hu]

end Wiener

/-! ### The product with integrable Fourier transforms (`s ≥ 0`) -/

section Tame

omit [CompleteSpace F₃] in
/-- Assume `0 ≤ s`, `(fourierRep u : E → F₁)` is integrable, and `(fourierRep v : E → F₂)` is
integrable. Then `(fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)` belongs to $L^2$ with
respect to `hsMeasure E s`. -/
theorem memLp_convolution_fourierRep (hs : 0 ≤ s) {u : BesselPotentialSpace E F₁ s 2}
    {v : BesselPotentialSpace E F₂ s 2} (hu : Integrable (fourierRep u : E → F₁))
    (hv : Integrable (fourierRep v : E → F₂)) :
    MemLp ((fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)) 2 (hsMeasure E s) := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_convolution_hsMeasure_le B hs hu.aestronglyMeasurable
      hv.aestronglyMeasurable).trans_lt ?_)
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) ?_,
      ENNReal.mul_lt_top ?_ (Lp.eLpNorm_lt_top _)⟩)
  · exact hv.hasFiniteIntegral
  · exact hu.hasFiniteIntegral

/-- The **product** `B(u, v) ∈ H^s(E; F₃)` of `u ∈ H^s(E; F₁)` and `v ∈ H^s(E; F₂)` with integrable
Fourier transforms, `s ≥ 0`: the element with Fourier transform `𝓕u ⋆[B] 𝓕v`
(`fourierRep_bilinMul`); it is the pointwise product `B(u(x), v(x))` (`toDistribution_bilinMul`,
`coeFn_toL2_bilinMul`). -/
def bilinMul (hs : 0 ≤ s) (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ s 2)
    (hu : Integrable (fourierRep u : E → F₁)) (hv : Integrable (fourierRep v : E → F₂)) :
    BesselPotentialSpace E F₃ s 2 :=
  (fourierRepₗᵢ E F₃ s).symm ((memLp_convolution_fourierRep B hs hu hv).toLp _)

variable (hs : 0 ≤ s) {u u' : BesselPotentialSpace E F₁ s 2} {v v' : BesselPotentialSpace E F₂ s 2}
  (hu : Integrable (fourierRep u : E → F₁)) (hv : Integrable (fourierRep v : E → F₂))

/-- `𝓕 B(u, v) = 𝓕u ⋆[B] 𝓕v`. -/
theorem fourierRep_bilinMul :
    (fourierRep (bilinMul B hs u v hu hv) : E → F₃) =ᵐ[volume]
      (fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂) :=
  coeFn_fourierRep_fourierRepₗᵢ_symm_toLp _

/-- The Fourier representative of the product is integrable. -/
theorem integrable_fourierRep_bilinMul :
    Integrable (fourierRep (bilinMul B hs u v hu hv) : E → F₃) :=
  (hu.integrable_convolution B hv).congr (fourierRep_bilinMul B hs hu hv).symm

/-- The continuous representative of `B(u, v)` is the pointwise product of those of `u` and `v`. -/
theorem fourierInv_fourierRep_bilinMul (x : E) :
    𝓕⁻ (fourierRep (bilinMul B hs u v hu hv) : E → F₃) x =
      B (𝓕⁻ (fourierRep u : E → F₁) x) (𝓕⁻ (fourierRep v : E → F₂) x) := by
  rw [fourierInv_congr_ae (fourierRep_bilinMul B hs hu hv), fourierInv_convolution B hu hv]

/-- **`B(u, v)` is the pointwise product** of the continuous functions `𝓕⁻𝓕u` and `𝓕⁻𝓕v`, as a
tempered distribution. -/
theorem toDistribution_bilinMul (φ : 𝓢(E, ℂ)) :
    (bilinMul B hs u v hu hv).toDistribution φ =
      ∫ x, φ x • B (𝓕⁻ (fourierRep u : E → F₁) x) (𝓕⁻ (fourierRep v : E → F₂) x) := by
  rw [toDistribution_apply_eq_integral _ (integrable_fourierRep_bilinMul B hs hu hv)]
  simp only [fourierInv_fourierRep_bilinMul]

/-- **`B(u, v)` is the pointwise product of the `L²` functions** `u` and `v`. -/
theorem coeFn_toL2_bilinMul :
    (toL2 F₃ hs (bilinMul B hs u v hu hv) : E → F₃) =ᵐ[volume]
      fun x ↦ B (toL2 F₁ hs u x) (toL2 F₂ hs v x) := by
  filter_upwards [coeFn_toL2_ae_eq_fourierInv hs _ (integrable_fourierRep_bilinMul B hs hu hv),
    coeFn_toL2_ae_eq_fourierInv hs u hu, coeFn_toL2_ae_eq_fourierInv hs v hv] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, fourierInv_fourierRep_bilinMul]

/-- **The tame product estimate**, `s ≥ 0`:
`‖B(u, v)‖_{H^s} ≤ 2ˢ ‖B‖ (‖u‖_{H^s} ‖𝓕v‖_{L¹} + ‖𝓕u‖_{L¹} ‖v‖_{H^s})`. -/
theorem norm_bilinMul_le :
    ‖bilinMul B hs u v hu hv‖ ≤ 2 ^ s * ‖B‖ *
      (‖u‖ * (∫ ξ, ‖fourierRep v ξ‖) + (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖) := by
  have key : ‖bilinMul B hs u v hu hv‖ₑ ≤ ENNReal.ofReal (2 ^ s) * ‖B‖ₑ *
      (‖u‖ₑ * (∫⁻ ξ, ‖fourierRep v ξ‖ₑ) + (∫⁻ ξ, ‖fourierRep u ξ‖ₑ) * ‖v‖ₑ) := by
    rw [← (fourierRepₗᵢ E F₃ s).eNorm_map, fourierRepₗᵢ_apply, bilinMul,
      fourierRep_fourierRepₗᵢ_symm, Lp.eNorm_toLp, ← (fourierRepₗᵢ E F₁ s).eNorm_map u,
      ← (fourierRepₗᵢ E F₂ s).eNorm_map v, fourierRepₗᵢ_apply, fourierRepₗᵢ_apply,
      Lp.eNorm_def, Lp.eNorm_def]
    exact eLpNorm_convolution_hsMeasure_le B hs hu.aestronglyMeasurable hv.aestronglyMeasurable
  rw [← ofReal_integral_norm_fourierRep hu, ← ofReal_integral_norm_fourierRep hv] at key
  simp only [← ofReal_norm] at key
  have hu0 : 0 ≤ ∫ ξ, ‖fourierRep u ξ‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hv0 : 0 ≤ ∫ ξ, ‖fourierRep v ξ‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hu0,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- `B(u, v)` is determined by its Fourier transform `𝓕u ⋆[B] 𝓕v`. -/
theorem bilinMul_eq_iff {w : BesselPotentialSpace E F₃ s 2} :
    bilinMul B hs u v hu hv = w ↔ (fourierRep w : E → F₃) =ᵐ[volume]
      (fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂) :=
  ⟨fun h ↦ h ▸ fourierRep_bilinMul B hs hu hv,
    fun h ↦ eq_of_fourierRep_ae_eq ((fourierRep_bilinMul B hs hu hv).trans h.symm)⟩

/-- `B(u, v) = B^♭(v, u)`, with `B^♭ = B.flip`. -/
theorem bilinMul_flip : bilinMul B.flip hs v u hv hu = bilinMul B hs u v hu hv := by
  refine (bilinMul_eq_iff B.flip hs hv hu).2 ?_
  rw [convolution_flip]
  exact fourierRep_bilinMul B hs hu hv

/-- If `(fourierRep u' : E → F₁)` is integrable and `(fourierRep (u + u') : E → F₁)` is
integrable, then `bilinMul` preserves addition in the first argument. -/
theorem bilinMul_add_left (hu' : Integrable (fourierRep u' : E → F₁))
    (huu : Integrable (fourierRep (u + u') : E → F₁)) :
    bilinMul B hs (u + u') v huu hv = bilinMul B hs u v hu hv + bilinMul B hs u' v hu' hv := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep (u + u') : E → F₁) ⋆[B] (fourierRep v : E → F₂) =
      ((fourierRep u : E → F₁) + (fourierRep u' : E → F₁)) ⋆[B] (fourierRep v : E → F₂) :=
    convolution_congr B (fourierRep_add u u') (ae_eq_refl _)
  filter_upwards [fourierRep_bilinMul B hs huu hv, fourierRep_add (bilinMul B hs u v hu hv)
      (bilinMul B hs u' v hu' hv), fourierRep_bilinMul B hs hu hv, fourierRep_bilinMul B hs hu' hv,
    hu.ae_convolution_exists B hv, hu'.ae_convolution_exists B hv] with ξ h₁ h₂ h₃ h₄ e₁ e₂
  rw [h₁, h₂, h₃, h₄, hc, e₁.add_distrib e₂]

/-- If `(fourierRep v' : E → F₂)` is integrable and `(fourierRep (v + v') : E → F₂)` is
integrable, then `bilinMul` preserves addition in the second argument. -/
theorem bilinMul_add_right (hv' : Integrable (fourierRep v' : E → F₂))
    (hvv : Integrable (fourierRep (v + v') : E → F₂)) :
    bilinMul B hs u (v + v') hu hvv = bilinMul B hs u v hu hv + bilinMul B hs u v' hu hv' := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep u : E → F₁) ⋆[B] (fourierRep (v + v') : E → F₂) =
      (fourierRep u : E → F₁) ⋆[B] ((fourierRep v : E → F₂) + (fourierRep v' : E → F₂)) :=
    convolution_congr B (ae_eq_refl _) (fourierRep_add v v')
  filter_upwards [fourierRep_bilinMul B hs hu hvv, fourierRep_add (bilinMul B hs u v hu hv)
      (bilinMul B hs u v' hu hv'), fourierRep_bilinMul B hs hu hv, fourierRep_bilinMul B hs hu hv',
    hu.ae_convolution_exists B hv, hu.ae_convolution_exists B hv'] with ξ h₁ h₂ h₃ h₄ e₁ e₂
  rw [h₁, h₂, h₃, h₄, hc, e₁.distrib_add e₂]

/-- If `(fourierRep (c • u) : E → F₁)` is integrable, then `bilinMul` preserves scalar
multiplication in the first argument. -/
theorem bilinMul_smul_left (c : ℂ) (hcu : Integrable (fourierRep (c • u) : E → F₁)) :
    bilinMul B hs (c • u) v hcu hv = c • bilinMul B hs u v hu hv := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep (c • u) : E → F₁) ⋆[B] (fourierRep v : E → F₂) =
      (c • (fourierRep u : E → F₁)) ⋆[B] (fourierRep v : E → F₂) :=
    convolution_congr B (fourierRep_smul c u) (ae_eq_refl _)
  filter_upwards [fourierRep_bilinMul B hs hcu hv, fourierRep_smul c (bilinMul B hs u v hu hv),
    fourierRep_bilinMul B hs hu hv] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, hc, smul_convolution, Pi.smul_apply]

/-- If `(fourierRep (c • v) : E → F₂)` is integrable, then `bilinMul` preserves scalar
multiplication in the second argument. -/
theorem bilinMul_smul_right (c : ℂ) (hcv : Integrable (fourierRep (c • v) : E → F₂)) :
    bilinMul B hs u (c • v) hu hcv = c • bilinMul B hs u v hu hv := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep u : E → F₁) ⋆[B] (fourierRep (c • v) : E → F₂) =
      (fourierRep u : E → F₁) ⋆[B] (c • (fourierRep v : E → F₂)) :=
    convolution_congr B (ae_eq_refl _) (fourierRep_smul c v)
  filter_upwards [fourierRep_bilinMul B hs hu hcv, fourierRep_smul c (bilinMul B hs u v hu hv),
    fourierRep_bilinMul B hs hu hv] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, hc, convolution_smul, Pi.smul_apply]

end Tame

/-! ### `H^s` is an algebra for `s > d/2` -/

section Algebra

variable (hs : (Module.finrank ℝ E : ℝ) < 2 * s)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hs in
/-- `s` is nonnegative. -/
theorem nonneg_of_finrank_lt : 0 ≤ s := by
  have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  linarith

/-- The product estimate for `s > d/2`:
`‖B(u, v)‖_{H^s} ≤ 2^{s+1} ‖B‖ C_{E,s} ‖u‖_{H^s} ‖v‖_{H^s}`. -/
theorem norm_bilinMul_le_of_finrank_lt (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    ‖bilinMul B (nonneg_of_finrank_lt hs) u v (integrable_fourierRep hs u)
        (integrable_fourierRep hs v)‖ ≤
      2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal * ‖u‖ * ‖v‖ := by
  refine (norm_bilinMul_le B _ _ _).trans ?_
  have hu := integral_norm_fourierRep_le hs u
  have hv := integral_norm_fourierRep_le hs v
  calc 2 ^ s * ‖B‖ * (‖u‖ * (∫ ξ, ‖fourierRep v ξ‖) + (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖)
      ≤ 2 ^ s * ‖B‖ * (‖u‖ * ((sobolevEmbeddingConst E s).toReal * ‖v‖) +
          (sobolevEmbeddingConst E s).toReal * ‖u‖ * ‖v‖) := by gcongr
    _ = 2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal * ‖u‖ * ‖v‖ := by
        rw [Real.rpow_add_one two_ne_zero]; ring

/-- The bilinear product on `H^s`, `s > n/2`, as a plain function. -/
private def bilinMulFun (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) : BesselPotentialSpace E F₃ s 2 :=
  bilinMul B (nonneg_of_finrank_lt hs) u v (integrable_fourierRep hs u) (integrable_fourierRep hs v)

/-- The product is additive in the first factor. -/
private theorem bilinMulFun_add_left (u u' : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    bilinMulFun B hs (u + u') v = bilinMulFun B hs u v + bilinMulFun B hs u' v :=
  bilinMul_add_left B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) (integrable_fourierRep hs u') (integrable_fourierRep hs _)

/-- The product is homogeneous in the first factor. -/
private theorem bilinMulFun_smul_left (c : ℂ) (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    bilinMulFun B hs (c • u) v = c • bilinMulFun B hs u v :=
  bilinMul_smul_left B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) c (integrable_fourierRep hs _)

/-- The product is additive in the second factor. -/
private theorem bilinMulFun_add_right (u : BesselPotentialSpace E F₁ s 2)
    (v v' : BesselPotentialSpace E F₂ s 2) :
    bilinMulFun B hs u (v + v') = bilinMulFun B hs u v + bilinMulFun B hs u v' :=
  bilinMul_add_right B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) (integrable_fourierRep hs v') (integrable_fourierRep hs _)

/-- The product is homogeneous in the second factor. -/
private theorem bilinMulFun_smul_right (c : ℂ) (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    bilinMulFun B hs u (c • v) = c • bilinMulFun B hs u v :=
  bilinMul_smul_right B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) c (integrable_fourierRep hs _)

/-- The bilinear product on `H^s`, `s > n/2`, as a bilinear map. -/
private def bilinMulₗ :
    BesselPotentialSpace E F₁ s 2 →ₗ[ℂ] BesselPotentialSpace E F₂ s 2 →ₗ[ℂ]
      BesselPotentialSpace E F₃ s 2 :=
  LinearMap.mk₂ ℂ (bilinMulFun B hs)
    (bilinMulFun_add_left B hs) (bilinMulFun_smul_left B hs)
    (bilinMulFun_add_right B hs) (bilinMulFun_smul_right B hs)

/-- Bound for the bilinear product on `H^s` with the Sobolev embedding constant. -/
private theorem norm_bilinMulₗ_le (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    ‖bilinMulₗ B hs u v‖ ≤
      2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal * ‖u‖ * ‖v‖ :=
  norm_bilinMul_le_of_finrank_lt B hs u v

/-- **The product `H^s × H^s → H^s` for `s > d/2`**, as a continuous bilinear map, of norm at most
`2^{s+1} ‖B‖ C_{E,s}` (`norm_bilinMulCLM_apply_le`). -/
def bilinMulCLM :
    BesselPotentialSpace E F₁ s 2 →L[ℂ] BesselPotentialSpace E F₂ s 2 →L[ℂ]
      BesselPotentialSpace E F₃ s 2 :=
  (bilinMulₗ B hs).mkContinuous₂ (2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal)
    (norm_bilinMulₗ_le B hs)

/-- The continuous bilinear product has the same values as `bilinMul`. -/
theorem bilinMulCLM_apply (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ s 2) :
    bilinMulCLM B hs u v = bilinMul B (nonneg_of_finrank_lt hs) u v (integrable_fourierRep hs u)
      (integrable_fourierRep hs v) :=
  rfl

/-- `𝓕 B(u, v) = 𝓕u ⋆[B] 𝓕v`. -/
theorem fourierRep_bilinMulCLM (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    (fourierRep (bilinMulCLM B hs u v) : E → F₃) =ᵐ[volume]
      (fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂) :=
  fourierRep_bilinMul B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v)

/-- **`H^s` is an algebra for `s > d/2`**:
`‖B(u, v)‖_{H^s} ≤ 2^{s+1} ‖B‖ C_{E,s} ‖u‖_{H^s} ‖v‖_{H^s}`. -/
theorem norm_bilinMulCLM_apply_le (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) :
    ‖bilinMulCLM B hs u v‖ ≤
      2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal * ‖u‖ * ‖v‖ :=
  norm_bilinMul_le_of_finrank_lt B hs u v

/-- The operator norm of the bilinear product on `H^s`. -/
theorem opNorm_bilinMulCLM_le :
    ‖bilinMulCLM (E := E) B hs‖ ≤ 2 ^ (s + 1) * ‖B‖ * (sobolevEmbeddingConst E s).toReal :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- **The product is the pointwise product of the continuous representatives** (the Sobolev
embedding `toZeroAtInfty`). -/
theorem toZeroAtInfty_bilinMulCLM (u : BesselPotentialSpace E F₁ s 2)
    (v : BesselPotentialSpace E F₂ s 2) (x : E) :
    toZeroAtInfty F₃ hs (bilinMulCLM B hs u v) x =
      B (toZeroAtInfty F₁ hs u x) (toZeroAtInfty F₂ hs v x) := by
  simp only [toZeroAtInfty_apply]
  exact fourierInv_fourierRep_bilinMul B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v) x

/-- The product is symmetric under exchanging the factors and flipping `B`. -/
theorem bilinMulCLM_flip (u : BesselPotentialSpace E F₁ s 2) (v : BesselPotentialSpace E F₂ s 2) :
    bilinMulCLM B.flip hs v u = bilinMulCLM B hs u v :=
  bilinMul_flip B (nonneg_of_finrank_lt hs) (integrable_fourierRep hs u)
    (integrable_fourierRep hs v)

end Algebra

/-! ### Multiplication on `H⁰ = L²` -/

section L2

variable {u : BesselPotentialSpace E F₁ t 2} (hu : Integrable (fourierRep u : E → F₁))

/-- `(fourierRep v : E → F)` belongs to $L^2$ with respect to `volume`. -/
theorem memLp_fourierRep_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (v : BesselPotentialSpace E F 0 2) :
    MemLp (fourierRep v : E → F) 2 volume := by
  rw [← hsMeasure_zero]; exact Lp.memLp _

omit [CompleteSpace F₃] in
include hu in
/-- `(fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)` belongs to $L^2$ with respect to
`hsMeasure E 0`. -/
theorem memLp_convolution_fourierRep_zero (v : BesselPotentialSpace E F₂ 0 2) :
    MemLp ((fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)) 2 (hsMeasure E 0) := by
  refine (congrArg (fun μ : Measure E ↦ MemLp ((fourierRep u : E → F₁) ⋆[B]
    (fourierRep v : E → F₂)) 2 μ) hsMeasure_zero).mpr ?_
  have hv := memLp_fourierRep_zero v
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_convolution_le B hu.aestronglyMeasurable hv.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hu.hasFiniteIntegral)
        hv.eLpNorm_lt_top))

omit [CompleteSpace F₃] in
include hu in
/-- The $L^2$ seminorm of `(fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)` for `hsMeasure E
0` is bounded above by the nonnegative extended-real value of `‖B‖ * (∫ ξ, ‖fourierRep u ξ‖) *
‖v‖`. -/
private theorem eLpNorm_convolution_fourierRep_zero_le (v : BesselPotentialSpace E F₂ 0 2) :
    eLpNorm ((fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂)) 2 (hsMeasure E 0) ≤
      ENNReal.ofReal (‖B‖ * (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖) := by
  rw [congrArg (fun μ : Measure E ↦ eLpNorm ((fourierRep u : E → F₁) ⋆[B]
    (fourierRep v : E → F₂)) 2 μ) hsMeasure_zero]
  refine (eLpNorm_convolution_le B hu.aestronglyMeasurable
    (memLp_fourierRep_zero v).aestronglyMeasurable).trans_eq ?_
  have hv : eLpNorm (fourierRep v : E → F₂) 2 volume = ENNReal.ofReal ‖v‖ := by
    rw [← congrArg (fun μ : Measure E ↦ eLpNorm (fourierRep v : E → F₂) 2 μ) hsMeasure_zero,
      ← Lp.eNorm_def, ← fourierRepₗᵢ_apply, (fourierRepₗᵢ E F₂ 0).eNorm_map v, ofReal_norm]
  rw [hv, ← ofReal_integral_norm_fourierRep hu, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

/-- The product with a fixed factor `u` on `L²`, as a plain function. -/
private def bilinMulL2Fun (v : BesselPotentialSpace E F₂ 0 2) : BesselPotentialSpace E F₃ 0 2 :=
  (fourierRepₗᵢ E F₃ 0).symm ((memLp_convolution_fourierRep_zero B hu v).toLp _)

/-- The product with a fixed factor on `L²` is additive. -/
private theorem bilinMulL2Fun_add (v v' : BesselPotentialSpace E F₂ 0 2) :
    bilinMulL2Fun B hu (v + v') = bilinMulL2Fun B hu v + bilinMulL2Fun B hu v' := by
  unfold bilinMulL2Fun
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep u : E → F₁) ⋆[B] (fourierRep (v + v') : E → F₂) =
      (fourierRep u : E → F₁) ⋆[B] ((fourierRep v : E → F₂) + (fourierRep v' : E → F₂)) :=
    convolution_congr B (ae_eq_refl _) (fourierRep_add v v')
  filter_upwards [coeFn_fourierRep_fourierRepₗᵢ_symm_toLp
      (memLp_convolution_fourierRep_zero B hu (v + v')),
    fourierRep_add ((fourierRepₗᵢ E F₃ 0).symm
      ((memLp_convolution_fourierRep_zero B hu v).toLp _))
      ((fourierRepₗᵢ E F₃ 0).symm ((memLp_convolution_fourierRep_zero B hu v').toLp _)),
    coeFn_fourierRep_fourierRepₗᵢ_symm_toLp (memLp_convolution_fourierRep_zero B hu v),
    coeFn_fourierRep_fourierRepₗᵢ_symm_toLp (memLp_convolution_fourierRep_zero B hu v'),
    ae_convolutionExistsAt_of_memLp B hu (memLp_fourierRep_zero v),
    ae_convolutionExistsAt_of_memLp B hu (memLp_fourierRep_zero v')]
    with ξ h₁ h₂ h₃ h₄ e₁ e₂
  rw [h₁, h₂, h₃, h₄, hc, e₁.distrib_add e₂]

/-- The product with a fixed factor on `L²` is homogeneous. -/
private theorem bilinMulL2Fun_smul (c : ℂ) (v : BesselPotentialSpace E F₂ 0 2) :
    bilinMulL2Fun B hu (c • v) = c • bilinMulL2Fun B hu v := by
  unfold bilinMulL2Fun
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep u : E → F₁) ⋆[B] (fourierRep (c • v) : E → F₂) =
      (fourierRep u : E → F₁) ⋆[B] (c • (fourierRep v : E → F₂)) :=
    convolution_congr B (ae_eq_refl _) (fourierRep_smul c v)
  filter_upwards [coeFn_fourierRep_fourierRepₗᵢ_symm_toLp
      (memLp_convolution_fourierRep_zero B hu (c • v)),
    fourierRep_smul c ((fourierRepₗᵢ E F₃ 0).symm
      ((memLp_convolution_fourierRep_zero B hu v).toLp _)),
    coeFn_fourierRep_fourierRepₗᵢ_symm_toLp (memLp_convolution_fourierRep_zero B hu v)]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, hc, convolution_smul, Pi.smul_apply]

/-- Multiplication by `u` on `H⁰ = L²`, as a linear map. -/
private def bilinMulL2ₗ : BesselPotentialSpace E F₂ 0 2 →ₗ[ℂ] BesselPotentialSpace E F₃ 0 2 where
  toFun := bilinMulL2Fun B hu
  map_add' := bilinMulL2Fun_add B hu
  map_smul' := bilinMulL2Fun_smul B hu

/-- The norm of `bilinMulL2ₗ B hu v` is bounded above by `‖B‖ * (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖`. -/
private theorem norm_bilinMulL2ₗ_le (v : BesselPotentialSpace E F₂ 0 2) :
    ‖bilinMulL2ₗ B hu v‖ ≤ ‖B‖ * (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖ := by
  change ‖(fourierRepₗᵢ E F₃ 0).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNorm_convolution_fourierRep_zero_le B hu v)

/-- **Multiplication on `H⁰ = L²`** by `u ∈ H^t(E; F₁)` with integrable Fourier transform:
`v ↦ B(u, v)`, `L²(E; F₂) →L[ℂ] L²(E; F₃)` (as `H⁰`), with `𝓕 B(u, v) = 𝓕u ⋆[B] 𝓕v`
(`fourierRep_bilinMulL2`) and `‖B(u, v)‖_{L²} ≤ ‖B‖ ‖𝓕u‖_{L¹} ‖v‖_{L²}`
(`norm_bilinMulL2_apply_le`). -/
def bilinMulL2 : BesselPotentialSpace E F₂ 0 2 →L[ℂ] BesselPotentialSpace E F₃ 0 2 :=
  (bilinMulL2ₗ B hu).mkContinuous (‖B‖ * ∫ ξ, ‖fourierRep u ξ‖) (norm_bilinMulL2ₗ_le B hu)

/-- `𝓕 B(u, v) = 𝓕u ⋆[B] 𝓕v`. -/
theorem fourierRep_bilinMulL2 (v : BesselPotentialSpace E F₂ 0 2) :
    (fourierRep (bilinMulL2 B hu v) : E → F₃) =ᵐ[volume]
      (fourierRep u : E → F₁) ⋆[B] (fourierRep v : E → F₂) :=
  coeFn_fourierRep_fourierRepₗᵢ_symm_toLp _

/-- `‖B(u, v)‖_{L²} ≤ ‖B‖ ‖𝓕u‖_{L¹} ‖v‖_{L²}`. -/
theorem norm_bilinMulL2_apply_le (v : BesselPotentialSpace E F₂ 0 2) :
    ‖bilinMulL2 B hu v‖ ≤ ‖B‖ * (∫ ξ, ‖fourierRep u ξ‖) * ‖v‖ :=
  norm_bilinMulL2ₗ_le B hu v

end L2

/-! ### Linearity of the multiplication on `H⁰ = L²` in the multiplier -/

section L2Left

variable {u u' : BesselPotentialSpace E F₁ t 2} (hu : Integrable (fourierRep u : E → F₁))
  (v : BesselPotentialSpace E F₂ 0 2)

include hu in
/-- If `(fourierRep u' : E → F₁)` is integrable and `(fourierRep (u + u') : E → F₁)` is
integrable, then `bilinMulL2 B huu v` equals `bilinMulL2 B hu v + bilinMulL2 B hu' v`. -/
theorem bilinMulL2_add_left (hu' : Integrable (fourierRep u' : E → F₁))
    (huu : Integrable (fourierRep (u + u') : E → F₁)) :
    bilinMulL2 B huu v = bilinMulL2 B hu v + bilinMulL2 B hu' v := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep (u + u') : E → F₁) ⋆[B] (fourierRep v : E → F₂) =
      ((fourierRep u : E → F₁) + (fourierRep u' : E → F₁)) ⋆[B] (fourierRep v : E → F₂) :=
    convolution_congr B (fourierRep_add u u') (ae_eq_refl _)
  filter_upwards [fourierRep_bilinMulL2 B huu v,
    fourierRep_add (bilinMulL2 B hu v) (bilinMulL2 B hu' v), fourierRep_bilinMulL2 B hu v,
    fourierRep_bilinMulL2 B hu' v, ae_convolutionExistsAt_of_memLp B hu (memLp_fourierRep_zero v),
    ae_convolutionExistsAt_of_memLp B hu' (memLp_fourierRep_zero v)] with ξ h₁ h₂ h₃ h₄ e₁ e₂
  rw [h₁, h₂, h₃, h₄, hc, e₁.add_distrib e₂]

include hu in
/-- If `(fourierRep (c • u) : E → F₁)` is integrable, then `bilinMulL2 B hcu v` equals `c •
bilinMulL2 B hu v`. -/
theorem bilinMulL2_smul_left (c : ℂ) (hcu : Integrable (fourierRep (c • u) : E → F₁)) :
    bilinMulL2 B hcu v = c • bilinMulL2 B hu v := by
  refine eq_of_fourierRep_ae_eq ?_
  have hc : (fourierRep (c • u) : E → F₁) ⋆[B] (fourierRep v : E → F₂) =
      (c • (fourierRep u : E → F₁)) ⋆[B] (fourierRep v : E → F₂) :=
    convolution_congr B (fourierRep_smul c u) (ae_eq_refl _)
  filter_upwards [fourierRep_bilinMulL2 B hcu v, fourierRep_smul c (bilinMulL2 B hu v),
    fourierRep_bilinMulL2 B hu v] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, hc, smul_convolution, Pi.smul_apply]

end L2Left

/-! ### Scalar multipliers: comparison with `smulLeftFourierInv` -/

section Scalar

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {u : BesselPotentialSpace E ℂ t 2} (hu : Integrable (fourierRep u : E → ℂ))

include hu in
/-- The weight of order `0` does not affect the integrability of the Fourier representative. -/
private theorem integrable_weight_zero :
    Integrable fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖fourierRep u ζ‖ := by
  simpa using hu.norm

/-- For a scalar `u`, multiplication by `u` on `L²` (`bilinMulL2` with `B = lsmul ℂ ℂ`) is the
multiplication operator `smulLeftFourierInv` by `𝓕⁻𝓕u` of
`Sobolev/Bessel/Products/Multiplication.lean` (case `s = a = 0`). -/
theorem bilinMulL2_lsmul_eq_smulLeftFourierInv :
    bilinMulL2 (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) hu =
      smulLeftFourierInv (by simp) hu (integrable_weight_zero hu) := by
  refine smulLeftFourierInv_unique _ hu _ _ fun f ↦ eq_of_fourierRep_ae_eq ?_
  filter_upwards [fourierRep_bilinMulL2 (ContinuousLinearMap.lsmul ℂ ℂ) hu (ofSchwartz f),
    coeFn_fourierRep_ofMemSobolev_of_integrable (integrable_fourierInv_smul hu f.integrable)
      (lintegral_fourier_fourierInv_smul_lt_top (by simp) hu (integrable_weight_zero hu)
        f.integrable (lintegral_fourier_schwartz_lt_top 0 f))] with ξ h₁ h₂
  rw [h₁, h₂, fourier_fourierInv_smul_eq_integral hu f.integrable, convolution_lsmul]
  refine integral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume ξ).ae_eq_comp
    (coeFn_fourierRep_ofSchwartz (s := 0) f)] with ζ hζ
  simp only [Function.comp_apply] at hζ
  rw [hζ, SchwartzMap.fourier_coe]

/-- For a scalar `u`, `B(u, v) = u v` is the pointwise product of the `L²` function `v` with the
bounded continuous function `𝓕⁻𝓕u`. -/
theorem coeFn_toL2_bilinMulL2_lsmul (v : BesselPotentialSpace E F 0 2) :
    (toL2 F le_rfl (bilinMulL2 (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F) hu v) :
      E → F) =ᵐ[volume] fun x ↦ 𝓕⁻ (fourierRep u : E → ℂ) x • toL2 F le_rfl v x := by
  rw [bilinMulL2_lsmul_eq_smulLeftFourierInv]
  exact coeFn_toL2_smulLeftFourierInv _ hu _ le_rfl v

end Scalar

end BesselPotentialSpace

end PDEResLib

import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Fourier.Basic
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Fractional.Space

/-!
# `W^{s,2}(E; F) ≃ H^s(E; F)`: the bundled spaces

Let `E` be a finite-dimensional real inner-product space with Lebesgue measure, `n = dim E`, and
`F` a complex Hilbert space. For every real `s ≥ 0`, `s = k + σ` with `k = ⌊s⌋₊` and
`σ = Int.fract s`, the fractional Sobolev space `W^{s,2}(E; F)`
(`PDEResLib.WspSpace volume ⊤ 2 s F`, weak derivatives and the Gagliardo seminorm) and the Bessel
potential space `H^s(E; F)`
(`PDEResLib.BesselPotentialSpace E F s 2`, built on Mathlib's `MemSobolev s 2`) consist of the same
`L²` functions (`memWsp_two_iff_memSobolev`, `Sobolev/Fractional/Fourier/Basic.lean`). This file
bundles that identity into a continuous linear equivalence with explicit norm bounds. `H^s` is only
defined through `MemSobolev`; nothing here defines a second space.

## Main definitions

* `WspSpace.equivBesselPotentialSpace F hs : W^{s,2}(E; F) ≃L[ℝ] H^s(E; F)` for `hs : 0 ≤ s`, the
  identity on the underlying `L²` functions (`WspSpace.toDistribution_equivBesselPotentialSpace`).

## Main results

With `c = (fracFourierConst n σ).toReal` (the constant of `homogeneousWspENorm_two_eq`):

* `WspSpace.norm_equivBesselPotentialSpace_le`:
  `‖u‖_{H^s} ≤ (2^s max(1, (c (2π)^{2k})⁻¹))^{1/2} ‖u‖_{W^{s,2}}`;
* `WspSpace.norm_le_norm_equivBesselPotentialSpace`:
  `‖u‖_{W^{s,2}} ≤ (2π)^k (1 + c)^{1/2} ‖u‖_{H^s}`.

For integer `s` the factor `c` only weakens the bounds; the sharp integer constants are those of
`WkpSpace.equivBesselPotentialSpace` (`Sobolev/Bessel/Identification/IntegerOrder.lean`),
`(√2)^k` and `(2π)^k`, which the proofs recover
(`WspSpace.norm_equivBesselPotentialSpace_le_of_fract_eq_zero`).

## Implementation notes

* The scalar field is `ℝ`: `W^{s,2}(E; F)` is a real space (its seminorm involves the real
  multilinear maps `D^k u`), `H^s(E; F)` a complex one. This mirrors
  `WkpSpace.equivBesselPotentialSpace`.
* The norm bounds are proved on the Fourier side: for noninteger `s`,
  `‖u‖²_{W^{s,2}} = ‖u‖²_{W^{k,2}} + c (2π)^{2k} ‖u‖²_{Ḣˢ}` (`MemWkp.homogeneousWspENorm_two_eq`),
  `‖u‖²_{H^s} ≤ 2^s (‖u‖²_{L²} + ‖u‖²_{Ḣˢ})` (`BesselPotentialSpace.enorm_sq_le`), and
  `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^k} ≤ (2π)^k ‖u‖_{H^s}`. If `E` is trivial, `c = 0` and
  `‖u‖_{Ḣˢ} = 0` (`s > 0`).
-/

open MeasureTheory TopologicalSpace TemperedDistribution
open scoped ENNReal SchwartzMap Real

noncomputable section

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ}

namespace WspSpace

/-- The `L²` class of `u ∈ W^{s,2}(E; F)` for Lebesgue measure, as a linear map. -/
private def toL2ₗ : WspSpace (volume : Measure E) ⊤ 2 s F →ₗ[ℝ] Lp F 2 (volume : Measure E) where
  toFun u := u.memWsp.memWkp.memLp_top.toLp u
  map_add' u v := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (Lp.coeFn_add u.toLp v.toLp))
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (Lp.coeFn_smul c u.toLp))

/-- The map to `L²` takes an element of `W^{s,2}` to its class in `L²`. -/
private theorem toL2ₗ_apply (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    toL2ₗ u = u.memWsp.memWkp.memLp_top.toLp u :=
  rfl

/-- An element of `W^{s,2}` of the whole space is in the Fourier-side space `H^s`. -/
private theorem memSobolev_toL2ₗ (hs : 0 ≤ s) (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    MemSobolev s 2 (toL2ₗ u : 𝓢'(E, F)) :=
  (memWsp_two_iff_memSobolev hs u.memWsp.memWkp.memLp_top).1 u.memWsp

/-- The `L²` function of an element of `H^s`, `s ≥ 0`, is in `W^{s,2}`. -/
private theorem memWsp_toL2 (hs : 0 ≤ s) (w : BesselPotentialSpace E F s 2) :
    MemWsp (volume : Measure E) ⊤ 2 s (BesselPotentialSpace.toL2 F hs w) :=
  (memWsp_two_iff_memSobolev hs (Lp.memLp _)).2 <| by
    rw [Lp.toLp_coeFn, BesselPotentialSpace.coe_toL2]
    exact w.memSobolev

/-- `W^{s,2}(E; F) ≃ H^s(E; F)` as a linear equivalence. -/
private def equivₗ (hs : 0 ≤ s) :
    WspSpace (volume : Measure E) ⊤ 2 s F ≃ₗ[ℝ] BesselPotentialSpace E F s 2 where
  toFun u := BesselPotentialSpace.ofMemSobolev (memSobolev_toL2ₗ hs u)
  invFun w := ofMemWsp (memWsp_toL2 hs w)
  map_add' u v := BesselPotentialSpace.ext <| by
    rw [BesselPotentialSpace.toDistribution_add, BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev, map_add, coe_lp_add]
  map_smul' c u := BesselPotentialSpace.ext <| by
    have h2 : (c • toL2ₗ u : Lp F 2 (volume : Measure E)) = (c : ℂ) • toL2ₗ u := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_smul c (toL2ₗ u), Lp.coeFn_smul (c : ℂ) (toL2ₗ u)] with x h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
    rw [RingHom.id_apply, ← Complex.coe_smul, BesselPotentialSpace.toDistribution_smul,
      BesselPotentialSpace.toDistribution_ofMemSobolev,
      BesselPotentialSpace.toDistribution_ofMemSobolev, map_smul, h2, coe_lp_smul]
  left_inv u := by
    refine ext (Lp.ext ?_)
    have h1 : BesselPotentialSpace.toL2 F hs
        (BesselPotentialSpace.ofMemSobolev (memSobolev_toL2ₗ hs u)) = toL2ₗ u :=
      BesselPotentialSpace.toL2_ofMemSobolev hs _
    refine (coeFn_ofMemWsp _).trans ?_
    rw [h1, toL2ₗ_apply]
    exact ae_restrict_of_ae u.memWsp.memWkp.memLp_top.coeFn_toLp
  right_inv w := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistribution_ofMemSobolev, ← BesselPotentialSpace.coe_toL2 hs w]
    congr 1
    rw [toL2ₗ_apply, ← Lp.toLp_coeFn (BesselPotentialSpace.toL2 F hs w) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ (ae_of_ae_restrict_top (coeFn_ofMemWsp (memWsp_toL2 hs w)))

/-- The equivalence between `W^{s,2}` and `H^s` does not change the underlying distribution. -/
private theorem toDistribution_equivₗ (hs : 0 ≤ s) (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    (equivₗ hs u).toDistribution = (toL2ₗ u : 𝓢'(E, F)) :=
  BesselPotentialSpace.toDistribution_ofMemSobolev _

/-! ### The three pieces of the norm -/

/-- `‖u‖_{L²} ≤ ‖u‖_{W^{k,2}}`. -/
private theorem enorm_toL2ₗ_le (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖toL2ₗ u‖ₑ ≤ ‖u.toWkpSpace‖ₑ := by
  have h : ‖toL2ₗ u‖ₑ = ‖u.toWkpSpace.toLp‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, toL2ₗ_apply, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    exact congrArg (fun ν ↦ eLpNorm (u : E → F) 2 ν) (restrict_top_eq _).symm
  rw [h, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (WkpSpace.norm_toLp_le _)

/-- `‖u‖_{W^{k,2}} ≤ (2π)^k ‖u‖_{H^s}`, `k = ⌊s⌋₊`. -/
private theorem norm_toWkpSpace_le_equivₗ (hs : 0 ≤ s) (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖u.toWkpSpace‖ ≤ (2 * π) ^ ⌊s⌋₊ * ‖equivₗ hs u‖ := by
  have h : WkpSpace.equivBesselPotentialSpace F ⌊s⌋₊ u.toWkpSpace =
      BesselPotentialSpace.inclusion F (Nat.floor_le hs) (equivₗ hs u) :=
    BesselPotentialSpace.ext <| by
      rw [BesselPotentialSpace.toDistribution_inclusion, toDistribution_equivₗ,
        WkpSpace.toDistribution_equivBesselPotentialSpace]
      rfl
  refine (WkpSpace.norm_le_norm_equivBesselPotentialSpace _).trans ?_
  rw [h]
  gcongr
  exact BesselPotentialSpace.norm_inclusion_apply_le _ _

/-- For noninteger `s`, `[D^k u]_{W^{σ,2}} = c^{1/2} (2π)^k ‖u‖_{Ḣˢ}`. -/
private theorem enorm_fracDiffQuotLp_eq (hs : 0 ≤ s) (hσ : Int.fract s ≠ 0)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖u.fracDiffQuotLp‖ₑ = fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) * homogeneousSobolevENorm s (toL2ₗ u : 𝓢'(E, F)) := by
  rw [enorm_fracDiffQuotLp hσ, homogeneousWspENorm_two_eq hs hσ u.memWsp.memWkp.memLp_top]
  rfl

/-! ### The norm bounds -/

/-- `‖u‖_{W^{s,2}} ≤ (2π)^k (1 + c)^{1/2} ‖u‖_{H^s}`. -/
private theorem norm_le_norm_equivₗ (hs : 0 ≤ s) (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖u‖ ≤ (2 * π) ^ ⌊s⌋₊ * √(1 + (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal) *
      ‖equivₗ hs u‖ := by
  set c := (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have ha := norm_toWkpSpace_le_equivₗ hs u
  have hb : ‖u.fracDiffQuotLp‖ ≤ √c * (2 * π) ^ ⌊s⌋₊ * ‖equivₗ hs u‖ := by
    by_cases hσ : Int.fract s = 0
    · rw [fracDiffQuotLp_of_fract_eq_zero hσ, norm_zero]
      positivity
    have hσ1 := Int.fract_lt_one s
    have hσ0 := (Int.fract_nonneg s).lt_of_ne' hσ
    have hle : ‖u.fracDiffQuotLp‖ₑ ≤
        fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) * ‖equivₗ hs u‖ₑ := by
      rw [enorm_fracDiffQuotLp_eq hs hσ, ← toDistribution_equivₗ hs]
      gcongr
      exact BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs le_rfl _
    have hfin : fracFourierConst (Module.finrank ℝ E) (Int.fract s) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal ((2 * π) ^ ⌊s⌋₊) * ‖equivₗ hs u‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (fracFourierConst_ne_top _ hσ0 hσ1)) ENNReal.ofReal_ne_top) eNorm_ne_top
    have h := ENNReal.toReal_mono hfin hle
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), toReal_eNorm, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
  have key : ‖u‖ ^ 2 ≤ ((2 * π) ^ ⌊s⌋₊ * √(1 + c) * ‖equivₗ hs u‖) ^ 2 := by
    rw [norm_sq_eq_add, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hc0] at h2
    rw [mul_pow] at h1
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key

/-- `‖u‖²_{H^s} ≤ 2^s ‖u‖²_{W^{s,2}}` for integer `s` (the constant of `W^{k,2} ≃ H^k`). -/
private theorem norm_equivₗ_sq_le_of_fract_eq_zero (hs : 0 ≤ s) (hσ : Int.fract s = 0)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) : ‖equivₗ hs u‖ ^ 2 ≤ 2 ^ s * ‖u‖ ^ 2 := by
  have hk : (⌊s⌋₊ : ℝ) = s := by
    rw [natCast_floor_eq_intCast_floor hs, ← Int.self_sub_fract, hσ, sub_zero]
  set v := WkpSpace.equivBesselPotentialSpace F ⌊s⌋₊ u.toWkpSpace
  have he : ‖equivₗ hs u‖ = ‖v‖ := by
    have h : ENNReal.ofReal (‖equivₗ hs u‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [WkpSpace.ofReal_norm_equivBesselPotentialSpace_sq, ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, equivₗ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        BesselPotentialSpace.enorm_sq_ofMemSobolev_lp]
      refine lintegral_congr fun ξ ↦ ?_
      rw [← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) ⌊s⌋₊, hk]
      rfl
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (WkpSpace.norm_equivBesselPotentialSpace_le u.toWkpSpace) 2
  have h2 : (2 : ℝ) ^ ⌊s⌋₊ = 2 ^ s := by rw [← Real.rpow_natCast, hk]
  rwa [← he, mul_pow, ← pow_mul, mul_comm (⌊s⌋₊) 2, pow_mul, Real.sq_sqrt zero_le_two,
    ← norm_of_fract_eq_zero hσ, h2] at h

/-- `‖u‖_{H^s} ≤ (2^s max(1, (c (2π)^{2k})⁻¹))^{1/2} ‖u‖_{W^{s,2}}`. -/
private theorem norm_equivₗ_le (hs : 0 ≤ s) (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖equivₗ hs u‖ ≤ √(2 ^ s * max 1
      ((fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal * (2 * π) ^ (2 * ⌊s⌋₊))⁻¹) *
        ‖u‖ := by
  set c := (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal with hc
  set M := max 1 (c * (2 * π) ^ (2 * ⌊s⌋₊))⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h2s : 0 < (2 : ℝ) ^ s := by positivity
  suffices key : ‖equivₗ hs u‖ ^ 2 ≤ 2 ^ s * M * ‖u‖ ^ 2 by
    rw [← Real.sqrt_sq (norm_nonneg (equivₗ hs u)), ← Real.sqrt_sq (norm_nonneg u),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt key
  by_cases hσ : Int.fract s = 0
  · refine (norm_equivₗ_sq_le_of_fract_eq_zero hs hσ u).trans ?_
    gcongr
    exact le_mul_of_one_le_right h2s.le hM1
  have hσ1 := Int.fract_lt_one s
  have hσ0 := (Int.fract_nonneg s).lt_of_ne' hσ
  set T : 𝓢'(E, F) := (toL2ₗ u : 𝓢'(E, F)) with hT
  set H := homogeneousSobolevENorm s T with hH
  have hHw : H ≤ ‖equivₗ hs u‖ₑ := by
    rw [hH, hT, ← toDistribution_equivₗ hs]
    exact BesselPotentialSpace.homogeneousSobolevENorm_le_enorm hs le_rfl _
  have hHt : H ≠ ⊤ := ne_top_of_le_ne_top eNorm_ne_top hHw
  -- `‖u‖²_{H^s} ≤ 2^s (‖u‖²_{L²} + ‖u‖²_{Ḣˢ})`
  have h1 : ‖equivₗ hs u‖ ^ 2 ≤ 2 ^ s * (‖toL2ₗ u‖ ^ 2 + H.toReal ^ 2) := by
    have h := BesselPotentialSpace.enorm_sq_le hs (equivₗ hs u)
    rw [toDistribution_equivₗ, homogeneousSobolevENorm_zero_lp] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top eNorm_ne_top, ENNReal.pow_ne_top hHt⟩)) h
    rwa [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2s.le,
      ENNReal.toReal_add (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top hHt),
      ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm] at h'
  -- `‖u‖_{L²} ≤ ‖u‖_{W^{k,2}}`
  have h2 : ‖toL2ₗ u‖ ≤ ‖u.toWkpSpace‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm]
    exact enorm_toL2ₗ_le u
  -- `[D^k u]_{W^{σ,2}} = c^{1/2} (2π)^k ‖u‖_{Ḣˢ}`
  have h3 : ‖u.fracDiffQuotLp‖ ^ 2 = c * (2 * π) ^ (2 * ⌊s⌋₊) * H.toReal ^ 2 := by
    have h := congrArg ENNReal.toReal (enorm_fracDiffQuotLp_eq hs hσ u)
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by positivity), ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
    rw [h, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← pow_mul, mul_comm ⌊s⌋₊ 2]
  -- `‖u‖²_{Ḣˢ} ≤ M [D^k u]²_{W^{σ,2}}`
  have h4 : H.toReal ^ 2 ≤ M * ‖u.fracDiffQuotLp‖ ^ 2 := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have h0 : H = 0 := homogeneousSobolevENorm_eq_zero_of_subsingleton
        (hs.lt_of_ne (by rintro rfl; simp at hσ)) _
      rw [h0, ENNReal.toReal_zero, zero_pow two_ne_zero]
      positivity
    have hcpos : 0 < c := ENNReal.toReal_pos (fracFourierConst_pos Module.finrank_pos.ne' _).ne'
      (fracFourierConst_ne_top _ hσ0 hσ1)
    have hpos : 0 < c * (2 * π) ^ (2 * ⌊s⌋₊) := by positivity
    rw [h3, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    calc (1 : ℝ) = (c * (2 * π) ^ (2 * ⌊s⌋₊))⁻¹ * (c * (2 * π) ^ (2 * ⌊s⌋₊)) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ M * (c * (2 * π) ^ (2 * ⌊s⌋₊)) := by gcongr; exact le_max_right _ _
  rw [norm_sq_eq_add]
  calc ‖equivₗ hs u‖ ^ 2 ≤ 2 ^ s * (‖toL2ₗ u‖ ^ 2 + H.toReal ^ 2) := h1
    _ ≤ 2 ^ s * (M * ‖u.toWkpSpace‖ ^ 2 + M * ‖u.fracDiffQuotLp‖ ^ 2) := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
          (le_mul_of_one_le_left (by positivity) hM1)
    _ = 2 ^ s * M * (‖u.toWkpSpace‖ ^ 2 + ‖u.fracDiffQuotLp‖ ^ 2) := by ring

/-! ### The equivalence -/

variable (F) in
/-- **`W^{s,2}(E; F) ≃ H^s(E; F)`**: for a complex Hilbert space `F` and every real `s ≥ 0`, the
fractional Sobolev space `W^{s,2}(E; F)` (weak derivatives up to order `k = ⌊s⌋₊` and the
Gagliardo seminorm of order `σ = Int.fract s` of `D^k u`) and the Bessel potential space
`H^s(E; F)` (Mathlib's `MemSobolev s 2`) consist of the same `L²` functions; the identity is a
continuous `ℝ`-linear equivalence, with the explicit bounds
`WspSpace.norm_equivBesselPotentialSpace_le` and `WspSpace.norm_le_norm_equivBesselPotentialSpace`.
For integer `s` it agrees with `WkpSpace.equivBesselPotentialSpace` through
`WspSpace.equivWkpSpace`. -/
def equivBesselPotentialSpace (hs : 0 ≤ s) :
    WspSpace (volume : Measure E) ⊤ 2 s F ≃L[ℝ] BesselPotentialSpace E F s 2 :=
  (equivₗ hs).toContinuousLinearEquivOfBounds
    (√(2 ^ s * max 1 ((fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal *
      (2 * π) ^ (2 * ⌊s⌋₊))⁻¹))
    ((2 * π) ^ ⌊s⌋₊ * √(1 + (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal))
    (norm_equivₗ_le hs) fun w ↦ by
      have h := norm_le_norm_equivₗ hs ((equivₗ hs).symm w)
      rwa [LinearEquiv.apply_symm_apply] at h

/-- `u ∈ W^{s,2}(E; F)` and its image in `H^s(E; F)` are the same tempered distribution. -/
theorem toDistribution_equivBesselPotentialSpace (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    (equivBesselPotentialSpace F hs u).toDistribution =
      (u.memWsp.memWkp.memLp_top.toLp u : 𝓢'(E, F)) :=
  rfl

/-- `w ∈ H^s(E; F)` and its preimage in `W^{s,2}(E; F)` are the same tempered distribution. -/
theorem toDistribution_equivBesselPotentialSpace_symm (hs : 0 ≤ s)
    (w : BesselPotentialSpace E F s 2) :
    (((equivBesselPotentialSpace F hs).symm w).memWsp.memWkp.memLp_top.toLp _ : 𝓢'(E, F)) =
      w.toDistribution := by
  have h := congrArg BesselPotentialSpace.toDistribution
    ((equivBesselPotentialSpace F hs).apply_symm_apply w)
  rwa [toDistribution_equivBesselPotentialSpace] at h

/-- **`‖u‖_{H^s} ≤ C ‖u‖_{W^{s,2}}`** with `C = (2^s max(1, (c (2π)^{2k})⁻¹))^{1/2}`,
`c = (fracFourierConst n σ).toReal`, `k = ⌊s⌋₊`, `σ = Int.fract s` (for integer `s`, `c` plays no
role and `C` may be replaced by `(√2)^k`). -/
theorem norm_equivBesselPotentialSpace_le (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖equivBesselPotentialSpace F hs u‖ ≤ √(2 ^ s * max 1
      ((fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal * (2 * π) ^ (2 * ⌊s⌋₊))⁻¹) *
        ‖u‖ :=
  norm_equivₗ_le hs u

/-- **`‖u‖_{W^{s,2}} ≤ (2π)^k (1 + c)^{1/2} ‖u‖_{H^s}`**, `c = (fracFourierConst n σ).toReal`,
`k = ⌊s⌋₊`, `σ = Int.fract s`. -/
theorem norm_le_norm_equivBesselPotentialSpace (hs : 0 ≤ s)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖u‖ ≤ (2 * π) ^ ⌊s⌋₊ *
      √(1 + (fracFourierConst (Module.finrank ℝ E) (Int.fract s)).toReal) *
        ‖equivBesselPotentialSpace F hs u‖ :=
  norm_le_norm_equivₗ hs u

/-- For integer `s`, `‖u‖_{H^s} ≤ (√2)^k ‖u‖_{W^{s,2}}` (`k = s`), the sharper integer-order
constant of `WkpSpace.equivBesselPotentialSpace`. -/
theorem norm_equivBesselPotentialSpace_le_of_fract_eq_zero (hs : 0 ≤ s) (hσ : Int.fract s = 0)
    (u : WspSpace (volume : Measure E) ⊤ 2 s F) :
    ‖equivBesselPotentialSpace F hs u‖ ≤ √2 ^ ⌊s⌋₊ * ‖u‖ := by
  have hk : (⌊s⌋₊ : ℝ) = s := by
    rw [natCast_floor_eq_intCast_floor hs, ← Int.self_sub_fract, hσ, sub_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  refine (norm_equivₗ_sq_le_of_fract_eq_zero hs hσ u).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm ⌊s⌋₊ 2, pow_mul, Real.sq_sqrt zero_le_two,
    ← Real.rpow_natCast (2 : ℝ) ⌊s⌋₊, hk]

end WspSpace

end PDEResLib

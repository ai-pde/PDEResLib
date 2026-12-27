import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.TestFunctionBound
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Embeddings.SobolevInequality.Conjugate
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}(E; F)` and `W₀^{1,p}(Ω; F)`

Let `E` be a real normed space of finite dimension `n`, `μ` an additive Haar measure on `E`,
`1 ≤ p < n` and `p*` the Sobolev conjugate, `1/p* = 1/p - 1/n`. The **Gagliardo–Nirenberg–Sobolev
inequality** `‖u‖_{L^{p*}} ≤ C ‖Du‖_{Lᵖ}` holds for `u ∈ W^{1,p}(E; F)` and, with the same
constant, for `u ∈ W₀^{1,p}(Ω; F)` and every open `Ω ⊆ E`, where `Du` is the weak differential
(`weakIteratedFDeriv μ Ω 1 u`), measured pointwise in the operator norm.

The inequality for `C¹_c` functions is Mathlib's (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`
and its variants, `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`), with Mathlib's
constants; it extends to the Sobolev spaces by density
(`Sobolev/Embeddings/SobolevInequality/TestFunctionBound.lean`). The value space `F` is as general
as in Mathlib:

* any Banach space `F` at the endpoint `p = 1`, `p* = n/(n-1)`;
* any Hilbert space `F` for `1 ≤ p < n`;
* any finite-dimensional normed space `F` for `1 ≤ p < n`, and for the bounded-domain form
  `‖u‖_{L^q(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}`, `0 < q ≤ p*` (Poincaré–Sobolev).

## Main results

* `PDEResLib.MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_one`,
  `MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner`,
  `MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq`: GNS on `W₀^{1,p}(Ω; F)`.
* `PDEResLib.MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_one`, `..._of_eq_inner`, `..._of_eq`:
  GNS on `W^{1,p}(E; F)`.
* `PDEResLib.MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate`: GNS on
  `W₀^{1,p}(Ω; F)` with the Sobolev conjugate `p* = np/(n-p)` (`PDEResLib.sobolevConjugate`).
* `PDEResLib.MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_le`: the Poincaré–Sobolev form
  `‖u‖_{L^q(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}` on `W₀^{1,p}(Ω; F)` for bounded `Ω` and `1/p - 1/n ≤ 1/q`;
  `PDEResLib.exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_isBounded`: the same with
  `0 < q ≤ np/(n-p)` and an unspecified constant `C > 0`.
* Bundled forms, `E` an inner-product space, `Du` measured pointwise in the norm of
  `FrobeniusMultilinear` (the Frobenius norm for Hilbert-valued `F`):
  `PDEResLib.WkpZero.eLpNorm_le_enorm_derivLp_of_eq`, `WkpZero.eLpNorm_le_enorm_derivLp_of_eq_inner`
  and `WkpZero.eLpNorm_le_enorm_derivLp_of_le` on `W₀^{1,p}(Ω; F)`, and
  `PDEResLib.WkpSpace.eLpNorm_le_enorm_derivLp_of_eq`,
  `WkpSpace.eLpNorm_le_enorm_derivLp_of_eq_inner` on `W^{1,p}(E; F)`.

## Implementation notes

The exponents follow Mathlib: `p p' : ℝ≥0` with `p'⁻¹ = p⁻¹ - n⁻¹` (for
`p' = sobolevConjugate n p` this is `PDEResLib.inv_sobolevConjugate`); the inequality forces
`p < n` and `0 < n`. The constants are Mathlib's (`SNormLESNormFDerivOfEqConst F μ p`, ...); they
depend on `E`, `μ`, `p` (and `F`, resp. `Ω` and `q`) only, not on `Ω` in the `p*` inequality.
-/

open MeasureTheory TopologicalSpace Filter Distributions Module
open scoped ENNReal NNReal

namespace PDEResLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-! ### Banach-valued functions: the endpoint `p = 1` -/

section Endpoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W₀^{1,1}(Ω; F)`**, endpoint case, any Banach
space `F`: if `n = dim E` and `p'` are Hölder conjugate (`p' = n/(n-1)`, `n ≥ 2`), then
`‖f‖_{L^{p'}(Ω)} ≤ C ‖Df‖_{L¹(Ω)}` for every open `Ω` and every `f ∈ W₀^{1,1}(Ω; F)`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_one (hf : MemWkpZero μ Ω 1 1 f)
    {p' : ℝ≥0} (hp' : NNReal.HolderConjugate (finrank ℝ E) p') :
    eLpNorm f p' (μ.restrict Ω) ≤
      eLpNormLESNormFDerivOneConst μ p' *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) 1 (μ.restrict Ω) :=
  hf.eLpNorm_le_of_forall_contDiff le_rfl _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_one μ hφ hφc hp'

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W^{1,1}(E; F)`**, endpoint case, any Banach
space `F`: `‖f‖_{L^{n/(n-1)}} ≤ C ‖Df‖_{L¹}` for every `f ∈ W^{1,1}(E; F)`, `n = dim E ≥ 2`. -/
theorem MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_one (hf : MemWkp μ ⊤ 1 1 f) {p' : ℝ≥0}
    (hp' : NNReal.HolderConjugate (finrank ℝ E) p') :
    eLpNorm f p' μ ≤
      eLpNormLESNormFDerivOneConst μ p' * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) 1 μ :=
  hf.eLpNorm_le_of_forall_contDiff le_rfl ENNReal.one_ne_top _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_one μ hφ hφc hp'

end Endpoint

/-! ### Hilbert-valued functions -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {f : E → F} {p p' : ℝ≥0}

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W₀^{1,p}(Ω; F)`**, any Hilbert space `F`: for
`1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖f‖_{L^{p'}(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every
open `Ω` and every `f ∈ W₀^{1,p}(Ω; F)`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner
    (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm f p' (μ.restrict Ω) ≤
      eLpNormLESNormFDerivOfEqInnerConst μ p *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  hf.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp) _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hφ hφc hp hn hp'

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}(E; F)`**, any Hilbert space `F`: for
`1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖f‖_{L^{p'}} ≤ C ‖Df‖_{Lᵖ}` for every
`f ∈ W^{1,p}(E; F)`. -/
theorem MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner (hf : MemWkp μ ⊤ p 1 f)
    (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm f p' μ ≤
      eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ :=
  hf.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp) ENNReal.coe_ne_top _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hφ hφc hp hn hp'

end Inner

/-! ### Functions with values in a finite-dimensional space -/

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F} {p p' : ℝ≥0}

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W₀^{1,p}(Ω; F)`**, `F` finite-dimensional: for
`1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖f‖_{L^{p'}(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every
open `Ω` and every `f ∈ W₀^{1,p}(Ω; F)`, with `C` independent of `Ω`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq (hf : MemWkpZero μ Ω p 1 f)
    (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm f p' (μ.restrict Ω) ≤
      SNormLESNormFDerivOfEqConst F μ p *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  hf.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp) _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_of_eq μ hφ hφc hp hn hp'

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}(E; F)`**, `F` finite-dimensional: for
`1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖f‖_{L^{p'}} ≤ C ‖Df‖_{Lᵖ}` for every
`f ∈ W^{1,p}(E; F)`. -/
theorem MemWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq (hf : MemWkp μ ⊤ p 1 f)
    (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    eLpNorm f p' μ ≤ SNormLESNormFDerivOfEqConst F μ p * eLpNorm (weakIteratedFDeriv μ ⊤ 1 f) p μ :=
  hf.eLpNorm_le_of_forall_contDiff (by exact_mod_cast hp) ENNReal.coe_ne_top _ fun _ hφ hφc =>
    eLpNorm_le_eLpNorm_fderiv_of_eq μ hφ hφc hp hn hp'

/-- **Gagliardo–Nirenberg–Sobolev inequality on `W₀^{1,p}(Ω; F)` with the Sobolev conjugate**,
`F` finite-dimensional: for `1 ≤ p < n = dim E` and `p* = np/(n-p)` (`sobolevConjugate`),
`‖f‖_{L^{p*}(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every open `Ω` and every `f ∈ W₀^{1,p}(Ω; F)`, with `C`
independent of `Ω`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_sobolevConjugate
    (hf : MemWkpZero μ Ω p 1 f) (hp : 1 ≤ p) (hpn : p < finrank ℝ E) :
    eLpNorm f (sobolevConjugate (finrank ℝ E) p) (μ.restrict Ω) ≤
      SNormLESNormFDerivOfEqConst F μ p *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  hf.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp
    (Nat.cast_pos.1 ((zero_lt_one.trans_le hp).trans hpn))
    (inv_sobolevConjugate (zero_lt_one.trans_le hp) hpn)

/-- **Poincaré–Sobolev inequality on `W₀^{1,p}(Ω; F)`**, `Ω` bounded, `F` finite-dimensional: for
`1 ≤ p < n = dim E` and `1/p - 1/n ≤ 1/q` (that is, `0 < q ≤ p*`),
`‖f‖_{L^q(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W₀^{1,p}(Ω; F)`. -/
theorem MemWkpZero.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_le (hf : MemWkpZero μ Ω p 1 f)
    {q : ℝ≥0} (hp : 1 ≤ p) (h2p : p < finrank ℝ E)
    (hpq : p⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    eLpNorm f q (μ.restrict Ω) ≤
      eLpNormLESNormFDerivOfLeConst F μ Ω p q *
        eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) :=
  hf.eLpNorm_le_of_forall_testFunction_fderiv (by exact_mod_cast hp)
    Measure.AbsolutelyContinuous.rfl _ fun φ => by
      have hd := (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable (μ := μ)
      rw [eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset),
        ← eLpNormWithoutMeasurability_eq (hd.mono_measure Measure.restrict_le_self),
        eLpNorm_fderiv_restrict_eq_of_tsupport_subset φ.tsupport_subset,
        eLpNormWithoutMeasurability_eq hd]
      exact eLpNorm_le_eLpNorm_fderiv_of_le μ (φ.contDiff.of_le (by exact_mod_cast le_top))
        ((subset_tsupport _).trans φ.tsupport_subset) hp h2p hpq hΩ

/-- **Poincaré–Sobolev inequality on `W₀^{1,p}(Ω; F)`**, `Ω` bounded, `F` finite-dimensional,
existential form: for `1 ≤ p < n = dim E` and `0 < q ≤ p* = np/(n-p)` there is `C > 0` with
`‖f‖_{L^q(Ω)} ≤ C ‖Df‖_{Lᵖ(Ω)}` for every `f ∈ W₀^{1,p}(Ω; F)`. -/
theorem exists_eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_isBounded
    (hΩ : Bornology.IsBounded (Ω : Set E)) {q : ℝ≥0} (hp : 1 ≤ p) (h2p : p < finrank ℝ E)
    (hq : 0 < q) (hq' : (q : ℝ) ≤ finrank ℝ E * p / (finrank ℝ E - p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, MemWkpZero μ Ω p 1 f →
      eLpNorm f q (μ.restrict Ω) ≤ C * eLpNorm (weakIteratedFDeriv μ Ω 1 f) p (μ.restrict Ω) := by
  refine ⟨eLpNormLESNormFDerivOfLeConst F μ Ω p q + 1, add_pos_of_nonneg_of_pos zero_le
    one_pos, fun f hf => (hf.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_le hp h2p ?_ hΩ).trans ?_⟩
  rotate_left
  · gcongr
    exact_mod_cast le_self_add
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : (0 : ℝ) < finrank ℝ E - p := sub_pos.2 (by exact_mod_cast h2p)
  have hn : (0 : ℝ) < finrank ℝ E := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc (p : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ =
        ((finrank ℝ E : ℝ) * (p : ℝ) / ((finrank ℝ E : ℝ) - (p : ℝ)))⁻¹ := by
        field_simp
    _ ≤ (q : ℝ)⁻¹ := inv_anti₀ hq0 hq'

end FiniteDimensional

/-! ### The bundled spaces: derivatives in the Frobenius norm -/

section Bundled

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p p' : ℝ≥0}

omit [μ.IsAddHaarMeasure] in
/-- `‖Du‖_{Lᵖ}` in the operator norm is at most `‖Du‖_{Lᵖ}` in the norm of `FrobeniusMultilinear`
(the bundled one). -/
private theorem eLpNorm_weakIteratedFDeriv_le_enorm_derivLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {r : ℝ≥0∞} (u : WkpSpace μ Ω r 1 F) :
    eLpNorm (weakIteratedFDeriv μ Ω 1 u) r (μ.restrict Ω) ≤ ‖WkpSpace.derivLp 1 le_rfl u‖ₑ := by
  rw [WkpSpace.enorm_derivLp]
  exact eLpNorm_mono fun x => FrobeniusMultilinear.norm_le_norm_toFrobenius _

/-- **Gagliardo–Nirenberg–Sobolev inequality on the bundled `W₀^{1,p}(Ω; F)`**, `F`
finite-dimensional, `Du` measured in the norm of `FrobeniusMultilinear`: for `1 ≤ p` and
`1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖u‖_{L^{p'}(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}`. -/
theorem WkpZero.eLpNorm_le_enorm_derivLp_of_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) (u : WkpZero μ Ω p 1 F) :
    eLpNorm ((u : WkpSpace μ Ω p 1 F) : E → F) p' (μ.restrict Ω) ≤
      SNormLESNormFDerivOfEqConst F μ p * ‖WkpSpace.derivLp 1 le_rfl (u : WkpSpace μ Ω p 1 F)‖ₑ :=
  ((mem_WkpZero_iff.1 u.2).eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn hp').trans
    (by gcongr; exact eLpNorm_weakIteratedFDeriv_le_enorm_derivLp _)

/-- **Gagliardo–Nirenberg–Sobolev inequality on the bundled `W₀^{1,p}(Ω; F)`**, `F` a Hilbert
space, `Du` measured in the Frobenius norm: for `1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`),
`‖u‖_{L^{p'}(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}`. -/
theorem WkpZero.eLpNorm_le_enorm_derivLp_of_eq_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) (u : WkpZero μ Ω p 1 F) :
    eLpNorm ((u : WkpSpace μ Ω p 1 F) : E → F) p' (μ.restrict Ω) ≤
      eLpNormLESNormFDerivOfEqInnerConst μ p *
        ‖WkpSpace.derivLp 1 le_rfl (u : WkpSpace μ Ω p 1 F)‖ₑ :=
  ((mem_WkpZero_iff.1 u.2).eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner hp hn hp').trans
    (by gcongr; exact eLpNorm_weakIteratedFDeriv_le_enorm_derivLp _)

/-- **Poincaré–Sobolev inequality on the bundled `W₀^{1,p}(Ω; F)`**, `Ω` bounded, `F`
finite-dimensional, `Du` measured in the norm of `FrobeniusMultilinear`: for `1 ≤ p < n = dim E`
and `1/p - 1/n ≤ 1/q`, `‖u‖_{L^q(Ω)} ≤ C ‖Du‖_{Lᵖ(Ω)}`. -/
theorem WkpZero.eLpNorm_le_enorm_derivLp_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {q : ℝ≥0} (hp : 1 ≤ p) (h2p : p < finrank ℝ E)
    (hpq : p⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) (hΩ : Bornology.IsBounded (Ω : Set E))
    (u : WkpZero μ Ω p 1 F) :
    eLpNorm ((u : WkpSpace μ Ω p 1 F) : E → F) q (μ.restrict Ω) ≤
      eLpNormLESNormFDerivOfLeConst F μ Ω p q *
        ‖WkpSpace.derivLp 1 le_rfl (u : WkpSpace μ Ω p 1 F)‖ₑ :=
  ((mem_WkpZero_iff.1 u.2).eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_le hp h2p hpq hΩ).trans
    (by gcongr; exact eLpNorm_weakIteratedFDeriv_le_enorm_derivLp _)

/-- **Gagliardo–Nirenberg–Sobolev inequality on the bundled `W^{1,p}(E; F)`**, `F`
finite-dimensional, `Du` measured in the norm of `FrobeniusMultilinear`: for `1 ≤ p` and
`1/p' = 1/p - 1/n` (`n = dim E > 0`), `‖u‖_{L^{p'}} ≤ C ‖Du‖_{Lᵖ}`. -/
theorem WkpSpace.eLpNorm_le_enorm_derivLp_of_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) (u : WkpSpace μ ⊤ p 1 F) :
    eLpNorm (u : E → F) p' μ ≤
      SNormLESNormFDerivOfEqConst F μ p * ‖WkpSpace.derivLp 1 le_rfl u‖ₑ := by
  refine (u.memWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq hp hn hp').trans ?_
  gcongr
  simpa only [restrict_top_eq] using eLpNorm_weakIteratedFDeriv_le_enorm_derivLp u

/-- **Gagliardo–Nirenberg–Sobolev inequality on the bundled `W^{1,p}(E; F)`**, `F` a Hilbert space,
`Du` measured in the Frobenius norm: for `1 ≤ p` and `1/p' = 1/p - 1/n` (`n = dim E > 0`),
`‖u‖_{L^{p'}} ≤ C ‖Du‖_{Lᵖ}`. -/
theorem WkpSpace.eLpNorm_le_enorm_derivLp_of_eq_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (hp : 1 ≤ p) (hn : 0 < finrank ℝ E)
    (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) (u : WkpSpace μ ⊤ p 1 F) :
    eLpNorm (u : E → F) p' μ ≤
      eLpNormLESNormFDerivOfEqInnerConst μ p * ‖WkpSpace.derivLp 1 le_rfl u‖ₑ := by
  refine (u.memWkp.eLpNorm_le_eLpNorm_weakIteratedFDeriv_of_eq_inner hp hn hp').trans ?_
  gcongr
  simpa only [restrict_top_eq] using eLpNorm_weakIteratedFDeriv_le_enorm_derivLp u

end Bundled

end PDEResLib
